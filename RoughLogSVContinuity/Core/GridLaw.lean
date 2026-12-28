import RoughLogSVContinuity.Core.GaussianSteps
import RoughLogSVContinuity.Core.PartitionsSV
import RoughLogSVContinuity.Core.Duality
import RoughLogSVConjecture45
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
The original-law Riemann–Itô sums. There are no probability tilts in
the solution data. The two extra scalar arguments of logDensity are
test parameters used only in the proof.
-/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

abbrev Params := GeneralKernelParams

def volStep (p : Params) (d x : ℝ) (w : ℝ × ℝ) :=
  (p.κ₁ + p.κ₂*x)*(p.θ-x)*d + x*(p.β*w.1 + p.ε*w.2)

def noise (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (ω : Ω) (i : ℕ) :=
  volStep p (g.dt i) (σ ω (g.t i)) (B.W (g.t (i+1)) ω - B.W (g.t i) ω)

def approxVol (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (ω : Ω) (t : ℝ) :=
  ∑ i ∈ Finset.range g.N, causal p.T p.K (t-g.t i) * noise p B σ g ω i

def approxLog (B : Drivers Q) (σ : Ω → ℝ → ℝ) {T : ℝ} (g : Grid T) (ω : Ω) :=
  ∑ i ∈ Finset.range g.N, (σ ω (g.t i) * ((B.W (g.t (i+1)) ω).1 - (B.W (g.t i) ω).1)
    - g.dt i * (σ ω (g.t i))^2 / 2)

def phi (p : Params) (t : ℝ) := (p.T-t)^2
def dir (p : Params) (m l t x : ℝ) := m - l * phi p t * x
def score (p : Params) (m l t d x : ℝ) (w : ℝ × ℝ) :=
  logStep d (x + p.β * dir p m l t x) (p.ε * dir p m l t x) w.1 w.2

def logDensity (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
    (g : Grid p.T) (m l : ℝ) (ω : Ω) :=
  ∑ i ∈ Finset.range g.N, score p m l (g.t i) (g.dt i) (σ ω (g.t i))
    (B.W (g.t (i+1)) ω - B.W (g.t i) ω)

def dens (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
    (g : Grid p.T) (m l : ℝ) (ω : Ω) := Real.exp (logDensity p B σ g m l ω)

theorem mean_density [IsProbabilityMeasure Q] (p : Params) (B : Drivers Q)
    (σ : Ω → ℝ → ℝ) (h : ∀ t : ℝ, Measurable[B.F t] (fun ω => σ ω t))
    (g : Grid p.T) (m l : ℝ) : UnitMean Q (dens p B σ g m l) := by
  let x := fun i ω => σ ω (g.t i)
  let a := fun i ω => x i ω + p.β * dir p m l (g.t i) (x i ω)
  let b := fun i ω => p.ε * dir p m l (g.t i) (x i ω)
  have hd (i : ℕ) : Measurable[B.F (g.t i)] (fun ω => dir p m l (g.t i) (x i ω)) :=
    measurable_const.sub (measurable_const.mul (h _))
  exact grid_mean B g.t g.mono g.start a b
    (fun i => (h _).add (measurable_const.mul (hd i))) (fun i => measurable_const.mul (hd i)) _

theorem log_base (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
    (g : Grid p.T) (ω : Ω) : logDensity p B σ g 0 0 ω = approxLog B σ g ω := by
  simp [logDensity, approxLog, score, logStep, dir]

theorem v_sq (p : Params) : p.ϑ^2 = p.β^2 + p.ε^2 :=
  Real.sq_sqrt (by positivity)

theorem density_square (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
    (g : Grid p.T) (m : ℝ) (ω : Ω) :
    (dens p B σ g m 0 ω)^2 =
      Real.exp (p.ϑ^2 * m^2 * p.T) * dens p B σ g 0 0 ω * dens p B σ g (2*m) 0 ω := by
  unfold dens
  rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold logDensity
  rw [show p.ϑ^2 * m^2 * p.T = ∑ i ∈ Finset.range g.N, p.ϑ^2 * m^2 * g.dt i by
    rw [← Finset.mul_sum,g.total]]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold score logStep dir
  rw [v_sq]
  ring

def cost (p : Params) (M t x : ℝ) :=
  p.lam * phi p t * (p.c₀ + p.A_M M*x + p.q*x^2) -
    (1/2)*p.lam^2*p.ϑ^2*(phi p t)^2*x^2

private theorem score_sub (p : Params) (M t d x : ℝ) (w : ℝ × ℝ) :
    score p (M/p.ϑ) p.lam t d x w - score p (M/p.ϑ) 0 t d x w =
      cost p M t x * d - p.lam * (phi p t * volStep p d x w) := by
  have hp : p.ϑ^2 * (M / p.ϑ) = p.ϑ*M := by
    have hv := p.ϑ_pos.ne'
    field_simp
  have ha : p.A_M M = p.c₁ + (p.β^2+p.ε^2)*(M/p.ϑ) := by
    rw [← v_sq, hp]; rfl
  unfold score logStep dir cost volStep
  rw [ha, v_sq]
  unfold GeneralKernelParams.c₁ GeneralKernelParams.c₀ GeneralKernelParams.q
  ring

theorem log_difference (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
    (g : Grid p.T) (M : ℝ) (ω : Ω) :
    logDensity p B σ g (M/p.ϑ) p.lam ω - logDensity p B σ g (M/p.ϑ) 0 ω =
      g.left (fun t => cost p M t (σ ω t)) -
      p.lam * ∑ i ∈ Finset.range g.N, phi p (g.t i) * noise p B σ g ω i := by
  unfold logDensity Grid.left noise
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => score_sub _ _ _ _ _ _)

end DirectSV
