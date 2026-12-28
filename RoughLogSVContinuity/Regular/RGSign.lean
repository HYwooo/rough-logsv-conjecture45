import RoughLogSVContinuity.Regular.RGShift

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
open Paper Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open General Euler
variable {g : G} {X : Vol Ω} {p : Coeff}

lemma positive_cut (p : Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (T : ℝ≥0) (n : ℕ) :
    ∃ X, CutEq p n hB T X ∧ Moment μ T X ∧ Nonnegative μ T (coord X) := by
  obtain ⟨X,hx,hM⟩ := cut_exists p n hB hw h0
  obtain ⟨Y,hy,hy'⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hw h0 (kernel_ok p)
    (upper_good p) (g := fun _ _ => p.σ₀) continuous_const
  have hd : Continuous (cut p n) := by unfold cut drift clip; fun_prop
  have h := comparison hw hd (clipped_lipschitz p n) (upper_good p) (between p n)
    hx hy (hM 2 zero_le_two) (hy' 2 zero_le_two) T
  exact ⟨X,hx T,hM 2 zero_le_two T,h.mono fun _ hh t ht => (hh t ht).1⟩

def approxData (hc : CM g.K) (hn : Nonzero g.K) (m : ℕ) :=
  data g (shape_smooth hc hn m) (by norm_num) le_rfl

lemma as_full (hc : CM g.K) (hn : Nonzero g.K)
    (hx : Barrier.GE g hB X) :
    Full (approxData hc hn 0) (General.K g) hB (horizon g) X := by
  have hb : Barrier.bG g = b (approxData hc hn 0) := by
    funext s x i
    rw [b,normC,one_mul]
    rfl
  have ha : Barrier.aG g = a (approxData hc hn 0) := by
    funext s x i j
    rw [a,normC,one_mul,mul_comm]
    rfl
  unfold Full
  rw [← hb,← ha]
  exact hx

/-- Automatic nonnegativity. The input is a signed continuous
adapted process satisfying the volatility equation. There is no
power bound, moment bound, or hypothesis about the price. -/
theorem cm_nonnegative (hc : CM g.K) (hn : Nonzero g.K)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (he : volatilityEq g hB hv) : Nonnegative μ (horizon g) v := by
  have hx := as_full hc hn (Barrier.promote hv he)
  refine sign_of_limit hw (K_meas g) (axis_meas hc) (axis_square g) hx
    (fun m => onAxis (smooth g.K m)) (fun m => (kernel_ok (approxData hc hn m)).measurable)
    (axis_le hc hn) (smooth_converges hc hn) ?_
  intro n m
  obtain ⟨X,hx,hm,hp⟩ := positive_cut (approxData hc hn m) hB hw h0 (horizon g) n
  refine ⟨X,?_,hm,hp⟩
  have h1 : bc (approxData hc hn 0) n = bc (approxData hc hn m) n := by
    funext s x i; simp only [bc,normC,drift,approxData,data]
  have h2 : a (approxData hc hn 0) = a (approxData hc hn m) := by
    funext s x i j; simp only [a,normC,amp,approxData,data]
  have h3 : forcing (Ω := Ω) (approxData hc hn 0) = forcing (approxData hc hn m) := by
    funext s ω i; simp only [forcing,approxData,data]
  unfold Truncated
  rw [h1,h2,h3]
  exact hx

/-- The raw volatility equation at every horizon. -/
def SignedEquation {K : ℝ → ℝ} (p : Model) (h : LocSq K) (hB : IsBrownianFamily B ℱ μ)
    (hv : Nice ℱ v) : Prop :=
  ∀ (T : ℝ) (hT : 0 < T) t (ht : t ≤ T.toNNReal), ∀ᵐ z ∂μ,
    v t z - p.σ₀ = (∫ s, lag h hT t s * ((p.κ₁+p.κ₂*v s z)*(p.θ-v s z)) ∂timeMeasureT t) +
      (localItoMod (hB.filtered 0) (General.sq_times (lagM h hT t) (lagSq h hT ht)
        (nc p.β hv)) t z +
       localItoMod (hB.filtered 1) (General.sq_times (lagM h hT t) (lagSq h hT ht)
        (nc p.ε hv)) t z)

theorem cm_global_nonnegative {K : ℝ → ℝ} {p : Model} {h : LocSq K}
    (hc : CM K) (hn : Nonzero K) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hv : Nice ℱ v) (hx : SignedEquation p h hB hv) :
    ∀ᵐ ω ∂μ, ∀ t, 0 ≤ v t ω := by
  have step (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n:ℝ≥0)+1, 0 ≤ v t ω := by
    let u := (n:ℝ≥0) + 1
    have hu : 0 < (u:ℝ) := NNReal.coe_pos.mpr (by unfold u; positivity)
    obtain ⟨L,hL,_,he⟩ := (hc.decreasing hn h.localInt).exists_local hu
    let d : G := ⟨p.σ₀,p.κ₁,p.κ₂,p.θ,p.β,p.ε,u,L,K,p.hσ,p.h1,p.h2,p.hθ.le,p.hβ,hu,
      measure_ne_top _ _,h _ hu,he⟩
    have hh := cm_nonnegative (g := d) (hB := hB) hc hn hw h0 hv (hx _ hu)
    rw [show horizon d = u from Real.toNNReal_coe] at hh
    exact hh
  filter_upwards [ae_all_iff.mpr step] with ω hω t
  exact hω ⌈t⌉₊ t ((Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one))

end RegularSV
