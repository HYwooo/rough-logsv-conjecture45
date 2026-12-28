import RoughLogSVContinuity.Regular.RGShape
import RoughLogSVContinuity.Regular.RGGlobal
import RoughLogSVContinuity.Volterra.VolterraTest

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

open General
variable {g : G} {H : ℝ} {k : ℝ≥0 → ℝ} {X : Vol Ω}

def data (g : G) (h : Shape k H) (hp : 0 < H) (hu : H ≤ 1/2) : Coeff :=
  ⟨H,g.σ₀,g.κ₁,g.κ₂,g.θ,g.β,g.ε,hp,hu,g.hσ₀_pos,g.hκ₁_nonneg,g.hκ₂_nonneg,g.hθ_nonneg,k,h⟩

/-- The choice of Borel representative, including the value at zero,
is immaterial in both the Lebesgue and local Itô integrals. -/
lemma lag_agrees (he : ∀ r : ℝ≥0, 0 < r → r ≤ horizon g → k r = g.K r)
    (ht : t ≤ horizon g) :
    ∀ᵐ s ∂timeMeasureT t, k (t-s) = lagK g t s := by
  filter_upwards [lag_rep g ht,ae_open t] with s h hs
  rw [h,he (t-s) (tsub_pos_of_lt hs.2) (tsub_le_self.trans ht),NNReal.coe_sub hs.2.le]

lemma scalar_eq (hw : ∀ j ω, Continuous fun t => B j t ω)
    (he : ∀ r : ℝ≥0, 0 < r → r ≤ horizon g → k r = g.K r)
    {h : Shape k H} {hp : 0 < H} {hu : H ≤ 1/2}
    (hx : VEq (data g h hp hu) hB (horizon g) X) :
    volatilityEq g hB (nice_vol hx) := by
  intro t ht
  have hk := lag_agrees he ht
  have hd (ω : Ω) : (∫ s in Ioc 0 t, convCoeff k (b (data g h hp hu)) t s (X s ω) () ∂timeMeasure) =
      (∫ s, lagK g t s * origDrift g (coord X) s ω ∂timeMeasureT t) := by
    refine integral_congr_ae ?_
    filter_upwards [hk] with s hs
    simp only [convCoeff,Pi.smul_apply,smul_eq_mul,hs,b,normC,one_mul]
    rfl
  have hβ := localItoMod_congr (hB.filtered 0) (hw 0) (hx.diffusion t ht () 0)
    (sq_times (lag_meas g t) (lag_sq g ht) (nc g.β (nice_vol hx)))
    (ae_of_all _ fun ω => hk.mono fun s hs => by
      simp [convCoeff,a,kernel,normC,data,amp,hs,times,coord,mul_comm])
  have hε := localItoMod_congr (hB.filtered 1) (hw 1) (hx.diffusion t ht () 1)
    (sq_times (lag_meas g t) (lag_sq g ht) (nc g.ε (nice_vol hx)))
    (ae_of_all _ fun ω => hk.mono fun s hs => by
      simp [convCoeff,a,kernel,normC,data,amp,hs,times,coord,mul_comm])
  filter_upwards [hx.equation t ht,hβ,hε] with ω hv h1 h2
  specialize hv ()
  rw [Fin.sum_univ_two] at hv
  rw [← hd ω,sub_eq_iff_eq_add',← add_assoc,h1 t le_rfl,h2 t le_rfl]
  exact hv

theorem on_horizon (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (he : ∀ r : ℝ≥0, 0 < r → r ≤ horizon g → k r = g.K r)
    {h : Shape k H} {hp : 0 < H} {hu : H ≤ 1/2}
    (hx : Global (data g h hp hu) hB S₀ X S) :
    General.Solution g hB S₀ (coord X) S :=
  ⟨nice_vol (hx.2 (horizon g)).1,hold_nice _ hx.1,(hx.2 (horizon g)).2,vol_nonnegative hw h0 (hx.2 (horizon g)).1,
    scalar_eq hw he (hx.2 (horizon g)).1⟩

/-- A positive theorem for the general-kernel setting. No solution,
moment estimates, or positivity of the process are supplied. -/
theorem regular_general (g : G) (h : Shape k H) (hp : 0 < H) (hu : H ≤ 1/2)
    (he : ∀ r : ℝ≥0, 0 < r → r ≤ horizon g → k r = g.K r)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    ∃ v S, General.Solution g hB S₀ v S ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ horizon g, 0 ≤ v t ω ∧ 0 < S t ω) ∧
      (∀ v' (hv' : Nice ℱ v') S', volatilityEq g hB hv' → PEq hB (horizon g) S₀ v' S' →
        ∀ᵐ ω ∂μ, ∀ t ≤ horizon g, v t ω = v' t ω ∧ S t ω = S' t ω) ∧
      IsLocalMartingale (hold (horizon g) S) ℱ μ ∧ ¬ Martingale (hold (horizon g) S) ℱ μ ∧
      Integrable (S (horizon g)) μ ∧ (∫ ω, S (horizon g) ω ∂μ) < S₀ := by
  obtain ⟨X,S,hx⟩ := global_exists (data g h hp hu) hB hw h0 S₀
  have sol := on_horizon hw h0 he hx
  refine ⟨_,_,sol,?_,fun _ hv _ hv' hs' =>
    Barrier.pair_unique hw sol.vol hv sol.eqn hv' sol.price hs',
    (General.theorem3 g hw hz h0 hs sol).2.2.2.2.2.2⟩
  filter_upwards [sol.nonneg,(hx.2 (horizon g)).positive hw hs] with ω h1 h2 t ht
  exact ⟨h1 t ht,h2 t ht⟩

end RegularSV
