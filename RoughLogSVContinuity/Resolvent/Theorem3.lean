import RoughLogSVContinuity.Resolvent.GeneralTilt
import RoughLogSVContinuity.Resolvent.GeneralMargin

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {S₀ : ℝ}

/-- Part 2. The stopped extension represents the process on the given interval.
The only use of equality of the expectations is the reductio. -/
theorem strict (g : G) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Solution g hB S₀ v S) :
    IsLocalMartingale (hold (horizon g) S) ℱ μ ∧ ¬ Martingale (hold (horizon g) S) ℱ μ ∧
    Integrable (S (horizon g)) μ ∧ (∫ ω, S (horizon g) ω ∂μ) < S₀ := by
  obtain ⟨hL,hi,hle,_⟩ := share_finite (par g) hw hz h₀ h hx.vol hx.stock hx.price
  have hlt : (∫ ω, S (horizon g) ω ∂μ) < S₀ := by
    refine lt_of_le_of_ne hle ?_
    intro he
    obtain ⟨δ,hd,ht,hev⟩ := select_layer g
    obtain ⟨M,_,hA⟩ := hev.exists
    obtain ⟨_,hQ,hW,_,_,ha,hb,h7⟩ := double_tilt g hw hz h₀ h hx he M
    have hs : Safe (par g) μ v := by
      filter_upwards [initial g hw hx.vol hx.eqn,hx.nonneg] with ω h₁ h₂ using ⟨h₁,h₂⟩
    exact impossible_tilt g hd ht hA hW (shifted_cont g M hB hw hx.vol)
      (null_transfer hb h₀) hx.vol (ha.ae_le hs) h7
  refine ⟨hL,?_,hi,hlt⟩
  intro hm
  have he := hm.setIntegral_eq (show (0:ℝ≥0) ≤ horizon g from zero_le)
    (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ,hold,min_self,min_eq_left (zero_le (a := horizon g))] at he
  have hinit : S 0 =ᵐ[μ] fun _ => S₀ := hx.price.1
  rw [integral_congr_ae hinit,integral_const,probReal_univ,one_smul] at he
  exact hlt.ne he.symm

/-- Theorem 3, pp. 7–9 of the submitted PDF. The kernel hypotheses are in
GeneralKernelParams. No existence theorem for arbitrary kernels is assumed or
claimed beyond the continuous solution explicitly supplied by the statement. -/
theorem theorem3 (g : G) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Solution g hB S₀ v S) :
    0 < g.I₀ ∧
    (∀ δ ∈ Ioo 0 g.T, (quotients g δ).Nonempty ∧ BddAbove (quotients g δ) ∧
      Bsup g δ ≤ 2 * mass g g.T / δ) ∧
    (∀ s ∈ Ico 0 g.T, g.W₂ s / (g.T-s) ≤ 2*mass g (g.T-s)) ∧
    (∀ δ ∈ Ioo 0 g.T, 0 ≤ g.tail δ ∧ g.tail δ ≤ 2*mass g δ ^ 2 / g.q * δ) ∧
    Tendsto (fun δ => 2*mass g δ ^ 2 / g.q * δ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto g.tail (𝓝[>] 0) (𝓝 0) ∧
    IsLocalMartingale (hold (horizon g) S) ℱ μ ∧ ¬ Martingale (hold (horizon g) S) ℱ μ ∧
    Integrable (S (horizon g)) μ ∧ (∫ ω, S (horizon g) ω ∂μ) < S₀ := by
  refine ⟨I_pos g,?_,fun _ hs => ratio_bound g hs,(eq27 g).1,(eq27 g).2.1,
    (eq27 g).2.2,strict g hw hz h₀ h hx⟩
  intro δ hd
  obtain ⟨hn,hb,hu,_⟩ := eq26 g hd
  exact ⟨hn,hb,hu⟩

end General
