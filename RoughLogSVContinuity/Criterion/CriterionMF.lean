module
public import MathFinLib.Probability.Brownian.SDE.VolterraExistence
import all MathFinLib.Probability.Brownian.SDE.VolterraExistence

public section
noncomputable section
namespace MathFinLib.FilteredIto
open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg stronglyAdapted_of_ae_eq)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal
variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {K : ℝ≥0 → ℝ} {b b' : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ σ' : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}

theorem criterion_bound (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ≤ T, ∀ (k : ℝ≥0 → ℝ) (β : ℝ≥0 → Ω → ι → ℝ)
      (γ : ℝ≥0 → Ω → ι → J → ℝ) (a : ℝ≥0 → Ω → ℝ≥0∞), Measurable k →
      Measurable (Function.uncurry a) → (∀ s ω, ‖β s ω‖ₑ ≤ a s ω) → (∀ s ω, ‖γ s ω‖ₑ ≤ a s ω) →
      ∀ hγ : ∀ i j, PathwiseSquareIntegrable ℱ t fun s ω ↦ k s * γ s ω i j,
      ∫⁻ ω, ‖fun i ↦ ∫ s in Ioc 0 t, k s * β s ω i ∂timeMeasure
          + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω‖ₑ ^ p ∂μ
        ≤ C * (∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 ∂timeMeasure) ^ (p / 2 - 1)
          * ∫⁻ s in Ioc 0 t, ‖k s‖ₑ ^ 2 * ∫⁻ ω, a s ω ^ p ∂μ ∂timeMeasure := by
  exact exists_lintegral_volterra_rpow_le hB hBc hp T

def criterionPart (hB : IsBrownianFamily B ℱ μ)
    (hc : ∀ t, PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t)
    {X : ℝ≥0 → Ω → ι → ℝ} (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (t : ℝ≥0) (ω : Ω) : ι → ℝ := fun i ↦
  ∫ s in Ioc 0 t, K (t - s) * b s (X s ω) i ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) ((hc t).pathwiseSquareIntegrable hX hXc i j) t ω

theorem criterion_increment
    {hc : ∀ t, PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {γ : ℝ} (hK : IsVolterraKernel K γ)
    (hL : IsLipschitzCoeff b σ) {p : ℝ} (hp : 2 ≤ p) (N : ℝ≥0) {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ M' : ℝ≥0, ∀ (X : ℝ≥0 → Ω → ι → ℝ) (hX : StronglyAdapted ℱ X)
      (hXc : ∀ ω, Continuous fun t ↦ X t ω), (∀ u ≤ N, ∫⁻ ω, ‖X u ω‖ₑ ^ p ∂μ ≤ M) →
      ∀ s t, s ≤ t → t ≤ N →
      ∫⁻ ω, ‖criterionPart hB hc hX hXc t ω - criterionPart hB hc hX hXc s ω‖ₑ ^ p ∂μ
        ≤ M' * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (γ * (p / 2)) := by
  exact exists_lintegral_volterraPart_increment_le (hB := hB) (hc := hc) hBc hK hL hp N hM
end MathFinLib.FilteredIto
