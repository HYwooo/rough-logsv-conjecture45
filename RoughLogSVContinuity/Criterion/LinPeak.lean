import RoughLogSVContinuity.Criterion.UniPeak
import RoughLogSVContinuity.Criterion.LinSystem

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open General
open ChangeSign (d)
variable {K J : ℝ≥0 → ℝ} {α γ p : ℝ}

lemma conv_peak (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hp : 2 ≤ p) (hq : 1 < γ * (p/2)) (T : ℝ≥0)
    {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ {v : Proc Ω} (hv : Nice ℱ v), (∀ t ≤ T, mp μ p v t ≤ M) →
      ∫⁻ ω, peak p T (conv hB hk hv) ω ∂μ ≤ A := by
  obtain ⟨L,hl⟩ := increment hB hw hk hp T hM
  obtain ⟨A,hA,ha⟩ := uniform_peak (μ := μ) L (one_le_two.trans hp) hq T
  refine ⟨A,hA,fun {v} hv hm => ?_⟩
  specialize hl hv hm
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_two hp
  let V := fun (s : ℝ≥0) => conv hB hk hv (min s T)
  have hva : ∀ t, Measurable (V t) := fun t => conv_meas hw hk hv _
  have hinc (s t : ℝ≥0) (hst : s ≤ t) :
      ∫⁻ ω, edist (V s ω) (V t ω) ^ p ∂μ ≤ L * edist s t ^ (γ*(p/2)) := by
    have hd : min t T - min s T ≤ t - s := by
      rw [tsub_le_iff_right]
      rcases le_total s T with hs | hs
      · rw [min_eq_left hs, tsub_add_cancel_of_le hst]
        exact min_le_left _ _
      · rw [min_eq_right hs]
        exact (min_le_right _ _).trans le_add_self
    have he : edist s t = ((t - s : ℝ≥0) : ℝ≥0∞) := by
      rw [edist_nndist, NNReal.nndist_eq, tsub_eq_zero_of_le hst, max_eq_right zero_le]
    rw [he]
    refine le_trans (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
      ((hl _ _ (min_le_min_right _ hst) (min_le_right _ _)).trans (mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hd) (zero_le_one.trans hq.le))))
    rw [edist_comm, eDist_eq_eNorm_sub]
  have hKol : IsKolmogorovProcess V μ p (γ*(p/2)) L := by
    refine .mk_of_secondCountableTopology hva (fun s t => ?_) hp0 (zero_lt_one.trans hq)
    rcases le_total s t with hst|hst
    · exact hinc s t hst
    · simp only [edist_comm (V s _), edist_comm s t]
      exact hinc t s hst
  have hzero : V 0 =ᵐ[μ] 0 := by
    simp only [V,min_eq_left zero_le]
    exact localItoMod_zero_ae (hB.filtered 0) (hw 0) (noise_sq hk hv 0)
  have he : peak p T V = peak p T (conv hB hk hv) := by
    funext ω
    simp only [peak,V,sample,min_assoc,min_self]
  rw [← he]
  exact ha hKol hzero

end Criterion
