import RoughLogSVContinuity.Fractional.Section3

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Barrier
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

set_option maxHeartbeats 800000
/-- An event with sizeable mass cannot carry tiny density except on a tiny
exceptional set when the second moment of the density is controlled. -/
lemma cost {A E : Set Ω} {D : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (ha : MeasurableSet A) (he : MeasurableSet E)
    (hD : Integrable D μ) (hD2 : Integrable (fun ω => D ω ^ 2) μ)
    (hm : 1/4 ≤ ∫ ω in A, D ω ∂μ) (hu : (∫ ω, D ω ^ 2 ∂μ) ≤ C)
    (hb : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ E → D ω ≤ 1/8) :
    1 ≤ 64*C * μ.real E := by
  have hh : (∫ ω, (16*C) * A.indicator D ω ∂μ) ≤
      ∫ ω, (2*C + (64*C^2) * E.indicator (fun _ => (1:ℝ)) ω) + D ω ^ 2 ∂μ := by
    have hF : Integrable (fun ω => E.indicator (fun _ => (1:ℝ)) ω) μ :=
      (integrable_const 1).indicator he
    refine integral_mono_ae ((hD.indicator ha).const_mul (16*C))
      (((integrable_const (2*C)).add (hF.const_mul (64*C^2))).add hD2) ?_
    filter_upwards [hb] with ω h
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      by_cases hw' : ω ∈ A
      · rw [indicator_of_mem hw']
        nlinarith [sq_nonneg (D ω - 8*C)]
      · rw [indicator_of_notMem hw']
        nlinarith [sq_nonneg (D ω)]
    rw [indicator_of_notMem hw]
    by_cases hw' : ω ∈ A
    · rw [indicator_of_mem hw']
      nlinarith [mul_le_mul_of_nonneg_left (h hw' hw) hC.le,sq_nonneg (D ω)]
    rw [indicator_of_notMem hw']
    nlinarith [sq_nonneg (D ω)]
  have hF : Integrable (fun ω => E.indicator (fun _ => (1:ℝ)) ω) μ :=
    (integrable_const 1).indicator he
  erw [integral_const_mul,integral_indicator ha,
    integral_add ((integrable_const (2*C)).add (hF.const_mul (64*C^2))) hD2,
    integral_add (integrable_const (2*C)) (hF.const_mul (64*C^2)),
    integral_const,integral_const_mul,integral_indicator he,setIntegral_const,
    probReal_univ,smul_eq_mul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hC
  linarith [mul_le_mul_of_nonneg_left hm hC.le]

omit mΩ in
lemma scale_qv (a : ℝ) (f : Proc Ω) (T : ℝ≥0) (ω : Ω) :
    qv (fun s x => a * f s x) T ω = a^2 * qv f T ω := by
  unfold qv driftPath
  simp_rw [mul_pow]
  rw [integral_const_mul]

lemma density_moments (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun u => W u ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hf : PathwiseSquareIntegrable ℱ T f) {C : ℝ} (hb : ∀ ω, qv f T ω ≤ C)
    (hs : s ≤ T) (hZ : ∀ᵐ ω ∂μ, expo hW hf s ω = 1) {A : Set Ω}
    (ha : MeasurableSet[ℱ s] A) :
    let D := expo hW hf T
    Integrable D μ ∧ (∫ ω in A, D ω ∂μ) = μ.real A ∧
      Integrable (fun ω => D ω ^ 2) μ ∧ (∫ ω, D ω ^ 2 ∂μ) ≤ Real.exp C := by
  obtain ⟨_,Z,hm,h⟩ := true_dd hW hw h₀ hf (ae_of_all _ hb)
  have hT : Z T =ᵐ[μ] expo hW hf T := h.mono fun ω hω => by simpa only [min_self] using hω T
  have hi := (hm.integrable T).congr hT
  have hs' : Z s =ᵐ[μ] fun _ => 1 := by
    filter_upwards [h,hZ] with ω hh he
    rw [hh s,min_eq_left hs,he]
  refine ⟨hi,?_,?_⟩
  · have he := hm.setIntegral_eq hs ha
    rw [integral_congr_ae (ae_restrict_of_ae hs'),integral_congr_ae (ae_restrict_of_ae hT)] at he
    simpa using he.symm
  have hg := hf.const_mul 2
  have hc (ω : Ω) : qv (fun t ω => 2 * f t ω) T ω ≤ 2^2 * C := by
    rw [scale_qv]; exact mul_le_mul_of_nonneg_left (hb ω) (by norm_num)
  obtain ⟨he,Y,hy,hy'⟩ := true_dd hW hw h₀ hg (ae_of_all _ hc)
  have hj : Integrable (expo hW hg T) μ := (hy.integrable T).congr
    (hy'.mono fun _ h => by simpa only [min_self] using h T)
  have hu : ∀ᵐ ω ∂μ, (expo hW hf T ω)^2 ≤ Real.exp C * expo hW hg T ω := by
    filter_upwards [localItoMod_const_mul hW hw 2 hf hg] with ω hh
    unfold expo exponent
    rw [hh T le_rfl,scale_qv, sq, ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [hb ω]
  have h2 := (hj.const_mul (Real.exp C)).mono'
    (hi.aestronglyMeasurable.pow 2) (hu.mono fun _ h => by
      rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]; exact h)
  refine ⟨h2,(integral_mono_ae h2 (hj.const_mul _) hu).trans_eq ?_⟩
  rw [integral_const_mul,he,mul_one]

end Barrier
