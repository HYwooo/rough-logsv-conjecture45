import RoughLogSVContinuity.Criterion.LinIncrement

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

def weight (K : ℝ≥0 → ℝ) (t : ℝ≥0) := ‖K t‖ₑ ^ 2

lemma wm (hk : IsVolterraKernel K γ) : Measurable (weight K) := hk.measurable.eNorm.pow_const _

lemma conv_meas (hw : ∀ j ω, Continuous fun t => B j t ω) (hk : IsVolterraKernel K γ)
    (hv : Nice ℱ v) (t : ℝ≥0) : Measurable (conv hB hk hv t) :=
  (((localItoMod_isStronglyPredictable (hB.filtered 0) (hw 0) (noise_sq hk hv t)).stronglyAdapted t).mono (ℱ.le _)).measurable

lemma est (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hp : 2 ≤ p) (T : ℝ≥0) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ {v : Proc Ω} (hv : Nice ℱ v) t, t ≤ T →
    mp μ p (conv hB hk hv) t ≤ c * ∫⁻ s in Ioc 0 t, weight K (t-s) * mp μ p v s ∂timeMeasure := by
  obtain ⟨C,hC,h⟩ := criterion_bound (ι := Unit) hB hw hp T
  have hp0 : 0 ≤ p/2 - 1 := by linarith
  refine ⟨C * (∫⁻ s in Ioc 0 T, weight K s ∂timeMeasure) ^ (p/2-1),
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hp0 (hk.lintegral_sq_ne_top T)),?_⟩
  intro v hv t ht
  have ha : StronglyAdapted ℱ (Barrier.liftV v) :=
    fun t => (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ =>
      continuous_id).comp_stronglyMeasurable (hv.ad t)
  have hc : ∀ ω, Continuous fun t => Barrier.liftV v t ω :=
    fun ω => continuous_pi fun _ => hv.cont ω
  have hm : Measurable (Function.uncurry v) := measurable_uncurry_of_continuous_of_measurable
    hv.cont fun t => ((hv.ad t).mono (ℱ.le _)).measurable
  have hh := h t ht (fun s => K (t-s)) (fun s ω => Barrier.bG d s (Barrier.liftV v s ω))
    (fun s ω => Barrier.aG d s (Barrier.liftV v s ω)) (fun s ω => ‖v s ω‖ₑ)
    (hk.measurable.comp (measurable_const.sub measurable_id)) hm.eNorm
    (fun s ω => pi_eBound (fun i => by simp [Barrier.bG,d]))
    (fun s ω => pi_eBound (fun i => pi_eBound fun j => by
      by_cases hj : j = 0 <;> simp [Barrier.aG,d,Barrier.liftV,hj]))
    ((path hk t).pathwiseSquareIntegrable ha hc)
  refine le_trans (lintegral_mono_ae ?_) (hh.trans (mul_le_mul' (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow ?_ hp0)) le_rfl))
  · filter_upwards [coord_ae (hB := hB) hw hk hv ha hc t] with ω he
    rw [← he]
    exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2
      (norm_le_pi_norm (criterionPart hB (path hk) ha hc t ω) ())) (zero_le_two.trans hp)
  · exact ((measurePreserving_sub_left_timeMeasure t).lintegral_comp (wm hk)).trans_le
      (lintegral_mono_set (Ioc_subset_Ioc_right ht))

end Criterion
