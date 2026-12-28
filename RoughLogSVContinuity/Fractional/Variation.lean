import RoughLogSVContinuity.Fractional.Balance

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {p : ModelParams} {f : Proc Ω}
def stoppedRate (τ : Ω → ℝ≥0) (l : ℝ) (f : Proc Ω) : Proc Ω :=
  fun s ω => stopFactor τ (s,ω) * (l * f s ω)

omit mΩ in
lemma qv_stop (τ : Ω → ℝ≥0) (l : ℝ) (f : Proc Ω) (t : ℝ≥0) (ω : Ω) :
    qv (stoppedRate τ l f) t ω = l^2 * qv f (min t (τ ω)) ω := by
  have h : (fun s => (stoppedRate τ l f s ω)^2) =
      (Iic (τ ω)).indicator (fun s => l^2 * (f s ω)^2) := by
    funext s
    by_cases hs : s ≤ τ ω <;> simp [stoppedRate,stopFactor_apply,hs,mul_pow]
  unfold qv driftPath
  rw [h,setIntegral_indicator measurableSet_Iic,integral_const_mul]
  have he : Ioc 0 t ∩ Iic (τ ω) = Ioc 0 (min t (τ ω)) := by
    ext s
    simp only [mem_inter_iff,mem_Ioc,mem_Iic,le_min_iff,and_assoc]
  rw [he]

omit mΩ in
lemma qv_formula (p : ModelParams) (v : Proc Ω) (ω : Ω) :
    qv (integrand p v) (endT p) ω = p.ϑ^2 *
      ∫ s in (0:ℝ)..p.T, (p.T-s)^4 * (asReal v ω s)^2 := by
  rw [← intervalIntegral.integral_const_mul]
  apply toReal p (fun s => (integrand p v s ω)^2)
  intro s hs
  simp only [test,integrand,diff,asReal,Real.coe_toNNReal _ hs.1]
  ring

omit [IsProbabilityMeasure μ] in
theorem stopped_variation (p : ModelParams) (hv : Nice ℱ v) (hs : Safe p μ v) (n : ℕ) :
    ∀ᵐ ω ∂μ, qv (integrand p v) (tau (endT p) v n ω) ω ≤
      p.ϑ^2 * (n:ℝ)^2 * p.T^5 / 5 := by
  let F := fun s : ℝ≥0 => (p.T-(s:ℝ))^4 * (p.ϑ * (n:ℝ))^2
  have hi : Integrable F (timeMeasureT (endT p)) :=
    ((show Continuous F by unfold F;fun_prop).integrableOn_Icc
      (μ := timeMeasure)).mono_set Ioc_subset_Icc_self
  have he : (∫ s, F s ∂timeMeasureT (endT p)) = p.ϑ^2 * (n:ℝ)^2 * p.T^5 / 5 := by
    rw [toReal p F (fun u => (p.T-u)^4 * (p.ϑ * (n:ℝ))^2)
      (fun x hx => by simp only [F,Real.coe_toNNReal _ hx.1]),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => x^4) p.T,sub_self,sub_zero,integral_pow]
    norm_num
    ring
  filter_upwards [bound p hv hs n] with ω hb
  let r := tau (endT p) v n ω
  have hr : r ≤ endT p := exitCap_le _ _ _
  have hsub : timeMeasureT r ≤ timeMeasureT (endT p) :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hr)
  rw [← he]
  refine le_trans ?_ (integral_mono_measure hsub
    (ae_of_all _ fun _ => by unfold F;positivity) hi)
  refine integral_mono_ae (((nice_test p hv).square r).integrable_sq ω) (hi.mono_measure hsub) ?_
  filter_upwards [ae_open r] with s hs'
  have h := hb s hs'.1 hs'.2.le
  rw [Real.norm_eq_abs] at h
  rw [integrand,test,mul_pow,← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (p.T-(s:ℝ))^4 by positivity)
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

end Paper
