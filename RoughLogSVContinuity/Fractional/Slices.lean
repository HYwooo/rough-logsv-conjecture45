import RoughLogSVContinuity.Fractional.Equation7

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

open RoughLogSVAudit (K RL RL_finite resolvent_identity)
open MathFinLib.ItoIntegralL2 (measurePreserving_sub_left_timeMeasure)
open StochasticFubini
def cutK (p : ModelParams) (u : ℝ≥0) : ℝ≥0 → ℝ :=
  (Ioc 0 u).indicator (fun s => kernel p (u-s) * normC p)

lemma cutK_meas (p : ModelParams) :
    Measurable (Function.uncurry (cutK p)) := by
  have he : Function.uncurry (cutK p) = {z : ℝ≥0 × ℝ≥0 | 0 < z.2 ∧ z.2 ≤ z.1}.indicator
      (fun z => kernel p (z.1-z.2) * normC p) := by
    funext z
    rfl
  rw [he]
  exact (((kernel_ok p).measurable.comp (measurable_fst.sub measurable_snd)).mul
    measurable_const).indicator ((measurableSet_lt (measurable_const (a := (0:ℝ≥0))) (measurable_snd (α := ℝ≥0))).inter
      (measurableSet_le measurable_snd measurable_fst))

lemma cutK_spec (p : ModelParams) {u : ℝ≥0} (hu : u ≤ T) :
    MemLp (cutK p u) 2 (timeMeasureT T) ∧
    (∫ s, (cutK p u s)^2 ∂timeMeasureT T) ≤
      ∫ s, (kernel p s * normC p)^2 ∂timeMeasureT T := by
  have hm : Measurable (cutK p u) :=
    (cutK_meas p).comp (measurable_const.prodMk measurable_id)
  have h := (kernel_ok p).measurable
  have hsq : MemLp (kernel p) 2 (timeMeasureT T) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr ((kernel_ok p).integrableOn_sq T)
  have he : (fun s => (cutK p u s)^2) =
      (Ioc 0 u).indicator (fun s => (kernel p (u-s) * normC p)^2) := by
    funext s
    by_cases hs : s ∈ Ioc 0 u <;> simp [cutK,hs]
  have hr : (timeMeasureT T).restrict (Ioc 0 u) = timeMeasureT u := by
    rw [timeMeasureT,timeMeasureT,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hu)]
  constructor
  · rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,he,
      integrable_indicator_iff measurableSet_Ioc,IntegrableOn,hr]
    exact ((shifted_L2 p u).mul_const (normC p)).integrable_sq
  · rw [he,integral_indicator measurableSet_Ioc,hr]
    have hp := measurePreserving_sub_left_timeMeasure u
    have hmap := integral_map (μ := timeMeasure.restrict (Ioc 0 u)) (f := fun s => (kernel p s * normC p)^2) hp.measurable.aemeasurable
      ((h.mul measurable_const).pow_const (2:ℕ) :
        Measurable (fun s => (kernel p s * normC p)^2)).aestronglyMeasurable
    rw [hp.map_eq] at hmap
    rw [timeMeasureT,← hmap]
    exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hu))
      (ae_of_all _ fun _ => sq_nonneg _) (hsq.mul_const _).integrable_sq

def resol (p : ModelParams) (T : ℝ≥0) : Measure ℝ := (RL p).restrict (Icc 0 (T : ℝ))
def lag (T : ℝ≥0) (r : ℝ) := T - r.toNNReal
lemma lag_le (T : ℝ≥0) (r : ℝ) : lag T r ≤ T := tsub_le_self
lemma lag_real (T : ℝ≥0) (r : ℝ) (h : r ∈ Icc 0 (T:ℝ)) :
    (lag T r : ℝ) = T - r := by
  rw [lag, NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr h.2),Real.coe_toNNReal _ h.1]

lemma fin_res (p : ModelParams) (ht : T ≤ endT p) : IsFiniteMeasure (resol p T) := by
  refine isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top (RL_finite p) (measure_mono
    (Icc_subset_Icc_right ?_)))
  simpa [endT,Real.coe_toNNReal _ p.hT_pos.le] using NNReal.coe_le_coe.mpr ht

lemma resolve (p : ModelParams) (T : ℝ≥0) :
    ∀ᵐ s ∂timeMeasureT T, (∫ r, cutK p (lag T r) s ∂resol p T) = 1 := by
  filter_upwards [ae_open T] with s hs
  have hs' : (s:ℝ) < T := NNReal.coe_lt_coe.mpr hs.2
  rw [← resolvent_identity p (sub_pos.mpr hs')]
  have hsub : Icc 0 ((T:ℝ)-s) ⊆ Icc 0 (T:ℝ) :=
    Icc_subset_Icc_right (sub_le_self _ s.coe_nonneg)
  have hrest : (resol p T).restrict (Icc 0 ((T:ℝ)-s)) = (RL p).restrict (Icc 0 ((T:ℝ)-s)) := by
    rw [resol, Measure.restrict_restrict measurableSet_Icc,inter_eq_self_of_subset_left hsub]
  rw [← hrest,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := RL p) (s := Icc 0 (T:ℝ)) measurableSet_Icc] with r hr
  have hh : s ≤ lag T r ↔ r ≤ (T:ℝ) - s := by
    rw [← NNReal.coe_le_coe,lag_real T r hr]
    constructor <;> intro h <;> linarith
  by_cases he : s ≤ lag T r
  · rw [cutK, indicator_of_mem (show s ∈ Ioc 0 (lag T r) from ⟨hs.1,he⟩),
      indicator_of_mem (show r ∈ Icc 0 ((T:ℝ)-s) from ⟨hr.1,hh.mp he⟩),
      show (T:ℝ)-s-r = (lag T r:ℝ) - s by rw [lag_real T r hr]; ring,
      kern_real p s.coe_nonneg (NNReal.coe_le_coe.mpr he),Real.toNNReal_coe,Real.toNNReal_coe]
  · simp [cutK,he,hr.1,mt hh.mpr he]

abbrev Htime (T : ℝ≥0) := Lp ℝ 2 (timeMeasureT T)
def piece (p : ModelParams) (T : ℝ≥0) (r : ℝ) : Htime T :=
  (cutK_spec p (lag_le T r)).1.toLp _
def unity (T : ℝ≥0) : Htime T := (memLp_const (1:ℝ)).toLp _

theorem slices (p : ModelParams) (ht : T ≤ endT p) :
    Integrable (piece p T) (resol p T) ∧ (∫ r, piece p T r ∂resol p T) = unity T := by
  let _ := fin_res p ht
  let ψ := fun r => cutK p (lag T r)
  have hm : Measurable (Function.uncurry ψ) :=
    (cutK_meas p).comp (((measurable_const.sub
      (measurable_fst.real_toNNReal))).prodMk measurable_snd)
  have hv := aestronglyMeasurable_toLp_kernel hm (fun r => (cutK_spec p (lag_le T r)).1) (resol p T)
  have he (r : ℝ) : ⇑(piece p T r) =ᵐ[timeMeasureT T] ψ r :=
    (cutK_spec p (lag_le T r)).1.coeFn_toLp
  have hi : Integrable (piece p T) (resol p T) := by
    refine (integrable_const (Real.sqrt (∫ s, (kernel p s * normC p)^2 ∂timeMeasureT T))).mono'
      hv (ae_of_all _ fun r => ?_)
    rw [← Real.sqrt_sq (norm_nonneg (piece p T r)), lp_two_norm_sq]
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq (integral_congr_ae ((he r).mono fun _ h => congrArg (· ^ 2) h))) ?_
    exact (cutK_spec p (lag_le T r)).2
  have hφ := ae_of_all (resol p T) he
  have hj := jointIntegrable_of_integrable_lp _ hi ψ hm.aestronglyMeasurable hφ
  refine ⟨hi,Lp.ext ?_⟩
  filter_upwards [coeFn_integral_ae_eq _ hi ψ hj hφ, resolve p T,
    (memLp_const (μ := timeMeasureT T) (p := 2) (1:ℝ)).coeFn_toLp] with s hs he hg
  exact hs.trans (he.trans hg.symm)

end Paper
