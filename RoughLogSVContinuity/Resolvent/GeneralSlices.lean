import RoughLogSVContinuity.Resolvent.GeneralKernel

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
open MathFinLib.ItoIntegralL2 (measurePreserving_sub_left_timeMeasure)
open StochasticFubini
def gen_cutK (p : G) (u : ℝ≥0) : ℝ≥0 → ℝ :=
  (Ioc 0 u).indicator (fun s => K p (u-s))

lemma cutK_meas (p : G) :
    Measurable (Function.uncurry (gen_cutK p)) := by
  have he : Function.uncurry (gen_cutK p) = {z : ℝ≥0 × ℝ≥0 | 0 < z.2 ∧ z.2 ≤ z.1}.indicator
      (fun z => K p (z.1-z.2)) := by
    funext z
    rfl
  rw [he]
  exact ((K_meas p).comp (measurable_fst.sub measurable_snd)).indicator ((measurableSet_lt (measurable_const (a := (0:ℝ≥0))) (measurable_snd (α := ℝ≥0))).inter
      (measurableSet_le measurable_snd measurable_fst))

lemma cutK_spec (p : G) (ht : T ≤ horizon p) {u : ℝ≥0} (hu : u ≤ T) :
    MemLp (gen_cutK p u) 2 (timeMeasureT T) ∧
    (∫ s, (gen_cutK p u s)^2 ∂timeMeasureT T) ≤
      ∫ s, (K p s)^2 ∂timeMeasureT T := by
  have hm : Measurable (gen_cutK p u) :=
    (cutK_meas p).comp (measurable_const.prodMk measurable_id)
  have h := K_meas p
  have hsq := k_sq p ht
  have he : (fun s => (gen_cutK p u s)^2) =
      (Ioc 0 u).indicator (fun s => (K p (u-s))^2) := by
    funext s
    by_cases hs : s ∈ Ioc 0 u <;> simp [gen_cutK,hs]
  have hr : (timeMeasureT T).restrict (Ioc 0 u) = timeMeasureT u := by
    rw [timeMeasureT,timeMeasureT,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hu)]
  constructor
  · rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,he,
      integrable_indicator_iff measurableSet_Ioc,IntegrableOn,hr]
    exact (lag_sq p (hu.trans ht)).integrable_sq
  · rw [he,integral_indicator measurableSet_Ioc,hr]
    have hp := measurePreserving_sub_left_timeMeasure u
    have hmap := integral_map (μ := timeMeasure.restrict (Ioc 0 u)) (f := fun s => (K p s)^2) hp.measurable.aemeasurable
      (h.pow_const (2:ℕ) :
        Measurable (fun s => (K p s)^2)).aestronglyMeasurable
    rw [hp.map_eq] at hmap
    rw [timeMeasureT,← hmap]
    exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hu))
      (ae_of_all _ fun _ => sq_nonneg _) hsq.integrable_sq

def gen_resol (p : G) (T : ℝ≥0) : Measure ℝ := p.L.restrict (Icc 0 (T : ℝ))
lemma gen_fin_res (p : G) (ht : T ≤ horizon p) : IsFiniteMeasure (gen_resol p T) := by
  refine isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top p.hL_fin (measure_mono
    (Icc_subset_Icc_right ?_)))
  exact (NNReal.coe_le_coe.mpr ht).trans_eq (horizon_eq p)

lemma gen_resolve (p : G) (ht : T ≤ horizon p) :
    ∀ᵐ s ∂timeMeasureT T, (∫ r, gen_cutK p (lag T r) s ∂gen_resol p T) = 1 := by
  have ha := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right ((NNReal.coe_le_coe.mpr ht).trans_eq (horizon_eq p))) (rep_resolves p)
  filter_upwards [ae_open T, ((time_real T).comp (measurePreserving_sub_left_timeMeasure T)).quasiMeasurePreserving.ae ha] with s hs h
  simp only [Function.comp_apply,NNReal.coe_sub hs.2.le] at h
  rw [← h]
  have hsub : Icc 0 ((T:ℝ)-s) ⊆ Icc 0 (T:ℝ) :=
    Icc_subset_Icc_right (sub_le_self _ s.coe_nonneg)
  have hrest : (gen_resol p T).restrict (Icc 0 ((T:ℝ)-s)) = p.L.restrict (Icc 0 ((T:ℝ)-s)) := by
    rw [gen_resol, Measure.restrict_restrict measurableSet_Icc,inter_eq_self_of_subset_left hsub]
  rw [← hrest,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := p.L) (s := Icc 0 (T:ℝ)) measurableSet_Icc] with r hr
  have hh : s ≤ lag T r ↔ r ≤ (T:ℝ) - s := by
    rw [← NNReal.coe_le_coe,lag_real T r hr]
    constructor <;> intro h <;> linarith
  by_cases he : s ≤ lag T r
  · rw [gen_cutK, indicator_of_mem (show s ∈ Ioc 0 (lag T r) from ⟨hs.1,he⟩),
      indicator_of_mem (show r ∈ Icc 0 ((T:ℝ)-s) from ⟨hr.1,hh.mp he⟩),
      show (T:ℝ)-s-r = (lag T r:ℝ) - s by rw [lag_real T r hr]; ring,
      K,NNReal.coe_sub he]
  · simp [gen_cutK,he,hr.1,mt hh.mpr he]

def gen_piece (p : G) (ht : T ≤ horizon p) (r : ℝ) : Htime T :=
  (cutK_spec p ht (lag_le T r)).1.toLp _

theorem gen_slices (p : G) (ht : T ≤ horizon p) :
    Integrable (gen_piece p ht) (gen_resol p T) ∧ (∫ r, gen_piece p ht r ∂gen_resol p T) = unity T := by
  let _ := gen_fin_res p ht
  let ψ := fun r => gen_cutK p (lag T r)
  have hm : Measurable (Function.uncurry ψ) :=
    (cutK_meas p).comp (((measurable_const.sub
      (measurable_fst.real_toNNReal))).prodMk measurable_snd)
  have hv := aestronglyMeasurable_toLp_kernel hm (fun r => (cutK_spec p ht (lag_le T r)).1) (gen_resol p T)
  have he (r : ℝ) : ⇑(gen_piece p ht r) =ᵐ[timeMeasureT T] ψ r :=
    (cutK_spec p ht (lag_le T r)).1.coeFn_toLp
  have hi : Integrable (gen_piece p ht) (gen_resol p T) := by
    refine (integrable_const (Real.sqrt (∫ s, (K p s)^2 ∂timeMeasureT T))).mono'
      hv (ae_of_all _ fun r => ?_)
    rw [← Real.sqrt_sq (norm_nonneg (gen_piece p ht r)), lp_two_norm_sq]
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq (integral_congr_ae ((he r).mono fun _ h => congrArg (· ^ 2) h))) ?_
    exact (cutK_spec p ht (lag_le T r)).2
  have hφ := ae_of_all (gen_resol p T) he
  have hj := jointIntegrable_of_integrable_lp _ hi ψ hm.aestronglyMeasurable hφ
  refine ⟨hi,Lp.ext ?_⟩
  filter_upwards [coeFn_integral_ae_eq _ hi ψ hj hφ, gen_resolve p ht,
    (memLp_const (μ := timeMeasureT T) (p := 2) (1:ℝ)).coeFn_toLp] with s hs he hg
  exact hs.trans (he.trans hg.symm)

end General
