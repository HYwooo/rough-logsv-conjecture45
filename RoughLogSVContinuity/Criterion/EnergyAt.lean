import RoughLogSVContinuity.Criterion.GridIff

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

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

def E (k : ℝ → ℝ) (t : ℝ≥0) := ∫ s, k (s:ℝ) ^ 2 ∂timeMeasureT t
def L1 (k : ℝ → ℝ) (t : ℝ≥0) := ∫ s, |k (s:ℝ)| ∂timeMeasureT t

lemma shrinking {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasureT 1)) :
    Tendsto (fun t => ∫ s, f s ∂timeMeasureT t) (𝓝 0) (𝓝 0) := by
  have hs : Tendsto ((timeMeasureT 1) ∘ fun t => Ioc 0 t) (𝓝 0) (𝓝 0) := by
    have ht := ENNReal.tendsto_coe.mpr (tendsto_id (x := 𝓝 (0:ℝ≥0)))
    rw [ENNReal.coe_zero] at ht
    refine ht.congr' ?_
    filter_upwards [gt_mem_nhds (one_pos : (0:ℝ≥0)<1)] with t ht'
    rw [Function.comp_apply,timeMeasureT,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right (le_of_lt ht')),timeMeasure_Ioc]
    simp
  refine (hf.tendsto_setIntegral_nhds_zero hs).congr' ?_
  filter_upwards [gt_mem_nhds (one_pos : (0:ℝ≥0)<1)] with t ht
  rw [timeMeasureT,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right (le_of_lt ht))]
  rfl

lemma ksq (hk : LocSq k) : MemLp (fun r : ℝ≥0 => k r) 2 (timeMeasureT 1) := by
  have hh := (hk 1 one_pos).mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
  have h := General.time_real 1
  rw [NNReal.coe_one] at h
  exact hh.comp_measurePreserving h

lemma energy_zero (hk : LocSq k) : Tendsto (E k) (𝓝 0) (𝓝 0) :=
  shrinking (ksq hk).integrable_sq
lemma lag_zero (hk : LocSq k) : Tendsto (L1 k) (𝓝 0) (𝓝 0) :=
  shrinking ((ksq hk).integrable one_le_two).abs
lemma energy_pos (k : ℝ → ℝ) (t : ℝ≥0) : 0 ≤ E k t :=
  integral_nonneg fun _ => sq_nonneg _

lemma lag_l1 (hk : LocSq k) (ht : t ≤ (1:ℝ).toNNReal) :
    (∫ u, |lag hk one_pos t u| ∂timeMeasureT t) = L1 k t := by
  have hp := measurePreserving_sub_left_timeMeasure t
  have hm := (ksq hk).mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right
    (show t ≤ 1 by simpa using ht)))
  have hh := integral_map (f := fun v : ℝ≥0 => |k v|) hp.measurable.aemeasurable
    (by rw [hp.map_eq];exact (hm.integrable (μ := timeMeasureT t) one_le_two).abs.aestronglyMeasurable)
  rw [hp.map_eq] at hh
  exact (integral_congr_ae ((lag_exact hk one_pos ht).mono fun u h => congrArg abs h)).trans hh.symm

def cutE (hk : LocSq k) (s t u : ℝ≥0) := (Ioi s).indicator (fun v => lag hk one_pos t v ^ 2) u

lemma cut_int (hk : LocSq k) (s : ℝ≥0) (ht : t ≤ (1:ℝ).toNNReal) :
    Integrable (cutE hk s t) (timeMeasureT t) :=
  (lagSq hk one_pos ht).integrable_sq.indicator measurableSet_Ioi

lemma cut_eq (hk : LocSq k) (hst : s ≤ t) (ht : t ≤ (1:ℝ).toNNReal) :
    (∫ u, cutE hk s t u ∂timeMeasureT t) = E k (t-s) := by
  have hp := measurePreserving_sub_left_timeMeasure t
  have hm := (ksq hk).mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right
    (show t ≤ 1 by simpa using ht)))
  have hh := integral_map (f := (Ioc 0 (t-s)).indicator fun v : ℝ≥0 => k v ^ 2)
    hp.measurable.aemeasurable
    (by rw [hp.map_eq];exact (hm.integrable_sq.indicator measurableSet_Ioc).aestronglyMeasurable)
  rw [hp.map_eq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right tsub_le_self)] at hh
  refine Eq.trans (integral_congr_ae ?_) hh.symm
  have hn : ∀ᵐ u ∂timeMeasure, u ≠ s := by rw [ae_iff];simp
  filter_upwards [ae_open t,lag_exact hk one_pos ht,ae_restrict_of_ae hn] with u hu he hne
  have heq : t-u ∈ Ioc 0 (t-s) ↔ s < u := by
    rw [mem_Ioc,and_iff_right (tsub_pos_of_lt hu.2),← NNReal.coe_le_coe,
      NNReal.coe_sub hu.2.le,NNReal.coe_sub hst,sub_le_sub_iff_left,NNReal.coe_le_coe]
    exact ⟨fun h => lt_of_le_of_ne h hne.symm,le_of_lt⟩
  simp only [cutE,indicator,mem_Ioi,heq,he]

end Criterion
