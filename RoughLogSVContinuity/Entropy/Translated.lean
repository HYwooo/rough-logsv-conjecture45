import RoughLogSVContinuity.Entropy.EntropySum

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

lemma squ (hk : LocSq k) (t : ℝ≥0) :
    MemLp (fun r : ℝ≥0 => k r) 2 (timeMeasureT t) := by
  have ht : (t:ℝ) ≤ (t:ℝ)+1 := by linarith
  exact ((hk _ (by positivity : (0:ℝ) < t+1)).mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht)))).comp_measurePreserving (General.time_real t)

lemma axis_lp (hk : LocSq k) (t : ℝ≥0) : MemLp (onAxis k) 2 (timeMeasureT t) := by
  apply (squ hk t).ae_eq
  filter_upwards [ae_open t] with s hs
  exact (onAxis_pos k hs.1).symm

lemma e_mono (hk : LocSq k) (hst : s ≤ t) : E k s ≤ E k t :=
  integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hst))
    (ae_of_all _ fun _ => sq_nonneg _) (squ hk t).integrable_sq

lemma lag_lp (hk : LocSq k) (ht : t ≤ T) : MemLp (lagAt k t) 2 (timeMeasureT T) := by
  have hh := (axis_lp hk t).comp_measurePreserving (measurePreserving_sub_left_timeMeasure t)
  have hg : MemLp ((Iic t).indicator (lagAt k t)) 2 (timeMeasureT T) := by
    rw [memLp_indicator_iff_restrict (measurableSet_Iic.nullMeasurableSet (μ := timeMeasureT T)),timeMeasureT,Measure.restrict_restrict measurableSet_Iic,
      show Iic t ∩ Ioc 0 T = Ioc 0 t by
        ext x;simp only [mem_inter_iff,mem_Iic,mem_Ioc];exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht⟩⟩]
    exact hh
  refine hg.ae_eq (ae_of_all _ fun s => ?_)
  by_cases h : s ≤ t
  · exact indicator_of_mem (mem_Iic.mpr h) _
  rw [indicator_of_notMem (show s ∉ Iic t from h),off_lag k (le_of_not_ge h)]

lemma lag_e (hk : LocSq k) (ht : t ≤ T) :
    (∫ s, (lagAt k t s)^2 ∂timeMeasureT T) = E k t := by
  rw [narrow (f := fun s => (lagAt k t s)^2) ht (fun s h => by simp [off_lag k h.le])]
  have hp := measurePreserving_sub_left_timeMeasure t
  have hh := integral_map (f := fun v : ℝ≥0 => k v ^ 2)
    hp.measurable.aemeasurable
    (by rw [hp.map_eq];exact (squ hk t).integrable_sq.aestronglyMeasurable)
  rw [hp.map_eq] at hh
  refine (integral_congr_ae ?_).trans hh.symm
  filter_upwards [ae_open t] with s hs
  rw [lagAt,onAxis_pos _ (tsub_pos_of_lt hs.2)]

lemma part_e (hk : LocSq k) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ u, piece k t s u ∂timeMeasureT T) = E k (t-s) := by
  rw [narrow (f := piece k t s) ht (fun r h => by simp [piece,indicator,off_lag k h.le])]
  have hp := measurePreserving_sub_left_timeMeasure t
  have hm := squ hk t
  have hh := integral_map (f := (Ioc 0 (t-s)).indicator fun v : ℝ≥0 => k v ^ 2)
    hp.measurable.aemeasurable
    (by rw [hp.map_eq];exact (hm.integrable_sq.indicator measurableSet_Ioc).aestronglyMeasurable)
  rw [hp.map_eq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right tsub_le_self)] at hh
  refine Eq.trans (integral_congr_ae ?_) hh.symm
  have hn : ∀ᵐ u ∂timeMeasure, u ≠ s := by rw [ae_iff];simp
  filter_upwards [ae_open t,ae_restrict_of_ae hn] with u hu hne
  have heq : t-u ∈ Ioc 0 (t-s) ↔ s < u := by
    rw [mem_Ioc,and_iff_right (tsub_pos_of_lt hu.2),← NNReal.coe_le_coe,
      NNReal.coe_sub hu.2.le,NNReal.coe_sub hst,sub_le_sub_iff_left,NNReal.coe_le_coe]
    exact ⟨fun h => lt_of_le_of_ne h hne.symm,le_of_lt⟩
  simp only [piece,indicator,mem_Ioi,heq,lagAt,onAxis_pos _ (tsub_pos_of_lt hu.2)]

end Entropy
