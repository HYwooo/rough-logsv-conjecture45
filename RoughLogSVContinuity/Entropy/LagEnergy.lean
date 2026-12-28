import RoughLogSVContinuity.Entropy.ShiftD
import RoughLogSVContinuity.Entropy.Scales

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

def lagAt (k : ℝ → ℝ) (t s : ℝ≥0) := onAxis k (t-s)
lemma off_lag (k : ℝ → ℝ) (ht : t ≤ s) : lagAt k t s = 0 := by
  simp [lagAt,onAxis,tsub_eq_zero_of_le ht]
lemma lag_meas (hc : CM k) (t : ℝ≥0) : Measurable (lagAt k t) :=
  (axis_meas hc).comp (measurable_const.sub measurable_id)
lemma lag_ae (hk : LocSq k) (ht : t ≤ 1) :
    lagAt k t =ᵐ[timeMeasureT t] lag hk one_pos t := by
  filter_upwards [ae_open t,lag_exact hk one_pos (show t ≤ (1:ℝ).toNNReal by simpa)] with s hs he
  rw [lagAt,onAxis_pos _ (tsub_pos_of_lt hs.2),he]

lemma narrow {f : ℝ≥0 → ℝ} (ht : t ≤ T) (hf : ∀ s, t < s → f s = 0) :
    (∫ s, f s ∂timeMeasureT T) = ∫ s, f s ∂timeMeasureT t := by
  have h : f = (Iic t).indicator f := by
    funext x
    by_cases hx : x ≤ t
    · exact (indicator_of_mem (mem_Iic.mpr hx) _).symm
    rw [indicator_of_notMem (show x ∉ Iic t from hx),hf x (lt_of_not_ge hx)]
  conv_lhs => arg 2;rw [h]
  rw [integral_indicator measurableSet_Iic,timeMeasureT,Measure.restrict_restrict measurableSet_Iic,
    show Iic t ∩ Ioc 0 T = Ioc 0 t by
      ext x;simp only [mem_inter_iff,mem_Iic,mem_Ioc];exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht⟩⟩]
  rfl

lemma lag_ok (hc : CM k) (hk : LocSq k) (ht : t ≤ 1) : Adm (lagAt k t) := by
  have hh := ((lagSq hk one_pos (show t ≤ (1:ℝ).toNNReal by simpa)).ae_eq (lag_ae hk ht).symm)
  have hg : MemLp ((Iic t).indicator (lagAt k t)) 2 (timeMeasureT 1) := by
    rw [memLp_indicator_iff_restrict (measurableSet_Iic.nullMeasurableSet (μ := timeMeasureT 1)),timeMeasureT,Measure.restrict_restrict measurableSet_Iic,
      show Iic t ∩ Ioc 0 1 = Ioc 0 t by
        ext x;simp only [mem_inter_iff,mem_Iic,mem_Ioc];exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht⟩⟩]
    exact hh
  refine ⟨lag_meas hc t,hg.ae_eq (ae_of_all _ fun s => ?_)⟩
  by_cases h : s ≤ t
  · exact indicator_of_mem (mem_Iic.mpr h) _
  rw [indicator_of_notMem (show s ∉ Iic t from h),off_lag k (le_of_not_ge h)]

def piece (k : ℝ → ℝ) (t u : ℝ≥0) := (Ioi u).indicator (fun s => (lagAt k t s)^2)
lemma piece_int (hc : CM k) (hk : LocSq k) (ht : t ≤ 1) (u : ℝ≥0) :
    Integrable (piece k t u) (timeMeasureT 1) :=
  (lag_ok hc hk ht).sq.integrable_sq.indicator measurableSet_Ioi

lemma piece_eq (hk : LocSq k) (ht : t ≤ 1) (hu : u ≤ t) :
    (∫ s, piece k t u s ∂timeMeasureT 1) = E k (t-u) := by
  rw [narrow (f := piece k t u) ht (fun s h => by simp [piece,indicator,off_lag k h.le]),
    ← cut_eq hk hu (by simpa)]
  refine integral_congr_ae ?_
  filter_upwards [lag_ae hk ht] with s he
  simp only [piece,cutE,indicator,he]

end Entropy
