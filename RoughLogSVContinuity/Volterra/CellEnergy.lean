import RoughLogSVContinuity.Volterra.OneInterval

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

open General
open MathFinLib.ItoIntegralL2 (measurePreserving_sub_left_timeMeasure timeMeasure_Ioc)
variable {g : General.G}

/-- First exit from (1/2, 2), capped at the chosen horizon. -/
def quit (T : ℝ≥0) (v : Proc Ω) := exitCap T v (Ioo (1/2) 2)

lemma quit_stop (T : ℝ≥0) (hv : Nice ℱ v) : IsStop ℱ (quit T v) :=
  isStop_exitCap isOpen_Ioo hv.ad hv.cont

def budget (g : General.G) := 4 * ∫ u, (General.K g u)^2 ∂timeMeasureT (horizon g)

lemma lag_bound (g : General.G) (ht : t ≤ horizon g) :
    (∫ u, 4 * (lagK g t u)^2 ∂timeMeasureT t) ≤ budget g := by
  have hp := measurePreserving_sub_left_timeMeasure t
  have hmap := integral_map (μ := timeMeasure.restrict (Ioc 0 t))
    (f := fun u => (General.K g u)^2) hp.measurable.aemeasurable
    (((K_meas g).pow_const 2).aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (hmap.symm.trans_le ?_) (by norm_num)
  exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht))
    (ae_of_all _ fun _ => sq_nonneg _) (k_sq g le_rfl).integrable_sq

lemma high_energy_bound (hv : Nice ℱ v) (ht : t ≤ horizon g) (s : ℝ≥0) (ω : Ω) :
    qv (block (quit (horizon g) v) s (times (lagK g t) v)) t ω ≤ budget g := by
  have hf := sq_times (lag_meas g t) (lag_sq g ht) hv
  refine le_trans ?_ (lag_bound g ht)
  refine integral_mono_ae ((block_sq hf (quit_stop (horizon g) hv) s).integrable_sq ω)
    ((lag_sq g ht).integrable_sq.const_mul 4) ?_
  filter_upwards [ae_open t] with u hu
  rw [eval_block]
  split
  · rename_i hs
    have h : v u ω ∈ Icc (1/2:ℝ) 2 :=
      mem_of_pos_of_le_exitCap (hv.cont ω) isClosed_Icc Ioo_subset_Icc_self hu.1 hs.2
    have hh : (v u ω)^2 ≤ 4 := by nlinarith [h.1,h.2]
    rw [times,mul_pow,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  · simp; positivity

lemma low_energy_bound (hv : Nice ℱ v) (ht : t ≤ horizon g) (hg : g.K = rough)
    (n : ℕ) (hs : s ≤ t) (hd : speed n * ((t:ℝ)-s) = 1)
    {ω : Ω} (hω : ω ∈ live (quit (horizon g) v) t) :
    (b n)^2 ≤ qv (block (quit (horizon g) v) s (times (lagK g t) v)) t ω := by
  have hf := block_sq (sq_times (lag_meas g t) (lag_sq g ht) hv) (quit_stop (horizon g) hv) s
  have hu : timeMeasure.restrict (Ioc s t) ≤ timeMeasureT t :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_left zero_le)
  have hc : Integrable (fun _ => (b n)^2 * speed n) (timeMeasure.restrict (Ioc s t)) :=
    (continuous_const.integrableOn_Icc (μ := timeMeasure)).mono_set Ioc_subset_Icc_self
  have he : (b n)^2 = ∫ _ in Ioc s t, (b n)^2 * speed n ∂timeMeasure := by
    rw [setIntegral_const,measureReal_def,timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)),smul_eq_mul]
    linear_combination -(b n)^2 * hd
  rw [he]
  refine le_trans ?_ (integral_mono_measure hu (ae_of_all _ fun _ => sq_nonneg _)
    (hf.integrable_sq ω))
  refine integral_mono_ae hc ((hf.integrable_sq ω).mono_measure hu) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(ae_open t).filter_mono ((Measure.absolutelyContinuous_of_le hu).ae_le),
    (lag_rep g ht).filter_mono ((Measure.absolutelyContinuous_of_le hu).ae_le)] with u h h' hr
  have hlt : u < quit (horizon g) v ω := h.2.trans_lt hω
  have hh : 1/2 < v u ω := (mem_of_lt_exitCap hlt).1
  have hh' : 2 * b n * Real.sqrt (speed n) ≤ lagK g t u := by
    rw [hr,hg]
    refine lower n (sub_pos.mpr (NNReal.coe_lt_coe.mpr h'.2)) ?_
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (NNReal.coe_le_coe.mpr h.1.le) _) (speed_pos n).le).trans_eq hd
  rw [eval_block,ite_eq_left ⟨h.1,hlt.le⟩,times]
  have hb := bpos n
  have hsp := speed_pos n
  have h1 : b n * Real.sqrt (speed n) ≤ lagK g t u * v u ω := by
    have h2 := mul_le_mul hh' hh.le (by norm_num) (le_trans (by positivity) hh')
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rwa [mul_pow,Real.sq_sqrt hsp.le] at h2

end Barrier
