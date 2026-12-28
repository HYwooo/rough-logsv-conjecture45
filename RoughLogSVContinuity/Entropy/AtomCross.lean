import RoughLogSVContinuity.Entropy.AtomEnergy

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

namespace Example
variable {n i : ℕ}

def cross (n i : ℕ) := ∫ s in Ioc 0 (rad n:ℝ), rough s * term i s

lemma rough_lp (n : ℕ) : MemLp rough 2 (volume.restrict (Ioc 0 (rad n:ℝ))) :=
  (admissible.1 _ (NNReal.coe_pos.mpr (rp n))).mono_measure
    (Measure.restrict_mono_set _ Ioc_subset_Icc_self)

lemma energy_r (n : ℕ) : E rough (rad n) = ∫ s in Ioc 0 (rad n:ℝ), rough s ^ 2 := by
  have hp := General.time_real (rad n)
  have hl := integral_map (f := fun u => rough u ^ 2) hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact (rough_lp n).integrable_sq.aestronglyMeasurable)
  rw [hp.map_eq] at hl
  exact hl.symm

lemma live_pos {t : ℝ} (ht : 0 < t) : 0 < rough t := rates.mix_pos spectrum_ne ht

lemma decomp (n : ℕ) : HasSum (cross n) (E rough (rad n)) := by
  rw [energy_r]
  let f (i : ℕ) (t : ℝ) := rough t * term i t
  have hh : ∀ᵐ t ∂volume.restrict (Ioc 0 (rad n:ℝ)), HasSum (fun i => f i t) (rough t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [sq]
    exact (term_sum ht.1).mul_left _
  refine hasSum_integral_of_dominated_convergence (F := f) f ?_ ?_
    (hh.mono fun _ h => h.summable) ?_ hh
  · exact fun i => (rough_lp n).aestronglyMeasurable.mul (term_sq i (rad n).coe_nonneg).aestronglyMeasurable
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact le_of_eq (Real.norm_of_nonneg (mul_nonneg (live_pos ht.1).le (term_pos i t).le))
  · exact (rough_lp n).integrable_sq.congr (hh.mono fun t ht => ht.tsum_eq.symm)

lemma cross_le {d : ℝ} (hd : 0 ≤ d) (h : (∫ s in Ioc 0 (rad n:ℝ), (term i s)^2) ≤ d^2) :
    cross n i ≤ Real.sqrt (E rough (rad n))*d := by
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := rough) (g := term i) (μ := volume.restrict (Ioc 0 (rad n:ℝ)))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht;exact (live_pos ht.1).le)
    (ae_of_all _ fun t => (term_pos i t).le)
    (by norm_num;exact rough_lp n) (by norm_num;exact term_sq i (rad n).coe_nonneg)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,← energy_r] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hd))
    (Real.sqrt_nonneg _))

end Example

end Entropy
