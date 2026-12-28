import RoughLogSVContinuity.Criterion.LimitDom
import RoughLogSVContinuity.Criterion.Stages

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

open RegularSV
variable {a : ℕ → ℝ} {n : ℕ} {x : ℝ}

variable {z : ∀ n, Stage hB n}

lemma Small.upper (ha : Small a) (hx : 0 < x) (n : ℕ) : partialK a n x ≤ mixK a x :=
  add_le_add le_rfl ((ha.sum hx).sum_le_tsum _ fun m _ => (ha.tp hx m).le)

lemma Small.limit (ha : Small a) (hx : 0 < x) :
    Tendsto (fun n => partialK a n x) atTop (𝓝 (mixK a x)) :=
  tendsto_const_nhds.add (ha.sum hx).hasSum.tendsto_sum_nat

lemma noise_dom (ha : Small a) (hk : ∀ n, (z n).k = partialK a n)
    (hv : Nice ℱ v) {ω : Ω} (he : Tracks (fun n => (z n).y.x) v ω)
    {U : ℝ} (hu : 0 < U) (ht : t ≤ U.toNNReal) :
    Dominated t (fun n s => noise (onAxis (z n).k) (z n).y.x t s ω)
      (fun s => General.times (lag ha.loc hu t) (fun r y => 1 * v r y) s ω) := by
  obtain ⟨C,hC,hc,hf⟩ := he.bound (hv.cont ω) t
  have hlag := lag_exact ha.loc hu ht
  have hs (s : ℝ≥0) (h : s < t) (n : ℕ) :
      onAxis (z n).k (t-s) = partialK a n ((t-s:ℝ≥0):ℝ) := by
    rw [onAxis_pos _ (tsub_pos_of_lt h),hk]
  constructor
  · filter_upwards [ae_open t,hlag] with s h hl
    simp only [noise,General.times,one_mul,hl,hs s h.2]
    exact (ha.limit (NNReal.coe_pos.mpr (tsub_pos_of_lt h.2))).mul (he.at_time _)
  refine ⟨_,(lagSq ha.loc hu ht).const_mul C,?_⟩
  filter_upwards [hf] with n hn
  filter_upwards [ae_open t,hlag] with s h hl
  have hp := NNReal.coe_pos.mpr (tsub_pos_of_lt h.2)
  have h1 : 0 < onAxis (z n).k (t-s) := by
    rw [onAxis_pos _ (tsub_pos_of_lt h.2)]
    exact (z n).good.pos _ hp
  have h2 := (hs s h.2 n).trans_le (ha.upper hp n)
  simp only [General.times,noise,hl,one_mul,abs_mul,abs_of_pos h1,abs_of_pos (h1.trans_le h2),
    abs_of_nonneg hC]
  rw [mul_comm C]
  exact ⟨mul_le_mul h2 (hn s h.2.le) (abs_nonneg _) (h1.trans_le h2).le,
    mul_le_mul_of_nonneg_left (hc s h.2.le) (h1.trans_le h2).le⟩

end Criterion
