import RoughLogSVContinuity.Criterion.Powers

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

def term (a : ℕ → ℝ) (n : ℕ) (x : ℝ) := a n * P (n+1) x
def mixK (a : ℕ → ℝ) (x : ℝ) := 1 + ∑' n, term a n x

structure Small (a : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < a n
  size : ∀ n, a n ≤ eps n
  sq : ∀ n, eLpNorm (term a n) 2 (volume.restrict (Icc 0 ((n:ℝ)+1))) ≤ ENNReal.ofReal (eps n)

lemma Small.tp (ha : Small a) (hx : 0 < x) (n : ℕ) : 0 < term a n x :=
  mul_pos (ha.pos n) (pp _ hx)

lemma Small.sum (ha : Small a) (hx : 0 < x) : Summable fun n => term a n x := by
  refine Summable.of_nonneg_of_le (fun n => (ha.tp hx n).le) (fun n => ?_)
    (es.mul_right (max 1 (x ^ (-1/2:ℝ))))
  refine mul_le_mul (ha.size n) ?_ (pp _ hx).le (ep _).le
  unfold P
  rcases le_total 1 x with h|h
  · refine le_trans ?_ (le_max_left _ _)
    simpa using Real.rpow_le_rpow_of_exponent_le h (show H (n+1)-1/2 ≤ 0 by linarith [hu (n+1)])
  exact (Real.rpow_le_rpow_of_exponent_ge hx h (show -1/2 ≤ H (n+1)-1/2 by linarith [hp (n+1)])).trans
    (le_max_right _ _)

lemma Small.low (ha : Small a) (hx : 0 < x) (n : ℕ) : term a n x ≤ mixK a x :=
  ((ha.sum hx).le_tsum n fun m _ => (ha.tp hx m).le).trans (le_add_of_nonneg_left zero_le_one)

lemma Small.nz (ha : Small a) : Nonzero (mixK a) :=
  ⟨1,one_pos,((ha.tp one_pos 0).trans_le (ha.low one_pos 0)).ne'⟩

theorem Small.cm (ha : Small a) : CM (mixK a) := by
  have h (n : ℕ) := eq39 (K := term a n) ((pm (n+1)).scale (ha.pos n).le)
    ⟨1,one_pos,(ha.tp one_pos n).ne'⟩
  choose M _ _ hr he using h
  have hr' : Rates (Measure.sum M) := by
    refine ⟨Measure.ae_sum_iff.mpr (fun n => (hr n).supp),fun t ht => ?_⟩
    refine integrable_sum_measure (fun n => (hr n).int t ht) ((ha.sum ht).congr fun n => ?_)
    rw [he n t ht]
    exact integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (expK_pos x t).le).symm)
  refine (one_good.cm.add hr'.cm).congr (fun t ht => ?_)
  unfold mixK mix
  rw [integral_sum_measure (hr'.int t ht)]
  exact congrArg (1 + ·) (tsum_congr (fun n => he n t ht))

theorem Small.no_power (ha : Small a) {b : ℝ} (hb : 0 < b) : ¬ NearZero (mixK a) b := by
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / b)
  have h : H (n+1) < b := by
    unfold H
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [(div_lt_iff₀ hb).mp hn]
  have hd := sub_pos.mpr h
  have hc : Continuous (fun t : ℝ => (C:ℝ) * t ^ (b - H (n+1))) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hd.le))
  have he : Tendsto (fun t : ℝ => (C:ℝ) * t ^ (b - H (n+1))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := (gt_mem_nhds one_pos : Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds
  obtain ⟨t,h1,h2,h3⟩ := ((he.eventually_lt_const (ha.pos n)).and
    (ht0.and ht1)).exists
  have ht : 0 < t := h2
  have hh := mul_lt_mul_of_pos_right h1 (pp (n+1) ht)
  unfold P at hh
  rw [mul_assoc,← Real.rpow_add ht,show b-H (n+1)+(H (n+1)-1/2)=b-1/2 by ring] at hh
  exact hh.not_ge ((ha.low ht n).trans (hC t ht (le_of_lt h3)))

end Criterion
