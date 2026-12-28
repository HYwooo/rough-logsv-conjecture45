import RoughLogSVContinuity.Entropy.LowerSeries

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

def weight (k : ℝ → ℝ) (n : ℕ) := price n * Real.sqrt (E k (rad n))
def Test (k : ℝ → ℝ) := Summable (weight k)
lemma w0 (k : ℝ → ℝ) (n : ℕ) : 0 ≤ weight k n := mul_nonneg (pp _).le (Real.sqrt_nonneg _)

lemma sqrt_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

lemma recur (hk : LocSq k) (n : ℕ) :
    weight k n ≤ wgt k n + weight k (n+1)/2 := by
  have h : E k (rad n) = band k n + E k (rad (n+1)) := (sub_add_cancel _ _).symm
  rw [weight,h]
  refine le_trans (mul_le_mul_of_nonneg_left (sqrt_sum (band_pos hk _) (energy_pos _ _)) (pp n).le) ?_
  unfold weight wgt price;rw [pow_succ];exact le_of_eq (by ring)

lemma w_bound (hk : LocSq k) (hs : BandsFinite k) (n : ℕ) :
    weight k n ≤ ∑' j, wgt k j := by
  have h (m : ℕ) : weight k n ≤ (∑ i ∈ Finset.range m, wgt k (i+n)) +
      price n * Real.sqrt (E k (rad (m+n))) := by
    induction m with
    | zero => simp [weight]
    | succ m ih =>
      rw [Finset.sum_range_succ,Nat.succ_add]
      apply ih.trans
      have he : Real.sqrt (E k (rad (m+n))) ≤ Real.sqrt (band k (m+n)) +
          Real.sqrt (E k (rad (m+n+1))) := by
        refine le_trans (b := Real.sqrt (band k (m+n) + E k (rad (m+n+1)))) ?_ (sqrt_sum (band_pos hk _) (energy_pos _ _))
        rw [band,sub_add_cancel]
      have hp : price n ≤ price (m+n) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
      have h1 := mul_le_mul_of_nonneg_left he (pp n).le
      have h2 := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (band k (m+n)))
      unfold wgt
      linarith
  have ht := ((((energy_zero hk).comp rlim).comp (tendsto_add_atTop_nat n)).sqrt.const_mul (price n))
  simp only [Real.sqrt_zero,mul_zero] at ht
  have hs' := (summable_nat_add_iff n).mpr hs
  have hh := ge_of_tendsto' (hs'.hasSum.tendsto_sum_nat.add ht) h
  rw [add_zero] at hh
  unfold BandsFinite at hs
  exact hh.trans (by rw [← hs.sum_add_tsum_nat_add n]
                     exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => wpos _ _))

theorem test_iff (hk : LocSq k) : Test k ↔ BandsFinite k := by
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (wpos k) (fun i => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sub_le_self _ (energy_pos _ _))) (pp i).le) h
  intro h
  refine summable_of_sum_range_le (w0 k) (c := 3 * ∑' i, wgt k i) (fun n => ?_)
  have hh : ∑ i ∈ Finset.range n, weight k i ≤
      2 * ∑ i ∈ Finset.range n, wgt k i + weight k n := by
    induction n with
    | zero => simpa using w0 k 0
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith [recur hk n]
  unfold BandsFinite at h
  linarith [w_bound hk h n,h.sum_le_tsum (Finset.range n) (fun i _ => wpos k i)]

end Entropy
