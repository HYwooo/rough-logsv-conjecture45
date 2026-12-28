import RoughLogSVContinuity.Entropy.Meshes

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

def fine (k : ℝ → ℝ) (n : ℕ) := weight k n + eps n
def pile (k : ℝ → ℝ) (n : ℕ) := ∑' i, fine k (i+n)
def risk (n : ℕ) := 4 * Real.exp (-((32*price n)^2/2))
def bill (T : ℝ≥0) (n : ℕ) := ((T:ℝ)+1) * 4 * eps n
def fee (T : ℝ≥0) (n : ℕ) := ∑' i, bill T (i+n)

lemma fine_pos (k : ℝ → ℝ) (n : ℕ) : 0 < fine k n := add_pos_of_nonneg_of_pos (w0 _ _) (ep n)
lemma fine_sum (h : Test k) : Summable (fine k) := Summable.add h es
lemma pile_zero (k : ℝ → ℝ) : Tendsto (pile k) atTop (𝓝 0) :=
  tendsto_sum_nat_add (f := fine k)
lemma fee_zero (T : ℝ≥0) : Tendsto (fee T) atTop (𝓝 0) :=
  tendsto_sum_nat_add (f := bill T)
lemma fine_ge (k : ℝ → ℝ) (n : ℕ) : Real.sqrt (E k (rad n)) ≤ fine k n := by
  refine le_trans ?_ (le_add_of_nonneg_right (ep n).le)
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

lemma bill_sum (T : ℝ≥0) : Summable (bill T) := es.mul_left _
lemma exponent_cost (n : ℕ) : (M (n+1):ℝ) * Real.exp (-((32*price n)^2/2)) ≤ eps n := by
  have hh : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [mul_pow,psq,Real.exp_neg,← div_eq_mul_inv,eps,one_div,inv_pow,← one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul,M,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  refine le_trans (pow_le_pow_left₀ (by norm_num) hh _) ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,show L (n+1) = L n * 4 by simp [L,pow_succ]]
  push_cast
  linarith [show (n:ℝ)+1 ≤ L n by exact_mod_cast lp n]

lemma count_cost (T : ℝ≥0) (n : ℕ) : ((mesh T (n+1)).card:ℝ)*risk n ≤ bill T n := by
  refine (mul_le_mul_of_nonneg_right (mesh_card _ _) (by unfold risk; positivity)).trans ?_
  rw [risk,bill,show ((T:ℝ)+1) * M (n+1) * (4 * Real.exp (-((32*price n)^2/2))) =
    ((T:ℝ)+1)*4*((M (n+1):ℝ)*Real.exp (-((32*price n)^2/2))) by ring]
  exact mul_le_mul_of_nonneg_left (exponent_cost _) (by positivity)

end Entropy
