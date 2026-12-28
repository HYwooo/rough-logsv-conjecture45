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

def base (n : ℕ) := cost * b n
lemma base_pos (n : ℕ) : 0 < base n := mul_pos cost_pos (bpos _)

lemma ratio (h : i < n) : speed i/speed n ≤ ((1/4:ℝ)^n)^2 := by
  rw [speed,speed,M,M,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,one_div,
    inv_pow,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hm : L (i+1) ≤ L n := by unfold L;gcongr;omega
  rw [show L (i+1) = L i * 4 by simp [L,pow_succ]] at hm
  have := lp n;omega

lemma small (n : ℕ) : (1/4:ℝ)^n ≤ b n := by
  have h : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ j ih => rw [pow_succ,Nat.cast_succ];linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [b,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← mul_pow];norm_num

lemma initial (hi : i < n) :
    (∫ s in Ioc 0 (rad n:ℝ), (term i s)^2) ≤ (base n*(1/2:ℝ)^i)^2 := by
  refine (term_short i n).trans ((mul_le_mul_of_nonneg_left (ratio hi) (sq_nonneg _)).trans ?_)
  rw [← mul_pow]
  have := cost_pos
  refine pow_le_pow_left₀ (by have := bpos i;positivity) ?_ _
  unfold base; rw [mul_right_comm cost (b i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (small n) this.le)
    (div_le_self (by positivity) (by simp)) (bpos i).le (base_pos n).le

lemma suffix (i n : ℕ) :
    (∫ s in Ioc 0 (rad n:ℝ), (term (i+n) s)^2) ≤ (base n*(1/2:ℝ)^i)^2 := by
  refine (term_global _ (rad n).coe_nonneg).trans
    (pow_le_pow_left₀ (base_pos (i+n)).le ?_ _)
  have := cost_pos
  unfold base;rw [mul_assoc cost (b n)]
  refine mul_le_mul_of_nonneg_left ?_ this.le
  rw [b,b,div_mul_eq_mul_div,pow_add,mul_comm ((1/2:ℝ)^i)]
  gcongr; simp

end Example

end Entropy
