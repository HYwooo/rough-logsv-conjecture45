import RoughLogSVContinuity.Criterion.CMResults
import Mathlib.Analysis.Complex.ExponentialBounds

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

def L (n : ℕ) := 4^n
def M (n : ℕ) := 2^(32 * L n)
def N (n : ℕ) := 2^(16 * L n)
def rad (n : ℕ) : ℝ≥0 := (M n : ℝ≥0)⁻¹
def price (n : ℕ) : ℝ := (2:ℝ)^n
def toll (n : ℕ) := (1/2:ℝ)^n / 8

lemma Mp (n : ℕ) : 0 < M n := by unfold M; positivity
lemma Np (n : ℕ) : 0 < N n := by unfold N; positivity
lemma pp (n : ℕ) : 0 < price n := by unfold price; positivity
lemma psq (n : ℕ) : price n ^ 2 = (L n:ℝ) := by
  unfold price L;rw [← pow_mul,mul_comm,pow_mul];norm_num
lemma lp (n : ℕ) : n+1 ≤ L n := by
  induction n with
  | zero => simp [L]
  | succ n ih => unfold L at *;rw [pow_succ];omega
lemma rp (n : ℕ) : 0 < rad n := by have := Mp n;unfold rad; positivity
lemma rle (n : ℕ) : rad n ≤ 1 := by
  unfold rad
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ M n from Mp n))
lemma ranti : Antitone rad := by
  intro m n h
  unfold rad
  have hm : 0 < (M m:ℝ≥0) := by exact_mod_cast Mp m
  have hn : 0 < (M n:ℝ≥0) := by exact_mod_cast Mp n
  rw [inv_le_inv₀ hn hm]
  unfold M L;gcongr
lemma rlim : Tendsto rad atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ≥0)) zero_le (by norm_num))
    (fun _ => zero_le) (fun n => ?_)
  simp only [rad,M,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) (by have := lp n;omega))
lemma fit (n : ℕ) : (N (n+1):ℝ≥0) * rad (n+1) ≤ rad n := by
  have hp : 0 < (M n:ℝ≥0) := by exact_mod_cast Mp n
  have hp' : 0 < (M (n+1):ℝ≥0) := by exact_mod_cast Mp (n+1)
  rw [rad,rad,← div_eq_mul_inv,← one_div,div_le_div_iff₀ hp' hp,one_mul]
  norm_cast
  unfold M N
  rw [← pow_add]
  refine pow_le_pow_right₀ (by decide) ?_
  unfold L;rw [pow_succ];omega

lemma toll_pos (n : ℕ) : 0 < toll n := by unfold toll;positivity
lemma toll_step (n : ℕ) : toll n ≤ eps n / 4 - eps (n+2) / 4 := by
  unfold eps toll;rw [pow_add];linarith [ep n,show 0 < (1/2:ℝ)^n by positivity]

lemma cost_room (n : ℕ) :
    Real.exp (2*(L n:ℝ)) ≤ (N n:ℝ) * toll n ^ 2 := by
  have h2 : Real.exp 2 ≤ 2^4 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add];norm_num
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  rw [mul_comm,Real.exp_nat_mul]
  refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le h2 _) ?_
  have ht : toll n = (2^ (n+3):ℝ)⁻¹ := by
    rw [toll,one_div,inv_pow,pow_add,mul_inv,div_eq_mul_inv]; norm_num
  rw [N,Nat.cast_pow,Nat.cast_ofNat,ht,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := lp n;omega)

end Entropy
