import RoughLogSVContinuity.Entropy.ExampleLower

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

def term (i : ℕ) (t : ℝ) := mass i * expK (speed i) t
def cost : ℝ := 4 * Real.exp 1
lemma cost_pos : 0 < cost := by unfold cost; positivity

lemma term_pos (i : ℕ) (t : ℝ) : 0 < term i t := mul_pos (mass_pos _) (expK_pos _ _)
lemma term_sq (i : ℕ) {t : ℝ} (_ht : 0 ≤ t) :
    MemLp (term i) 2 (volume.restrict (Ioc 0 t)) := by
  refine MemLp.of_bound (by unfold term expK;fun_prop) (mass i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (term_pos i s).le,term]
  exact mul_le_of_le_one_right (mass_pos _).le ((expK_anti (speed_pos i).le hs.1.le).trans
    (by simp [expK]))

lemma term_sum {t : ℝ} (ht : 0 < t) : HasSum (fun i => term i t) (rough t) := by
  have hh := hasSum_integral_measure (μ := atom) (rates.int t ht)
  apply hh.congr_fun
  intro i
  rw [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (mass_pos i).le,smul_eq_mul]
  rfl

lemma sp1 (i : ℕ) : 1 ≤ speed i := by unfold speed; exact_mod_cast (show 1 ≤ M i from Mp i)
lemma msq (i : ℕ) : mass i ^ 2 ≤ (cost * b i)^2 * speed i := by
  rw [mass,mul_pow,Real.sq_sqrt (by linarith [sp1 i]),cost]
  nlinarith only [mul_nonneg (sq_nonneg (Real.exp 1 * b i))
    (show 0 ≤ 3 * speed i - 1 by linarith [sp1 i])]

lemma term_global (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, (term i s)^2) ≤ (cost*b i)^2 := by
  have hs := speed_pos i
  have he : (∫ s in Ioc 0 t, (term i s)^2) = (mass i)^2 * phi t (speed i+speed i) := by
    rw [phi,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _
    change (term i s)^2 = mass i ^ 2 * expK (speed i + speed i) s
    rw [term,mul_pow,sq (expK _ _)]
    exact congrArg (mass i ^ 2 * ·) (F_eq (speed i,speed i) s)
  rw [he,phi_eq ht (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (expK_pos _ _).le)) ?_
  exact (msq i).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.le) (sq_nonneg _))

lemma term_short (i n : ℕ) :
    (∫ s in Ioc 0 (rad n:ℝ), (term i s)^2) ≤ (cost*b i)^2 * (speed i/speed n) := by
  refine le_trans (b := ∫ _ in Ioc 0 (rad n:ℝ), (mass i)^2) ?_ ?_
  · refine integral_mono_ae (term_sq i (rad n).coe_nonneg).integrable_sq (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine pow_le_pow_left₀ (term_pos i s).le (mul_le_of_le_one_right (mass_pos _).le ?_) 2
    exact (expK_anti (speed_pos i).le hs.1.le).trans (by simp [expK])
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (rad n).coe_nonneg,sub_zero,smul_eq_mul,rco,
    div_eq_mul_inv,← mul_assoc,mul_comm _ (mass i ^ 2)]
  exact mul_le_mul_of_nonneg_right (msq i) (by have := speed_pos n; positivity)

end Example

end Entropy
