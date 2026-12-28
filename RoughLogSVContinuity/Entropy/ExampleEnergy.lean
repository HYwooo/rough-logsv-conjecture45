import RoughLogSVContinuity.Entropy.AtomCross
import RoughLogSVContinuity.Entropy.SparseBounds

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

lemma bound (n : ℕ) : Real.sqrt (E rough (rad n)) ≤ 4 * base n := by
  let a := Real.sqrt (E rough (rad n))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb := base_pos n
  let g (i : ℕ) := a * (base n * (1/2:ℝ)^i)
  have hg : HasSum g (a * (base n * 2)) := by
    have hg' := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at hg'
    exact (hg'.mul_left _).mul_left _
  have h1 : ∑ i ∈ Finset.range n, cross n i ≤ a * (base n * 2) := by
    refine le_trans (b := ∑ i ∈ Finset.range n, g i)
      (Finset.sum_le_sum fun i hi => cross_le (by positivity) (initial (Finset.mem_range.mp hi)))
      ((hg.summable.sum_le_tsum _ (fun i _ => by unfold g;positivity)).trans_eq hg.tsum_eq)
  have hd := decomp n
  have h2 : (∑' i, cross n (i+n)) ≤ a * (base n * 2) := by
    refine le_trans ?_ (le_of_eq hg.tsum_eq)
    exact ((summable_nat_add_iff n).mpr hd.summable).tsum_le_tsum
      (fun i => cross_le (by positivity) (suffix i n)) hg.summable
  have h3 : a^2 ≤ a * (4*base n) := by
    rw [show a^2 = E rough (rad n) from Real.sq_sqrt (energy_pos _ _),
      ← hd.tsum_eq,← hd.summable.sum_add_tsum_nat_add n]
    linarith
  rcases ha.eq_or_lt with he|he
  · exact he.symm.le.trans (by positivity)
  rw [sq] at h3
  exact le_of_mul_le_mul_left h3 he

lemma log_speed (n : ℕ) : Real.log (speed (n+1)) = 128 * Real.log 2 * price n ^ 2 := by
  rw [psq,speed,M,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,L,L,pow_succ]
  push_cast;ring

lemma tail_bound (n : ℕ) :
    E rough (rad n) * Real.log (speed (n+1)) ≤
        128 * Real.log 2 * (4*cost*(1/((n:ℝ)+1)))^2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (bound n) 2
  rw [Real.sq_sqrt (energy_pos _ _)] at h
  refine le_trans (mul_le_mul_of_nonneg_right h (Real.log_nonneg (sp1 _))) ?_
  rw [log_speed,base,b,price,one_div (2:ℝ),inv_pow]
  exact le_of_eq (by field_simp)

end Example

end Entropy
