import RoughLogSVContinuity.Entropy.StoppedEq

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

variable {C : RegularSV.Coeff} {X Y : Vol Ω} {j : Fin 2} {ω : Ω}
namespace Sol
variable (z : Sol C k hB m X)
include z

lemma prob (hw : ∀ j ω, Continuous fun s => B j s ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hR : 0 < R) (ht : t ≤ T) (n : ℕ) :
    Safe μ (fun ω => |z.out T R t ω - z.out T R (pt n t) ω| ≤
      (128*gain C*R)*fine k n) (risk n) := by
  let D := 2 * (gain C * R) * (fine k n / price n)
  have hp := pp n
  have hf := fine_pos k n
  have hg := gp C
  have hd : (gain C * R)^2 * (2*E k (rad n)) ≤ D^2 := by
    have he : Real.sqrt (E k (rad n)) ≤ fine k n / price n := by
      rw [le_div_iff₀ hp,mul_comm];exact le_add_of_nonneg_right (ep _).le
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [Real.sq_sqrt (energy_pos _ _)] at h
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*E k (rad n) ≤ 4*(fine k n/price n)^2 by linarith [energy_pos k (rad n)]) (sq_nonneg (gain C * R))]
  have hj (j : Fin 2) := tails (hB.filtered j) (hw j) h0
    ((z.ino T R t j).sub (z.ino T R (pt n t) j)) (show 0 < 32 * price n by positivity)
    (show 0 < D by unfold D;positivity) (fun ω => (z.qdiff (p_le n t) ht (p_gap n t) hR j ω).trans hd)
  have ha := finite_safe Finset.univ (fun j _ => hj j)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,← mul_assoc,show (2:ℝ)*2=4 by norm_num] at ha
  refine ha.mono ?_
  have he (j : Fin 2) := localItoMod_sub (hB.filtered j) (hw j) (z.ino T R t j)
    (z.ino T R (pt n t) j) ((z.ino T R t j).sub (z.ino T R (pt n t) j))
  filter_upwards [ae_all_iff.mpr he] with ω he' h
  rw [out,out,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin 2, 32*price n*D) (Finset.sum_le_sum (fun j hj' => ?_)) ?_
  · rw [← he' j T le_rfl];exact h j hj'
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    unfold D; exact le_of_eq (by field_simp; ring)

end Sol

end Entropy
