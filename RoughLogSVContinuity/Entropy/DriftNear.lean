import RoughLogSVContinuity.Entropy.DriftBound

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

lemma local_mod (hs : Test k) (hw : ∀ j ω, Continuous fun s => B j s ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hR : 0 < R) (T : ℝ≥0) (n : ℕ) {D : ℝ}
    (hd : 0 ≤ D) (hb : ∀ x : ℝ, |x| ≤ R → |RegularSV.drift C x| ≤ D) :
    Safe μ (fun ω => stop T R X ω = T →
      ∀ t ≤ T, |coord X t ω - coord X (pt n t) ω| ≤
        (128*gain C*R+D*((T:ℝ)+2))*pile k n) (fee T n) := by
  have ha (i : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      Safe μ (fun ω => |coord X t ω - coord X (pt i t) ω| ≤
        (128*gain C*R+D*((T:ℝ)+2))*fine k i ∨ stop T R X ω ≠ T) (risk i) := by
    refine (z.prob hw h0 hR ht i).mono ?_
    have hl := (p_le i t).trans ht
    filter_upwards [z.eqn hw ht R,z.eqn hw hl R] with ω h1 h2 h
    by_cases hτ : stop T R X ω = T
    · left
      have h3 : |trend C k m X T t ω - trend C k m X T (pt i t) ω| ≤
          D * ((T:ℝ)+2) * fine k i := by
        let g := fun u => lagM' k m t u - lagM' k m (pt i t) u
        have hg : MemLp g 2 (timeMeasureT T) := (z.ls ht).sub (z.ls hl)
        have he := z.lmod (p_le i t) ht (p_gap i t)
        have he' := pow_le_pow_left₀ (Real.sqrt_nonneg _) (fine_ge k i) 2
        rw [Real.sq_sqrt (energy_pos _ _)] at he'
        have hav := avg_abs hg (fine_pos _ i) (he.trans (mul_le_mul_of_nonneg_left he' (by norm_num)))
        rw [trend,trend,← integral_sub (z.tr_int ht ω) (z.tr_int hl ω),mul_assoc]
        refine (abs_integral_le_integral_abs).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hav hd))
        rw [← integral_const_mul]
        refine integral_mono_ae ((z.tr_int ht ω).sub (z.tr_int hl ω)).abs
          ((hg.integrable one_le_two).abs.const_mul D) ?_
        filter_upwards [ae_open T] with u hu
        simp only [← sub_mul,abs_mul,driftIn,one_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hb _ (z.small hu.1 (by rw [hτ];exact hu.2.le))) (abs_nonneg _)
      rw [h1 (by rwa [hτ]),h2 (by rwa [hτ]),add_sub_add_comm,add_sub_add_left_eq_sub,add_mul,add_comm (128*_ * _ * _)]
      exact (abs_add_le _ _).trans (add_le_add h3 h)
    exact Or.inr hτ
  let w := fun s ω => if stop T R X ω = T then coord X s ω else (0:ℝ)
  refine (chained (v := w) hs (by have := gp C; positivity) n
    (R := 128*gain C*R+D*((T:ℝ)+2)) (fun i t ht => (ha i t ht).imp ?_)).imp ?_
  · intro ω h
    by_cases hh : stop T R X ω = T
    · simpa [w,hh] using h
    simp only [w,ite_eq_right hh,sub_self,abs_zero]
    have := gp C;have := fine_pos k i;positivity
  intro ω h hτ t ht
  refine approx_pt (n := n) (z.nice.cont ω) ?_
  simpa [w,hτ] using h t ht

end Sol

end Entropy
