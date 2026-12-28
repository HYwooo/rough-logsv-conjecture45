import RoughLogSVContinuity.Entropy.Budget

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

def Moves (k : ℝ → ℝ) (T : ℝ≥0) (R : ℝ) (v : Proc Ω) (ω : Ω) (n : ℕ) :=
  ∀ t ∈ mesh T (n+1), |v t ω - v (pt n t) ω| ≤ R*fine k n

def Chained (T : ℝ≥0) (v : Proc Ω) (n : ℕ) (r : ℝ) (ω : Ω) :=
  ∀ t ≤ T, ∀ i : ℕ, |v (pt (i+n) t) ω - v (pt n t) ω| ≤ r

lemma chained (hs : Test k) (hR : 0 ≤ R) (n : ℕ)
    (he : ∀ i, ∀ t ≤ T, Safe μ (fun ω => |v t ω - v (pt i t) ω| ≤ R * fine k i) (risk i)) :
    Safe μ (Chained T v n (R*pile k n)) (fee T n) := by
  have h1 (i : ℕ) : Safe μ (fun ω => Moves k T R v ω (i+n)) (bill T (i+n)) :=
    (finite_safe (mesh T (i+n+1)) (fun t ht => he _ t (mesh_le ht))).relax (count_cost _ _)
  refine (count_safe ((summable_nat_add_iff n).mpr (bill_sum T)) h1).imp ?_
  intro ω hω t ht j
  have h2 (i : ℕ) : |v (pt (i+n) t) ω - v (pt n t) ω| ≤ R*∑ l ∈ Finset.range i, fine k (l+n) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ha := hω i _ (p_mem ht (i+n+1))
      rw [parent_pt] at ha
      rw [Finset.sum_range_succ,mul_add,add_comm (R*_ : ℝ),Nat.succ_add]
      exact (abs_sub_le _ _ _).trans (add_le_add ha ih)
  refine (h2 j).trans (mul_le_mul_of_nonneg_left ?_ hR)
  exact ((summable_nat_add_iff n).mpr (fine_sum hs)).sum_le_tsum _ (fun l _ => (fine_pos _ _).le)

omit [IsProbabilityMeasure μ] in
lemma mesh_ae {P : ℝ≥0 → Ω → Prop} (he : ∀ t ≤ T, ∀ᵐ ω ∂μ, P t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ n, P (pt n t) ω := by
  have h (n i : ℕ) : ∀ᵐ ω ∂μ, loc n i ≤ T → P (loc n i) ω := by
    by_cases h : loc n i ≤ T
    · exact (he _ h).mono fun _ h' _ => h'
    exact ae_of_all _ fun _ ha => (h ha).elim
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with ω hω t ht n
  exact hω _ _ ((p_le n t).trans ht)

omit mΩ in
lemma approx_pt {ω : Ω} (hc : Continuous fun t => v t ω)
    (h : ∀ i : ℕ, |v (pt (i+n) t) ω - r| ≤ R) : |v t ω - r| ≤ R :=
  le_of_tendsto' (((hc.tendsto t).comp ((pt_lim t).comp (tendsto_add_atTop_nat n))).sub_const r).abs h

end Entropy
