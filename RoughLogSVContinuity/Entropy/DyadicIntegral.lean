import RoughLogSVContinuity.Entropy.EntropyIff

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

lemma p1 (n : ℕ) : 1 ≤ price n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
lemma p2 (n : ℕ) : price n ≤ price (n+1) := by
  unfold price; rw [pow_succ];linarith [pp n,show (0:ℝ)<2^n by positivity]

lemma dyadic {g : ℝ → ℝ} (hg : AntitoneOn g (Ici 1)) (hp : ∀ x, 0 ≤ g x) :
    IntegrableOn g (Ioi 1) ↔ Summable (fun n => price n * g (price n)) := by
  let I (n : ℕ) := Ioc (price n) (price (n+1))
  have hs (n : ℕ) : I n ⊆ Ioi 1 := fun x h => (p1 _).trans_lt h.1
  have hi (n : ℕ) : IntegrableOn g (I n) := by
    have h := hg.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (p1 n)) :
      Icc (price n) (price (n+1)) ⊆ _)
    exact (h.integrableOn_of_measure_ne_top (isLeast_Icc (p2 n)) (isGreatest_Icc (p2 n))
      (measure_Icc_lt_top.ne) measurableSet_Icc).mono_set Ioc_subset_Icc_self
  have hm (n : ℕ) (c : ℝ) : (∫ _ in I n, c) = price n * c := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (p2 n),smul_eq_mul,
      show price (n+1) = price n * 2 from pow_succ _ _];ring
  constructor
  · intro h
    have hb (n : ℕ) : (∑ i ∈ Finset.range n, price i * g (price (i+1))) ≤
        ∫ x in Ioc 1 (price n), g x := by
      induction n with
      | zero => simp [price]
      | succ n ih =>
        have hh := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl (price n)))
          measurableSet_Ioc (h.mono_set (Ioc_subset_Ioi_self : Ioc (1:ℝ) (price n) ⊆ Ioi 1)) (hi n)
        rw [Ioc_union_Ioc_eq_Ioc (p1 n) (p2 n)] at hh
        rw [Finset.sum_range_succ,hh,← hm]
        exact add_le_add ih (setIntegral_mono_on (integrable_const _) (hi n) measurableSet_Ioc
          fun x hx => hg ((p1 n).trans hx.1.le) (p1 _) hx.2)
    have h1 : Summable (fun i => price i*g (price (i+1))) :=
      summable_of_sum_range_le (fun i => mul_nonneg (pp _).le (hp _))
        (c := ∫ x in Ioi 1, g x) fun n => (hb n).trans
          (setIntegral_mono_set h (ae_of_all _ hp) (ae_of_all _ fun _ hx => hx.1))
    apply (summable_nat_add_iff 1).mp
    exact (h1.mul_left 2).congr (fun n => by dsimp [price];rw [pow_succ];ring)
  intro h
  have hu : Ioi (1:ℝ) ⊆ ⋃ i, I i := by
    intro x hx
    have h' : ∃ n, x ≤ price n := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<2)).eventually (eventually_ge_atTop x)).exists
    have h0 := Nat.find_spec h'
    have h1 : 0 < Nat.find h' := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,price,pow_zero] at h0
      exact (not_le_of_gt hx) h0
    exact mem_iUnion.mpr ⟨Nat.find h'-1,lt_of_not_ge (Nat.find_min h' (by omega)),
      by rwa [Nat.sub_add_cancel (by omega)]⟩
  refine (integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) h)).mono_set hu
  rw [← hm]
  refine setIntegral_mono_on (hi n).norm (integrable_const _) measurableSet_Ioc fun x hx => ?_
  rw [Real.norm_of_nonneg (hp _)]
  exact hg (p1 n) ((p1 n).trans hx.1.le) hx.1.le

end Entropy
