import RoughLogSVContinuity.Ito.MFRate

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
open scoped BigOperators
namespace Euler
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {d : ℝ → ℝ}
  {X : Vol Ω} {n : ℕ} {t : ℝ≥0}

def rho (p : Coeff) := (2:ℝ) ^ (p.H-1/2)
lemma rho_pos (p : Coeff) : 0 < rho p := by unfold rho; positivity
lemma rho_le (p : Coeff) : rho p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.mpr p.hH_le)
lemma strict (p : Coeff) {r : ℝ≥0} (hr : 0 < r) : 0 < kernel p r :=
  Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hr) _
lemma log_convex (p : Coeff) {u v y z : ℝ≥0} (hu : u ≤ v) (hv : v < y) (hy : y ≤ z) :
    kernel p (z-v) / kernel p (y-v) ≤ kernel p (z-u) / kernel p (y-u) := by
  have hzu : u ≤ z := hu.trans (hv.le.trans hy)
  have hyu : u ≤ y := hu.trans hv.le
  have hzv := hv.le.trans hy
  unfold kernel
  rw [← Real.div_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    ← Real.div_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  apply Real.rpow_le_rpow_of_nonpos _ _ (sub_nonpos.mpr p.hH_le)
  · exact div_pos (NNReal.coe_pos.mpr (tsub_pos_of_lt (hu.trans_lt (hv.trans_le hy))))
      (NNReal.coe_pos.mpr (tsub_pos_of_lt (hu.trans_lt hv)))
  · rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (tsub_pos_of_lt (hu.trans_lt hv)))
      (NNReal.coe_pos.mpr (tsub_pos_of_lt hv)),NNReal.coe_sub hzu,NNReal.coe_sub hv.le,
      NNReal.coe_sub hzv,NNReal.coe_sub hyu]
    nlinarith [mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hy))
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu))]

def hist (p : Coeff) (T : ℝ≥0) (n : ℕ) (x : ℝ) (δ : ℕ → ℝ) (j : ℕ) (y : ℝ≥0) :=
  x + ∑ i ∈ Finset.range j, kernel p (y - q T n i) * δ i
lemma hist_succ (p : Coeff) (T : ℝ≥0) (n : ℕ) (x : ℝ) (δ : ℕ → ℝ) (j : ℕ) (y : ℝ≥0) :
    hist p T n x δ (j+1) y = hist p T n x δ j y + kernel p (y - q T n j) * δ j := by
  rw [hist,hist,Finset.sum_range_succ,add_assoc]

/-- If the previous node values are nonnegative, the contribution of their
history retains a definite fraction of the current node. -/
theorem memory (p : Coeff) (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x) (δ : ℕ → ℝ)
    (j : ℕ) (hj : ∀ i ≤ j, 0 ≤ hist p T n x δ i (q T n i))
    {y z : ℝ≥0} (hy : q T n j ≤ y) (hz : y ≤ z) :
    0 ≤ hist p T n x δ j y ∧
    kernel p (z - q T n (j-1)) / kernel p (y - q T n (j-1)) * hist p T n x δ j y ≤
      hist p T n x δ j z := by
  induction j generalizing y z with
  | zero =>
    simp only [hist,Finset.range_zero,Finset.sum_empty,add_zero,Nat.zero_sub]
    refine ⟨hx, mul_le_of_le_one_left hx ?_⟩
    rcases hy.eq_or_lt with he|hlt
    · subst y
      rw [tsub_self]
      rcases p.hH_le.eq_or_lt with e|e
      · simp [kernel,e]
      · simp only [kernel,NNReal.coe_zero,Real.zero_rpow (sub_ne_zero.mpr e.ne),div_zero,zero_le_one]
    · exact (div_le_one (strict p (tsub_pos_of_lt hlt))).mpr
        (ratio p (tsub_pos_of_lt hlt) (tsub_le_tsub_right hz _))
  | succ j ih =>
    have step {a b : ℝ≥0} (ha : q T n (j+1) ≤ a) (hab : a ≤ b) :
        kernel p (b-q T n j) / kernel p (a-q T n j) * hist p T n x δ (j+1) a ≤
          hist p T n x δ (j+1) b := by
      have hja := (q_strict hT n (Nat.lt_succ_self j)).trans_le ha
      have h := ih (fun i h => hj i (Nat.le_succ_of_le h)) hja.le hab
      have hle := (mul_le_mul_of_nonneg_right (log_convex p
        (qmono T n (Nat.sub_le j 1)) hja hab) h.1).trans h.2
      rw [hist_succ,hist_succ,mul_add, ← mul_assoc _ (kernel p (a-q T n j)),
        div_mul_cancel₀ _ (strict p (tsub_pos_of_lt hja)).ne']
      exact add_le_add hle le_rfl
    exact ⟨(mul_nonneg (div_nonneg (kpos p _) (kpos p _)) (hj _ le_rfl)).trans (step le_rfl hy),
      step hy hz⟩

lemma positive_nodes (p : Coeff) (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x)
    (δ X : ℕ → ℝ) (he : ∀ j, X j = hist p T n x δ j (q T n j))
    (hd : ∀ i < n+1, 0 ≤ X i → 0 ≤ rho p * X i + kernel p (mesh T n) * δ i) :
    ∀ j ≤ n+1, 0 ≤ X j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simpa only [he 0,hist,Finset.range_zero,Finset.sum_empty,add_zero] using hx
    | succ j =>
      have h := ih j (Nat.lt_succ_self j) (by omega)
      rw [he (j+1),hist_succ,q_sub]
      refine (hd j hj h).trans (add_le_add ?_ le_rfl)
      rw [he j]
      cases j with
      | zero => simpa [hist] using mul_le_of_le_one_left hx (rho_le p)
      | succ k =>
        have hh := (memory (n := n) p hT hx δ (k+1)
          (fun i hi => by rw [← he]; exact ih i (by omega) (by omega))
          le_rfl (qmono T n (Nat.le_succ (k+1)))).2
        rw [Nat.add_sub_cancel,q_sub,← tsub_add_tsub_cancel (qmono T n (Nat.le_succ (k+1)))
          (qmono T n (Nat.le_succ k)),q_sub,q_sub] at hh
        have hr : kernel p (mesh T n+mesh T n) / kernel p (mesh T n) = rho p := by
          rw [kernel,kernel,NNReal.coe_add,← two_mul,Real.mul_rpow (by norm_num)
            (NNReal.coe_nonneg _),mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (mesh_pos hT n)) _).ne']
          rfl
        rw [hr] at hh
        exact hh
end Euler
end ClassicalSV
