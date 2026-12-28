import RoughLogSVContinuity.CompletelyMonotone.Density

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

variable {f g : ℝ → ℝ}
lemma CM.congr (hf : CM f) (he : ∀ t, 0 < t → g t = f t) : CM g := by
  intro t ht
  have he' : g =ᶠ[𝓝 t] f := by filter_upwards [Ioi_mem_nhds ht] with x hx using he x hx
  refine ⟨(hf _ ht).1.congr_of_eventuallyEq he',fun n => ?_⟩
  rw [he'.iteratedDeriv_eq]
  exact (hf _ ht).2 n

lemma CM.add (hf : CM f) (hg : CM g) : CM (fun x => f x + g x) := by
  intro t ht
  obtain ⟨h1,h2⟩ := hf t ht
  obtain ⟨h3,h4⟩ := hg t ht
  refine ⟨h1.add h3,fun n => ?_⟩
  change 0 ≤ (-1:ℝ)^n * iteratedDeriv n (f+g) t
  rw [iteratedDeriv_add (h1.of_le (by simp)) (h3.of_le (by simp)),mul_add]
  exact add_nonneg (h2 _) (h4 _)

lemma CM.scale (hf : CM f) (ha : 0 ≤ a) : CM (fun x => a * f x) := by
  intro t ht
  refine ⟨contDiffAt_const.mul (hf _ ht).1,fun n => ?_⟩
  rw [iteratedDeriv_const_mul _ ((hf _ ht).1.of_le (by simp)),mul_left_comm]
  exact mul_nonneg ha ((hf _ ht).2 n)

lemma CM.mul (hf : CM f) (hg : CM g) : CM (fun x => f x * g x) := by
  intro t ht
  obtain ⟨h1,h2⟩ := hf t ht
  obtain ⟨h3,h4⟩ := hg t ht
  refine ⟨h1.mul h3,fun n => ?_⟩
  change 0 ≤ (-1:ℝ)^n * iteratedDeriv n (f*g) t
  rw [iteratedDeriv_mul (h1.of_le (by simp)) (h3.of_le (by simp)),Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (-1:ℝ)^n = (-1:ℝ)^i * (-1)^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi']
  rw [he]
  convert mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose i))
    (mul_nonneg (h2 i) (h4 (n-i))) using 1
  ring

def shifted (a η t : ℝ) := (t+η)^(a-1)

theorem shift_rep (ha : a < 1) (ht : 0 < t+η) :
    shifted a η t = mix (D (gammaK (1-a) η)) t := by
  have hp := sub_pos.mpr ha
  rw [mix,(gamma_density hp η).eval,gamma_transform hp ht,neg_sub,shifted]

theorem eq43 (ha : a < 1) (ht : 0 < t+η) :
    shifted a η t = 1/Real.Gamma (1-a) *
      ∫ x in Ioi 0, x^(-a)*expK η x*expK x t := by
  rw [shift_rep ha ht,mix,(gamma_density (sub_pos.mpr ha) η).eval,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [gammaK,show 1-a-1 = -a by ring];ring

theorem shifted_cm (ha : a < 1) (hη : 0 ≤ η) : CM (shifted a η) := by
  have hr : Rates (D (gammaK (1-a) η)) := by
    refine ⟨D_supp _,fun t ht => Integrable.of_integral_ne_zero ?_⟩
    rw [show (∫ x, expK x t ∂D (gammaK (1-a) η)) = shifted a η t from
      (shift_rep ha (by linarith)).symm,shifted]
    positivity
  exact hr.cm.congr fun _ ht => shift_rep ha (by linarith)

theorem shifted_family (ha : a < 1) (hη : 0 < η) :
    CM (shifted a η) ∧ Nonzero (shifted a η) ∧ LocSq (shifted a η) ∧
    shifted a η 0 = η^(a-1) := by
  refine ⟨shifted_cm ha hη.le,⟨1,one_pos,by unfold shifted;positivity⟩,?_,by simp [shifted]⟩
  intro t _
  have hc : ContinuousOn (shifted a η) (Icc 0 t) := fun u hu =>
    (ContinuousAt.rpow_const (by fun_prop : ContinuousAt (fun r : ℝ => r+η) u)
      (Or.inl (add_pos_of_nonneg_of_pos hu.1 hη).ne')).continuousWithinAt
  exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable measurableSet_Icc)).mpr
    ((hc.pow 2).integrableOn_compact isCompact_Icc)

theorem shift_limit (a : ℝ) (ht : 0 < t) :
    Tendsto (fun η => shifted a η t) (𝓝[>] 0) (𝓝 (t^(a-1))) := by
  have hc := (show ContinuousAt (fun η : ℝ => t+η) 0 by fun_prop).rpow_const
    (p := a-1) (Or.inl (by simpa using ht.ne'))
  simpa [shifted] using (hc.continuousWithinAt (s := Ioi 0)).tendsto

end Kernels
