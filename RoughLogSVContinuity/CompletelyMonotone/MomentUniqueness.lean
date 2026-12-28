import RoughLogSVContinuity.CompletelyMonotone.CorollaryFour
import Mathlib.Topology.ContinuousMap.Weierstrass

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def UnitSupp (μ : Measure ℝ) := ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 1
lemma UnitSupp.int [IsFiniteMeasure μ] (hs : UnitSupp μ) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn
    (s := Icc (0:ℝ) 1))
  exact Integrable.of_bound hf.aestronglyMeasurable C (hs.mono fun _ h => hC _ h)

lemma moment_unique [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : UnitSupp μ) (hn : UnitSupp ν)
    (he : ∀ n : ℕ, (∫ y, y^n ∂μ) = ∫ y, y^n ∂ν) : μ = ν := by
  have hp (p : Polynomial ℝ) : (∫ y, p.eval y ∂μ) = ∫ y, p.eval y ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ =>
      simp_rw [Polynomial.eval_add]
      rw [integral_add (hm.int p.continuous) (hm.int q.continuous),
          integral_add (hn.int p.continuous) (hn.int q.continuous),h₁,h₂]
    | monomial n c =>
      simp_rw [Polynomial.eval_monomial]
      rw [integral_const_mul,integral_const_mul,he]
  suffices h : (⟨μ,inferInstance⟩ : FiniteMeasure ℝ) = ⟨ν,inferInstance⟩ from congrArg FiniteMeasure.toMeasure h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let A := (μ : Measure ℝ).real univ
  let B := (ν : Measure ℝ).real univ
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! h
  let d := |(∫ x, f x ∂(μ:Measure ℝ)) - ∫ x, f x ∂(ν:Measure ℝ)|
  change 0 < d at h
  let ε := d/(A+B+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p,ha⟩ := exists_polynomial_near_of_continuousOn 0 1 _ f.continuous.continuousOn ε hε
  have hbound (L : Measure ℝ) [IsFiniteMeasure L] (hs : UnitSupp L) :
      |(∫ x, p.eval x ∂L) - ∫ x, f x ∂L| ≤ L.real univ * ε := by
    rw [← integral_sub (hs.int p.continuous) (f.integrable _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
    · exact hs.mono (fun _ hx => by rw [Real.norm_eq_abs];exact (ha _ hx).le)
    · simp [mul_comm]
  have u := hbound μ hm
  have v := hbound ν hn
  rw [hp p] at u
  have hlo : d ≤ A*ε+B*ε := by
    unfold d A B
    rw [abs_le] at u v ⊢
    constructor <;> linarith
  have hprod : ε*(A+B+1)=d := div_mul_cancel₀ _ (by positivity)
  nlinarith

end Kernels
