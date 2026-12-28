import RoughLogSVContinuity.Criterion.CMResults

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

omit [IsProbabilityMeasure μ] in
lemma orth_sq {N : ℕ} (G : Fin N → Ω → ℝ) {C : ℝ}
    (hi : ∀ i j, Integrable (fun ω => G i ω * G j ω) μ)
    (ho : ∀ i j, i ≠ j → (∫ ω, G i ω * G j ω ∂μ) = 0)
    (hb : ∀ i, (∫ ω, G i ω * G i ω ∂μ) ≤ C) :
    Integrable (fun ω => (∑ i, G i ω)^2) μ ∧
    ∫ ω, (∑ i, G i ω)^2 ∂μ ≤ N * C := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  have hh (i) := integrable_finsetSum Finset.univ fun j _ => hi j i
  refine ⟨integrable_finsetSum _ (fun i _ => hh i),?_⟩
  rw [integral_finsetSum _ fun i _ => hh i]
  refine le_trans (b := ∑ _i : Fin N, C) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  rw [integral_finsetSum _ fun j _ => hi j i,Finset.sum_eq_single i]
  · exact hb _
  · exact fun j _ hj => ho j i hj
  · simp

lemma good_index {N : ℕ} (hN : 0 < N) (G : Fin N → Ω → ℝ) {C ε : ℝ}
    (hf : ∀ i, Integrable (G i) μ)
    (hi : ∀ i j, Integrable (fun ω => G i ω * G j ω) μ)
    (ho : ∀ i j, i ≠ j → (∫ ω, G i ω * G j ω ∂μ) = 0)
    (hb : ∀ i, (∫ ω, G i ω * G i ω ∂μ) ≤ C) (hε : 0 < ε) (hc : C ≤ N * ε^2)
    {A : Set Ω} (ha : MeasurableSet A) :
    ∃ i, (∫ ω in A, G i ω ∂μ) ≤ ε := by
  let S := fun ω => ∑ i, G i ω
  have hs : Integrable S μ := integrable_finsetSum _ fun i _ => hf i
  obtain ⟨hi',hu⟩ := orth_sq G hi ho hb
  let R := (N:ℝ)*ε
  have hR : 0 < R := by unfold R;positivity
  have hh : (∫ ω in A, S ω ∂μ) ≤ R := by
    have h := integral_mono ((hs.indicator ha).const_mul (2*R))
      (hi'.add (integrable_const (R^2))) (fun ω => by
        change 2*R * A.indicator S ω ≤ S ω ^ 2 + R^2
        by_cases he : ω ∈ A
        · rw [indicator_of_mem he];nlinarith [sq_nonneg (S ω-R)]
        rw [indicator_of_notMem he];nlinarith [sq_nonneg (S ω)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul,integral_indicator ha,integral_add hi' (integrable_const _),
      integral_const,probReal_univ,one_smul] at h
    have hu' : (∫ ω, S ω ^ 2 ∂μ) ≤ R^2 := hu.trans ((mul_le_mul_of_nonneg_left hc
      (Nat.cast_nonneg _)).trans_eq (by unfold R;ring))
    apply le_of_mul_le_mul_left _ hR
    unfold S at hu' h ⊢
    linarith
  by_contra! hn
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  unfold S R at hh
  rw [integral_finsetSum _ (fun i _ => (hf i).integrableOn)] at hh
  exact hh.not_gt (by simpa using Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty (fun i _ => hn i))

end Entropy
