import RoughLogSVContinuity.Entropy.LagBound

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

variable {P Q H : Ω → Prop}
def Safe (μ : Measure Ω) (P : Ω → Prop) (r : ℝ) : Prop := μ.real {ω | ¬ P ω} ≤ r

lemma real_mono_ae {A C : Set Ω} (h : A ≤ᵐ[μ] C) : μ.real A ≤ μ.real C :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma Safe.mono (hp : Safe μ P r) (he : ∀ᵐ ω ∂μ, P ω → Q ω) : Safe μ Q r :=
  le_trans (real_mono_ae (he.mono fun _ h => mt h)) hp
lemma Safe.imp (hp : Safe μ P r) (he : ∀ ω, P ω → Q ω) : Safe μ Q r :=
  hp.mono (ae_of_all _ he)
omit [IsProbabilityMeasure μ] in
lemma Safe.relax (hp : Safe μ P r) (hr : r ≤ R) : Safe μ P R := le_trans hp hr

lemma Safe.and (hp : Safe μ P r) (hq : Safe μ Q R) : Safe μ (fun ω => P ω ∧ Q ω) (r+R) := by
  refine le_trans (measureReal_mono (μ := μ) (s₂ := {ω | ¬P ω} ∪ {ω | ¬Q ω}) ?_ (measure_ne_top μ _)) ?_
  · intro ω h; simp only [mem_union,mem_ofPred_eq];exact not_and_or.mp h
  exact (measureReal_union_le _ _).trans (add_le_add hp hq)

lemma finite_safe {ι : Type*} (I : Finset ι) {P : ι → Ω → Prop}
    (he : ∀ i ∈ I, Safe μ (P i) r) :
    Safe μ (fun ω => ∀ i ∈ I, P i ω) (I.card*r) := by
  refine le_trans (measureReal_mono (μ := μ) (s₂ := ⋃ i ∈ I, {ω | ¬P i ω}) ?_ (measure_ne_top μ _)) ?_
  · intro ω h;simp only [mem_iUnion,mem_ofPred_eq];simpa using h
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
  simp

lemma count_safe {P : ℕ → Ω → Prop} {c : ℕ → ℝ} (hs : Summable c)
    (he : ∀ i, Safe μ (P i) (c i)) :
    Safe μ (fun ω => ∀ i, P i ω) (∑' i, c i) := by
  have hp (i) : 0 ≤ c i := measureReal_nonneg.trans (he i)
  have h : μ (⋃ i, {ω | ¬P i ω}) ≤ ENNReal.ofReal (∑' i, c i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hp hs]
    refine (measure_iUnion_le _).trans (tsum_le_tsum (f := fun i => μ {ω | ¬P i ω}) (g := fun i => ENNReal.ofReal (c i)) (fun i => ?_))
    change μ {ω | ¬P i ω} ≤ ENNReal.ofReal (c i)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | ¬P i ω})]
    exact ENNReal.ofReal_le_ofReal (he i)
  refine le_trans (measureReal_mono (μ := μ) (s₂ := ⋃ i, {ω | ¬P i ω}) ?_ (measure_ne_top μ _)) ?_
  · intro ω h';simp only [mem_iUnion,mem_ofPred_eq];simpa using h'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hp))

end Entropy
