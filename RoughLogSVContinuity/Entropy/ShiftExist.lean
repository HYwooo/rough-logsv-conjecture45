import RoughLogSVContinuity.Entropy.FixedData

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
lemma solvable (p : Model) (a : Kernel k) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (m : ℕ) :
    ∃ X : Vol Ω, Sol (fixed p a 0) k hB m X := by
  obtain ⟨X,S,hx⟩ := RegularSV.global_exists (fixed p a m) hB hw h0 1

  have hp := RegularSV.global_sign (c := fixed p a m) hw h0 (show (0:ℝ) < 1 by norm_num) hx
  refine ⟨X,a,?_,hp.mono (fun ω h t => (h t).1)⟩
  intro T
  have ht := (hx.2 T).1
  unfold RegularSV.VEq at ht
  rw [cb p a m,ca p a m,cg p a m] at ht
  exact ht

end Entropy
