import RoughLogSVContinuity.Entropy.FixedRaw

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

lemma cb (p : Model) (a : Kernel k) (m : ℕ) :
    RegularSV.b (fixed p a m) = RegularSV.b (fixed p a 0) := by
  funext s x u
  simp only [fixed,RegularSV.b,RegularSV.drift,RegularSV.normC]
lemma ca (p : Model) (a : Kernel k) (m : ℕ) :
    RegularSV.a (fixed p a m) = RegularSV.a (fixed p a 0) := by
  funext s x u j
  simp only [fixed,RegularSV.a,RegularSV.amp,RegularSV.normC]
omit mΩ in
lemma cg (p : Model) (a : Kernel k) (m : ℕ) :
    RegularSV.forcing (Ω := Ω) (fixed p a m) = RegularSV.forcing (fixed p a 0) := by
  funext s x u
  simp only [fixed,RegularSV.forcing]

end Entropy
