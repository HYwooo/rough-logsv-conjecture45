import RoughLogSVContinuity.Entropy.FixedRaw
import RoughLogSVContinuity.Entropy.ShiftLimit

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
variable {α : Kernel k} {φ : ℕ → ℕ} {U : ℝ}

lemma Sol.channel (z : Sol (fixed p α 0) k hB m X) (t : ℝ≥0) (r : ℝ) :
    PathwiseSquareIntegrable ℱ t (fun s ω => lagM' k m t s * (r * coord X s ω)) :=
  General.sq_times (lag_meas (sm_cm α.cm m) t) (z.ls le_rfl) (nc r z.nice)

lemma Sol.components (z : Sol (fixed p α 0) k hB m X)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, coord X t ω - p.σ₀ =
      (∫ s, lagM' k m t s * dd p (coord X s ω) ∂timeMeasureT t) +
      (localItoMod (hB.filtered 0) (z.channel t p.β) t ω +
       localItoMod (hB.filtered 1) (z.channel t p.ε) t ω) := by
  have hx := z.eq t
  have hβ := localItoMod_congr (hB.filtered 0) (hw 0) (hx.diffusion t le_rfl () 0)
    (z.channel t p.β) (ae_of_all _ fun ω => ae_of_all _ fun s => by
      simp [convCoeff,RegularSV.a,RegularSV.normC,fixed,RegularSV.amp,lagM',lagAt,coord,mul_comm])
  have hε := localItoMod_congr (hB.filtered 1) (hw 1) (hx.diffusion t le_rfl () 1)
    (z.channel t p.ε) (ae_of_all _ fun ω => ae_of_all _ fun s => by
      simp [convCoeff,RegularSV.a,RegularSV.normC,fixed,RegularSV.amp,lagM',lagAt,coord,mul_comm])
  have hd (ω : Ω) : (∫ s in Ioc 0 t, convCoeff (onAxis (smooth k m)) (RegularSV.b (fixed p α 0))
      t s (X s ω) () ∂timeMeasure) = ∫ s, lagM' k m t s * dd p (coord X s ω) ∂timeMeasureT t := by
    simp [convCoeff,RegularSV.b,RegularSV.normC,RegularSV.drift,dd,lagM',lagAt,coord,fixed,timeMeasureT]
  filter_upwards [hx.equation t le_rfl,hβ,hε] with ω hv h1 h2
  specialize hv ()
  rw [Fin.sum_univ_two] at hv
  rw [← hd ω,sub_eq_iff_eq_add',← add_assoc,h1 t le_rfl,h2 t le_rfl]
  exact hv

end Entropy
