import RoughLogSVContinuity.Resolvent.GeneralEquation
import RoughLogSVContinuity.Resolvent.FiniteShare

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {S₀ : ℝ}

/-- (4)–(7). Terminal densities are specified, the same volatility is used
under all three measures. The equality of price expectations is a premise
only in this reductio step. -/
theorem double_tilt (p : G) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Solution p hB S₀ v S) (he : (∫ ω, S (horizon p) ω ∂μ) = S₀)
    (M : ℝ) :
    let P := shareLaw μ S S₀ (horizon p)
    let Y := hatB (par p) B v
    let Q := tiltLaw P Y M (horizon p)
    let hv := hx.vol
    (∃ (_ : IsProbabilityMeasure P) (hY : IsFilteredPreBrownian Y ℱ P),
      P ≪ μ ∧ μ ≪ P ∧ Martingale (ratio S S₀ (horizon p)) ℱ μ ∧
      IsDensityProcess ℱ μ P (ratio S S₀ (horizon p)) ∧ afterTilt p 0 hY hv) ∧
    (∃ (_ : IsProbabilityMeasure Q) (hU : IsFilteredPreBrownian (shifted (par p) B M v) ℱ Q),
      Q ≪ P ∧ P ≪ Q ∧ Q ≪ μ ∧ μ ≪ Q ∧ afterTilt p M hU hv) := by
  obtain ⟨hP,ha,hb,hm,hd,hY⟩ := (share_finite (par p) hw hz h₀ h hx.vol hx.stock hx.price).2.2.2 he
  have hy : shifted (par p) B 0 v = hatB (par p) B v := by
    funext t ω
    simp [shifted,tiltPath,hatB]
  have ht : IsFilteredPreBrownian (shifted (par p) B 0 v) ℱ
      (shareLaw μ S S₀ (horizon p)) := hy.symm ▸ (show IsFilteredPreBrownian
        (hatB (par p) B v) ℱ (shareLaw μ S S₀ (horizon p)) from hY)
  have h5 := transport_general p 0 hw hx.vol hx.eqn ha ht
  have hp' : IsProbabilityMeasure (shareLaw μ S S₀ (horizon p)) := hP
  have hs : ∃ hY : IsFilteredPreBrownian (hatB (par p) B v) ℱ
      (shareLaw μ S S₀ (horizon p)), afterTilt p 0 hY hx.vol := by
    rw [← hy]
    exact ⟨ht,h5⟩
  obtain ⟨_,hs⟩ := hs
  obtain ⟨hQ,hc,hd',hU⟩ := second hY M (horizon p)
  exact ⟨⟨hP,hY,ha,hb,hm,hd,hs⟩,⟨hQ,hU,hc,hd',hc.trans ha,hb.trans hd',
    transport_general p M hw hx.vol hx.eqn (hc.trans ha) hU⟩⟩

end General
