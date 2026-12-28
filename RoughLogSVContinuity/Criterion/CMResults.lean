import RoughLogSVContinuity.Criterion.CMCriterion
import RoughLogSVContinuity.Criterion.PowerGap

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open RegularSV
variable {k : ℝ → ℝ}

/-- In particular, there is no higher integrability to exploit at the origin. -/
theorem no_higher (h : OutsidePowers k) (q : ℝ) (hq : 2 < q) :
    ¬ IntegrableOn (fun t => |k t| ^ q) (Ioc (0:ℝ) 1) := by
  intro hi
  obtain ⟨H,hH,_,hb⟩ := (near_iff_above_two h.1 h.2.1).mpr ⟨q,hq,hi⟩
  exact h.2.2.2 H hH hb

theorem beyond_Lp (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ a : ℕ → ℝ, Small a ∧ OutsidePowers (mixK a) ∧
      (∀ q : ℝ, 2 < q → ¬ IntegrableOn (fun t => |mixK a t| ^ q) (Ioc (0:ℝ) 1)) ∧
      LogReal (mixK a) ∧ WellPosed (mixK a) Barrier.params hB 1 := by
  obtain ⟨⟨a,ha,ho,hl,_,hx⟩,_⟩ := separation hB hw hz h0
  exact ⟨a,ha,ho,no_higher ho,hl,hx⟩

end Criterion
