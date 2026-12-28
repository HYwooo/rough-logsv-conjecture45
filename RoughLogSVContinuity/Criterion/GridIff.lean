import RoughLogSVContinuity.Criterion.GridTest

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
variable {k : ℝ → ℝ} {F : ℕ → Proc Ω} {ω : Ω} {U : ℝ} {d : ℝ → ℝ} {p : Model}

theorem continuous_iff_grid (hc : CM k) (hn : Nonzero k) (h : LocSq k)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (p : Model) :
    HasVol p h hB ↔ GridCondition p k hB := by
  constructor
  · rintro ⟨v,hv,he⟩
    have hl := ae_of_all μ (fun ω => tab_tracks (hv.cont ω))
    exact ⟨tab v,tab_ad hv,hl.mono (fun ω hh => coherent_of_tracks (hv.cont ω) hh),
      (grid_iff_eq hc hn h hw (tab_ad hv) hv hl).mpr he⟩
  rintro ⟨A,ha,hc',hr⟩
  obtain ⟨v,hv,he⟩ := limit_nice h0 ha (hc'.mono fun _ hh => fits_of_coherent hh)
  exact ⟨v,hv,(grid_iff_eq hc hn h hw ha hv he).mp hr⟩

theorem all_iff_grid (hc : CM k) (hn : Nonzero k) (h : LocSq k)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) (p : Model) :
    WellPosed k p hB S₀ ↔ GridCondition p k hB :=
  (well_iff hc hn hw hz h0 hs).trans (continuous_iff_grid hc hn h hB hw h0 p)

end Criterion
