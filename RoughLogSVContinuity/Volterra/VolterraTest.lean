import RoughLogSVContinuity.Volterra.UniquenessGeneral

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Barrier
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open General Kernels

/-- One actual Brownian model, one explicit completely monotone kernel.
On every positive horizon even the signed continuous volatility equation fails. -/
theorem counterexample :
    (LocSq rough ∧ CM rough ∧ Nonzero rough) ∧
    ∃ (Ω' : Type) (m : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (F : Filtration ℝ≥0 m) (W : Fin 2 → Proc Ω') (hW : IsBrownianFamily W F Q),
      (∀ j ω, Continuous fun t => W j t ω) ∧ (∀ j ω, W j 0 ω = 0) ∧
      nullsAlg m Q ≤ F 0 ∧
      (∀ hK : LocSq rough, ∀ v S, ¬ GlobalSolution params hK hW 1 v S) ∧
      ∀ U : ℝ, 0 < U →
        ∃ g : General.G, g.K = rough ∧ g.T = U ∧ g.σ₀ = 1 ∧ g.θ = 1 ∧
          g.κ₁ = 0 ∧ g.κ₂ = 0 ∧ g.β = 1 ∧ g.ε = 0 ∧ IsFiniteMeasure g.L ∧
          (∀ v (hv : Nice F v), ¬ volatilityEq g hW hv) ∧
          (∀ v S, ¬ General.Solution g hW 1 v S) := by
  obtain ⟨Ω',m,Q,hQ,F,W,hW,hw,hz⟩ := RoughLogSVStochastic.exists_two_brownian_family
  have h0 : nullsAlg m Q ≤ (ItoLocalMartingale.nullAugmentation F Q) 0 := le_sup_right
  refine ⟨admissible,Ω',m,Q,hQ,_,W,hW.nullAugmentation,hw,hz,h0,fun hK _ _ =>
    no_complete hw h0 hK,?_⟩
  intro U hU
  obtain ⟨g,hg,ht,hσ,hθ,h1,h2,hb,hε,hL⟩ := problems U hU
  exact ⟨g,hg,ht,hσ,hθ,h1,h2,hb,hε,hL,
    fun _ hv => no_vol hw h0 hg hσ h1 h2 hb hε hv,
    fun _ _ => no_general hw h0 hg hσ h1 h2 hb hε⟩

end Barrier
