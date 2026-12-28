import RoughLogSVContinuity.Criterion.NonPower
import RoughLogSVContinuity.Criterion.LogReal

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

/-- Complete chain with the exact criterion in the middle. -/
theorem classification (h : LocSq k) (hc : CM k) (hn : Nonzero k)
    (p : Model) (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    ((∃ H, 0 < H ∧ H ≤ 1/2 ∧ NearZero k H) → HasVol p h hB) ∧
    (HasVol p h hB ↔ GridCondition p k hB) ∧
    (WellPosed k p hB S₀ ↔ GridCondition p k hB) ∧
    (HasVol p h hB → LogReal k) := by
  refine ⟨?_,continuous_iff_grid hc hn h hB hw h0 p,all_iff_grid hc hn h hB hw hz h0 hs p,
    log_real_necessary hc hn hw h0⟩
  rintro ⟨H,hH,hH',hg⟩
  exact (well_iff hc hn hw hz h0 hs).mp
    (from_power p h hc hn hH hH' hg hB hw hz h0 hs)

def OutsidePowers (k : ℝ → ℝ) :=
  CM k ∧ Nonzero k ∧ LocSq k ∧ (∀ H : ℝ, 0 < H → ¬ NearZero k H)

lemma rough_outside : OutsidePowers Barrier.rough := by
  obtain ⟨h,hc,hn⟩ := Barrier.admissible
  refine ⟨hc,hn,h,fun H hp hb => ?_⟩
  obtain ⟨C,hC⟩ := hb
  refine RegularSV.no_power (H := min H (1/2)) (by positivity) (min_le_right _ _) ⟨C,?_⟩
  intro t ht ht'
  exact (hC _ ht ht').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht' (sub_le_sub_right (min_le_left _ _) _)) C.2)

/-- The two outcomes occur on the same basis for the same initial data and noises. -/
theorem separation (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    (∃ a : ℕ → ℝ, Small a ∧ OutsidePowers (mixK a) ∧ LogReal (mixK a) ∧
        GridCondition Barrier.params (mixK a) hB ∧ WellPosed (mixK a) Barrier.params hB 1) ∧
    (OutsidePowers Barrier.rough ∧ ¬ LogReal Barrier.rough ∧
      ∀ p, ¬ HasVol p Barrier.admissible.1 hB) := by
  obtain ⟨a,ha,hc,hn,h,hp,hw'⟩ := power_not_necessary hB hw hz h0
  have he := (well_iff (h := h) hc hn hw hz h0 one_pos).mp hw'
  exact ⟨⟨a,ha,⟨hc,hn,h,hp⟩,log_real_necessary hc hn hw h0 he,
    (continuous_iff_grid hc hn h hB hw h0 _).mp he,hw'⟩,rough_outside,
    (log_real_iff Barrier.admissible.1).not.mpr rough_log_fails,no_rough hB hw h0⟩

/-- The hypotheses on the stochastic basis are jointly inhabited. -/
theorem witness :
    ∃ (Ω' : Type) (m : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (F : Filtration ℝ≥0 m) (W : Fin 2 → Proc Ω') (hW : IsBrownianFamily W F Q),
      (∀ j ω, Continuous fun t => W j t ω) ∧ (∀ j ω, W j 0 ω = 0) ∧
      nullsAlg m Q ≤ F 0 ∧
      (∃ k, OutsidePowers k ∧ WellPosed k Barrier.params hW 1) ∧
      (∀ p, ¬ HasVol p Barrier.admissible.1 hW) := by
  obtain ⟨_,Ω',m,Q,hQ,F,W,hW,hw,hz,h0,_⟩ := Barrier.counterexample
  obtain ⟨⟨a,_,ho,_,_,hx⟩,_,_,hn⟩ := separation hW hw hz h0
  exact ⟨Ω',m,Q,hQ,F,W,hW,hw,hz,h0,⟨mixK a,ho,hx⟩,hn⟩

end Criterion
