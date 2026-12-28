import RoughLogSVContinuity.Entropy.TakeLimit
import RoughLogSVContinuity.Entropy.SolveLimit
import RoughLogSVContinuity.Entropy.Counterexample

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

/-- The purely analytic condition uses only Lebesgue integrals on the real axis.
Local square integrability is included explicitly since a totalized integral in
Lean is zero for non-integrable functions. -/
def Analytic (k : ℝ → ℝ) : Prop :=
  LocSq k ∧ Summable (fun n : ℕ => (2:ℝ)^n *
    Real.sqrt (∫ s in Ioc 0 ((2:ℝ)^(32*4^n : ℕ))⁻¹, k s ^ 2))

lemma radius_real (n : ℕ) : (rad n:ℝ) = ((2:ℝ)^(32*4^n : ℕ))⁻¹ := by
  simp [rad,M,L]

theorem test_real (hk : LocSq k) : Test k ↔ Analytic k := by
  have he (n : ℕ) : weight k n =
      (2:ℝ)^n * Real.sqrt (∫ s in Ioc 0 ((2:ℝ)^(32*4^n : ℕ))⁻¹, k s ^ 2) := by
    have hp := General.time_real (rad n)
    have hi := (hk _ (NNReal.coe_pos.mpr (rp n))).integrable_sq.mono_measure
      (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
    have h := integral_map (f := fun u => k u ^ 2) hp.measurable.aemeasurable
      (by rw [hp.map_eq];exact hi.aestronglyMeasurable)
    rw [hp.map_eq,radius_real] at h
    rw [weight,price,E,← h]
  rw [Test,Analytic,funext he,and_iff_right hk]

theorem sufficient (hc : CM k) (hn : Nonzero k) (hk : LocSq k) (hs : Test k)
    (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    HasVol p hk hB := by
  obtain ⟨φ,Z,v,hφ,hz,hv,he⟩ := take_limit ⟨hk,hc,hn⟩ hs p hB hw h0
  exact ⟨v,hv,solves hφ hw hz hv he⟩

theorem exact_volatility (hc : CM k) (hn : Nonzero k)
    (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    (∃ hk : LocSq k, HasVol p hk hB) ↔ Analytic k := by
  constructor
  · rintro ⟨hk,hx⟩
    exact (test_real hk).mp ((test_iff hk).mpr (bands_necessary hc hn hw h0 hx))
  exact fun h => ⟨h.1,sufficient hc hn h.1 ((test_real h.1).mpr h) p hB hw h0⟩

theorem exact_equation_one (hc : CM k) (hn : Nonzero k)
    (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hp : 0 < S₀) :
    WellPosed k p hB S₀ ↔ Analytic k := by
  rw [← exact_volatility hc hn p hB hw h0]
  constructor
  · intro h
    exact ⟨h.choose,(well_iff hc hn hw hz h0 hp).mp h⟩
  rintro ⟨hk,h⟩
  exact (well_iff hc hn hw hz h0 hp).mpr h

end Entropy
