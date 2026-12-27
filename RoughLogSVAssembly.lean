import RoughLogSVConjecture45
import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
import MathFinLib.Probability.Martingales.DriftPath

/-!
# Assembly helpers for the concrete stochastic model of Conjecture 4.5

This module contains the horizon and measure-conversion bridge between the Layer 1
real-parameter model `ModelParams` (with `p.T : ℝ`) and the MathFinLib stochastic
layer (with horizon `T : ℝ≥0` and `timeMeasure`).
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace RoughLogSVAssembly

open RoughLogSVConjecture45

open MathFinLib.ItoIntegralL2
  (timeMeasure setIntegral_timeMeasure_Ioc_eq_intervalIntegral timeMeasure_Ioc_eq_interval)
open MathFinLib.AdaptedDrift (driftPath)

/-- The MathFinLib `ℝ≥0` horizon associated to `p.T : ℝ`. -/
def horizon (p : ModelParams) : ℝ≥0 := Real.toNNReal p.T

@[simp]
lemma horizon_coe (p : ModelParams) : (horizon p : ℝ) = p.T :=
  Real.coe_toNNReal p.T (le_of_lt p.hT_pos)

lemma horizon_pos (p : ModelParams) : 0 < horizon p :=
  Real.toNNReal_pos.mpr p.hT_pos

lemma horizon_ne_zero (p : ModelParams) : horizon p ≠ 0 :=
  ne_of_gt (horizon_pos p)

/-- Conversion of a `W₂` integral from `timeMeasure` on `Ioc 0 (horizon p)` to a
real interval integral on `(0)..p.T`. -/
lemma W₂_timeMeasure_eq (p : ModelParams) :
    (∫ s in Ioc (0 : ℝ≥0) (horizon p), p.W₂ (s : ℝ) ∂timeMeasure)
      = ∫ s in (0 : ℝ)..p.T, p.W₂ s := by
  simpa [horizon_coe] using
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := (0 : ℝ≥0)) (b := horizon p)
      (zero_le) (fun x : ℝ => p.W₂ x)

/-- The constant term `σ₀ ∫₀ᵀ W₂` is Layer 1's `leadingTerm`. -/
lemma leadingTerm_timeMeasure_eq (p : ModelParams) :
    p.σ₀ * (∫ s in Ioc (0 : ℝ≥0) (horizon p), p.W₂ (s : ℝ) ∂timeMeasure)
      = p.leadingTerm := by
  rw [W₂_timeMeasure_eq]
  exact constant_test_weight_integral_eq p

/-- The closed form of `W₂` on the `ℝ≥0` time axis. -/
lemma W₂_nn_eq (p : ModelParams) {s : ℝ≥0} (hs : s ≤ horizon p) :
    p.W₂ (s : ℝ) = 2 * (p.T - (s : ℝ)) ^ (2 - p.α) / Real.Gamma (3 - p.α) := by
  apply resolvent_test_weight_eq p
  rw [← horizon_coe]
  exact NNReal.coe_le_coe.2 hs

/-- Real-time extension of a `ℝ≥0`-indexed volatility path for Layer 1. -/
def σR {Ω : Type*} (σ : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ → ℝ :=
  fun x => σ (Real.toNNReal x) ω

lemma σR_continuousOn {Ω : Type*} (p : ModelParams) (σ : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hcont : Continuous fun t : ℝ≥0 => σ t ω) :
    ContinuousOn (σR σ ω) (Icc 0 p.T) := by
  have hcomp : Continuous (σR σ ω) :=
    (hcont.comp continuous_real_toNNReal)
  exact hcomp.continuousOn

lemma σR_nonneg {Ω : Type*} (p : ModelParams) (σ : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hnonneg : ∀ t : ℝ≥0, 0 ≤ σ t ω) :
    ∀ x ∈ Icc (0 : ℝ) p.T, 0 ≤ σR σ ω x := by
  intro x _
  exact hnonneg (Real.toNNReal x)

end RoughLogSVAssembly
