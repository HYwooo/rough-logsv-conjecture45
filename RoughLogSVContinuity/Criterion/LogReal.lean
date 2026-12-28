import RoughLogSVContinuity.Criterion.RoughLog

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

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

def LogReal (k : ℝ → ℝ) :=
  Tendsto (fun h : ℝ => (∫ s in Ioc 0 h, k s ^ 2) * Real.log (1/h)) (𝓝[>] 0) (𝓝 0)

lemma log_real_iff (hk : LocSq k) : LogReal k ↔ LogEnergy k := by
  have he (h : ℝ≥0) (hh : 0 < h) : E k h = ∫ s in Ioc 0 (h:ℝ), k s ^ 2 := by
    have hp := General.time_real h
    have hi := (hk h (NNReal.coe_pos.mpr hh)).integrable_sq.mono_measure
      (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
    have hl := integral_map (f := fun u => k u ^ 2) hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    rw [hp.map_eq] at hl
    exact hl.symm
  constructor
  · intro h
    have ht : Tendsto (fun s : ℝ≥0 => (s:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (NNReal.continuous_coe.continuousAt (x := 0)).continuousWithinAt
          (s := Ioi 0) |>.tendsto
      exact (show ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).mono
        fun _ hs => NNReal.coe_pos.mpr hs
    refine (Filter.Tendsto.comp h ht).congr' ?_
    filter_upwards [show ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin] with s hs
    simp [he s hs]
  intro h
  have ht : Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous Real.toNNReal by fun_prop).continuousAt (x := 0)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
    exact (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).mono
      fun _ hs => Real.toNNReal_pos.mpr hs
  refine (Filter.Tendsto.comp h ht).congr' ?_
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin] with s hs
  simp [he _ (Real.toNNReal_pos.mpr hs),Real.coe_toNNReal _ hs.le]

theorem log_real_necessary {hk : LocSq k} (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hex : HasVol p hk hB) : LogReal k :=
  (log_real_iff hk).mpr (log_necessary hc hn hw h0 hex)

end Criterion
