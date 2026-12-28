import RoughLogSVContinuity.Criterion.Charge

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

/-- Intrinsic, deterministic, and independent of the model parameters. -/
def LogEnergy (k : ℝ → ℝ) :=
  Tendsto (fun h : ℝ≥0 => E k h * Real.log (1/(h:ℝ))) (𝓝[>] 0) (𝓝 0)

theorem log_necessary {hk : LocSq k} (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hex : HasVol p hk hB) : LogEnergy k := by
  obtain ⟨v,hv,he⟩ := hex
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨r,hr,hr',hr''⟩ := scale_choice p hε
  obtain ⟨C,hC⟩ := charge hk hc hn hw h0 hv he hr hr'
  have hm := mult_pos p hr
  have hlim := (((energy_zero hk).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul
    (mult p r)).mul_const C
  rw [mul_zero,zero_mul] at hlim
  have ht : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)
  filter_upwards [hC,ht,show ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin,
    hlim.eventually_lt_const (mul_pos hm (half_pos hε))] with h hh h1 hp h2
  have hle : (h:ℝ) ≤ 1 := by exact_mod_cast h1.le
  have hl := Real.log_nonneg ((one_le_div (NNReal.coe_pos.mpr hp)).mpr hle)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (energy_pos k h) hl)]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [hh,hr'',h2]

theorem no_grid_of_log_failure (hk : LocSq k) (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (h : ¬ LogEnergy k) (p : Model) : ¬ GridCondition p k hB :=
  fun hh => h (log_necessary hc hn hw h0 ((continuous_iff_grid hc hn hk hB hw h0 p).mpr hh))

end Criterion
