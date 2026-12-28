import RoughLogSVContinuity.Criterion.LinDelta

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

open General
open ChangeSign (d)
variable {K J : ℝ≥0 → ℝ} {α γ p : ℝ}

def Bad (T : ℝ≥0) (r : ℝ) (X Y : Proc Ω) : Set Ω :=
  {ω | ∃ t ≤ T, r < dist (X t ω) (Y t ω)}

theorem stable (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hj : IsVolterraKernel J α) (T : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q a : ℝ} {hl : IsVolterraKernel (fun z => K z + a * J z) q},
    0 < a → a ≤ δ → ∀ (X : Sol hB hk) (Y : Sol hB hl),
    μ (Bad T r X.x Y.x) ≤ ENNReal.ofReal r := by
  obtain ⟨p,M,hp,hM,hm⟩ := uniform_delta hB hw hk hj T
  let R := (M / ENNReal.ofReal r).toReal + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hE : 1 ≤ ENNReal.ofReal R := ENNReal.one_le_ofReal.mpr hR
  have hE0 := (zero_lt_one.trans_le hE).ne'
  have hr0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hmr : M ≤ ENNReal.ofReal r * ENNReal.ofReal R := by
    rw [mul_comm,← ENNReal.div_le_iff hr0 ENNReal.ofReal_ne_top,
      ENNReal.le_ofReal_iff_toReal_le (ENNReal.div_ne_top hM hr0) hR0.le]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨min 1 (r/R),by positivity,?_⟩
  intro q a hl ha hb X Y
  have hv := dn a X.nice Y.nice
  have hf : Measurable (peak p T (delta a X.x Y.x)) :=
    pk_meas fun t => ((hv.ad t).mono (ℱ.le _)).measurable
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hf.aemeasurable hE0
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hE0 ENNReal.ofReal_ne_top).mpr
      ((hm ha (hb.trans (min_le_left _ _)) X Y).trans hmr)))
  rintro ω ⟨t,ht,h⟩
  have hr' := (le_div_iff₀ hR0).mp (hb.trans (min_le_right _ _))
  have hd : ENNReal.ofReal R ≤ ‖delta a X.x Y.x t ω‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs,delta,abs_mul,abs_inv,abs_of_pos ha,← Real.dist_eq,dist_comm]
    exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ ha).mpr (hr'.trans h.le))
  exact (show ENNReal.ofReal R ≤ ENNReal.ofReal R ^ p from by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le hE (one_le_two.trans hp)).trans
      ((ENNReal.rpow_le_rpow hd (zero_le_two.trans hp)).trans (peak_ge (hv.cont ω) p ht))

end Criterion
