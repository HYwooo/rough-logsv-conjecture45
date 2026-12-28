import RoughLogSV.Model
import RoughLogSV.Step2
import RoughLogSV.ItoShift

/-!
# The classical `H = 1/2` branch of Conjecture 4.5

When `p.H = 1 / 2`, the fractional kernel is identically `1` (`p.α = 1`).  The stochastic
Volterra equation is then an ordinary Itô equation, and the three inputs of
`RoughVolterraBridge` are available unconditionally:

* the local Itô drift shift for the share and constant-drift tilts is the `L²`/continuous
  integrand case (`RoughLogSVItoShift`);
* the stopped resolvent inversion is the `α = 1` inversion from `RoughLogSVStep2`.

This file constructs `classicalBridge` and deduces
`conjecture_4_5_classical`.
-/

noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVClassical

open RoughLogSVConjecture45 RoughLogSVStochastic RoughLogSVAssembly RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVItoShift
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

/-! ### Kernel and positivity facts at `H = 1 / 2` -/

lemma kernel_eq_one_of_H_eq_half (p : ModelParams) (hH : p.H = 1 / 2) :
    kernel p = fun _ : ℝ≥0 => (1 : ℝ) := by
  funext t
  unfold kernel
  have h0 : (1 : ℝ) / 2 - 1 / 2 = 0 := by norm_num
  have h1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  rw [hH, h0, h1, Real.rpow_zero, Real.Gamma_one, div_one]

lemma alpha_eq_one_of_H_eq_half (p : ModelParams) (hH : p.H = 1 / 2) :
    p.α = 1 := by
  unfold ModelParams.α
  rw [hH]
  norm_num

/-- The price density is integrable under the model measure, hence the model measure is
absolutely continuous with respect to the share measure. -/
lemma mu_absolutelyContinuous_shareMeasure {p : ModelParams} (M : RoughVolterraModel p) :
    M.μ ≪ M.shareMeasure := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  have hPriceInt : Integrable M.priceDensity M.μ := by
    have h := (M.price_expectation_le 1 (by norm_num)).1
    convert h using 1
    funext ω
    simp [RoughLogSVModel.RoughVolterraModel.S_T]
  have hPriceAEMeas : AEMeasurable (fun ω => ENNReal.ofReal (M.priceDensity ω)) M.μ :=
    hPriceInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hPriceNe : ∀ᵐ ω ∂M.μ, ENNReal.ofReal (M.priceDensity ω) ≠ 0 := by
    filter_upwards with ω
    simp only [ENNReal.ofReal_ne_zero_iff]
    exact Real.exp_pos _
  change M.μ ≪ M.μ.withDensity (fun ω => ENNReal.ofReal (M.priceDensity ω))
  exact withDensity_absolutelyContinuous' hPriceAEMeas hPriceNe

/-- The share measure is absolutely continuous with respect to the constant-drift tilt,
because the constant-drift density is strictly positive. -/
lemma integrableOn_sigma_model {p : ModelParams} (M : RoughVolterraModel p)
    (ω : M.Ω) :
    letI : MeasurableSpace M.Ω := M.mΩ
    IntegrableOn (fun s : ℝ≥0 => M.σ s ω) (Ioc 0 (horizon p)) timeMeasure := by
  letI : MeasurableSpace M.Ω := M.mΩ
  exact ((M.hσc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    (Ioc_subset_Icc_self : Ioc 0 (horizon p) ⊆ Icc 0 (horizon p))

lemma measurable_shareBrownian {p : ModelParams} (M : RoughVolterraModel p)
    (t : ℝ≥0) :
    letI : MeasurableSpace M.Ω := M.mΩ
    Measurable (shareBrownian p M.B M.σ t) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  have hbpred : IsStronglyPredictable M.ℱ M.σ := M.pathwiseSquareIntegrable.predictable
  have hσFV : IsFiniteVariationProcess M.ℱ
      (fun s ω => driftPath M.σ (min s (horizon p)) ω) :=
    isFiniteVariationProcess_driftPath_min (T := horizon p) hbpred
      (fun ω => integrableOn_sigma_model M ω)
  have hweighted : Measurable (fun ω : M.Ω => weightedDriver p M.B t ω) := by
    simp only [weightedDriver]
    have h0 : Measurable (fun ω : M.Ω => M.B 0 t ω) :=
      ((M.hB.adapted 0 t).mono (M.ℱ.le t)).measurable
    have h1 : Measurable (fun ω : M.Ω => M.B 1 t ω) :=
      ((M.hB.adapted 1 t).mono (M.ℱ.le t)).measurable
    have hc0 : Measurable fun _ : M.Ω => p.β / p.ϑ := measurable_const
    have hc1 : Measurable fun _ : M.Ω => p.ε / p.ϑ := measurable_const
    exact (hc0.mul h0).add (hc1.mul h1)
  have hdrift : Measurable (fun ω : M.Ω => driftPath M.σ (min t (horizon p)) ω) :=
    ((hσFV.adapted t).mono (M.ℱ.le t)).measurable
  have hfun : shareBrownian p M.B M.σ t =
      fun ω => weightedDriver p M.B t ω
        - (p.β / p.ϑ) * driftPath M.σ (min t (horizon p)) ω := by
    funext ω
    simp [shareBrownian, driftPath]
  rw [hfun]
  exact hweighted.sub (measurable_const.mul hdrift)

lemma shareMeasure_absolutelyContinuous_constTiltMeasure
    {p : ModelParams} (M : RoughVolterraModel p) (Mconst : ℝ) :
    M.shareMeasure ≪ constTiltMeasure p M Mconst := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  have hShareMeas : Measurable (shareBrownian p M.B M.σ (horizon p)) :=
    measurable_shareBrownian M (horizon p)
  have hConstMeas : Measurable (constTiltDensity p M.B M.σ Mconst) := by
    unfold constTiltDensity
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul hShareMeas).sub measurable_const)
  have hConstNe : ∀ᵐ ω ∂M.shareMeasure,
      ENNReal.ofReal (constTiltDensity p M.B M.σ Mconst ω) ≠ 0 := by
    filter_upwards with ω
    simp only [ENNReal.ofReal_ne_zero_iff, constTiltDensity]
    exact Real.exp_pos _
  change M.shareMeasure ≪ M.shareMeasure.withDensity
    (fun ω => ENNReal.ofReal (constTiltDensity p M.B M.σ Mconst ω))
  exact withDensity_absolutelyContinuous' hConstMeas.ennreal_ofReal.aemeasurable hConstNe

/-- The model measure is absolutely continuous with respect to the constant-drift tilt,
using the explicit positivity of both density factors. -/
lemma mu_absolutelyContinuous_constTiltMeasure
    {p : ModelParams} (M : RoughVolterraModel p) (Mconst : ℝ)
    (h_QhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst) :
    M.μ ≪ constTiltMeasure p M Mconst :=
  (mu_absolutelyContinuous_shareMeasure M).trans h_QhatQM

/-- `M.shareMeasure` and `M.constTiltMeasure` are complete for the model filtration whenever
the model filtration is complete for `M.μ`. -/
lemma complete_constTiltMeasure
    {p : ModelParams} (M : RoughVolterraModel p) (Mconst : ℝ)
    (hcomplete : M.ℱ.IsComplete M.μ)
    (hμQM : M.μ ≪ constTiltMeasure p M Mconst) :
    M.ℱ.IsComplete (constTiltMeasure p M Mconst) := by
  letI : M.ℱ.IsComplete M.μ := hcomplete
  exact Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQM

/-! ### Local boundedness of the classical integrands -/

/-- At `H = 1/2` the Volterra diffusion coefficient is `s ↦ ϑ * σ_s`, whose convolution
integrand is continuous adapted and hence locally bounded for every measure. -/
lemma isLocallyBounded_convCoeff_scalarVol_of_kernel_one
    {p : ModelParams} (M : RoughVolterraModel p) (hH : p.H = 1 / 2)
    (t : ℝ≥0) (i j : Unit) (P : @Measure M.Ω M.mΩ) :
    IsLocallyBounded M.ℱ P
      (Function.uncurry fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) i j) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  have hker : kernel p = fun _ : ℝ≥0 => (1 : ℝ) := kernel_eq_one_of_H_eq_half p hH
  have hfun : (fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
      (sigmaProcess M.σ s ω) i j) = fun s ω => p.ϑ * M.σ s ω := by
    funext s ω
    cases i
    cases j
    simp [convCoeff, scalarVolVec, sigmaProcess, hker]
  simp only [hfun]
  refine isLocallyBounded_of_continuous ?_ ?_
  · exact fun s => (M.hσad s).const_mul p.ϑ
  · exact fun ω => (M.hσc ω).const_mul p.ϑ

/-! ### Continuity of the tilted drivers -/

lemma continuous_weightedDriver {p : ModelParams} (M : RoughVolterraModel p)
    (ω : M.Ω) :
    letI : MeasurableSpace M.Ω := M.mΩ
    Continuous fun t : ℝ≥0 => weightedDriver p M.B t ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  simp only [weightedDriver]
  exact (continuous_const.mul (M.hBc 0 ω)).add (continuous_const.mul (M.hBc 1 ω))

lemma continuous_shareBrownian {p : ModelParams} (M : RoughVolterraModel p)
    (ω : M.Ω) :
    letI : MeasurableSpace M.Ω := M.mΩ
    Continuous fun t : ℝ≥0 => shareBrownian p M.B M.σ t ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  have hbpred : IsStronglyPredictable M.ℱ M.σ := M.pathwiseSquareIntegrable.predictable
  have hbint : ∀ ω, IntegrableOn (fun s => M.σ s ω)
      (Ioc 0 (horizon p)) timeMeasure := by
    intro ω'
    exact ((M.hσc ω').continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self : Ioc 0 (horizon p) ⊆ Icc 0 (horizon p))
  have hσFV : IsFiniteVariationProcess M.ℱ
      (fun s ω => driftPath M.σ (min s (horizon p)) ω) :=
    isFiniteVariationProcess_driftPath_min (T := horizon p) hbpred hbint
  have hweighted : Continuous fun s : ℝ≥0 => weightedDriver p M.B s ω :=
    continuous_weightedDriver M ω
  have hfun : (fun s => shareBrownian p M.B M.σ s ω) =
      fun s => weightedDriver p M.B s ω
        - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω := by
    funext s
    simp [shareBrownian, driftPath]
  rw [hfun]
  exact hweighted.sub (continuous_const.mul (hσFV.continuous ω))

lemma continuous_constBrownian {p : ModelParams} (M : RoughVolterraModel p)
    (Mconst : ℝ) (ω : M.Ω) :
    letI : MeasurableSpace M.Ω := M.mΩ
    Continuous fun t : ℝ≥0 => constBrownian p M.B M.σ Mconst t ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  have hfun : (fun t => constBrownian p M.B M.σ Mconst t ω) =
      fun t => shareBrownian p M.B M.σ t ω - Mconst * (min t (horizon p) : ℝ) := by
    funext t
    rfl
  rw [hfun]
  exact (continuous_shareBrownian M ω).sub
    (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

/-! ### Combined deterministic/random drift shift -/

lemma driftPath_combined_eq {p : ModelParams} (M : RoughVolterraModel p)
    (Mconst : ℝ) {t : ℝ≥0} (ht : t ≤ horizon p) (ω : M.Ω) :
    letI : MeasurableSpace M.Ω := M.mΩ
    driftPath (fun s (ω' : M.Ω) => (p.β / p.ϑ) * M.σ s ω' + Mconst) t ω =
      (p.β / p.ϑ) * driftPath M.σ t ω + Mconst * (t : ℝ) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  have hσt : IntegrableOn (fun s : ℝ≥0 => M.σ s ω) (Ioc 0 t) timeMeasure :=
    (integrableOn_sigma_model M ω).mono_set (Ioc_subset_Ioc_right ht)
  have h1 : IntegrableOn (fun s : ℝ≥0 => (p.β / p.ϑ) * M.σ s ω)
      (Ioc 0 t) timeMeasure := hσt.const_mul (p.β / p.ϑ)
  have hμt : timeMeasure (Ioc (0 : ℝ≥0) t) ≠ ∞ := by
    rw [timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : ℝ≥0 => Mconst) (Ioc 0 t) timeMeasure :=
    integrableOn_const hμt
  have hadd := driftPath_add_of_integrableOn
    (b := fun s (ω' : M.Ω) => (p.β / p.ϑ) * M.σ s ω')
    (c := fun _ _ => Mconst) h1 hc
  rw [hadd]
  have hscale : driftPath (fun s (ω' : M.Ω) => (p.β / p.ϑ) * M.σ s ω') t ω =
      (p.β / p.ϑ) * driftPath M.σ t ω := by
    rw [driftPath, driftPath, ← integral_const_mul]
  have hconst : driftPath (fun _ (ω' : M.Ω) => Mconst) t ω =
      Mconst * (t : ℝ) := by
    rw [driftPath_const, mul_comm]
  rw [hscale, hconst]

lemma constBrownian_eq_weighted_sub_driftPath {p : ModelParams}
    (M : RoughVolterraModel p) (Mconst : ℝ) :
    letI : MeasurableSpace M.Ω := M.mΩ
    (fun t ω => weightedDriver p M.B t ω
        - 1 * driftPath
          (fun s (ω' : M.Ω) => (p.β / p.ϑ) * M.σ s ω' + Mconst)
          (min t (horizon p)) ω) = constBrownian p M.B M.σ Mconst := by
  letI : MeasurableSpace M.Ω := M.mΩ
  funext t ω
  have hcomb := driftPath_combined_eq M Mconst (min_le_right t (horizon p)) ω
  rw [hcomb, one_mul]
  simp [constBrownian, shareBrownian, driftPath]
  ring

lemma isLocallyBounded_combined_rate {p : ModelParams} (M : RoughVolterraModel p)
    (Mconst : ℝ) (P : @Measure M.Ω M.mΩ) :
    IsLocallyBounded M.ℱ P (Function.uncurry
      fun s (ω : M.Ω) => (p.β / p.ϑ) * M.σ s ω + Mconst) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  refine isLocallyBounded_of_continuous ?_ ?_
  · intro s
    have h1 : StronglyMeasurable[M.ℱ s]
        (fun ω : M.Ω => (p.β / p.ϑ) * M.σ s ω) :=
      (M.hσad s).const_mul (p.β / p.ϑ)
    exact h1.add stronglyMeasurable_const
  · intro ω
    exact (continuous_const.mul (M.hσc ω)).add continuous_const

/-- The finite-variation integral arising from the combined share/constant drift path equals
the sum of `shareDelta` and `constDelta` at `H = 1/2`. -/
lemma classical_correction_eq {p : ModelParams} (M : RoughVolterraModel p)
    (hH : p.H = 1 / 2) (Mconst : ℝ) {t : ℝ≥0} (_ht : t ≤ horizon p) (i j : Unit)
    (ω : M.Ω) :
    - (1 * ∫ s in Ioc 0 t,
        (fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
          (sigmaProcess M.σ s ω) i j) s ω
        * (fun s ω => (p.β / p.ϑ) * M.σ s ω + Mconst) s ω ∂timeMeasure) =
      shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  have hker : kernel p = fun _ : ℝ≥0 => (1 : ℝ) := kernel_eq_one_of_H_eq_half p hH
  have hσ_cont : Continuous fun s : ℝ≥0 => M.σ s ω := M.hσc ω
  have hσ_int : IntegrableOn (fun s : ℝ≥0 => M.σ s ω) (Ioc 0 t) timeMeasure :=
    (hσ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hσ2_int : IntegrableOn (fun s : ℝ≥0 => (M.σ s ω) ^ 2) (Ioc 0 t) timeMeasure :=
    ((hσ_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  let extra : ℝ≥0 → ℝ := fun s =>
    p.β * (M.σ s ω) ^ 2 + Mconst * (p.ϑ * M.σ s ω)
  have hf_int : IntegrableOn (fun s : ℝ≥0 => p.β * (M.σ s ω) ^ 2)
      (Ioc 0 t) timeMeasure := hσ2_int.const_mul p.β
  have hg_int : IntegrableOn (fun s : ℝ≥0 => Mconst * (p.ϑ * M.σ s ω))
      (Ioc 0 t) timeMeasure := (hσ_int.const_mul p.ϑ).const_mul Mconst
  have hextra_int : IntegrableOn extra (Ioc 0 t) timeMeasure := hf_int.add hg_int
  have hprod : (∫ s in Ioc 0 t,
        (fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
          (sigmaProcess M.σ s ω) i j) s ω
        * (fun s ω => (p.β / p.ϑ) * M.σ s ω + Mconst) s ω ∂timeMeasure) =
      ∫ s in Ioc 0 t, extra s ∂timeMeasure := by
    apply integral_congr_ae
    filter_upwards with s
    cases i
    cases j
    simp only [convCoeff, scalarVolVec, sigmaProcess, hker, one_smul]
    have hϑ : p.ϑ ≠ 0 := ne_of_gt p.ϑ_pos
    field_simp [hϑ]
    ring
  have hshare : shareDelta p M.σ t i j ω =
      - ∫ s in Ioc 0 t, p.β * (M.σ s ω) ^ 2 ∂timeMeasure := by
    simp [shareDelta, hker]
  have hconst : constDelta p M.σ Mconst t i j ω =
      - ∫ s in Ioc 0 t, Mconst * (p.ϑ * M.σ s ω) ∂timeMeasure := by
    have h1 : constDelta p M.σ Mconst t i j ω =
        - Mconst * ∫ s in Ioc 0 t, p.ϑ * M.σ s ω ∂timeMeasure := by
      simp only [constDelta, hker, one_mul]
    have hR : (∫ s in Ioc 0 t, Mconst * (p.ϑ * M.σ s ω) ∂timeMeasure) =
        Mconst * ∫ s in Ioc 0 t, p.ϑ * M.σ s ω ∂timeMeasure := by
      rw [← integral_const_mul]
    rw [h1, hR]
    ring
  have hint_extra : (∫ s in Ioc 0 t, extra s ∂timeMeasure) =
      (∫ s in Ioc 0 t, p.β * (M.σ s ω) ^ 2 ∂timeMeasure) +
        ∫ s in Ioc 0 t, Mconst * (p.ϑ * M.σ s ω) ∂timeMeasure := by
    unfold extra
    exact integral_add hf_int hg_int
  rw [hprod, hint_extra, hshare, hconst]
  ring

/-- Algebraic cancellation of the combined share/constant drift correction in the classical
branch: the tilted drift plus `shareDelta + constDelta` equals the original drift. -/
lemma classical_drift_algebra {p : ModelParams} (M : RoughVolterraModel p)
    (hH : p.H = 1 / 2) (Mconst : ℝ) {t : ℝ≥0} (_ht : t ≤ horizon p) (ω : M.Ω) :
    letI : MeasurableSpace M.Ω := M.mΩ
    (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure)
      + (shareDelta p M.σ t () () ω + constDelta p M.σ Mconst t () () ω) =
      ∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  have hker : kernel p = fun _ : ℝ≥0 => (1 : ℝ) := kernel_eq_one_of_H_eq_half p hH
  have hσ_cont : Continuous fun s : ℝ≥0 => M.σ s ω := M.hσc ω
  have hσ_int : IntegrableOn (fun s : ℝ≥0 => M.σ s ω) (Ioc 0 t) timeMeasure :=
    (hσ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hσ2_int : IntegrableOn (fun s : ℝ≥0 => (M.σ s ω) ^ 2) (Ioc 0 t) timeMeasure :=
    ((hσ_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hf_int : IntegrableOn (fun s : ℝ≥0 => p.β * (M.σ s ω) ^ 2)
      (Ioc 0 t) timeMeasure := hσ2_int.const_mul p.β
  have hg_int : IntegrableOn (fun s : ℝ≥0 => p.ϑ * Mconst * M.σ s ω)
      (Ioc 0 t) timeMeasure := by
    change Integrable (fun s : ℝ≥0 => p.ϑ * Mconst * M.σ s ω)
      (timeMeasure.restrict (Ioc 0 t))
    have h := (hσ_int.const_mul p.ϑ).const_mul Mconst
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hb_int : IntegrableOn
      (fun s => convCoeff (kernel p) (driftVec p) t s (sigmaProcess M.σ s ω) ())
      (Ioc 0 t) timeMeasure :=
    integrableOn_driftVec p (t := t) ω (M.hSol.continuous ω)
  let extra : ℝ≥0 → ℝ := fun s => p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω
  have hextra_int : IntegrableOn extra (Ioc 0 t) timeMeasure :=
    hf_int.add hg_int
  have hpoint : ∀ s : ℝ≥0,
      convCoeff (kernel p) (driftTiltVec p Mconst) t s (sigmaProcess M.σ s ω) () =
        convCoeff (kernel p) (driftVec p) t s (sigmaProcess M.σ s ω) () + extra s := by
    intro s
    simp only [convCoeff, hker, one_smul, driftTiltVec, driftVec,
      sigmaProcess, driftTiltScalar, driftScalar]
    simp only [ModelParams.q, ModelParams.A_M, ModelParams.c₀, ModelParams.c₁]
    ring
  have hIntTilt : (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure) =
      (∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure) +
        ∫ s in Ioc 0 t, extra s ∂timeMeasure := by
    rw [show (fun s => convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) ()) =
      fun s => convCoeff (kernel p) (driftVec p) t s (sigmaProcess M.σ s ω) () + extra s by
        funext s; exact hpoint s]
    exact integral_add hb_int hextra_int
  have hshare : shareDelta p M.σ t () () ω =
      - ∫ s in Ioc 0 t, p.β * (M.σ s ω) ^ 2 ∂timeMeasure := by
    simp [shareDelta, hker]
  have hconst : constDelta p M.σ Mconst t () () ω =
      - ∫ s in Ioc 0 t, p.ϑ * Mconst * M.σ s ω ∂timeMeasure := by
    have h1 : constDelta p M.σ Mconst t () () ω =
        - Mconst * ∫ s in Ioc 0 t, p.ϑ * M.σ s ω ∂timeMeasure := by
      simp only [constDelta, hker, one_mul]
    have hR2 : (∫ s in Ioc 0 t, p.ϑ * M.σ s ω ∂timeMeasure) =
        p.ϑ * ∫ s in Ioc 0 t, M.σ s ω ∂timeMeasure := by
      rw [← integral_const_mul]
    have hR : (∫ s in Ioc 0 t, p.ϑ * Mconst * M.σ s ω ∂timeMeasure) =
        (p.ϑ * Mconst) * ∫ s in Ioc 0 t, M.σ s ω ∂timeMeasure := by
      rw [← integral_const_mul]
    rw [h1, hR2, hR]
    ring
  have hint_extra : (∫ s in Ioc 0 t, extra s ∂timeMeasure) =
      (∫ s in Ioc 0 t, p.β * (M.σ s ω) ^ 2 ∂timeMeasure) +
        ∫ s in Ioc 0 t, p.ϑ * Mconst * M.σ s ω ∂timeMeasure := by
    unfold extra
    exact integral_add hf_int hg_int
  rw [hIntTilt, hshare, hconst, hint_extra]
  ring

/-! ### The classical `H = 1 / 2` bridge and main theorem -/

theorem classicalBridge (p : ModelParams) (M : RoughVolterraModel p)
    (hH : p.H = 1 / 2) : RoughVolterraBridge p M := by
  refine
    { shareIto := ?_
      constIto := ?_
      resolventZ := ?_ }
  ·
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    intro hQprob hBhat t ht i j
    letI : IsProbabilityMeasure M.shareMeasure := hQprob
    letI : M.ℱ.IsComplete M.μ := M.hcomplete
    have hμQhat : M.μ ≪ M.shareMeasure := mu_absolutelyContinuous_shareMeasure M
    have hcompleteQhat : M.ℱ.IsComplete M.shareMeasure :=
      Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQhat
    letI : M.ℱ.IsComplete M.shareMeasure := hcompleteQhat
    have hLocμ := isLocallyBounded_convCoeff_scalarVol_of_kernel_one M hH t i j M.μ
    have hLocQ := isLocallyBounded_convCoeff_scalarVol_of_kernel_one M hH t i j
      M.shareMeasure
    exact shareIto_of_locallyBounded M hμQhat hQprob hBhat t ht i j hLocμ hLocQ
  ·
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    intro Mconst _hAM hQprob hQMprob hBhat hBM t ht i j
    letI : IsProbabilityMeasure M.shareMeasure := hQprob
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    letI : M.ℱ.IsComplete M.μ := M.hcomplete
    have hμQhat : M.μ ≪ M.shareMeasure := mu_absolutelyContinuous_shareMeasure M
    have hQhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst :=
      shareMeasure_absolutelyContinuous_constTiltMeasure M Mconst
    have hcompleteShare : M.ℱ.IsComplete M.shareMeasure :=
      Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQhat
    letI : M.ℱ.IsComplete M.shareMeasure := hcompleteShare
    have hμQM : M.μ ≪ constTiltMeasure p M Mconst := hμQhat.trans hQhatQM
    have hcompleteQM : M.ℱ.IsComplete (constTiltMeasure p M Mconst) :=
      Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQM
    letI : M.ℱ.IsComplete (constTiltMeasure p M Mconst) := hcompleteQM
    have hLocQhat := isLocallyBounded_convCoeff_scalarVol_of_kernel_one M hH t i j
      M.shareMeasure
    have hLocQM := isLocallyBounded_convCoeff_scalarVol_of_kernel_one M hH t i j
      (constTiltMeasure p M Mconst)
    exact constIto_of_locallyBounded M hμQhat Mconst hQhatQM hQprob hQMprob hBhat hBM
      t ht i j hLocQhat hLocQM
  ·
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    intro Mconst _hAM hQMprob hBM
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    letI : M.ℱ.IsComplete M.μ := M.hcomplete
    have hμQhat : M.μ ≪ M.shareMeasure := mu_absolutelyContinuous_shareMeasure M
    have hQhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst :=
      shareMeasure_absolutelyContinuous_constTiltMeasure M Mconst
    have hμQM : M.μ ≪ constTiltMeasure p M Mconst := hμQhat.trans hQhatQM
    have hQMμ : constTiltMeasure p M Mconst ≪ M.μ := by
      have h1 : constTiltMeasure p M Mconst ≪ M.shareMeasure :=
        withDensity_absolutelyContinuous M.shareMeasure _
      have h2 : M.shareMeasure ≪ M.μ := withDensity_absolutelyContinuous M.μ _
      exact h1.trans h2
    have hcompleteShare : M.ℱ.IsComplete M.shareMeasure :=
      Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQhat
    letI : M.ℱ.IsComplete M.shareMeasure := hcompleteShare
    have hcompleteQM : M.ℱ.IsComplete (constTiltMeasure p M Mconst) :=
      Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQM
    letI : M.ℱ.IsComplete (constTiltMeasure p M Mconst) := hcompleteQM
    -- combined drift rate `bcomb = (β/ϑ) σ + Mconst`
    let bcomb : ℝ≥0 → M.Ω → ℝ :=
      fun s ω => (p.β / p.ϑ) * M.σ s ω + Mconst
    have hb_ad : StronglyAdapted M.ℱ bcomb := by
      intro s
      have h1 : StronglyMeasurable[M.ℱ s]
          (fun ω : M.Ω => (p.β / p.ϑ) * M.σ s ω) :=
        (M.hσad s).const_mul (p.β / p.ϑ)
      exact h1.add stronglyMeasurable_const
    have hb_c : ∀ ω, Continuous fun s : ℝ≥0 => bcomb s ω := by
      intro ω
      exact (continuous_const.mul (M.hσc ω)).add continuous_const
    have hbpred : IsStronglyPredictable M.ℱ bcomb :=
      isStronglyPredictable_of_bdd_adapted_cont hb_ad hb_c
    have hbint : ∀ ω, IntegrableOn (fun s : ℝ≥0 => bcomb s ω)
        (Ioc 0 (horizon p)) timeMeasure := by
      intro ω
      have hσ := integrableOn_sigma_model M ω
      have h1 : IntegrableOn (fun s : ℝ≥0 => (p.β / p.ϑ) * M.σ s ω)
          (Ioc 0 (horizon p)) timeMeasure := hσ.const_mul (p.β / p.ϑ)
      have hne : timeMeasure (Ioc (0 : ℝ≥0) (horizon p)) ≠ ∞ := by
        rw [timeMeasure_Ioc]
        exact ENNReal.ofReal_ne_top
      have h2 : IntegrableOn (fun _ : ℝ≥0 => Mconst)
          (Ioc 0 (horizon p)) timeMeasure := integrableOn_const hne
      have hsum := h1.add h2
      refine hsum.congr_fun ?_ measurableSet_Ioc
      intro s _
      simp [bcomb]
    have hbQloc : IsLocallyBounded M.ℱ (constTiltMeasure p M Mconst)
        (Function.uncurry bcomb) :=
      isLocallyBounded_combined_rate M Mconst (constTiltMeasure p M Mconst)
    -- source driver `W^σ` and target driver `constBrownian`
    have hWμ : IsFilteredPreBrownian (weightedDriver p M.B) M.ℱ M.μ :=
      (weightedFamily (p := p) M.hB).filtered ()
    have hWc : ∀ ω, Continuous fun s : ℝ≥0 => weightedDriver p M.B s ω :=
      fun ω => continuous_weightedDriver M ω
    have hB_eq : (fun t ω => weightedDriver p M.B t ω
        - 1 * driftPath bcomb (min t (horizon p)) ω) =
        constBrownian p M.B M.σ Mconst := by
      have h := constBrownian_eq_weighted_sub_driftPath M Mconst
      simpa [bcomb] using h
    have hBQ : IsFilteredPreBrownian
        (fun t ω => weightedDriver p M.B t ω
          - 1 * driftPath bcomb (min t (horizon p)) ω)
        M.ℱ (constTiltMeasure p M Mconst) := by
      rw [hB_eq]
      exact hBM.filtered ()
    -- local-Itô comparison for the tilted solution
    have hΔ : ∀ t (ht : t ≤ horizon p), ∀ i j : Unit,
        ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
        localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω =
          localItoMod ((weightedFamily (p := p) M.hB).filtered j)
            (M.hSol.diffusion t ht i j) t ω
          + (shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω) := by
      intro t ht i j
      have hLocμ := isLocallyBounded_convCoeff_scalarVol_of_kernel_one M hH t i j M.μ
      have hLocQM := isLocallyBounded_convCoeff_scalarVol_of_kernel_one M hH t i j
        (constTiltMeasure p M Mconst)
      have hShift := localItoMod_sub_driftPath
        (μ := M.μ) (Q := constTiltMeasure p M Mconst) (ℱ := M.ℱ)
        (W := weightedDriver p M.B) (a := 1) (b := bcomb)
        (T := horizon p) (S := t) hQMμ hμQM hWμ hWc hbpred hbint hbQloc hBQ ht
        (M.hSol.diffusion t ht i j) hLocμ hLocQM
      filter_upwards [hShift] with ω hω
      have hωt := hω t le_rfl
      have hleft : localItoMod hBQ (M.hSol.diffusion t ht i j) t ω =
          localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω := by
        simp only [localItoMod]
        rw [hB_eq]
      have hright : localItoMod ((weightedFamily (p := p) M.hB).filtered ())
            (M.hSol.diffusion t ht i j) t ω =
          localItoMod ((weightedFamily (p := p) M.hB).filtered j)
            (M.hSol.diffusion t ht i j) t ω := rfl
      have hcorr := classical_correction_eq M hH Mconst ht i j ω
      rw [← hleft]
      rw [hωt, ← hright]
      rw [sub_eq_add_neg, hcorr]
    -- solution of the constant-tilted Volterra equation
    have hSolTilted : IsVolterraSolution hBM
        (convCoeff (kernel p) (driftTiltVec p Mconst))
        (convCoeff (kernel p) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
      have hDrift' : ∀ t (_ht : t ≤ horizon p), ∀ i ω,
          IntegrableOn (fun s => convCoeff (kernel p) (driftTiltVec p Mconst) t s
            (sigmaProcess M.σ s ω) i) (Ioc 0 t) timeMeasure := by
        intro t ht i ω
        cases i
        exact integrableOn_driftTiltVec p ω (M.hSol.continuous ω) Mconst
      have hAlg : ∀ t (ht : t ≤ horizon p),
          ∀ᵐ ω ∂(constTiltMeasure p M Mconst), ∀ i,
          (fun _ _ _ => p.σ₀) t ω i
            + (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
                (sigmaProcess M.σ s ω) i ∂timeMeasure)
            + ∑ j : Unit, (shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω)
          = (fun _ _ _ => p.σ₀) t ω i
            + ∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
                (sigmaProcess M.σ s ω) i ∂timeMeasure := by
        intro t ht
        filter_upwards with ω i
        cases i
        simp only [Finset.univ_unique, Finset.sum_singleton]
        have h := classical_drift_algebra M hH Mconst ht ω
        rw [add_assoc, h]
      refine isVolterraSolution_of_localItoMod_ae_eq
        (Q := constTiltMeasure p M Mconst)
        (B := fun _ : Unit => weightedDriver p M.B)
        (B' := fun _ : Unit => constBrownian p M.B M.σ Mconst)
        (b := convCoeff (kernel p) (driftVec p))
        (b' := convCoeff (kernel p) (driftTiltVec p Mconst))
        (σ := convCoeff (kernel p) (scalarVolVec p))
        (σ' := convCoeff (kernel p) (scalarVolVec p))
        (g := fun _ _ _ => p.σ₀) (g' := fun _ _ _ => p.σ₀)
        (X := sigmaProcess M.σ)
        (Δ := fun t i j ω => shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω)
        hQMμ M.hSol hDrift'
        (fun t ht i j => M.hSol.diffusion t ht i j)
        hΔ hAlg
    -- continuous diffusion coefficient of the tilted equation
    let hσ_cont : ∀ j : Unit, Continuous fun q : ℝ≥0 × (Unit → ℝ) =>
        scalarVolVec p q.1 q.2 () j := by
      intro j
      cases j
      simp only [scalarVolVec]
      exact continuous_const.mul ((continuous_apply ()).comp continuous_snd)
    -- the `α = 1` resolvent inversion
    have hSolOne : IsVolterraSolution hBM
        (convCoeff (1 : ℝ≥0 → ℝ) (driftTiltVec p Mconst))
        (convCoeff (1 : ℝ≥0 → ℝ) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
      have h := hSolTilted
      rw [kernel_eq_one_of_H_eq_half p hH] at h
      exact h
    have hBMc : ∀ j ω, Continuous fun t =>
        (fun _ : Unit => constBrownian p M.B M.σ Mconst) j t ω :=
      fun _ ω => continuous_constBrownian M Mconst ω
    have hb_cont : Continuous fun q : ℝ≥0 × (Unit → ℝ) =>
        driftTiltVec p Mconst q.1 q.2 () := by
      have h : Continuous fun q : ℝ≥0 × (Unit → ℝ) =>
          driftTiltScalar p Mconst (q.2 ()) :=
        (continuous_driftTiltScalar p Mconst).comp
          ((continuous_apply ()).comp continuous_snd)
      simpa [driftTiltVec] using h
    have hg_cont : ∀ ω : M.Ω, Continuous fun t : ℝ≥0 =>
        (fun (_ : ℝ≥0) (_ : M.Ω) (_ : Unit) => p.σ₀) t ω () := by
      intro ω
      simpa only using (continuous_const : Continuous fun _ : ℝ≥0 => p.σ₀)
    have hInv := resolvent_inversion_convCoeff_one_ae_forall
      (hB := hBM) hBMc hb_cont hσ_cont hg_cont hSolOne
    -- the unconvolved process `Z`
    let aZ : ℝ≥0 → M.Ω → ℝ := rateZ p M Mconst
    let σZ : Unit → ℝ≥0 → M.Ω → ℝ := noiseZ p M
    have haZ_ad : StronglyAdapted M.ℱ aZ := by
      intro s
      unfold aZ rateZ
      exact (continuous_driftTiltScalar p Mconst).comp_stronglyMeasurable (M.hσad s)
    have haZ_c : ∀ ω, Continuous fun s : ℝ≥0 => aZ s ω := by
      intro ω
      unfold aZ rateZ
      exact (continuous_driftTiltScalar p Mconst).comp (M.hσc ω)
    have hσZ_ad : ∀ j : Unit, StronglyAdapted M.ℱ (σZ j) := by
      intro j s
      unfold σZ noiseZ
      exact (M.hσad s).const_mul p.ϑ
    have hσZ_c : ∀ j : Unit, ∀ ω, Continuous fun s : ℝ≥0 => σZ j s ω := by
      intro j ω
      cases j
      unfold σZ noiseZ
      exact continuous_const.mul (M.hσc ω)
    let hσZ : ∀ j, PathwiseSquareIntegrable M.ℱ (horizon p) (σZ j) :=
      fun j => PathwiseSquareIntegrable.ofContinuous (hσZ_ad j) (hσZ_c j)
    let Z : ℝ≥0 → M.Ω → ℝ := itoUnconvolvedProcess hBM (horizon p) aZ σZ hσZ
    have hIto : HasItoDifferential hBM (horizon p) Z aZ σZ := by
      simpa [Z, hσZ] using hasItoDifferential_itoUnconvolvedProcess
        (hB := hBM) (T := horizon p) (a := aZ) (σ := σZ)
        haZ_ad haZ_c hσZ_ad hσZ_c
    have hZ_volterra : ∀ t ω, Z t ω =
        volterraSolutionZ hBM (horizon p) (driftTiltVec p Mconst) (scalarVolVec p)
          (sigmaProcess M.σ) hSolTilted.adapted hSolTilted.continuous hσ_cont t ω := by
      intro t ω
      simp only [Z, volterraSolutionZ, volterraZ, itoUnconvolvedProcess, aZ, σZ,
        driftTiltVec, scalarVolVec, sigmaProcess]
      rfl
    refine ⟨Z, ?_, ?_, ?_⟩
    · simpa [aZ, σZ] using hIto
    · have hZ0 := itoUnconvolvedProcess_zero_ae (hB := hBM) (T := horizon p)
        (a := aZ) (σ := σZ) hBMc hσZ
      simpa [Z] using hZ0
    · filter_upwards [hInv] with ω hω
      intro u hu
      have htu : Real.toNNReal u ≤ horizon p := by
        have h := Real.toNNReal_le_toNNReal hu.2
        simpa [horizon] using h
      have hZ_eq := hZ_volterra (Real.toNNReal u) ω
      have hInv_u := hω (Real.toNNReal u) htu
      rw [hZ_eq, hInv_u]
      have hα : ¬ p.α < 1 := by
        rw [alpha_eq_one_of_H_eq_half p hH]
        norm_num
      simp [hα, sigmaProcess]

theorem conjecture_4_5_classical (p : ModelParams) (hH : p.H = 1 / 2)
    (M : RoughVolterraModel p) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    (∫ ω, M.priceDensity ω ∂M.μ) < 1 := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  exact RoughLogSVModel.RoughVolterraModel.volterra_strict_local_martingale p M
    (classicalBridge p M hH)

end RoughLogSVClassical
