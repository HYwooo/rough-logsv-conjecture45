import RoughLogSVContinuity.Ito.MFGlobal
import MathFinLib.Probability.Brownian.LevyCharacterization
import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
import MathFinLib.Probability.Martingales.StochasticIntegral
import MathFinLib.Probability.Brownian.Girsanov.NovikovGirsanov
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferentialLocalisation
import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

def density (μ : Measure Ω) (z : Ω → ℝ) := μ.withDensity fun ω => ENNReal.ofReal (z ω)

omit [IsProbabilityMeasure μ] in
lemma equivalent {z : Ω → ℝ} (hm : AEStronglyMeasurable z μ) (hp : ∀ᵐ ω ∂μ, 0 < z ω) :
    density μ z ≪ μ ∧ μ ≪ density μ z :=
  ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    hm.aemeasurable.ennreal_ofReal (hp.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')⟩

def hold (T : ℝ≥0) (S : Proc Ω) : Proc Ω := fun t => S (min t T)

lemma hold_nice (T : ℝ≥0) (h : Nice ℱ S) : Nice ℱ (hold T S) :=
  ⟨fun _ => (h.ad _).mono (ℱ.mono (min_le_left _ _)),
    fun ω => (h.cont ω).comp (continuous_id.min continuous_const)⟩

lemma super_le (h : Supermartingale Z ℱ μ) {s t : ℝ≥0} (hle : s ≤ t) :
    (∫ ω, Z t ω ∂μ) ≤ ∫ ω, Z s ω ∂μ := by
  simpa using h.setIntegral_le hle (s := univ) MeasurableSet.univ

/-- For equality of terminal and initial mass a positive supermartingale
becomes a true martingale up to T, with the specified density. -/
lemma share (h : Supermartingale Z ℱ μ) (hc : Nice ℱ Z)
    (hp : ∀ᵐ ω ∂μ, ∀ t, 0 < Z t ω) (h₀ : Z 0 =ᵐ[μ] fun _ => 1)
    (he : (∫ ω, Z T ω ∂μ) = 1) (hs : ∀ t, Z (min t T) = Z t) :
    IsProbabilityMeasure (density μ (Z T)) ∧ IsDensityProcess ℱ μ (density μ (Z T)) Z := by
  have hz : (∫ ω, Z 0 ω ∂μ) = 1 := by rw [integral_congr_ae h₀]; simp
  have hp' (t : ℝ≥0) : ∀ᵐ ω ∂μ, 0 ≤ Z t ω := hp.mono fun _ h => (h t).le
  have hprob : IsProbabilityMeasure (density μ (Z T)) := by
    constructor
    rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.integrable T) (hp' T), he, ENNReal.ofReal_one]
  refine ⟨hprob, isDensityProcess_of_setIntegral_eq hc.ad (fun ω => (hc.cont ω).isCadlag)
    hp' h.integrable (fun t A hA => ?_)⟩
  have hm := ℱ.le t A hA
  rw [measureReal_def, density, withDensity_apply _ hm,
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable T).integrableOn
      (ae_restrict_of_ae (hp' T)), ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (ae_restrict_of_ae (hp' T)))]
  rcases le_total t T with hle|hle
  · have h₁ := h.setIntegral_le hle hA
    have h₂ := h.setIntegral_le hle hA.compl
    have h₃ := integral_add_compl hm (h.integrable t)
    have h₄ := integral_add_compl hm (h.integrable T)
    linarith [super_le h (show 0 ≤ t from zero_le)]
  · rw [← hs t,min_eq_right hle]

lemma nice_int (hv : Nice ℱ v) : Nice ℱ (driftPath v) :=
  ⟨stronglyAdapted_driftPath_of_continuous hv.ad hv.cont,
    fun ω => continuous_driftPath_of_integrableOn (fun _ =>
      ((hv.cont ω).integrableOn_Icc (μ := timeMeasure)).mono_set Ioc_subset_Icc_self)⟩

lemma int_diff (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (U : ℝ≥0) :
    HasItoDifferential hB U (driftPath v) v (fun _ _ _ => 0) :=
  .of_driftPath hB hw (x := fun _ => 0) measurable_const
    (.of_continuousOn (hv.ad.isStronglyPredictable_of_leftContinuous
      fun ω _ => (hv.cont ω).continuousWithinAt) fun ω => (hv.cont ω).continuousOn)
    (ae_of_all _ fun _ _ _ => (zero_add _).symm)

def project (B : Fin 2 → Proc Ω) (c : Fin 2 → ℝ) (v : Proc Ω) (T : ℝ≥0) : Proc Ω :=
  fun t ω => (∑ j, c j * B j t ω) - c 0 * driftPath v (min t T) ω

omit [IsProbabilityMeasure μ] in
lemma nice_project (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (c : Fin 2 → ℝ) (hv : Nice ℱ v) (T : ℝ≥0) : Nice ℱ (project B c v T) := by
  have h := hold_nice T (nice_int hv)
  unfold project
  simp only [Fin.sum_univ_two]
  exact ⟨fun t => ((stronglyMeasurable_const.mul (hB.adapted 0 t)).add
    (stronglyMeasurable_const.mul (hB.adapted 1 t))).sub (stronglyMeasurable_const.mul (h.ad t)),
    fun ω => ((continuous_const.mul (hw 0 ω)).add (continuous_const.mul (hw 1 ω))).sub
      (continuous_const.mul (h.cont ω))⟩

lemma diff_project (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (c : Fin 2 → ℝ) (hv : Nice ℱ v) (T U : ℝ≥0) :
    HasItoDifferential hB U (project B c v T)
      (fun s ω => -(c 0 * (stopFactor (fun _ => T) (s,ω) * v s ω))) (fun j _ _ => c j) := by
  have h := ((int_diff hB hw hv U).stop hw (isStop_const T)).const_mul hw (c 0)
  have hh := (HasItoDifferential.drift_add_brownian hB hw U 0 c).sub h hw
  unfold project
  simpa using hh

/-- Girsanov for an arbitrary unit projection of the original pair.
The local martingale Bayes rule is applied to Y and Y²-t. -/
theorem projection_girsanov [IsProbabilityMeasure ν] (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hν : ν ≪ μ) (hd : IsDensityProcess ℱ μ ν Z)
    (hc : Nice ℱ Z) (hy : Nice ℱ Y) (hy0 : ∀ ω, Y 0 ω = 0)
    (f : Proc Ω) (c : Fin 2 → ℝ) (hn : c 0 ^ 2 + c 1 ^ 2 = 1)
    (hz : ∀ U, HasItoDifferential hB U Z (fun _ _ => 0)
      (fun j t ω => if j = 0 then Z t ω * f t ω else 0))
    (hY : ∀ U, HasItoDifferential hB U Y (fun s ω => -(c 0 * f s ω)) (fun j _ _ => c j)) :
    IsFilteredPreBrownian Y ℱ ν := by
  have bayes {D : Proc Ω} (hD : Nice ℱ D)
      (ht : ∀ U, ∃ a, HasItoDifferential hB U (D * Z) (fun _ _ => 0) a) :
      IsLocalMartingale D ℱ ν :=
    hd.isLocalMartingale_of_mul hν hD.ad (fun ω => (hD.cont ω).isCadlag)
      (HasItoDifferential.isLocalMartingale h₀ hw (hD.ad.mul hc.ad)
        (fun ω => ((hD.cont ω).mul (hc.cont ω)).isCadlag) ht)
  apply LevyCharacterization.isFilteredPreBrownian_of_localMartingale hy.ad hy.cont hy0
  · apply bayes hy
    intro U
    have h := (hY U).mul hw h₀ (hz U)
    simp only [Fin.sum_univ_two, ite_true, ite_false, one_ne_zero, mul_zero, add_zero, zero_add] at h
    exact ⟨_,h.congr (ae_of_all _ fun _ _ _ => rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => by ring)
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)⟩
  · apply bayes ⟨fun t => ((hy.ad t).pow 2).sub stronglyMeasurable_const,
      fun ω => ((hy.cont ω).pow 2).sub NNReal.continuous_coe⟩
    intro U
    have ht := int_diff hB hw (v := fun _ _ => 1)
      ⟨fun _ => stronglyMeasurable_const, fun _ => continuous_const⟩ U
    have h := (((hY U).mul hw h₀ (hY U)).sub ht hw).mul hw h₀ (hz U)
    refine ⟨_,h.congr (ae_of_all _ fun ω t _ => by simp [driftPath_const,pow_two])
      (ae_of_all _ fun ω => ae_of_all _ fun s => ?_)
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)⟩
    simp only [Fin.sum_univ_two, ite_true, ite_false, one_ne_zero, driftPath_const]
    linear_combination Z s ω * hn
