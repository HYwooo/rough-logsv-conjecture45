/-
  RoughLogSV/Singular/Fubini.lean
  ==============================================================================
  Singular-kernel resolvent bridge (`H < 1/2`, `0 < α < 1`) for the concrete
  rough log-normal stochastic-volatility model.

  The file isolates the stochastic-Fubini / stochastic-convolution-associativity
  input needed to eliminate the singular branch of `RoughVolterraBridge.resolventZ`.
  All deterministic and measure-theoretic reductions are proved without `sorry`,
  `admit`, `opaque`, or new axioms.

  Main results:
  * `resolvent_inversion_ae_forall_of_stochastic_convolution`: the simultaneous-in-time
    version of `RoughLogSVStep2.resolvent_inversion_of_stochastic_convolution`;
  * `exists_resolventZ_of_singular_solution`: the exact `resolventZ` bridge field for
    `RoughVolterraModel` when `p.α < 1`, conditional on the tilted Volterra solution,
    the simultaneous Volterra equation (`SimultaneousVolterraEquation`), and the singular
    stochastic-Fubini identity (`StochasticConvolutionIdentity`).

  The deterministic drift integrability `hIntD` and the `Integrable` conjunct of the
  stochastic-Fubini hypothesis are proved unconditionally here. The one remaining input is
  the integral identity `StochasticConvolutionIdentity`, i.e. the Abi Jaber–Larsson–Pulido
  Lemma 2.1 stochastic convolution associativity `L_α * (K_α * dM) = M`, which MathFinLib's
  `StochasticFubini.stochFubini_ofCLM`/`stochFubini_process` do not discharge for pathwise
  square-integrable (not `L²(Ω × time)`) integrands with singular kernels without a
  truncation-and-passage-to-the-limit argument.
-/

import RoughLogSV.Model
import RoughLogSV.Step2
import RoughLogSV.Resolvent

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularFubini

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc
  measurableEmbedding_nnrealCoe measurePreserving_sub_left_timeMeasure)

/-! ## Kernel and resolvent-density agreement -/

/-- The fractional Volterra kernel used in `RoughLogSVStep2` is the model kernel. -/
lemma fractionalKernel_eq_kernel (p : ModelParams) :
    fractionalKernel p.α = kernel p := by
  rw [fractionalKernel_ModelParams p]
  rfl

/-- The fractional kernel on the nonnegative time axis is measurable. -/
lemma fractionalKernel_measurable (α : ℝ) : Measurable (fractionalKernel α) := by
  have h1 : Measurable fun r : ℝ≥0 => (r : ℝ) ^ (α - 1) :=
    (measurable_real_rpow_const (α - 1)).comp measurable_subtype_coe
  exact h1.div_const (Real.Gamma α)

/-- The resolvent density on the nonnegative time axis is measurable. -/
lemma resolventDensity_measurable (α : ℝ) : Measurable (resolventDensity α) := by
  have h1 : Measurable fun r : ℝ≥0 => (r : ℝ) ^ (-α) :=
    (measurable_real_rpow_const (-α)).comp measurable_subtype_coe
  exact h1.div_const (Real.Gamma (1 - α))

/-- The resolvent density `L_α(r) = r^(-α)/Γ(1-α)` is integrable on `(0,T]` for `α < 1`. -/
lemma integrableOn_resolventDensity {α : ℝ} (hα1 : α < 1) (T : ℝ≥0) :
    IntegrableOn (resolventDensity α) (Ioc 0 T) timeMeasure := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -α))
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioc 0 (T : ℝ))
      (Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) := by
    rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
    exact h1.mono_measure Measure.restrict_le_self
  have h3 := measurableEmbedding_nnrealCoe.integrableOn_map_iff.1 h2
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext x
    simp
  rw [hpre] at h3
  have hΓpos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  refine IntegrableOn.congr_fun (Integrable.div_const h3 (Real.Gamma (1 - α))) ?_ measurableSet_Ioc
  intro r _
  rfl

/-- The fractional kernel `K_α(r) = r^(α-1)/Γ(α)` is integrable on `(0,T]` for `α > 0`. -/
lemma integrableOn_fractionalKernel {α : ℝ} (hα0 : 0 < α) (T : ℝ≥0) :
    IntegrableOn (fractionalKernel α) (Ioc 0 T) timeMeasure := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (α - 1)) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1))
  have h2 : IntegrableOn (fun x : ℝ => x ^ (α - 1)) (Ioc 0 (T : ℝ))
      (Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) := by
    rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
    exact h1.mono_measure Measure.restrict_le_self
  have h3 := measurableEmbedding_nnrealCoe.integrableOn_map_iff.1 h2
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext x
    simp
  rw [hpre] at h3
  refine IntegrableOn.congr_fun (Integrable.div_const h3 (Real.Gamma α)) ?_ measurableSet_Ioc
  intro r _
  rfl

lemma fractionalKernel_nonneg {α : ℝ} (hα0 : 0 < α) (r : ℝ≥0) :
    0 ≤ fractionalKernel α r := by
  dsimp only [fractionalKernel, fractionalKernelR]
  exact div_nonneg (Real.rpow_nonneg r.2 _) (Real.Gamma_pos_of_pos hα0).le

/-- Reversal of time preserves the `timeMeasure` integral of an integrable function. -/
lemma setIntegral_timeMeasure_sub_left {g : ℝ≥0 → ℝ} {u : ℝ≥0}
    (hg : IntegrableOn g (Ioc 0 u) timeMeasure) :
    ∫ s in Ioc 0 u, g (u - s) ∂timeMeasure =
      ∫ s in Ioc 0 u, g s ∂timeMeasure := by
  have hmp : MeasurePreserving (fun s : ℝ≥0 => u - s)
      (timeMeasure.restrict (Ioc 0 u)) (timeMeasure.restrict (Ioc 0 u)) :=
    measurePreserving_sub_left_timeMeasure u
  have hmeas_map : AEStronglyMeasurable g
      (Measure.map (fun s : ℝ≥0 => u - s) (timeMeasure.restrict (Ioc 0 u))) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  calc
    (∫ s in Ioc 0 u, g (u - s) ∂timeMeasure)
        = ∫ s, g (u - s) ∂(timeMeasure.restrict (Ioc 0 u)) := rfl
    _ = ∫ y, g y ∂(Measure.map (fun s : ℝ≥0 => u - s)
          (timeMeasure.restrict (Ioc 0 u))) :=
          (MeasureTheory.integral_map (hmp.measurable.aemeasurable) hmeas_map).symm
    _ = ∫ y, g y ∂(timeMeasure.restrict (Ioc 0 u)) := by rw [hmp.map_eq]
    _ = ∫ s in Ioc 0 u, g s ∂timeMeasure := rfl

/-- **Continuity of a convolution with a fixed integrable kernel and a continuous-on-compact
function.** For `k ∈ L¹(0,T]` and `F` continuous on `[0,T]`,
`t ↦ ∫₀ᵗ k(r) F(t-r) dr` is continuous on `[0,T]`. -/
lemma continuousOn_conv_kernel
    {k : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hk : IntegrableOn k (Ioc 0 T) timeMeasure)
    {F : ℝ≥0 → ℝ} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t : ℝ≥0 =>
      ∫ r in Ioc 0 t, k r * F (t - r) ∂timeMeasure) (Icc 0 T) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hF
  set M : ℝ := max C 0 with hMdef
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hF_bound : ∀ s ∈ Icc (0 : ℝ≥0) T, ‖F s‖ ≤ M :=
    fun s hs => (hC s hs).trans (le_max_left _ _)
  let Fext : ℝ≥0 → ℝ := Set.piecewise (Icc (0 : ℝ≥0) T) F (fun _ => 0)
  have hFext_meas : Measurable Fext :=
    hF.measurable_piecewise continuousOn_const measurableSet_Icc
  have hFext_eq : ∀ s ∈ Icc (0 : ℝ≥0) T, Fext s = F s := by
    intro s hs
    exact Set.piecewise_eq_of_mem (Icc (0 : ℝ≥0) T) F (fun _ => 0) hs
  let H : ℝ≥0 → ℝ≥0 → ℝ := fun t r =>
    (Ioc 0 t).indicator (fun r : ℝ≥0 => k r * Fext (t - r)) r
  have hrewrite : ∀ t ∈ Icc (0 : ℝ≥0) T,
      (∫ r in Ioc 0 t, k r * F (t - r) ∂timeMeasure)
        = ∫ r in Ioc 0 T, H t r ∂timeMeasure := by
    intro t ht
    have hHval : ∀ r ∈ Ioc (0 : ℝ≥0) t,
        H t r = k r * F (t - r) := by
      intro r hr
      have htr : t - r ∈ Icc (0 : ℝ≥0) T :=
        ⟨zero_le, tsub_le_self.trans ht.2⟩
      dsimp only [H]
      rw [Set.indicator_of_mem hr, hFext_eq (t - r) htr]
    calc
      (∫ r in Ioc 0 t, k r * F (t - r) ∂timeMeasure)
          = ∫ r in Ioc 0 t, H t r ∂timeMeasure := by
            exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => (hHval r hr).symm)
      _ = ∫ r in Ioc 0 t, (Ioc 0 t).indicator
            (fun r : ℝ≥0 => k r * Fext (t - r)) r ∂timeMeasure := rfl
      _ = ∫ r in Ioc 0 T, (Ioc 0 t).indicator
            (fun r : ℝ≥0 => k r * Fext (t - r)) r ∂timeMeasure := by
            have hsub : Ioc (0 : ℝ≥0) t ⊆ Ioc (0 : ℝ≥0) T := Ioc_subset_Ioc_right ht.2
            rw [setIntegral_indicator measurableSet_Ioc,
              setIntegral_indicator measurableSet_Ioc,
              Set.inter_self, Set.inter_eq_right.mpr hsub]
      _ = ∫ r in Ioc 0 T, H t r ∂timeMeasure := rfl
  have hne_t0 : ∀ t0 : ℝ≥0,
      ∀ᵐ r ∂(timeMeasure.restrict (Ioc 0 T)), r ≠ t0 := by
    intro t0
    rw [ae_iff]
    have hsub : {r : ℝ≥0 | ¬ r ≠ t0} ⊆ {t0} := fun r hr => by
      simpa using hr
    refine measure_mono_null hsub ?_
    rw [Measure.restrict_apply (measurableSet_singleton t0)]
    have hzero := MathFinLib.ItoIntegralL2.timeMeasure_singleton t0
    exact measure_mono_null Set.inter_subset_left hzero
  have hcont_g : ContinuousOn
      (fun t : ℝ≥0 => ∫ r in Ioc 0 T, H t r ∂timeMeasure) (Icc 0 T) := by
    intro t0 ht0
    have hHmeas : ∀ t : ℝ≥0, AEStronglyMeasurable (fun r : ℝ≥0 => H t r)
        (timeMeasure.restrict (Ioc 0 T)) := by
      intro t
      have h1 : AEStronglyMeasurable (fun r : ℝ≥0 => k r)
          (timeMeasure.restrict (Ioc 0 T)) := hk.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun r : ℝ≥0 => Fext (t - r))
          (timeMeasure.restrict (Ioc 0 T)) :=
        (hFext_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun r : ℝ≥0 => k r * Fext (t - r))
          (timeMeasure.restrict (Ioc 0 T)) := h1.mul h2
      exact h3.indicator measurableSet_Ioc
    have hbound_int : Integrable (fun r : ℝ≥0 => M * ‖k r‖)
        (timeMeasure.restrict (Ioc 0 T)) :=
      Integrable.const_mul hk.norm M
    have hlim : Tendsto (fun t : ℝ≥0 => ∫ r in Ioc 0 T, H t r ∂timeMeasure)
        (𝓝[Icc (0 : ℝ≥0) T] t0)
        (𝓝 (∫ r in Ioc 0 T, H t0 r ∂timeMeasure)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := timeMeasure.restrict (Ioc 0 T))
        (l := 𝓝[Icc (0 : ℝ≥0) T] t0)
        (F := fun t r => H t r) (f := fun r => H t0 r)
        (bound := fun r => M * ‖k r‖) ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact hHmeas t
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        dsimp only [H]
        by_cases hrt : r ∈ Ioc (0 : ℝ≥0) t
        · rw [Set.indicator_of_mem hrt]
          have htr : t - r ∈ Icc (0 : ℝ≥0) T :=
            ⟨zero_le, tsub_le_self.trans ht.2⟩
          have hFb : ‖Fext (t - r)‖ ≤ M := by
            rw [hFext_eq (t - r) htr]
            exact hF_bound (t - r) htr
          rw [norm_mul]
          calc
            ‖k r‖ * ‖Fext (t - r)‖ ≤ ‖k r‖ * M :=
              mul_le_mul_of_nonneg_left hFb (norm_nonneg _)
            _ = M * ‖k r‖ := by ring
        · rw [Set.indicator_of_notMem hrt, norm_zero]
          exact mul_nonneg hM_nonneg (norm_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_t0 t0] with r hr hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- `r < t0`
          have hr0 : 0 < r := hr.1
          have ht0pos : 0 < t0 := lt_trans hr0 hlt
          have htrpos : 0 < t0 - r := tsub_pos_of_lt hlt
          have htrlt : t0 - r < T :=
            (tsub_lt_self ht0pos hr0).trans_le ht0.2
          have hF_cwa : ContinuousWithinAt F (Icc (0 : ℝ≥0) T) (t0 - r) :=
            hF (t0 - r) ⟨le_of_lt htrpos, le_of_lt htrlt⟩
          have hF_ca : ContinuousAt F (t0 - r) :=
            hF_cwa.continuousAt (Icc_mem_nhds htrpos htrlt)
          have hFext_ca : ContinuousAt Fext (t0 - r) := by
            refine ContinuousAt.congr hF_ca ?_
            filter_upwards [Icc_mem_nhds htrpos htrlt] with u hu
            exact (hFext_eq u hu).symm
          have hcont_sub : Continuous fun t : ℝ≥0 => t - r := by fun_prop
          have htr_tendsto : Tendsto (fun t : ℝ≥0 => t - r)
              (𝓝[Icc (0 : ℝ≥0) T] t0) (𝓝 (t0 - r)) :=
            hcont_sub.continuousAt.tendsto.comp nhdsWithin_le_nhds
          have hprod : Tendsto (fun t : ℝ≥0 => k r * Fext (t - r))
              (𝓝[Icc (0 : ℝ≥0) T] t0) (𝓝 (k r * Fext (t0 - r))) :=
            tendsto_const_nhds.mul (hFext_ca.tendsto.comp htr_tendsto)
          have hev_ge : ∀ᶠ t in 𝓝[Icc (0 : ℝ≥0) T] t0, r ≤ t := by
            refine Filter.mem_of_superset
              (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)) ?_
            intro t ht
            exact le_of_lt (by simpa using ht)
          have hHev : ∀ᶠ t in 𝓝[Icc (0 : ℝ≥0) T] t0,
              H t r = k r * Fext (t - r) := by
            filter_upwards [hev_ge] with t hrt
            dsimp only [H]
            exact Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ≥0) t from ⟨hr0, hrt⟩)
              (fun r : ℝ≥0 => k r * Fext (t - r))
          have hlimH : Tendsto (fun t : ℝ≥0 => H t r)
              (𝓝[Icc (0 : ℝ≥0) T] t0) (𝓝 (k r * Fext (t0 - r))) :=
            hprod.congr' (hHev.mono fun t ht => ht.symm)
          have hHt0 : H t0 r = k r * Fext (t0 - r) := by
            dsimp only [H]
            exact Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ≥0) t0 from ⟨hr0, hlt.le⟩)
              (fun r : ℝ≥0 => k r * Fext (t0 - r))
          simpa only [hHt0] using hlimH
        · -- `t0 < r`
          have hev_lt : ∀ᶠ t in 𝓝[Icc (0 : ℝ≥0) T] t0, ¬ r ≤ t := by
            refine Filter.mem_of_superset
              (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)) ?_
            intro t ht
            exact not_le.mpr (by simpa using ht)
          have hHev : ∀ᶠ t in 𝓝[Icc (0 : ℝ≥0) T] t0, H t r = 0 := by
            filter_upwards [hev_lt] with t hlt
            dsimp only [H]
            exact Set.indicator_of_notMem
              (show r ∉ Ioc (0 : ℝ≥0) t from fun h => hlt h.2)
              (fun r : ℝ≥0 => k r * Fext (t - r))
          have hHt0 : H t0 r = 0 := by
            dsimp only [H]
            exact Set.indicator_of_notMem
              (show r ∉ Ioc (0 : ℝ≥0) t0 from fun h => not_le.mpr hgt h.2)
              (fun r : ℝ≥0 => k r * Fext (t0 - r))
          rw [hHt0]
          exact tendsto_const_nhds.congr' (hHev.mono fun t ht => ht.symm)
    exact hlim
  exact (continuousOn_congr hrewrite).mpr hcont_g

/-- Product integrability of an integrable kernel with a continuous-on-compact function composed
with time reversal. -/
lemma integrableOn_kernel_mul_comp_sub
    {k : ℝ≥0 → ℝ} {T : ℝ≥0} (hk : IntegrableOn k (Ioc 0 T) timeMeasure)
    {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ≥0} (ht : t ≤ T) :
    IntegrableOn (fun r : ℝ≥0 => k r * f (t - r)) (Ioc 0 t) timeMeasure := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hf
  set M : ℝ := max C 0 with hMdef
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hf_bound : ∀ s ∈ Icc (0 : ℝ≥0) T, ‖f s‖ ≤ M :=
    fun s hs => (hC s hs).trans (le_max_left _ _)
  let fext : ℝ≥0 → ℝ := Set.piecewise (Icc (0 : ℝ≥0) T) f (fun _ => 0)
  have hfext_meas : Measurable fext :=
    hf.measurable_piecewise continuousOn_const measurableSet_Icc
  have hfext_eq : ∀ s ∈ Icc (0 : ℝ≥0) T, fext s = f s := by
    intro s hs
    exact Set.piecewise_eq_of_mem (Icc (0 : ℝ≥0) T) f (fun _ => 0) hs
  have hk_t : IntegrableOn k (Ioc 0 t) timeMeasure :=
    hk.mono_set (Ioc_subset_Ioc_right ht)
  have hmeas0 : AEStronglyMeasurable (fun r : ℝ≥0 => k r * fext (t - r))
      (timeMeasure.restrict (Ioc 0 t)) := by
    refine hk_t.aestronglyMeasurable.mul ?_
    exact (hfext_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun r : ℝ≥0 => k r * f (t - r))
      (timeMeasure.restrict (Ioc 0 t)) := by
    refine hmeas0.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have htr : t - r ∈ Icc (0 : ℝ≥0) T :=
      ⟨zero_le, tsub_le_self.trans ht⟩
    rw [hfext_eq (t - r) htr]
  have hdom : Integrable (fun r : ℝ≥0 => M * ‖k r‖)
      (timeMeasure.restrict (Ioc 0 t)) :=
    Integrable.const_mul hk_t.norm M
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have htr : t - r ∈ Icc (0 : ℝ≥0) T :=
    ⟨zero_le, tsub_le_self.trans ht⟩
  have hfb : ‖f (t - r)‖ ≤ M := hf_bound (t - r) htr
  rw [norm_mul]
  calc
    ‖k r‖ * ‖f (t - r)‖ ≤ ‖k r‖ * M :=
      mul_le_mul_of_nonneg_left hfb (norm_nonneg _)
    _ = M * ‖k r‖ := by ring

/-- `volterraDrift` equals the standard convolution integral with the argument reversed. -/
lemma volterraDrift_eq_conv {K : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hInt : IntegrableOn (fun r : ℝ≥0 => K r * f (t - r)) (Ioc 0 t) timeMeasure) :
    volterraDrift K f t = ∫ r in Ioc 0 t, K r * f (t - r) ∂timeMeasure := by
  have hcomp : IntegrableOn (fun s : ℝ≥0 => (fun r : ℝ≥0 => K r * f (t - r)) (t - s))
      (Ioc 0 t) timeMeasure := by
    exact (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable
      (g := fun r : ℝ≥0 => K r * f (t - r)) hInt
  have hsub := setIntegral_timeMeasure_sub_left
    (g := fun r : ℝ≥0 => K r * f (t - r)) hInt
  have hcongr : (∫ s in Ioc 0 t, K (t - s) * f s ∂timeMeasure)
      = ∫ s in Ioc 0 t, K (t - s) * f (t - (t - s)) ∂timeMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hss : t - (t - s) = s := tsub_tsub_cancel_of_le hs.2
    simp only [hss]
  dsimp only [volterraDrift]
  rw [hcongr, hsub]

/-- Continuity of `volterraDrift` for an integrable kernel and a continuous-on-compact input. -/
lemma continuousOn_volterraDrift
    {K : ℝ≥0 → ℝ} {T : ℝ≥0} (hK : IntegrableOn K (Ioc 0 T) timeMeasure)
    {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t : ℝ≥0 => volterraDrift K f t) (Icc 0 T) := by
  have hconv := continuousOn_conv_kernel hK hf
  refine hconv.congr ?_
  intro t ht
  exact volterraDrift_eq_conv
    (integrableOn_kernel_mul_comp_sub hK hf ht.2)

/-- Continuity of the singular-branch resolvent convolution on `[0,T]`. -/
lemma continuousOn_resolventConv {α : ℝ} (hα1 : α < 1) {T : ℝ≥0}
    {F : ℝ≥0 → ℝ} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t : ℝ≥0 => resolventConv α F t) (Icc 0 T) := by
  have hconv := continuousOn_conv_kernel (integrableOn_resolventDensity hα1 T) hF
  refine hconv.congr ?_
  intro t _
  dsimp only [resolventConv]
  rw [ite_eq_left hα1]

/-- The real-line resolvent convolution agrees with `resolventZ`. -/
lemma resolventConvR_eq_resolventZ {α : ℝ} (hα1 : α < 1) (F : ℝ → ℝ) (u : ℝ) :
    resolventConvR α F u = resolventZ α F u := by
  dsimp only [resolventConvR, resolventZ]
  rw [ite_eq_left hα1]
  refine intervalIntegral.integral_congr ?_
  intro r _
  dsimp only [resolventDensityR]
  ring

/-- On nonnegative real times, `resolventConv` agrees with `resolventZ`. -/
lemma resolventConv_eq_resolventZ {α : ℝ} (hα1 : α < 1) {F : ℝ≥0 → ℝ}
    {u : ℝ} (hu : 0 ≤ u) :
    resolventConv α F (Real.toNNReal u) =
      resolventZ α (fun r : ℝ => F (Real.toNNReal r)) u := by
  rw [resolventConv_eq_resolventConvR (α := α) (t := Real.toNNReal u) hα1]
  rw [Real.coe_toNNReal u hu]
  exact resolventConvR_eq_resolventZ hα1 _ u

/-- **Drift integrability `hIntD`** of the singular Step 2 reduction, proved from continuity of
the drift coefficient. -/
lemma integrable_resolventDensity_mul_volterraDrift
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun r : ℝ≥0 => resolventDensity α r *
      volterraDrift (fractionalKernel α) f (t - r))
      (timeMeasure.restrict (Ioc 0 t)) := by
  have hK : IntegrableOn (fractionalKernel α) (Ioc 0 T) timeMeasure :=
    integrableOn_fractionalKernel hα0 T
  have hDcont : ContinuousOn (fun u : ℝ≥0 => volterraDrift (fractionalKernel α) f u)
      (Icc 0 T) := continuousOn_volterraDrift hK hf
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hDcont
  set M : ℝ := max C 0 with hMdef
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hD_bound : ∀ u ∈ Icc (0 : ℝ≥0) T,
      ‖volterraDrift (fractionalKernel α) f u‖ ≤ M :=
    fun u hu => (hC u hu).trans (le_max_left _ _)
  have hD_comp_cont : Continuous fun r : ℝ≥0 =>
      volterraDrift (fractionalKernel α) f (t - r) := by
    have hsub : Continuous fun r : ℝ≥0 => t - r := by fun_prop
    exact hDcont.comp_continuous hsub (fun r => ⟨zero_le, tsub_le_self.trans ht⟩)
  have hmeas : AEStronglyMeasurable (fun r : ℝ≥0 => resolventDensity α r *
      volterraDrift (fractionalKernel α) f (t - r))
      (timeMeasure.restrict (Ioc 0 t)) :=
    ((resolventDensity_measurable α).mul hD_comp_cont.measurable).aestronglyMeasurable
  have hL : IntegrableOn (resolventDensity α) (Ioc 0 t) timeMeasure :=
    integrableOn_resolventDensity hα1 t
  have hdom : Integrable (fun r : ℝ≥0 => M * ‖resolventDensity α r‖)
      (timeMeasure.restrict (Ioc 0 t)) :=
    Integrable.const_mul hL.norm M
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have htr : t - r ∈ Icc (0 : ℝ≥0) T :=
    ⟨zero_le, tsub_le_self.trans ht⟩
  have hDb : ‖volterraDrift (fractionalKernel α) f (t - r)‖ ≤ M :=
    hD_bound (t - r) htr
  rw [norm_mul]
  calc
    ‖resolventDensity α r‖ * ‖volterraDrift (fractionalKernel α) f (t - r)‖
        ≤ ‖resolventDensity α r‖ * M :=
          mul_le_mul_of_nonneg_left hDb (norm_nonneg _)
    _ = M * ‖resolventDensity α r‖ := by ring

/-- The simultaneous-in-time form of the Volterra equation for a solution of the convolution
equation with the fractional kernel. This is the `hEqAll` input of
`RoughLogSVStep2.resolvent_inversion_of_stochastic_convolution`. -/
def SimultaneousVolterraEquation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ≤ T,
    X t ω () - g t ω () =
      volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) t
        + convolvedMartingale hSol t ω

/-- **The singular stochastic-Fubini / convolution-associativity hypothesis.** This is exactly the
missing Abi Jaber–Larsson–Pulido Lemma 2.1 statement for `0 < α < 1`: the first-kind resolvent
density `L_α` convolved with the fractional stochastic convolution with kernel `K_α` produces the
unconvolved Itô integral. -/
def StochasticConvolutionAssociativity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j) : Prop :=
  ∀ t ≤ T, ∀ᵐ ω ∂μ,
    Integrable (fun r : ℝ≥0 => resolventDensity α r *
        convolvedMartingale hSol (t - r) ω) (timeMeasure.restrict (Ioc 0 t)) ∧
      (∫ r in Ioc 0 t,
          resolventDensity α r * convolvedMartingale hSol (t - r) ω ∂timeMeasure)
        = ∑ j, localItoMod (hB.filtered j)
            (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
            t ω

/-- The **integral-equality part** of stochastic convolution associativity; the integrability of
the left side is proved separately from the simultaneous Volterra equation and continuity. -/
def StochasticConvolutionIdentity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j) : Prop :=
  ∀ t ≤ T, ∀ᵐ ω ∂μ,
    (∫ r in Ioc 0 t,
        resolventDensity α r * convolvedMartingale hSol (t - r) ω ∂timeMeasure)
      = ∑ j, localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
          t ω

/-- **Integrability of `L_α` against the convolved martingale**, derived from the simultaneous
Volterra equation `hEq` and path continuity of the drift/output. This removes the `Integrable`
conjunct from the stochastic-Fubini hypothesis. -/
lemma integrable_resolventDensity_mul_convolvedMartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hEq : SimultaneousVolterraEquation hSol) :
    ∀ t ≤ T, ∀ᵐ ω ∂μ,
      Integrable (fun r : ℝ≥0 => resolventDensity α r *
        convolvedMartingale hSol (t - r) ω) (timeMeasure.restrict (Ioc 0 t)) := by
  have hMcont : ∀ᵐ ω ∂μ,
      ContinuousOn (fun u : ℝ≥0 => convolvedMartingale hSol u ω) (Icc 0 T) := by
    filter_upwards [hEq] with ω hω
    have hfun_cont : ContinuousOn (fun u : ℝ≥0 => b u (X u ω) ()) (Icc 0 T) :=
      (hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))).continuousOn
    have hK : IntegrableOn (fractionalKernel α) (Ioc 0 T) timeMeasure :=
      integrableOn_fractionalKernel hα0 T
    have hDcont : ContinuousOn (fun u : ℝ≥0 =>
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u) (Icc 0 T) :=
      continuousOn_volterraDrift hK hfun_cont
    have hXg : ContinuousOn (fun u : ℝ≥0 => X u ω () - g u ω ()) (Icc 0 T) :=
      (((continuous_apply ()).comp (hSol.continuous ω)).sub (hg_cont ω)).continuousOn
    refine (hXg.sub hDcont).congr ?_
    intro u hu
    have h := hω u hu.2
    simp only [Pi.sub_apply]
    linarith
  intro t ht
  filter_upwards [hMcont] with ω hMconton
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hMconton
  set M : ℝ := max C 0 with hMdef
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hMb : ∀ u ∈ Icc (0 : ℝ≥0) T,
      ‖convolvedMartingale hSol u ω‖ ≤ M :=
    fun u hu => (hC u hu).trans (le_max_left _ _)
  have hsub : Continuous fun r : ℝ≥0 => t - r := by fun_prop
  have hM_comp_cont : Continuous fun r : ℝ≥0 =>
      convolvedMartingale hSol (t - r) ω :=
    hMconton.comp_continuous hsub (fun r => ⟨zero_le, tsub_le_self.trans ht⟩)
  have hmeas : AEStronglyMeasurable (fun r : ℝ≥0 => resolventDensity α r *
      convolvedMartingale hSol (t - r) ω) (timeMeasure.restrict (Ioc 0 t)) :=
    ((resolventDensity_measurable α).mul hM_comp_cont.measurable).aestronglyMeasurable
  have hL : IntegrableOn (resolventDensity α) (Ioc 0 t) timeMeasure :=
    integrableOn_resolventDensity hα1 t
  have hdom : Integrable (fun r : ℝ≥0 => M * ‖resolventDensity α r‖)
      (timeMeasure.restrict (Ioc 0 t)) :=
    Integrable.const_mul hL.norm M
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have htr : t - r ∈ Icc (0 : ℝ≥0) T :=
    ⟨zero_le, tsub_le_self.trans ht⟩
  have hMb' : ‖convolvedMartingale hSol (t - r) ω‖ ≤ M := hMb (t - r) htr
  rw [norm_mul]
  calc
    ‖resolventDensity α r‖ * ‖convolvedMartingale hSol (t - r) ω‖
        ≤ ‖resolventDensity α r‖ * M :=
          mul_le_mul_of_nonneg_left hMb' (norm_nonneg _)
    _ = M * ‖resolventDensity α r‖ := by ring

/-- **Simultaneous-in-time singular resolvent inversion**, assuming the stochastic-Fubini
identity `hStoch` and the simultaneous Volterra equation `hEq`. This strengthens
`RoughLogSVStep2.resolvent_inversion_of_stochastic_convolution` from each time separately to all
times in `[0,T]` at once; the proof uses continuity of both sides. -/
theorem resolvent_inversion_ae_forall_of_stochastic_convolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hEq : SimultaneousVolterraEquation hSol)
    (hStoch : StochasticConvolutionIdentity hSol hσ_cont) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
  have hIntD : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      Integrable (fun r : ℝ≥0 => resolventDensity α r *
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) (t - r))
        (timeMeasure.restrict (Ioc 0 t)) := by
    intro t ht
    filter_upwards with ω
    have hf_cont : ContinuousOn (fun s : ℝ≥0 => b s (X s ω) ()) (Icc 0 T) := by
      have hcomp : Continuous fun s : ℝ≥0 => b s (X s ω) () :=
        hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))
      exact hcomp.continuousOn
    exact integrable_resolventDensity_mul_volterraDrift hα0 hα1 hf_cont ht
  have hStochFull : StochasticConvolutionAssociativity hSol hσ_cont := by
    intro t ht
    filter_upwards [hStoch t ht,
      integrable_resolventDensity_mul_convolvedMartingale hα0 hα1 hb_cont hg_cont
        hSol hEq t ht] with ω hId hInt
    exact ⟨hInt, hId⟩
  have hper : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
    intro t ht
    exact resolvent_inversion_of_stochastic_convolution hα0 hα1 hb_cont hσ_cont hSol
      hEq hStochFull hIntD t ht
  have hZcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t =>
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω)
      (Icc 0 T) := by
    have hLocCont : ∀ᵐ ω ∂μ, ∀ j, ContinuousOn (fun t =>
        localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
          t ω) (Icc 0 T) :=
      ae_all_iff.2 fun j =>
        localItoMod_continuousOn (hB.filtered j) (hBc j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
    filter_upwards [hLocCont] with ω hω
    have ha_path : Continuous fun s : ℝ≥0 => b s (X s ω) () :=
      hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))
    have hInt : IntegrableOn (fun s : ℝ≥0 => b s (X s ω) ())
        (Ioc 0 T) timeMeasure :=
      ha_path.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hdrift : ContinuousOn (fun t => driftPath (fun s ω => b s (X s ω) ()) t ω)
        (Icc 0 T) := by
      simpa only [driftPath] using AdaptedDrift.continuousOn_setIntegral_Ioc (T := T) hInt
    have hsum : ContinuousOn (fun t => ∑ j,
        localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
          t ω) (Icc 0 T) :=
      continuousOn_finsetSum _ fun j _ => hω j
    have hcont := hdrift.add hsum
    have hgoal : (fun t =>
        volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω) =
        fun t => driftPath (fun s ω => b s (X s ω) ()) t ω
          + ∑ j, localItoMod (hB.filtered j)
              (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
              t ω := by
      funext t
      exact volterraSolutionZ_eq hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
    rw [hgoal]
    exact hcont.congr (fun t _ => rfl)
  have hRcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t =>
      resolventConv α (fun u => X u ω () - g u ω ()) t) (Icc 0 T) := by
    filter_upwards with ω
    have hXc : Continuous fun t : ℝ≥0 => X t ω () :=
      (continuous_apply ()).comp (hSol.continuous ω)
    have hFc : ContinuousOn (fun u : ℝ≥0 => X u ω () - g u ω ()) (Icc 0 T) :=
      (hXc.sub (hg_cont ω)).continuousOn
    exact continuousOn_resolventConv hα1 hFc
  exact ae_forall_eq_of_continuousOn T hZcont hRcont hper

/-! ## Model-specific singular bridge field -/

section ModelWrapper

variable {p : ModelParams} {M : RoughVolterraModel p}

local instance instMSModel : MeasurableSpace M.Ω := M.mΩ
local instance instProbModel : IsProbabilityMeasure M.μ := M.hprob

lemma scalarVolVec_continuous (p : ModelParams) :
    ∀ j : Unit, Continuous fun q : ℝ≥0 × (Unit → ℝ) => scalarVolVec p q.1 q.2 () j := by
  intro j
  cases j
  simp only [scalarVolVec]
  exact continuous_const.mul ((continuous_apply ()).comp continuous_snd)

lemma driftTiltVec_continuous (p : ModelParams) (Mconst : ℝ) :
    Continuous fun q : ℝ≥0 × (Unit → ℝ) => driftTiltVec p Mconst q.1 q.2 () := by
  have h : Continuous fun q : ℝ≥0 × (Unit → ℝ) => driftTiltScalar p Mconst (q.2 ()) :=
    (RoughLogSVModel.RoughVolterraModel.continuous_driftTiltScalar p Mconst).comp
      ((continuous_apply ()).comp continuous_snd)
  simpa [driftTiltVec] using h

/-- Continuity of the constant-tilted Brownian driver along each path. -/
lemma continuous_constBrownian_model (p : ModelParams) (M : RoughVolterraModel p)
    (Mconst : ℝ) (ω : M.Ω) :
    Continuous fun t : ℝ≥0 => constBrownian p M.B M.σ Mconst t ω := by
  have hint_cont : Continuous fun t : ℝ≥0 =>
      ∫ s in Ioc 0 (min t (horizon p)), M.σ s ω ∂timeMeasure :=
    MathFinLib.ItoIntegralL2.continuous_setIntegral_timeMeasure_Ioc
      (F := fun (_ : ℝ≥0) (s : ℝ≥0) => M.σ s ω)
      ((M.hσc ω).comp continuous_snd) continuous_const
      (continuous_id.min continuous_const)
  have hweighted : Continuous fun t : ℝ≥0 => weightedDriver p M.B t ω := by
    simp only [weightedDriver]
    exact (continuous_const.mul (M.hBc 0 ω)).add
      (continuous_const.mul (M.hBc 1 ω))
  have hshare : Continuous fun t : ℝ≥0 => shareBrownian p M.B M.σ t ω := by
    have hfun : (fun t : ℝ≥0 => shareBrownian p M.B M.σ t ω) =
        fun t => weightedDriver p M.B t ω -
          (p.β / p.ϑ) * ∫ s in Ioc 0 (min t (horizon p)), M.σ s ω ∂timeMeasure := by
      funext t
      rfl
    rw [hfun]
    exact hweighted.sub (continuous_const.mul hint_cont)
  have hfun2 : (fun t : ℝ≥0 => constBrownian p M.B M.σ Mconst t ω) =
      fun t => shareBrownian p M.B M.σ t ω - Mconst * (min t (horizon p) : ℝ) := by
    funext t
    rfl
  rw [hfun2]
  exact hshare.sub (continuous_const.mul
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

/-- Convert a Volterra solution stated with the model kernel `kernel p` to the fractional kernel
`fractionalKernel p.α` used by `RoughLogSVStep2`. -/
lemma isVolterraSolution_fractionalKernel_of_kernel
    {p : ModelParams} {M : RoughVolterraModel p} {Mconst : ℝ}
    {hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst)}
    {hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
      M.ℱ (constTiltMeasure p M Mconst)}
    (hSol : letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob;
      IsVolterraSolution hBM
        (convCoeff (kernel p) (driftTiltVec p Mconst))
        (convCoeff (kernel p) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ)) :
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob;
      IsVolterraSolution hBM
        (convCoeff (fractionalKernel p.α) (driftTiltVec p Mconst))
        (convCoeff (fractionalKernel p.α) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
  letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
  rw [fractionalKernel_eq_kernel p]
  exact hSol

/-- **Singular-kernel `resolventZ` bridge field from a tilted Volterra solution.**

Given a probability measure `Q_M = constTiltMeasure p M Mconst`, a Brownian driver `B_M` under
`Q_M`, and a solution `hSol` of the tilted singular Volterra equation with kernel
`K_{p.α}` (`0 < p.α < 1`), the hypotheses `hEq` (simultaneous-in-time Volterra equation) and
`hStoch` (singular stochastic-Fubini / convolution associativity) yield the exact `resolventZ`
field of `RoughVolterraBridge`: an unconvolved process `Z` with Itô differential
`dZ = rateZ dt + noiseZ dB_M`, starting at zero, and equal to the first-kind resolvent transform
of `σ - σ₀`. -/
theorem exists_resolventZ_of_singular_solution
    (p : ModelParams) (M : RoughVolterraModel p) (Mconst : ℝ)
    (hAM : 0 < p.A_M Mconst)
    (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
    (hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
      M.ℱ (constTiltMeasure p M Mconst))
    (hα1 : p.α < 1)
    (hSol : letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      IsVolterraSolution hBM
        (convCoeff (fractionalKernel p.α) (driftTiltVec p Mconst))
        (convCoeff (fractionalKernel p.α) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ))
    (hEq : letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      SimultaneousVolterraEquation hSol)
    (hStoch : letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      StochasticConvolutionIdentity hSol (scalarVolVec_continuous p)) :
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    ∃ Z : ℝ≥0 → M.Ω → ℝ,
      HasItoDifferential hBM (horizon p) Z (rateZ p M Mconst) (noiseZ p M) ∧
      (∀ᵐ ω ∂(constTiltMeasure p M Mconst), Z 0 ω = 0) ∧
      (∀ᵐ ω ∂(constTiltMeasure p M Mconst), ∀ u ∈ Icc (0 : ℝ) p.T,
        Z (Real.toNNReal u) ω =
          if p.α < 1 then resolventZ p.α (fun r => M.σ (Real.toNNReal r) ω - p.σ₀) u
          else M.σ (Real.toNNReal u) ω - p.σ₀) := by
  letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
  have hb_cont : Continuous fun q : ℝ≥0 × (Unit → ℝ) =>
      driftTiltVec p Mconst q.1 q.2 () := driftTiltVec_continuous p Mconst
  have hσ_cont : ∀ j : Unit, Continuous fun q : ℝ≥0 × (Unit → ℝ) =>
      scalarVolVec p q.1 q.2 () j := scalarVolVec_continuous p
  have hg_cont : ∀ ω : M.Ω, Continuous fun t : ℝ≥0 =>
      (fun (_ : ℝ≥0) (_ : M.Ω) (_ : Unit) => p.σ₀) t ω () := by
    intro ω
    simpa only using (continuous_const : Continuous fun _ : ℝ≥0 => p.σ₀)
  have hBMc : ∀ j : Unit, ∀ ω : M.Ω, Continuous fun t : ℝ≥0 =>
      (fun _ : Unit => constBrownian p M.B M.σ Mconst) j t ω :=
    fun _ ω => continuous_constBrownian_model p M Mconst ω
  have hInv := resolvent_inversion_ae_forall_of_stochastic_convolution
    (hB := hBM) (T := horizon p) (α := p.α) (hBc := hBMc)
    p.α_pos hα1 hb_cont hσ_cont hg_cont hSol hEq hStoch
  have hInv' : ∀ᵐ ω ∂(constTiltMeasure p M Mconst), ∀ t ≤ horizon p,
      volterraSolutionZ hBM (horizon p) (driftTiltVec p Mconst) (scalarVolVec p)
        (sigmaProcess M.σ) hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv p.α (fun u => M.σ u ω - p.σ₀) t := by
    simpa only [sigmaProcess, Pi.sub_apply] using hInv
  let Z : ℝ≥0 → M.Ω → ℝ := volterraSolutionZ hBM (horizon p)
    (driftTiltVec p Mconst) (scalarVolVec p) (sigmaProcess M.σ)
    hSol.adapted hSol.continuous hσ_cont
  let aZ : ℝ≥0 → M.Ω → ℝ := rateZ p M Mconst
  let σZ : Unit → ℝ≥0 → M.Ω → ℝ := noiseZ p M
  have haZ_ad : StronglyAdapted M.ℱ aZ := by
    intro s
    unfold aZ rateZ
    exact (RoughLogSVModel.RoughVolterraModel.continuous_driftTiltScalar p Mconst).comp_stronglyMeasurable
      (M.hσad s)
  have haZ_c : ∀ ω, Continuous fun s : ℝ≥0 => aZ s ω := by
    intro ω
    unfold aZ rateZ
    exact (RoughLogSVModel.RoughVolterraModel.continuous_driftTiltScalar p Mconst).comp (M.hσc ω)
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
  let Zito : ℝ≥0 → M.Ω → ℝ := itoUnconvolvedProcess hBM (horizon p) aZ σZ hσZ
  have hIto0 : HasItoDifferential hBM (horizon p) Zito aZ σZ := by
    simpa [Zito, hσZ] using hasItoDifferential_itoUnconvolvedProcess
      (hB := hBM) (T := horizon p) (a := aZ) (σ := σZ)
      haZ_ad haZ_c hσZ_ad hσZ_c
  have hZ_eq_ito : ∀ t ω, Zito t ω = Z t ω := by
    intro t ω
    simp only [Zito, Z, volterraSolutionZ, volterraZ, itoUnconvolvedProcess,
      aZ, σZ, driftTiltVec, scalarVolVec, sigmaProcess]
    rfl
  have hItoZ : HasItoDifferential hBM (horizon p) Z (rateZ p M Mconst) (noiseZ p M) := by
    refine HasItoDifferential.congr hIto0 ?_ ?_ ?_
    · filter_upwards with ω
      intro t _
      exact hZ_eq_ito t ω
    · filter_upwards with ω; filter_upwards with s
      rfl
    · intro j; filter_upwards with ω; filter_upwards with s
      rfl
  have hZ0 : ∀ᵐ ω ∂(constTiltMeasure p M Mconst), Z 0 ω = 0 := by
    have h0 := itoUnconvolvedProcess_zero_ae (hB := hBM) (T := horizon p)
      (a := aZ) (σ := σZ) hBMc hσZ
    filter_upwards [h0] with ω hω
    rw [← hZ_eq_ito 0 ω]
    exact hω
  have hZinv : ∀ᵐ ω ∂(constTiltMeasure p M Mconst), ∀ u ∈ Icc (0 : ℝ) p.T,
      Z (Real.toNNReal u) ω =
        if p.α < 1 then resolventZ p.α (fun r => M.σ (Real.toNNReal r) ω - p.σ₀) u
        else M.σ (Real.toNNReal u) ω - p.σ₀ := by
    filter_upwards [hInv'] with ω hω
    intro u hu
    have htu : Real.toNNReal u ≤ horizon p := by
      rw [← NNReal.coe_le_coe]
      simp only [Real.coe_toNNReal u hu.1, horizon_coe]
      exact hu.2
    have hconv := hω (Real.toNNReal u) htu
    rw [ite_eq_left hα1]
    exact hconv.trans (resolventConv_eq_resolventZ hα1 hu.1)
  refine ⟨Z, hItoZ, hZ0, hZinv⟩

end ModelWrapper

end RoughLogSVSingularFubini
