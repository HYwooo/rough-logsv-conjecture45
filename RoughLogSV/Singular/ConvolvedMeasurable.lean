import RoughLogSV.Singular.Fubini
import RoughLogSV.Singular.NoSimultaneous
import MathFinLib.Probability.Brownian.SDE.VolterraKernel
import MathFinLib.Probability.Analysis.LpMulIsometry
import MathFinLib.Probability.Analysis.JointVersion
import MathFinLib.Probability.Brownian.Ito.Filtered.PathCLM
import MathFinLib.Probability.Brownian.Ito.Filtered.HorizonConsistency
import MathFinLib.Probability.Brownian.Ito.AdaptedProcessToLp
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
# Measurability of the singular Volterra stochastic convolution
...
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularConvolvedMeasurable

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVSingularFubini
  RoughLogSVSingularNoSimultaneous
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc
  measurePreserving_sub_left_timeMeasure)

/-! ## Deterministic fractional-kernel estimates -/

noncomputable def fractionalKernelExt (α : ℝ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (α - 1) / Real.Gamma α else 0

lemma fractionalKernelExt_eq_fractionalKernel {α : ℝ} (hα1 : α < 1)
    (u s : ℝ≥0) :
    fractionalKernel α (u - s) = fractionalKernelExt α ((u : ℝ) - (s : ℝ)) := by
  by_cases h : (s : ℝ) < (u : ℝ)
  · have hsu : s < u := NNReal.coe_lt_coe.mp h
    have hpos : (0 : ℝ) < (u : ℝ) - (s : ℝ) := sub_pos.mpr h
    have hcoe : ((u - s : ℝ≥0) : ℝ) = (u : ℝ) - (s : ℝ) := NNReal.coe_sub hsu.le
    dsimp only [fractionalKernel, fractionalKernelR, fractionalKernelExt]
    rw [ite_eq_left hpos, hcoe]
  · have hle : u ≤ s := NNReal.coe_le_coe.mp (le_of_not_gt h)
    have hzero_nn : u - s = 0 := tsub_eq_zero_of_le hle
    have hreal : ¬ (0 : ℝ) < (u : ℝ) - (s : ℝ) := by
      have : (u : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hle
      linarith
    dsimp only [fractionalKernel, fractionalKernelR, fractionalKernelExt]
    rw [hzero_nn, ite_eq_right hreal]
    have hαexp : α - 1 ≠ 0 := by linarith
    simp only [NNReal.coe_zero]
    rw [Real.zero_rpow hαexp]
    simp

lemma fractionalKernelExt_measurable (α : ℝ) : Measurable (fractionalKernelExt α) := by
  unfold fractionalKernelExt
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_real_rpow_const (α - 1)).comp measurable_id).div_const _

/-- Truncation of `fractionalKernelExt α` to a bounded support, still an `L²` function for
`α > 1/2`. -/
noncomputable def kernelExtTrunc (α : ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  if x ≤ (t : ℝ) + 1 then fractionalKernelExt α x else 0

lemma kernelExtTrunc_measurable (α : ℝ) (t : ℝ≥0) :
    Measurable (kernelExtTrunc α t) := by
  unfold kernelExtTrunc
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (fractionalKernelExt_measurable α) measurable_const

lemma kernelExtTrunc_eq_fractionalKernelExt {α : ℝ} {t : ℝ≥0} {x : ℝ}
    (hx : x ≤ (t : ℝ) + 1) :
    kernelExtTrunc α t x = fractionalKernelExt α x := by
  dsimp only [kernelExtTrunc]
  rw [ite_eq_left hx]

lemma kernelExtTrunc_memLp {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) (t : ℝ≥0) :
    MemLp (kernelExtTrunc α t) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (kernelExtTrunc α t) volume :=
    (kernelExtTrunc_measurable α t).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  have hsquare_eq : (fun x : ℝ => kernelExtTrunc α t x ^ 2) =
      (Icc (0 : ℝ) ((t : ℝ) + 1)).indicator
        (fun x : ℝ => x ^ (2 * α - 2) / (Real.Gamma α) ^ 2) := by
    funext x
    unfold kernelExtTrunc fractionalKernelExt
    by_cases hx0 : 0 < x
    · by_cases hxt : x ≤ (t : ℝ) + 1
      · have hmem : x ∈ Icc (0 : ℝ) ((t : ℝ) + 1) := ⟨le_of_lt hx0, hxt⟩
        rw [ite_eq_left hx0, ite_eq_left hxt, Set.indicator_of_mem hmem]
        rw [div_pow, ← Real.rpow_natCast (x ^ (α - 1)) 2, ← Real.rpow_mul hx0.le]
        congr 2
        push_cast
        ring
      · have hmem : x ∉ Icc (0 : ℝ) ((t : ℝ) + 1) := fun h => hxt h.2
        rw [ite_eq_left hx0, ite_eq_right hxt, Set.indicator_of_notMem hmem]
        ring
    · by_cases hxzero : x = 0
      · subst x
        have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) ((t : ℝ) + 1) := ⟨le_refl _, by positivity⟩
        have hxle : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
        rw [ite_eq_left hxle, Set.indicator_of_mem hmem]
        rw [ite_eq_right hx0]
        have hαexp : 2 * α - 2 ≠ 0 := by linarith
        rw [Real.zero_rpow hαexp]
        ring
      · have hxneg : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hxzero
        have hmem : x ∉ Icc (0 : ℝ) ((t : ℝ) + 1) := fun h => by linarith [h.1]
        rw [Set.indicator_of_notMem hmem]
        have hxle : x ≤ (t : ℝ) + 1 := by linarith [t.coe_nonneg]
        rw [ite_eq_left hxle, ite_eq_right hx0]
        ring
  have hrpow : IntegrableOn (fun x : ℝ => x ^ (2 * α - 2))
      (Icc (0 : ℝ) ((t : ℝ) + 1)) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * α - 2))
  have hint_on : IntegrableOn
      (fun x : ℝ => x ^ (2 * α - 2) / (Real.Gamma α) ^ 2)
      (Icc (0 : ℝ) ((t : ℝ) + 1)) volume :=
    hrpow.div_const _
  have hint : Integrable
      ((Icc (0 : ℝ) ((t : ℝ) + 1)).indicator
        (fun x : ℝ => x ^ (2 * α - 2) / (Real.Gamma α) ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hint_on
  rw [hsquare_eq]
  exact hint

/-- Translation continuity in `L²(volume)` for a compactly supported real `L²` function. -/
lemma tendsto_integral_sq_comp_add_sub {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    Tendsto (fun d : ℝ => ∫ x : ℝ, (f (d + x) - f x) ^ 2 ∂volume) (𝓝 0) (𝓝 0) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let F : Lp ℝ 2 (volume : Measure ℝ) := hf.toLp f
  have hc : Continuous fun d : ℝ => DomAddAct.mk d +ᵥ F :=
    (DomAddAct.continuous_mk.comp continuous_id).vadd continuous_const
  have h0 := (hc.tendsto 0).sub_const F
  rw [show DomAddAct.mk (0 : ℝ) +ᵥ F = F by rw [DomAddAct.mk_zero, zero_vadd], sub_self] at h0
  have hnorm : Tendsto (fun d : ℝ => ‖((DomAddAct.mk d +ᵥ F) - F : Lp ℝ 2 volume)‖)
      (𝓝 0) (𝓝 0) := by
    simpa using h0.norm
  have hsq_norm : Tendsto (fun d : ℝ =>
      ‖((DomAddAct.mk d +ᵥ F) - F : Lp ℝ 2 volume)‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using hnorm.pow 2
  have hEq (d : ℝ) :
      ‖((DomAddAct.mk d +ᵥ F) - F : Lp ℝ 2 volume)‖ ^ 2 =
        ∫ x : ℝ, (f (d + x) - f x) ^ 2 ∂volume := by
    rw [lp_two_norm_sq]
    refine integral_congr_ae ?_
    have h1 : ⇑(DomAddAct.mk d +ᵥ F) =ᵐ[volume] fun x : ℝ => F (d + x) :=
      DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk d) F
    have h2 := hf.coeFn_toLp
    have hmp : MeasurePreserving (fun x : ℝ => d + x) volume volume :=
      measurePreserving_add_left volume d
    filter_upwards [Lp.coeFn_sub (DomAddAct.mk d +ᵥ F) F, h1, h2,
      hmp.quasiMeasurePreserving.ae_eq_comp h2] with x hsub h1 h2 h3
    have hmain : (⇑((DomAddAct.mk d +ᵥ F) - F) x) = f (d + x) - f x := by
      rw [hsub]
      simp only [Pi.sub_apply]
      rw [h1, h2]
      have h3' : (⇑F) (d + x) = f (d + x) := by
        simpa only [Function.comp_apply] using h3
      rw [h3']
    rw [hmain]
  simpa only [hEq] using hsq_norm

/-- The shift `u ↦ K_α(u - ·)` is continuous in `L²(0,t]` on `[0,t]` for `1/2 < α < 1`. -/
lemma tendsto_timeIntegral_sq_shift {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (t : ℝ≥0) {u0 : ℝ≥0} (hu0 : u0 ∈ Icc (0 : ℝ≥0) t) :
    Tendsto (fun u : ℝ≥0 =>
      ∫ s in Ioc 0 t,
        (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
      (𝓝[Icc (0 : ℝ≥0) t] u0) (𝓝 0) := by
  let g : ℝ → ℝ := kernelExtTrunc α t
  have hg_mem : MemLp g 2 (volume : Measure ℝ) :=
    kernelExtTrunc_memLp hαhalf hα1 t
  have hfull : Tendsto (fun d : ℝ => ∫ x : ℝ, (g (d + x) - g x) ^ 2 ∂volume)
      (𝓝 0) (𝓝 0) :=
    tendsto_integral_sq_comp_add_sub hg_mem
  have hd : Tendsto (fun u : ℝ≥0 => (u : ℝ) - (u0 : ℝ))
      (𝓝[Icc (0 : ℝ≥0) t] u0) (𝓝 0) := by
    have hcont : Continuous fun u : ℝ≥0 => (u : ℝ) - (u0 : ℝ) :=
      NNReal.continuous_coe.sub continuous_const
    have h0 : (u0 : ℝ) - (u0 : ℝ) = 0 := sub_self _
    rw [← h0]
    exact (hcont.continuousAt.tendsto).comp nhdsWithin_le_nhds
  have hfull_comp : Tendsto (fun u : ℝ≥0 =>
      ∫ x : ℝ, (g (((u : ℝ) - (u0 : ℝ)) + x) - g x) ^ 2 ∂volume)
      (𝓝[Icc (0 : ℝ≥0) t] u0) (𝓝 0) :=
    hfull.comp hd
  have hbound : ∀ᶠ u : ℝ≥0 in 𝓝[Icc (0 : ℝ≥0) t] u0,
      (∫ s in Ioc 0 t,
        (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
        ≤ ∫ x : ℝ, (g (((u : ℝ) - (u0 : ℝ)) + x) - g x) ^ 2 ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0t : 0 ≤ (u : ℝ) := u.coe_nonneg
    have hut : (u : ℝ) ≤ (t : ℝ) := hu.2
    let d : ℝ := (u : ℝ) - (u0 : ℝ)
    have hpt : ∀ s : ℝ≥0,
        fractionalKernel α (u - s) - fractionalKernel α (u0 - s) =
          fractionalKernelExt α (d + ((u0 : ℝ) - (s : ℝ))) -
            fractionalKernelExt α ((u0 : ℝ) - (s : ℝ)) := by
      intro s
      rw [fractionalKernelExt_eq_fractionalKernel hα1 u s,
        fractionalKernelExt_eq_fractionalKernel hα1 u0 s]
      have harg : (u : ℝ) - (s : ℝ) = d + ((u0 : ℝ) - (s : ℝ)) := by
        dsimp only [d]; ring
      rw [harg]
    have hstep1 : (∫ s in Ioc 0 t,
        (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
        = ∫ s in (0 : ℝ)..(t : ℝ),
          (fractionalKernelExt α (d + ((u0 : ℝ) - s)) -
            fractionalKernelExt α ((u0 : ℝ) - s)) ^ 2 := by
      have hcongr : (∫ s in Ioc 0 t,
          (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
          = ∫ s in Ioc 0 t, (fun x : ℝ =>
              (fractionalKernelExt α (d + ((u0 : ℝ) - x)) -
                fractionalKernelExt α ((u0 : ℝ) - x)) ^ 2) (s : ℝ) ∂timeMeasure := by
        exact setIntegral_congr_fun measurableSet_Ioc (fun s _ => by rw [hpt s])
      rw [hcongr]
      exact MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral
        (a := (0 : ℝ≥0)) (b := t) zero_le (g := fun x : ℝ =>
          (fractionalKernelExt α (d + ((u0 : ℝ) - x)) -
            fractionalKernelExt α ((u0 : ℝ) - x)) ^ 2)
    have hstep2 : (∫ s in (0 : ℝ)..(t : ℝ),
          (fractionalKernelExt α (d + ((u0 : ℝ) - s)) -
            fractionalKernelExt α ((u0 : ℝ) - s)) ^ 2)
        = ∫ y in ((u0 : ℝ) - (t : ℝ))..(u0 : ℝ),
          (fractionalKernelExt α (d + y) - fractionalKernelExt α y) ^ 2 := by
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun y : ℝ =>
          (fractionalKernelExt α (d + y) - fractionalKernelExt α y) ^ 2)
        (u0 : ℝ) (a := (0 : ℝ)) (b := (t : ℝ))
      simpa only [sub_zero] using h
    have hle : (u0 : ℝ) - (t : ℝ) ≤ (u0 : ℝ) := by linarith [t.coe_nonneg]
    have hstep3 : (∫ y in ((u0 : ℝ) - (t : ℝ))..(u0 : ℝ),
          (fractionalKernelExt α (d + y) - fractionalKernelExt α y) ^ 2)
        = ∫ y in ((u0 : ℝ) - (t : ℝ))..(u0 : ℝ), (g (d + y) - g y) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hle] at hy
      have hy_le_t : y ≤ (t : ℝ) := by
        have := hy.2.trans hu0.2
        exact this
      have hyd_le_t : d + y ≤ (t : ℝ) := by
        have := hy.2
        dsimp only [d]
        linarith [hu0.2, hy.2, hut, hu0t]
      have hy_lt : y < (t : ℝ) + 1 := by linarith
      have hyd_lt : d + y < (t : ℝ) + 1 := by linarith
      dsimp only [g]
      rw [kernelExtTrunc_eq_fractionalKernelExt (le_of_lt hy_lt),
        kernelExtTrunc_eq_fractionalKernelExt (le_of_lt hyd_lt)]
    have hstep4 : (∫ y in ((u0 : ℝ) - (t : ℝ))..(u0 : ℝ), (g (d + y) - g y) ^ 2)
        ≤ ∫ x : ℝ, (g (d + x) - g x) ^ 2 ∂volume := by
      rw [intervalIntegral.integral_of_le hle]
      have hg_shift : MemLp (fun x : ℝ => g (d + x)) 2 (volume : Measure ℝ) := by
        have h := hg_mem.comp_measurePreserving
          (measurePreserving_add_left (volume : Measure ℝ) d)
        simpa [Function.comp_def] using h
      have hdiff : MemLp (fun x : ℝ => g (d + x) - g x) 2 (volume : Measure ℝ) :=
        hg_shift.sub hg_mem
      have hint_sq : Integrable (fun x : ℝ => (g (d + x) - g x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).1 hdiff
      exact setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun x => sq_nonneg _)
    exact hstep1.trans_le (hstep2.trans_le (hstep3.trans_le hstep4))
  refine squeeze_zero' (Filter.Eventually.of_forall fun u =>
    integral_nonneg fun s => sq_nonneg _) hbound ?_
  simpa only [sub_self] using hfull_comp

lemma fractionalKernel_zero {α : ℝ} (hα1 : α < 1) : fractionalKernel α 0 = 0 := by
  dsimp only [fractionalKernel, fractionalKernelR]
  have hαexp : α - 1 ≠ 0 := by linarith
  simp only [NNReal.coe_zero]
  rw [Real.zero_rpow hαexp]
  simp

lemma fractionalKernel_sq_eq_rpow {α : ℝ} (hαhalf : 1 / 2 < α) (s : ℝ≥0) :
    (fractionalKernel α s) ^ 2 =
      ((Real.Gamma α)⁻¹) ^ 2 * (((s : ℝ) ^ (α - 1 / 2 - 1 / 2)) ^ 2) := by
  dsimp only [fractionalKernel, fractionalKernelR]
  have hExp : α - 1 = α - 1 / 2 - 1 / 2 := by ring
  rw [hExp]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hΓ]

/-- The squared fractional kernel is integrable on `(0,T]`. -/
lemma integrableOn_sq_fractionalKernel {α : ℝ} (hαhalf : 1 / 2 < α) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) (Ioc 0 T) timeMeasure := by
  have hH : 0 < α - 1 / 2 := by linarith
  have h := integrableOn_sq_rpow_kernel hH (Real.Gamma α)⁻¹ T
  refine IntegrableOn.congr_fun h ?_ measurableSet_Ioc
  intro s hs
  have hsq := fractionalKernel_sq_eq_rpow (α := α) hαhalf s
  dsimp only
  rw [hsq]
  ring

/-- The squared shifted kernel is integrable on `(0,t]` when `u ≤ t`. -/
lemma integrableOn_sq_fractionalKernel_shift {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {u t : ℝ≥0} (_hu : u ≤ t) :
    IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
      (Ioc 0 t) timeMeasure := by
  have hgu : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) (Ioc 0 u) timeMeasure :=
    integrableOn_sq_fractionalKernel hαhalf u
  have hshift_u : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
      (Ioc 0 u) timeMeasure := by
    have h := (measurePreserving_sub_left_timeMeasure u).integrable_comp_of_integrable
      (g := fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) hgu
    change Integrable (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
      (timeMeasure.restrict (Ioc 0 u)) at h
    exact h
  have h_ind : Integrable ((Ioc (0 : ℝ≥0) u).indicator
      (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)) timeMeasure :=
    hshift_u.integrable_indicator measurableSet_Ioc
  have h_ind_t : IntegrableOn ((Ioc (0 : ℝ≥0) u).indicator
      (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)) (Ioc 0 t) timeMeasure :=
    h_ind.mono_measure Measure.restrict_le_self
  refine IntegrableOn.congr_fun h_ind_t ?_ measurableSet_Ioc
  intro s hs
  by_cases hsu : s ∈ Ioc (0 : ℝ≥0) u
  · rw [Set.indicator_of_mem hsu]
  · have hnotle : ¬ s ≤ u := by
      intro hle
      exact hsu ⟨hs.1, hle⟩
    have hzero : u - s = 0 := tsub_eq_zero_of_le (le_of_lt (lt_of_not_ge hnotle))
    rw [Set.indicator_of_notMem hsu]
    change (0 : ℝ) = (fractionalKernel α (u - s)) ^ 2
    rw [hzero, fractionalKernel_zero hα1]
    ring


/-! ## A generic predictable bounded random factor times a deterministic kernel -/

/-- Squared mean energy of `k(s) σ_s(ω)` is bounded by `C² ∫ k(s)² ds` for a bounded
predictable factor. This is the random-factor version of `lintegral_shift_mul_bdd_le`. -/
lemma lintegral_mul_sq_bdd_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {k : ℝ≥0 → ℝ} (hk : Measurable k) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) (T : ℝ≥0)
    (hk_int : IntegrableOn (fun s => (k s) ^ 2) (Ioc 0 T) timeMeasure) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T,
        ENNReal.ofReal ((k s * σ s ω) ^ 2) ∂timeMeasure ∂μ
      ≤ ENNReal.ofReal (C ^ 2 * ∫ s in Ioc 0 T, (k s) ^ 2 ∂timeMeasure) := by
  have hkpred : IsStronglyPredictable ℱ (fun s (_ : Ω) => k s) :=
    isStronglyPredictable_of_time ℱ hk.stronglyMeasurable
  have hψ_pred : IsStronglyPredictable ℱ (fun s ω => k s * σ s ω) :=
    hkpred.mul hσ_pred
  have hm : Measurable (Function.uncurry fun s ω => k s * σ s ω) :=
    (hψ_pred.mono ℱ.predictable_le_prod).measurable
  rw [lintegral_lintegral_swap
    ((hm.comp measurable_swap).pow_const 2).ennreal_ofReal.aemeasurable]
  have hinner : ∀ s : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal ((k s * σ s ω) ^ 2) ∂μ)
        ≤ ENNReal.ofReal (C ^ 2 * (k s) ^ 2) := by
    intro s
    have hsqσ : ∀ ω, (σ s ω) ^ 2 ≤ C ^ 2 := by
      intro ω
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hσ_bd s ω)
    have hpt : ∀ ω, ENNReal.ofReal ((k s * σ s ω) ^ 2)
        ≤ ENNReal.ofReal (C ^ 2 * (k s) ^ 2) := by
      intro ω
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      calc
        (k s) ^ 2 * (σ s ω) ^ 2 ≤ (k s) ^ 2 * C ^ 2 :=
              mul_le_mul_of_nonneg_left (hsqσ ω) (sq_nonneg _)
        _ = C ^ 2 * (k s) ^ 2 := by ring
    have hconst : (∫⁻ _ : Ω, ENNReal.ofReal (C ^ 2 * (k s) ^ 2) ∂μ)
        = ENNReal.ofReal (C ^ 2 * (k s) ^ 2) := by
      rw [lintegral_const, measure_univ, mul_one]
    exact (lintegral_mono hpt).trans_eq hconst
  have hmono : (∫⁻ s in Ioc 0 T, ∫⁻ ω,
        ENNReal.ofReal ((k s * σ s ω) ^ 2) ∂μ ∂timeMeasure)
      ≤ ∫⁻ s in Ioc 0 T, ENNReal.ofReal (C ^ 2 * (k s) ^ 2) ∂timeMeasure :=
    lintegral_mono hinner
  have hint : IntegrableOn (fun s : ℝ≥0 => C ^ 2 * (k s) ^ 2) (Ioc 0 T) timeMeasure :=
    hk_int.const_mul (C ^ 2)
  have hR : (∫⁻ s in Ioc 0 T, ENNReal.ofReal (C ^ 2 * (k s) ^ 2) ∂timeMeasure)
      = ENNReal.ofReal (C ^ 2 * ∫ s in Ioc 0 T, (k s) ^ 2 ∂timeMeasure) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun s => by positivity)]
    rw [integral_const_mul]
  exact hmono.trans_eq hR

/-- `MemLp` in the predictable `L²` space of `k(s) σ_s(ω)` for bounded predictable `σ`. -/
lemma memLp_mul_bdd
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {k : ℝ≥0 → ℝ} (hk : Measurable k) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) (T : ℝ≥0)
    (hk_int : IntegrableOn (fun s => (k s) ^ 2) (Ioc 0 T) timeMeasure) :
    MemLp (Function.uncurry fun s ω => k s * σ s ω) 2
      (trimMeasureT (μ := μ) T ℱ) := by
  have hkpred : IsStronglyPredictable ℱ (fun s (_ : Ω) => k s) :=
    isStronglyPredictable_of_time ℱ hk.stronglyMeasurable
  have hψ_pred : IsStronglyPredictable ℱ (fun s ω => k s * σ s ω) :=
    hkpred.mul hσ_pred
  refine memLp_trimMeasureT_of_energy_lt_top (μ := μ) (T := T) hψ_pred ?_
  refine (lintegral_mul_sq_bdd_le (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hk hC hσ_bd T
    hk_int).trans_lt ?_
  exact ENNReal.ofReal_lt_top

/-- Bounded predictable factor times the shifted fractional kernel is in predictable `L²`. -/
lemma memLp_fractionalKernel_shift_bdd
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {C : ℝ} (hC : 0 ≤ C) (hσ_bd : ∀ s ω, |σ s ω| ≤ C)
    {T u : ℝ≥0} (hu : u ≤ T) :
    MemLp (Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω) 2
      (trimMeasureT (μ := μ) T ℱ) := by
  have hk : Measurable fun s : ℝ≥0 => fractionalKernel α (u - s) :=
    (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
  exact memLp_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hk hC hσ_bd T
    (integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu)

/-- The `L²(trim_T)` class of `K_α(u - ·) σ`. -/
noncomputable def shiftMulLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) {T u : ℝ≥0} (hu : u ≤ T) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  (memLp_fractionalKernel_shift_bdd (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu).toLp
    (Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω)

lemma coeFn_shiftMulLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) {T u : ℝ≥0} (hu : u ≤ T) :
    ⇑(shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu)
      =ᵐ[trimMeasureT (μ := μ) T ℱ]
        Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω :=
  MemLp.coeFn_toLp _


/-- The shift family `u ↦ K_α(u - ·) σ` as a curve in the predictable `L²` space, extended
by zero past the horizon. -/
noncomputable def shiftMulLpFamily
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) (T u : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  if hu : u ≤ T then
    shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu
  else 0

lemma shiftMulLpFamily_eq_of_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) {T u : ℝ≥0} (hu : u ≤ T) :
    shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd T u
      = shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu := by
  simp only [shiftMulLpFamily, dite_eq_left hu]

/-- Squared `L²` distance of two shifted-kernel classes is bounded by the deterministic shifted
kernel difference. -/
lemma norm_sq_shiftMulLp_sub_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) {T u u0 : ℝ≥0} (hu : u ≤ T) (hu0 : u0 ≤ T) :
    ‖shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu
        - shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu0‖ ^ 2
      ≤ C ^ 2 * ∫ s in Ioc 0 T,
          (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure := by
  let k : ℝ≥0 → ℝ := fun s => fractionalKernel α (u - s) - fractionalKernel α (u0 - s)
  have hk_meas : Measurable k :=
    ((fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)).sub
      ((fractionalKernel_measurable α).comp (measurable_const.sub measurable_id))
  have hk_int : IntegrableOn (fun s => (k s) ^ 2) (Ioc 0 T) timeMeasure := by
    have h1 : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
        (Ioc 0 T) timeMeasure :=
      integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu
    have h2 : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u0 - s)) ^ 2)
        (Ioc 0 T) timeMeasure :=
      integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu0
    have hdom : IntegrableOn (fun s : ℝ≥0 =>
        2 * ((fractionalKernel α (u - s)) ^ 2 + (fractionalKernel α (u0 - s)) ^ 2))
        (Ioc 0 T) timeMeasure := (h1.add h2).const_mul 2
    have hmeas : AEStronglyMeasurable (fun s : ℝ≥0 => (k s) ^ 2)
        (timeMeasure.restrict (Ioc 0 T)) :=
      ((hk_meas.pow_const 2).aestronglyMeasurable)
    refine hdom.mono' hmeas ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [k]
    nlinarith [sq_nonneg (fractionalKernel α (u - s) -
      fractionalKernel α (u0 - s)), sq_nonneg (fractionalKernel α (u - s) +
      fractionalKernel α (u0 - s))]
  have hmem := memLp_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hk_meas hC hσ_bd T hk_int
  have hEq : shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu
      - shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu0
      = hmem.toLp (Function.uncurry fun s ω => k s * σ s ω) := by
    rw [shiftMulLp, shiftMulLp]
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards with p
    change fractionalKernel α (u - p.1) * σ p.1 p.2
        - fractionalKernel α (u0 - p.1) * σ p.1 p.2
      = (fractionalKernel α (u - p.1) - fractionalKernel α (u0 - p.1)) * σ p.1 p.2
    ring
  rw [hEq]
  -- norm square via lintegral bound
  have hsm : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry fun s ω => k s * σ s ω) :=
    ((isStronglyPredictable_of_time ℱ hk_meas.stronglyMeasurable).mul hσ_pred)
  have hnorm := enorm_toLp_sq (μ := μ) (ℱ := ℱ) (T := T) hsm hmem
  have hbound := lintegral_mul_sq_bdd_le (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hk_meas hC hσ_bd T hk_int
  have hreal : ‖(hmem.toLp (Function.uncurry fun s ω => k s * σ s ω))‖ ^ 2
      ≤ C ^ 2 * ∫ s in Ioc 0 T, (k s) ^ 2 ∂timeMeasure := by
    let x : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
      hmem.toLp (Function.uncurry fun s ω => k s * σ s ω)
    have hsq (z : ℝ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg z), sq_abs]
    have hfin : ‖x‖ₑ ^ 2
        ≤ ENNReal.ofReal (C ^ 2 * ∫ s in Ioc 0 T, (k s) ^ 2 ∂timeMeasure) := by
      rw [hnorm]
      refine le_trans (le_of_eq ?_) hbound
      refine lintegral_congr fun ω => lintegral_congr fun s => ?_
      rw [Function.uncurry_apply_pair, hsq]
    have hnorm_e : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
      rw [← ofReal_norm x, ← ENNReal.ofReal_pow (norm_nonneg x)]
    have hfin' : ENNReal.ofReal (‖x‖ ^ 2)
        ≤ ENNReal.ofReal (C ^ 2 * ∫ s in Ioc 0 T, (k s) ^ 2 ∂timeMeasure) := by
      rwa [← hnorm_e]
    have hnonneg : 0 ≤ C ^ 2 * ∫ s in Ioc 0 T, (k s) ^ 2 ∂timeMeasure := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).1 hfin'
  simpa only [k] using hreal

/-- Continuity of the shifted-kernel curve in predictable `L²` on `[0,T]`. -/
lemma continuousOn_shiftMulLpFamily
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) (T : ℝ≥0) :
    ContinuousOn (fun u : ℝ≥0 =>
      shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd T u)
      (Icc 0 T) := by
  intro u0 hu0
  have hu0T : u0 ≤ T := hu0.2
  let l := 𝓝[Icc (0 : ℝ≥0) T] u0
  let φ : ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) := fun u =>
    shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd T u
  let φ0 : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu0T
  have hφ0 : φ u0 = φ0 :=
    shiftMulLpFamily_eq_of_le (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu0T
  have hI : Tendsto (fun u : ℝ≥0 =>
      ∫ s in Ioc 0 T,
        (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
      l (𝓝 0) :=
    tendsto_timeIntegral_sq_shift hαhalf hα1 T hu0
  have hCI : Tendsto (fun u : ℝ≥0 => C ^ 2 * ∫ s in Ioc 0 T,
        (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
      l (𝓝 0) := by
    simpa using hI.const_mul (C ^ 2)
  have hsq : Tendsto (fun u : ℝ≥0 => ‖φ u - φ0‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun u => sq_nonneg _) ?_ hCI
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [show φ u = shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu.2 from
      shiftMulLpFamily_eq_of_le (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu.2]
    exact norm_sq_shiftMulLp_sub_le (μ := μ) (ℱ := ℱ) (σ := σ)
      hσ_pred hαhalf hα1 hC hσ_bd hu.2 hu0T
  have hsqrt : Tendsto (fun u : ℝ≥0 => Real.sqrt (‖φ u - φ0‖ ^ 2)) l (𝓝 0) := by
    have hcomp : Tendsto (fun u : ℝ≥0 => Real.sqrt (‖φ u - φ0‖ ^ 2)) l
        (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Real.sqrt_zero] using hcomp
  have hnorm : Tendsto (fun u : ℝ≥0 => ‖φ u - φ0‖) l (𝓝 0) := by
    refine hsqrt.congr' ?_
    filter_upwards with u
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hφ_tend : Tendsto φ l (𝓝 φ0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hnorm
  change Tendsto φ l (𝓝 (φ u0))
  rw [hφ0]
  exact hφ_tend


/-- The shifted fractional kernel times a bounded predictable scalar factor is pathwise square
integrable on every horizon `t ≥ u`. -/
lemma pathwiseSquareIntegrable_shiftMul
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) {T u : ℝ≥0} (hu : u ≤ T) :
    PathwiseSquareIntegrable ℱ T (fun s ω => fractionalKernel α (u - s) * σ s ω) := by
  refine ⟨?_, ?_⟩
  · have hk : Measurable fun s : ℝ≥0 => fractionalKernel α (u - s) :=
      (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
    exact (isStronglyPredictable_of_time ℱ hk.stronglyMeasurable).mul hσ_pred
  · intro ω
    have hk : Measurable fun s : ℝ≥0 => fractionalKernel α (u - s) :=
      (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
    have h1 : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
        (Ioc 0 T) timeMeasure :=
      integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu
    have hdom : Integrable (fun s : ℝ≥0 => C ^ 2 * (fractionalKernel α (u - s)) ^ 2)
        (timeMeasureT T) := by
      change Integrable (fun s : ℝ≥0 => C ^ 2 * (fractionalKernel α (u - s)) ^ 2)
        (timeMeasure.restrict (Ioc 0 T))
      exact h1.const_mul (C ^ 2)
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ≥0 => (fractionalKernel α (u - s) * σ s ω) ^ 2) (timeMeasureT T) := by
      change AEStronglyMeasurable
        (fun s : ℝ≥0 => (fractionalKernel α (u - s) * σ s ω) ^ 2)
        (timeMeasure.restrict (Ioc 0 T))
      exact ((hk.mul (MathFinLib.FilteredIto.IsStronglyPredictable.measurable_path hσ_pred ω)).pow_const 2).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hσsq : (σ s ω) ^ 2 ≤ C ^ 2 := by
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hσ_bd s ω)
    nlinarith [sq_nonneg (fractionalKernel α (u - s))]

/-- **Jointly measurable version of the local Itô integral with a shifted fractional kernel.**
On `[0,T]`, the canonical horizon `u` local integral of `K_α(u - ·) σ` coincides almost surely
with a jointly measurable process `V(u,ω)`. The version is obtained from the path-valued Itô
integral map `itoPathCLM` and `Lp.exists_jointVersion`. -/
theorem exists_jointlyMeasurable_shifted_localIto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {C : ℝ} (hC : 0 ≤ C) (hσ_bd : ∀ s ω, |σ s ω| ≤ C) (T : ℝ≥0) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      ∀ u ≤ T, V u =ᵐ[μ] localItoMod hB
        (pathwiseSquareIntegrable_shiftMul (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred
          hαhalf hα1 hC hσ_bd (T := u) (u := u) le_rfl) u := by
  let A := Set.Icc (0 : ℝ≥0) T
  let ψ : A → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) := fun a =>
    shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd a.2.2
  have hψ_cont : Continuous ψ := by
    have h := (continuousOn_shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ)
      hσ_pred hαhalf hα1 hC hσ_bd T).domRestrict
    have hEq : (A.domRestrict fun u : ℝ≥0 =>
        shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd T u)
        = ψ := by
      funext a
      simp only [Set.domRestrict, ψ]
      exact shiftMulLpFamily_eq_of_le (μ := μ) (ℱ := ℱ) (σ := σ)
        hσ_pred hαhalf hα1 hC hσ_bd a.2.2
    rw [hEq] at h
    exact h
  have hψ_sm : StronglyMeasurable ψ := hψ_cont.stronglyMeasurable
  let F : A → Lp (C(Set.Icc (0 : ℝ≥0) T, ℝ)) 2 μ := fun a =>
    MathFinLib.FilteredIto.itoPathCLM hB T hBc (ψ a)
  have hF_cont : Continuous F :=
    (MathFinLib.FilteredIto.itoPathCLM hB T hBc).continuous.comp hψ_cont
  have hF_sm : StronglyMeasurable F := hF_cont.stronglyMeasurable
  obtain ⟨f, hf_sm, hf_u⟩ := MeasureTheory.Lp.exists_jointVersion (μ := μ)
    (p := 2) (E := C(Set.Icc (0 : ℝ≥0) T, ℝ)) hF_sm
  let idx : ℝ≥0 → A := fun u => Set.projIcc (0 : ℝ≥0) T zero_le u
  -- joint measurability of the candidate version
  have hW_meas : Measurable fun p : ℝ≥0 × Ω => f (idx p.1, p.2) (idx p.1) := by
    have hidx_meas : Measurable idx := continuous_projIcc.measurable
    have hmap : Measurable fun p : ℝ≥0 × Ω => (idx p.1, p.2) :=
      (hidx_meas.comp measurable_fst).prodMk measurable_snd
    have hf_comp : Measurable fun p : ℝ≥0 × Ω => f (idx p.1, p.2) :=
      hf_sm.measurable.comp hmap
    have hcont_eval : Continuous fun q :
        C(Set.Icc (0 : ℝ≥0) T, ℝ) × A => q.1 q.2 := continuous_eval
    exact hcont_eval.measurable.comp (hf_comp.prodMk (hidx_meas.comp measurable_fst))
  let Wfun : ℝ≥0 × Ω → ℝ := fun p => f (idx p.1, p.2) (idx p.1)
  let Vfun : ℝ≥0 × Ω → ℝ :=
    {p : ℝ≥0 × Ω | p.1 ≤ T}.piecewise Wfun (fun _ => 0)
  let V : ℝ≥0 → Ω → ℝ := fun u ω => Vfun (u, ω)
  refine ⟨V, ?_, ?_⟩
  · have hEq : Function.uncurry V = Vfun := rfl
    rw [hEq]
    exact Measurable.piecewise
      (measurableSet_le measurable_fst measurable_const) hW_meas measurable_const
  intro u hu
  let a : A := ⟨u, ⟨zero_le, hu⟩⟩
  have hidx_u : idx u = a := by
    ext
    simp [idx, a, Set.projIcc, hu]
  have hmem := memLp_fractionalKernel_shift_bdd (μ := μ) (ℱ := ℱ) (σ := σ)
    hσ_pred hαhalf hα1 hC hσ_bd hu
  have hψa : ψ a = hmem.toLp
      (Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω) := by
    simp only [ψ, a, shiftMulLp]
  have hσ_uT := pathwiseSquareIntegrable_shiftMul (μ := μ) (ℱ := ℱ) (σ := σ)
    hσ_pred hαhalf hα1 hC hσ_bd (T := T) (u := u) hu
  have hσ_u := pathwiseSquareIntegrable_shiftMul (μ := μ) (ℱ := ℱ) (σ := σ)
    hσ_pred hαhalf hα1 hC hσ_bd (T := u) (u := u) (le_refl u)
  have hf_path : ∀ᵐ ω ∂μ, ∀ s : A,
      f (a, ω) s = itoContinuousMod T B (ψ a) s.val ω := by
    filter_upwards [hf_u a,
      MathFinLib.FilteredIto.itoPathCLM_apply_ae hB T hBc (ψ a)] with ω hfu hpath
    intro s
    rw [hfu]
    exact hpath s
  have hloc_cont : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      localItoMod hB hσ_uT t ω = itoContinuousMod T B (ψ a) t ω := by
    have hcoe : ⇑(ψ a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω := by
      rw [hψa]
      exact MemLp.coeFn_toLp _
    exact localItoMod_eq_continuousMod hB hBc hσ_uT (ψ a) hcoe
  have hhor : ∀ᵐ ω ∂μ, ∀ t ≤ u,
      localItoMod hB hσ_u t ω = localItoMod hB hσ_uT t ω :=
    localItoMod_eq_of_le_horizon hB hBc hσ_u hσ_uT hu
  filter_upwards [hf_path, hloc_cont, hhor] with ω hp hc hh
  have hVval : V u ω = f (a, ω) a := by
    have hmem : (u, ω) ∈ {p : ℝ≥0 × Ω | p.1 ≤ T} := hu
    simp only [V, Vfun, Set.piecewise_eq_of_mem _ _ _ hmem, Wfun]
    rw [hidx_u]
  rw [hVval]
  have hpath_u : f (a, ω) a = itoContinuousMod T B (ψ a) u ω := hp ⟨u, ⟨zero_le, hu⟩⟩
  rw [hpath_u]
  exact (hc u hu).symm.trans (hh u (le_refl u)).symm

/-! ## Bound of a diffusion coefficient on a bounded state set -/

/-- A continuous diffusion coefficient is bounded on every compact time interval and bounded state
ball. -/
lemma exists_bound_sigma_coord
    {J : Type*} {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (T : ℝ≥0) {R : ℝ} (_hR : 0 ≤ R) (j : J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ x : ℝ, |x| ≤ R →
      |σc s (fun _ => x) () j| ≤ C := by
  let g : ℝ≥0 × ℝ → ℝ := fun p => σc p.1 (fun _ => p.2) () j
  have hg : Continuous g := by
    have hv : Continuous fun p : ℝ≥0 × ℝ => (fun _ : Unit => p.2 : Unit → ℝ) :=
      continuous_pi fun _ => continuous_snd
    exact (hσ_cont j).comp (continuous_fst.prodMk hv)
  have hK : IsCompact (Icc (0 : ℝ≥0) T ×ˢ Icc (-R) R) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs x hx => ?_⟩
  have hmem : (s, x) ∈ Icc (0 : ℝ≥0) T ×ˢ Icc (-R) R := ⟨hs, abs_le.mp hx⟩
  have hnorm : ‖g (s, x)‖ ≤ max C 0 := (hC (s, x) hmem).trans (le_max_left _ _)
  simpa only [g, Real.norm_eq_abs] using hnorm

/-! ## Jointly measurable version for bounded fractional-kernel Volterra solutions -/

/-- **Jointly measurable version of `convolvedMartingale` on bounded state paths.** Under a
uniform pathwise bound on `X`, the bounded predictability input of
`exists_jointlyMeasurable_shifted_localIto` applies to each component, and summing over the finite
Brownian index gives a jointly measurable version of `convolvedMartingale hSol`. -/
theorem exists_jointlyMeasurable_convolvedMartingale_of_bounded
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    {R : ℝ} (hR : 0 ≤ R)
    (hXbd : ∀ s, s ≤ T → ∀ ω, |X s ω ()| ≤ R) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      ∀ t ≤ T, V t =ᵐ[μ] convolvedMartingale hSol t := by
  -- a bounded predictable representative for each scalar diffusion component
  have hcomp : ∀ j : J, ∃ W : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry W) ∧
      ∀ t (ht : t ≤ T), W t =ᵐ[μ] localItoMod (hB.filtered j)
        (hSol.diffusion t ht () j) t := by
    intro j
    let σj : ℝ≥0 → Ω → ℝ := fun s ω => σc s (X s ω) () j
    have hσj_ad : StronglyAdapted ℱ σj := by
      intro s
      have hcont : Continuous fun x : Unit → ℝ => σc s x () j :=
        (hσ_cont j).comp (continuous_const.prodMk continuous_id)
      exact hcont.comp_stronglyMeasurable (hSol.adapted s)
    have hσj_cont : ∀ ω, Continuous fun s : ℝ≥0 => σj s ω := by
      intro ω
      exact (hσ_cont j).comp (continuous_id.prodMk (hSol.continuous ω))
    have hσj_pred : IsStronglyPredictable ℱ σj :=
      StronglyAdapted.isStronglyPredictable_of_leftContinuous hσj_ad
        fun ω _ => (hσj_cont ω).continuousWithinAt
    let τj : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ T then σj s ω else 0
    have hτj_eq_mul : τj = fun s ω => (if s ≤ T then (1 : ℝ) else 0) * σj s ω := by
      funext s ω
      by_cases hs : s ≤ T <;> simp [τj, hs]
    have hτj_pred : IsStronglyPredictable ℱ τj := by
      rw [hτj_eq_mul]
      have hint : IsStronglyPredictable ℱ
          (fun (s : ℝ≥0) (_ : Ω) => if s ≤ T then (1 : ℝ) else 0) :=
        isStronglyPredictable_of_time ℱ (f := fun s : ℝ≥0 =>
          if s ≤ T then (1 : ℝ) else 0)
          (Measurable.stronglyMeasurable
            (Measurable.ite measurableSet_Iic measurable_const measurable_const))
      exact hint.mul hσj_pred
    obtain ⟨C, hC0, hC⟩ := exists_bound_sigma_coord (σc := σc) hσ_cont T hR j
    have hτj_bd : ∀ s ω, |τj s ω| ≤ C := by
      intro s ω
      by_cases hs : s ≤ T
      · have hsI : s ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, hs⟩
        have hXb : |X s ω ()| ≤ R := hXbd s hs ω
        have hle := hC s hsI (X s ω ()) hXb
        simpa [τj, hs, σj] using hle
      · have hzero : τj s ω = 0 := by simp [τj, hs]
        rw [hzero, abs_zero]
        exact hC0
    obtain ⟨W, hWmeas, hW⟩ := exists_jointlyMeasurable_shifted_localIto
      (μ := μ) (ℱ := ℱ) (B := fun t ω => B j t ω) (hB.filtered j) (hBc j)
      hαhalf hα1 hτj_pred hC0 hτj_bd T
    refine ⟨W, hWmeas, fun t ht => ?_⟩
    filter_upwards [hW t ht] with ω hω
    have hτpath := pathwiseSquareIntegrable_shiftMul (μ := μ) (ℱ := ℱ) (σ := τj)
      hτj_pred hαhalf hα1 hC0 hτj_bd (T := t) (u := t) le_rfl
    -- the τj-shifted kernel agrees with the hSol diffusion kernel
    have hfun : (fun s ω => fractionalKernel α (t - s) * τj s ω)
        = fun s ω => convCoeff (fractionalKernel α) σc t s (X s ω) () j := by
      funext s ω
      by_cases hst : s ≤ t
      · have hsT : s ≤ T := hst.trans ht
        simp [τj, hsT, σj, convCoeff, Pi.smul_apply, smul_eq_mul]
      · have hts : t - s = 0 := tsub_eq_zero_of_le (le_of_not_ge hst)
        have hK0 : fractionalKernel α (t - s) = 0 := by
          rw [hts]
          exact fractionalKernel_zero hα1
        simp [convCoeff, Pi.smul_apply, smul_eq_mul, hK0]
    have hcongr := localItoMod_congr_fun (hB := hB.filtered j) (T := t) (t := t) hfun hτpath
      (hSol.diffusion t ht () j) ω
    rw [hω, hcongr]
  choose W hWmeas hW using hcomp
  let V : ℝ≥0 → Ω → ℝ := fun t ω => ∑ j, W j t ω
  refine ⟨V, ?_, ?_⟩
  · have hsum : Function.uncurry V =
        fun p : ℝ≥0 × Ω => ∑ j, (Function.uncurry (W j)) p := by
      funext p
      rfl
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun j _ => hWmeas j
  · intro t ht
    have hall : ∀ᵐ ω ∂μ, ∀ j, W j t ω = localItoMod (hB.filtered j)
        (hSol.diffusion t ht () j) t ω :=
      ae_all_iff.2 fun j => hW j t ht
    filter_upwards [hall] with ω hω
    simp only [V, convolvedMartingale, dite_eq_left ht]
    exact Finset.sum_congr rfl fun j _ => hω j

/-! ## Fixed-time measurability and reduction to pathwise continuity -/

/-- At each fixed time, `convolvedMartingale hSol t` is measurable in the underlying path. -/
lemma measurable_convolvedMartingale_time
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (t : ℝ≥0) :
    Measurable (convolvedMartingale hSol t) := by
  by_cases ht : t ≤ T
  · unfold convolvedMartingale
    simp only [dite_eq_left ht]
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    have hpred := localItoMod_isStronglyPredictable (hB.filtered j) (hBc j)
      (hSol.diffusion t ht () j)
    exact (hpred.stronglyAdapted t).mono (ℱ.le t) |>.measurable
  · unfold convolvedMartingale
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    simp only [dite_eq_right ht]
    exact measurable_const

/-- **Exact joint measurability under pathwise continuity.** If the canonical singular
convolution has continuous paths for every outcome, then `Measurable (Function.uncurry ...)` follows
from `measurable_uncurry_of_continuous_of_measurable` and fixed-time measurability. -/
theorem measurable_uncurry_convolvedMartingale_of_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hMcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 => convolvedMartingale hSol t ω) (Icc 0 T)) :
    Measurable (Function.uncurry fun t : ℝ≥0 => convolvedMartingale hSol t) := by
  let A := Set.Icc (0 : ℝ≥0) T
  let u : A → Ω → ℝ := fun a ω => convolvedMartingale hSol a.val ω
  have hu_cont : ∀ ω, Continuous fun a : A => u a ω := by
    intro ω
    have h := (continuousOn_iff_continuous_domRestrict.mp (hMcont ω))
    change Continuous (Set.domRestrict (Set.Icc (0 : ℝ≥0) T)
      (fun t : ℝ≥0 => convolvedMartingale hSol t ω))
    exact h
  have hu_meas : ∀ a : A, Measurable (u a) := fun a =>
    measurable_convolvedMartingale_time (B := B) (hB := hB) hBc hSol a.val
  have hU_meas : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hu_cont hu_meas
  -- extend from the subtype `Icc 0 T` to all of `ℝ≥0`, zero outside
  let idx : ℝ≥0 → A := fun t => Set.projIcc (0 : ℝ≥0) T zero_le t
  have hidx_meas : Measurable idx := continuous_projIcc.measurable
  have hW_meas : Measurable fun p : ℝ≥0 × Ω =>
      (Function.uncurry u) (idx p.1, p.2) := by
    have hmap : Measurable fun p : ℝ≥0 × Ω => (idx p.1, p.2) :=
      (hidx_meas.comp measurable_fst).prodMk measurable_snd
    exact hU_meas.comp hmap
  have hpiece : Measurable
      ({p : ℝ≥0 × Ω | p.1 ≤ T}.piecewise
        (fun p : ℝ≥0 × Ω => (Function.uncurry u) (idx p.1, p.2))
        (fun _ => (0 : ℝ))) :=
    Measurable.piecewise (measurableSet_le measurable_fst measurable_const)
      hW_meas measurable_const
  have hEq : Function.uncurry (fun t : ℝ≥0 => convolvedMartingale hSol t) =
      {p : ℝ≥0 × Ω | p.1 ≤ T}.piecewise
        (fun p : ℝ≥0 × Ω => (Function.uncurry u) (idx p.1, p.2))
        (fun _ => (0 : ℝ)) := by
    funext p
    by_cases hp : p.1 ≤ T
    · have hidx : idx p.1 = ⟨p.1, ⟨zero_le, hp⟩⟩ := by
        ext
        simp [idx, Set.projIcc, hp]
      rw [Set.piecewise_eq_of_mem _ _ _ hp]
      change convolvedMartingale hSol p.1 p.2 =
        (Function.uncurry u) (idx p.1, p.2)
      rw [hidx]
      rfl
    · have hnot : ¬ p.1 ≤ T := hp
      rw [Set.piecewise_eq_of_notMem _ _ _ hp]
      change convolvedMartingale hSol p.1 p.2 = 0
      unfold convolvedMartingale
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dite_eq_right hnot]
  rw [hEq]
  exact hpiece

/-- **Simultaneous Volterra equation under pathwise continuity of the convolved martingale.**
If the singular convolution has continuous paths for every outcome, the per-time almost-sure
equation of `hSol` upgrades to all times in `[0,T]` at once. -/
theorem simultaneousVolterraEquation_of_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hMcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 => convolvedMartingale hSol t ω) (Icc 0 T)) :
    SimultaneousVolterraEquation hSol := by
  have hper : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      (fun s => X s ω () - g s ω ()) t =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) t
          + convolvedMartingale hSol t ω := by
    intro t ht
    filter_upwards [hSol.equation t ht] with ω hω
    have hω := hω ()
    have hM : (∑ j, localItoMod (hB.filtered j)
        (hSol.diffusion t ht () j) t ω) = convolvedMartingale hSol t ω := by
      unfold convolvedMartingale
      simp [ht]
    rw [hM] at hω
    have hVol : (∫ s in Ioc 0 t, convCoeff (fractionalKernel α) b t s (X s ω) () ∂timeMeasure)
        = volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) t := by
      rfl
    rw [hVol] at hω
    linarith
  have hXcont : ∀ᵐ ω ∂μ, ContinuousOn
      (fun t : ℝ≥0 => X t ω () - g t ω ()) (Icc 0 T) :=
    Filter.Eventually.of_forall fun ω =>
      (((continuous_apply ()).comp (hSol.continuous ω)).sub (hg_cont ω)).continuousOn
  have hRcont : ∀ᵐ ω ∂μ, ContinuousOn
      (fun t : ℝ≥0 => volterraDrift (fractionalKernel α)
        (fun s => b s (X s ω) ()) t + convolvedMartingale hSol t ω) (Icc 0 T) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hbω : Continuous fun s : ℝ≥0 => b s (X s ω) () :=
      hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))
    have hK : IntegrableOn (fractionalKernel α) (Ioc 0 T) timeMeasure :=
      integrableOn_fractionalKernel hα0 T
    have hDcont : ContinuousOn (fun t : ℝ≥0 =>
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) t) (Icc 0 T) :=
      continuousOn_volterraDrift hK hbω.continuousOn
    exact hDcont.add (hMcont ω)
  exact ae_forall_eq_of_continuousOn T hXcont hRcont hper

/-- **Fubini in time for a jointly measurable version of the convolved martingale.** If `V` is a
jointly measurable version of `convolvedMartingale hSol` at each time, then the per-time Volterra
equation of `hSol` yields the timewise-a.e. equation with `V` in place of the canonical
`convolvedMartingale`. -/
lemma ae_timewise_volterra_equation_of_version
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hg_meas : Measurable (Function.uncurry fun u (ω : Ω) => g u ω ()))
    (V : ℝ≥0 → Ω → ℝ) (hVmeas : Measurable (Function.uncurry V))
    (hV : ∀ u ≤ T, V u =ᵐ[μ] convolvedMartingale hSol u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t),
      X u ω () - g u ω () =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
          + V u ω := by
  let D' : ℝ≥0 → Ω → ℝ := fun u ω =>
    ∫ s in Ioc 0 T,
      (if s ≤ u then fractionalKernel α (u - s) * b s (X s ω) () else 0) ∂timeMeasure
  have hXmeas : Measurable (Function.uncurry fun u (ω : Ω) => X u ω ()) :=
    measurable_uncurry_X_coord hSol.adapted hSol.continuous
  have hDmeas : Measurable (Function.uncurry D') :=
    measurable_volterraDrift_param hSol.adapted hSol.continuous hb_cont
  let P : ℝ≥0 → Ω → Prop := fun u ω =>
    X u ω () - g u ω () = D' u ω + V u ω
  have hSet : MeasurableSet {p : ℝ≥0 × Ω | P p.1 p.2} := by
    have hL : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2 () - g p.1 p.2 () :=
      hXmeas.sub hg_meas
    have hR : Measurable fun p : ℝ≥0 × Ω => D' p.1 p.2 + V p.1 p.2 :=
      hDmeas.add hVmeas
    exact measurableSet_eq_fun hL hR
  have hD'_eq : ∀ u (ω : Ω), u ≤ T →
      D' u ω = volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u := by
    intro u ω huT
    have hsub : Ioc (0 : ℝ≥0) u ⊆ Ioc (0 : ℝ≥0) T := Ioc_subset_Ioc_right huT
    calc
      D' u ω = ∫ s in Ioc 0 T,
          (Ioc 0 u).indicator
            (fun s : ℝ≥0 => fractionalKernel α (u - s) * b s (X s ω) ()) s ∂timeMeasure := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        by_cases hsu : s ≤ u
        · have hmem : s ∈ Ioc 0 u := ⟨hs.1, hsu⟩
          simp [Set.indicator_of_mem hmem, hsu]
        · have hnot : s ∉ Ioc 0 u := fun h => hsu h.2
          simp [hsu]
      _ = ∫ s in Ioc 0 u,
            fractionalKernel α (u - s) * b s (X s ω) () ∂timeMeasure := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      _ = volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u := rfl
  have hEqTime : ∀ᵐ u ∂(timeMeasureT T), ∀ᵐ ω ∂μ, P u ω := by
    rw [timeMeasureT, ae_restrict_iff' measurableSet_Ioc]
    apply ae_of_all
    intro u hu
    filter_upwards [hSol.equation u hu.2, hV u hu.2] with ω hω hVω
    have hω := hω ()
    have hD : (∫ s in Ioc 0 u,
        convCoeff (fractionalKernel α) b u s (X s ω) () ∂timeMeasure) = D' u ω := by
      rw [hD'_eq u ω hu.2]
      simp [convCoeff, volterraDrift]
    have hM : (∑ j, localItoMod (hB.filtered j)
        (hSol.diffusion u hu.2 () j) u ω) = convolvedMartingale hSol u ω := by
      simp [convolvedMartingale, hu.2]
    rw [hD, hM, ← hVω] at hω
    dsimp only [P]
    linarith
  have hProd : ∀ᵐ p ∂((timeMeasureT T).prod μ), P p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae (μ := timeMeasureT T) (ν := μ) hSet).2 hEqTime
  have hProdRestr : ∀ᵐ p ∂((timeMeasureT t).prod μ), P p.1 p.2 := by
    have hres : timeMeasureT t = (timeMeasureT T).restrict (Ioc (0 : ℝ≥0) t) := by
      simp only [timeMeasureT]
      rw [Measure.restrict_restrict measurableSet_Ioc]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · intro hx; exact ⟨hx, ⟨hx.1, hx.2.trans ht⟩⟩
      · intro hx; exact hx.1
    rw [hres, Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_of_ae hProd
  have hTimeFirst : ∀ᵐ u ∂(timeMeasureT t), ∀ᵐ ω ∂μ, P u ω :=
    (Measure.ae_prod_iff_ae_ae (μ := timeMeasureT t) (ν := μ) hSet).1 hProdRestr
  have hIter : ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t), P u ω :=
    (Measure.ae_ae_comm (μ := timeMeasureT t) (ν := μ) hSet).1 hTimeFirst
  filter_upwards [hIter] with ω hω
  filter_upwards [hω, ae_restrict_mem (μ := timeMeasure) (s := Ioc (0 : ℝ≥0) t)
    measurableSet_Ioc] with u hu huIoc
  dsimp only [P] at hu
  have huT : u ≤ T := huIoc.2.trans ht
  rw [hD'_eq u ω huT] at hu
  exact hu

end RoughLogSVSingularConvolvedMeasurable
