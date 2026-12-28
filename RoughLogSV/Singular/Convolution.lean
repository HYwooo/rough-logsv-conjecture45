/-
  RoughLogSV/Singular/Convolution.lean
  ==============================================================================
  Attempt to close the singular stochastic convolution associativity gap
  (`StochasticConvolutionIdentity`) for the fractional kernel `K_α`, `1/2 < α < 1`.
-/

import RoughLogSV.Singular.Fubini
import RoughLogSV.Singular.ConvolvedMeasurable
import RoughLogSV.Singular.ConvolvedVersion
import MathFinLib.Probability.Analysis.LpMulIsometry
import MathFinLib.Probability.Brownian.Ito.StochasticFubini
import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto
import MathFinLib.Probability.Analysis.JointVersion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathFinLib.Probability.Brownian.Ito.Filtered.HorizonConsistency
import MathFinLib.Probability.Brownian.Ito.Filtered.AdaptedMultiplier
import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoMaximal
import MathFinLib.Probability.Brownian.Ito.AdaptedProcessToLp
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularConvolution

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVSingularFubini
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift MathFinLib.StochasticFubini
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc
  measurableEmbedding_nnrealCoe measurePreserving_sub_left_timeMeasure)

/-! ## Extension of the fractional kernel to the real line -/

/-- The fractional kernel extended by zero to the real line:
`x ↦ x^(α-1)/Γ(α)` for `x > 0`, and `0` otherwise. -/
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
    change (⇑((DomAddAct.mk d +ᵥ F) - F) x) ^ 2 = (f (d + x) - f x) ^ 2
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
    {u t : ℝ≥0} (hu : u ≤ t) :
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

/-- Exact `L²` mass of the shifted fractional kernel on `(0,t]`. -/
lemma integral_sq_fractionalKernel_shift {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {u t : ℝ≥0} (hu : u ≤ t) :
    ∫ s in Ioc 0 t, (fractionalKernel α (u - s)) ^ 2 ∂timeMeasure =
      (u : ℝ) ^ (2 * α - 1) / ((2 * α - 1) * (Real.Gamma α) ^ 2) := by
  have hgu : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) (Ioc 0 u) timeMeasure :=
    integrableOn_sq_fractionalKernel hαhalf u
  have hshift_u : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
      (Ioc 0 u) timeMeasure := by
    have h := (measurePreserving_sub_left_timeMeasure u).integrable_comp_of_integrable
      (g := fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) hgu
    change Integrable (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
      (timeMeasure.restrict (Ioc 0 u)) at h
    exact h
  have hcongr : (∫ s in Ioc 0 t, (fractionalKernel α (u - s)) ^ 2 ∂timeMeasure)
      = ∫ s in Ioc 0 t, (Ioc 0 u).indicator
          (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2) s ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    by_cases hsu : s ∈ Ioc (0 : ℝ≥0) u
    · rw [Set.indicator_of_mem hsu]
    · have hnotle : ¬ s ≤ u := by
        intro hle
        exact hsu ⟨hs.1, hle⟩
      have hzero : u - s = 0 := tsub_eq_zero_of_le (le_of_lt (lt_of_not_ge hnotle))
      rw [Set.indicator_of_notMem hsu]
      change (fractionalKernel α (u - s)) ^ 2 = 0
      rw [hzero, fractionalKernel_zero hα1]
      ring
  have hto_u : (∫ s in Ioc 0 t, (Ioc 0 u).indicator
        (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2) s ∂timeMeasure)
      = ∫ s in Ioc 0 u, (fractionalKernel α (u - s)) ^ 2 ∂timeMeasure := by
    rw [setIntegral_indicator measurableSet_Ioc]
    rw [Set.inter_eq_right.mpr (Ioc_subset_Ioc_right hu)]
  have hreflect : (∫ s in Ioc 0 u, (fractionalKernel α (u - s)) ^ 2 ∂timeMeasure)
      = ∫ s in Ioc 0 u, (fractionalKernel α s) ^ 2 ∂timeMeasure :=
    setIntegral_timeMeasure_sub_left (g := fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) hgu
  have hbase : (∫ s in Ioc 0 u, (fractionalKernel α s) ^ 2 ∂timeMeasure)
      = (u : ℝ) ^ (2 * α - 1) / ((2 * α - 1) * (Real.Gamma α) ^ 2) := by
    have hformula : (fun s : ℝ≥0 => (fractionalKernel α s) ^ 2) =
        fun s : ℝ≥0 => ((Real.Gamma α)⁻¹) ^ 2 *
          (((s : ℝ) ^ (α - 1 / 2 - 1 / 2)) ^ 2) := by
      funext s
      exact fractionalKernel_sq_eq_rpow hαhalf s
    rw [hformula, integral_const_mul]
    have hH : 0 < α - 1 / 2 := by linarith
    have hInt := integral_sq_rpow_kernel (H := α - 1 / 2) hH u
    rw [hInt]
    have hExp : 2 * (α - 1 / 2) = 2 * α - 1 := by ring
    have hTwo : 2 * (α - 1 / 2) ≠ 0 := by linarith
    rw [show 2 * (α - 1 / 2) = 2 * α - 1 from hExp]
    have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓ]
  exact hcongr.trans (hto_u.trans (hreflect.trans hbase))

/-- Bound on the predictable mean energy of `K_α(u - ·) σ` for bounded predictable `σ`. -/
lemma lintegral_shift_mul_bdd_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {C : ℝ} (hC : 0 ≤ C) (hσ_bd : ∀ s ω, |σ s ω| ≤ C)
    {t u : ℝ≥0} (hu : u ≤ t) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal ((fractionalKernel α (u - s) * σ s ω) ^ 2) ∂timeMeasure ∂μ
      ≤ ENNReal.ofReal (C ^ 2 *
        ∫ s in Ioc 0 t, (fractionalKernel α (u - s)) ^ 2 ∂timeMeasure) := by
  have hKmeas : Measurable fun s : ℝ≥0 => fractionalKernel α (u - s) :=
    (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
  have hKpred : IsStronglyPredictable ℱ (fun s (_ : Ω) => fractionalKernel α (u - s)) :=
    isStronglyPredictable_of_time ℱ hKmeas.stronglyMeasurable
  have hψ_pred : IsStronglyPredictable ℱ
      (fun s ω => fractionalKernel α (u - s) * σ s ω) :=
    hKpred.mul hσ_pred
  have hm : Measurable (Function.uncurry fun s ω =>
      fractionalKernel α (u - s) * σ s ω) :=
    (hψ_pred.mono ℱ.predictable_le_prod).measurable
  rw [lintegral_lintegral_swap
    ((hm.comp measurable_swap).pow_const 2).ennreal_ofReal.aemeasurable]
  have hinner : ∀ s : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal ((fractionalKernel α (u - s) * σ s ω) ^ 2) ∂μ)
        ≤ ENNReal.ofReal (C ^ 2 * (fractionalKernel α (u - s)) ^ 2) := by
    intro s
    have hsqσ : ∀ ω, (σ s ω) ^ 2 ≤ C ^ 2 := by
      intro ω
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hσ_bd s ω)
    have hpt : ∀ ω, ENNReal.ofReal ((fractionalKernel α (u - s) * σ s ω) ^ 2)
        ≤ ENNReal.ofReal (C ^ 2 * (fractionalKernel α (u - s)) ^ 2) := by
      intro ω
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      calc
        (fractionalKernel α (u - s)) ^ 2 * (σ s ω) ^ 2
            ≤ (fractionalKernel α (u - s)) ^ 2 * C ^ 2 :=
              mul_le_mul_of_nonneg_left (hsqσ ω) (sq_nonneg _)
        _ = C ^ 2 * (fractionalKernel α (u - s)) ^ 2 := by ring
    have hconst : (∫⁻ _ : Ω, ENNReal.ofReal
          (C ^ 2 * (fractionalKernel α (u - s)) ^ 2) ∂μ)
        = ENNReal.ofReal (C ^ 2 * (fractionalKernel α (u - s)) ^ 2) := by
      rw [lintegral_const, measure_univ, mul_one]
    exact (lintegral_mono hpt).trans_eq hconst
  have hmono : (∫⁻ s in Ioc 0 t, ∫⁻ ω,
        ENNReal.ofReal ((fractionalKernel α (u - s) * σ s ω) ^ 2) ∂μ ∂timeMeasure)
      ≤ ∫⁻ s in Ioc 0 t,
          ENNReal.ofReal (C ^ 2 * (fractionalKernel α (u - s)) ^ 2) ∂timeMeasure :=
    lintegral_mono hinner
  have hint_sq : IntegrableOn (fun s : ℝ≥0 => (fractionalKernel α (u - s)) ^ 2)
      (Ioc 0 t) timeMeasure :=
    integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu
  have hint : IntegrableOn
      (fun s : ℝ≥0 => C ^ 2 * (fractionalKernel α (u - s)) ^ 2)
      (Ioc 0 t) timeMeasure :=
    hint_sq.const_mul (C ^ 2)
  have hR : (∫⁻ s in Ioc 0 t,
        ENNReal.ofReal (C ^ 2 * (fractionalKernel α (u - s)) ^ 2) ∂timeMeasure)
      = ENNReal.ofReal (C ^ 2 *
          ∫ s in Ioc 0 t, (fractionalKernel α (u - s)) ^ 2 ∂timeMeasure) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun s => by positivity)]
    rw [integral_const_mul]
  exact hmono.trans_eq hR

/-- `K_α(u - ·) σ` is in the predictable `L²` space when `σ` is predictable and bounded. -/
lemma memLp_shift_mul_bdd
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {C : ℝ} (hC : 0 ≤ C) (hσ_bd : ∀ s ω, |σ s ω| ≤ C)
    {t u : ℝ≥0} (hu : u ≤ t) :
    MemLp (Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω) 2
      (trimMeasureT (μ := μ) t ℱ) := by
  have hKmeas : Measurable fun s : ℝ≥0 => fractionalKernel α (u - s) :=
    (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
  have hKpred : IsStronglyPredictable ℱ (fun s (_ : Ω) => fractionalKernel α (u - s)) :=
    isStronglyPredictable_of_time ℱ hKmeas.stronglyMeasurable
  have hψ_pred : IsStronglyPredictable ℱ
      (fun s ω => fractionalKernel α (u - s) * σ s ω) :=
    hKpred.mul hσ_pred
  have hE := lintegral_shift_mul_bdd_le (μ := μ) (α := α) (C := C) (t := t) (u := u)
    hσ_pred hαhalf hα1 hC hσ_bd hu
  have hInt := integral_sq_fractionalKernel_shift (α := α) (u := u) (t := t)
    hαhalf hα1 hu
  refine memLp_trimMeasureT_of_energy_lt_top (μ := μ) (T := t) hψ_pred ?_
  refine hE.trans_lt ?_
  rw [hInt]
  exact ENNReal.ofReal_lt_top

/-- **Analytic core for bounded coefficients.** For `1/2 < α < 1` and a bounded predictable
process `σ`, every shifted kernel `K_α(u - ·) σ` is in the predictable `L²` space on `(0,t]`, and
the shift `u ↦ K_α(u - ·)` is continuous in the time-measure `L²` norm on `[0,t]`. These are the
deterministic input estimates needed to build the Bochner-integrable `L²`-valued family for the
stochastic Fubini theorem. -/
theorem fractionalKernel_shift_memLp_and_tendsto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {C : ℝ} (hC : 0 ≤ C) (hσ_bd : ∀ s ω, |σ s ω| ≤ C) (t : ℝ≥0) :
    (∀ u : ℝ≥0, u ≤ t →
      MemLp (Function.uncurry fun s ω => fractionalKernel α (u - s) * σ s ω) 2
        (trimMeasureT (μ := μ) t ℱ)) ∧
    (∀ u0 ∈ Icc (0 : ℝ≥0) t,
      Tendsto (fun u : ℝ≥0 =>
        ∫ s in Ioc 0 t,
          (fractionalKernel α (u - s) - fractionalKernel α (u0 - s)) ^ 2 ∂timeMeasure)
        (𝓝[Icc (0 : ℝ≥0) t] u0) (𝓝 0)) := by
  refine ⟨fun u hu => memLp_shift_mul_bdd hσ_pred hαhalf hα1 hC hσ_bd hu, ?_⟩
  intro u0 hu0
  exact tendsto_timeIntegral_sq_shift hαhalf hα1 t hu0

/-- **Pathwise continuity of the convolved martingale** from the simultaneous Volterra
equation. This is the measurability/continuity input needed when passing to jointly measurable
versions in the stochastic-Fubini argument. -/
lemma continuousOn_convolvedMartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hEq : SimultaneousVolterraEquation hSol) :
    ∀ᵐ ω ∂μ,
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

/-! ## The `L²(trim_T)` class of `K_α(u - ·) σ` -/

/-- Squared mean energy of `k(s) σ_s(ω)` is bounded by `C² ∫ k(s)² ds` for a bounded
predictable factor. -/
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

/-- The `L²(trim_T)` class of `K_α(u - ·) σ`. -/
noncomputable def shiftMulLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1) {C : ℝ} (hC : 0 ≤ C)
    (hσ_bd : ∀ s ω, |σ s ω| ≤ C) {T u : ℝ≥0} (hu : u ≤ T) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  (memLp_shift_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC hσ_bd hu).toLp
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
    rcases p with ⟨s, ω⟩
    simp only [Pi.sub_apply, Function.uncurry_apply_pair, k]
    ring
  rw [hEq]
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

/-- `shiftMulLp` extended by zero past the horizon. -/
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
  simp only [shiftMulLpFamily, dif_pos hu]

/-- The shifted-kernel curve is continuous in predictable `L²` on `[0,T]`. -/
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

/-! ## Stochastic convolution identity for a jointly measurable version -/

/-- The scalar diffusion component `σc(s, X_s)^j`. -/
noncomputable def volterraSigma {Ω J : Type*}
    (σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ)
    (X : ℝ≥0 → Ω → Unit → ℝ) (j : J) : ℝ≥0 → Ω → ℝ :=
  fun s ω => σc s (X s ω) () j

/-- The version-based singular stochastic-Fubini identity. -/
def StochasticConvolutionIdentityVersion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (V : ℝ≥0 → Ω → ℝ)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j) : Prop :=
  ∀ t ≤ T, ∀ᵐ ω ∂μ,
    (∫ r in Ioc 0 t,
        resolventDensity α r * V (t - r) ω ∂timeMeasure)
      = ∑ j, localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
          t ω

/-- A shifted-kernel local Itô integral (horizon `u`) equals the `itoIntegralCLM` class of
`K_α(u - ·) σ` on the fixed horizon `T`. -/
lemma shiftedLocalIto_ae_eq_itoIntegralCLM
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {hB : IsFilteredPreBrownian B ℱ μ}
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {α : ℝ} (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    {C : ℝ} (hC0 : 0 ≤ C) (hCbd : ∀ s ω, |σ s ω| ≤ C)
    {T u : ℝ≥0} (hu : u ≤ T) :
    localItoMod hB
        (RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
          (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC0 hCbd
          (T := u) (u := u) le_rfl) u
      =ᵐ[μ] itoIntegralCLM hB T
        (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred
          hαhalf hα1 hC0 hCbd T u) := by
  let k : ℝ≥0 → ℝ := fun s => fractionalKernel α (u - s)
  have hk_meas : Measurable k :=
    (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
  have hmem : MemLp (Function.uncurry fun s ω => k s * σ s ω) 2
      (trimMeasureT (μ := μ) T ℱ) :=
    memLp_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hk_meas hC0 hCbd T
      (integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu)
  have hσ_shift_u : PathwiseSquareIntegrable ℱ u (fun s ω => k s * σ s ω) :=
    RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
      (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC0 hCbd
      (T := u) (u := u) le_rfl
  have hσ_shift_T : PathwiseSquareIntegrable ℱ T (fun s ω => k s * σ s ω) :=
    RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
      (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC0 hCbd
      (T := T) (u := u) hu
  have hh : ∀ᵐ ω ∂μ, ∀ s ≤ u,
      localItoMod hB hσ_shift_u s ω = localItoMod hB hσ_shift_T s ω :=
    localItoMod_eq_of_le_horizon hB hBc hσ_shift_u hσ_shift_T hu
  have hproc : localItoMod hB hσ_shift_T u =ᵐ[μ]
      itoProcessCLM hB T u (hmem.toLp (Function.uncurry fun s ω => k s * σ s ω)) :=
    localItoMod_ae_eq_itoProcessCLM hB hBc hσ_shift_T hmem hu
  let φT : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    (memLp_shift_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1
      hC0 hCbd hu).toLp (Function.uncurry fun s ω => k s * σ s ω)
  have hφFam : shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred
      hαhalf hα1 hC0 hCbd T u = φT := by
    rw [shiftMulLpFamily_eq_of_le (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred
      hαhalf hα1 hC0 hCbd hu]
    rfl
  have hvan : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), u < p.1 → φT p = 0 := by
    filter_upwards [MemLp.coeFn_toLp (memLp_shift_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σ)
      hσ_pred hαhalf hα1 hC0 hCbd hu),
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with p hp hpT hup
    rw [hp]
    have h0 : u - p.1 = 0 := tsub_eq_zero_of_le (le_of_lt hup)
    change k p.1 * σ p.1 p.2 = 0
    simp only [k, h0, fractionalKernel_zero hα1, zero_mul]
  have hint_eq : itoIntegralCLM hB T φT = itoProcessCLM hB T u φT :=
    itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after hB T u hu φT hvan
  have hφT_same : φT = hmem.toLp (Function.uncurry fun s ω => k s * σ s ω) := by
    apply MemLp.toLp_congr
    filter_upwards with p
    rfl
  filter_upwards [hh, hproc] with ω hhω hp
  calc
    localItoMod hB
        (RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
          (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred hαhalf hα1 hC0 hCbd
          (T := u) (u := u) le_rfl) u ω
        = localItoMod hB hσ_shift_u u ω := by
          -- the two `PathwiseSquareIntegrable` proofs encode the same process
          rfl
    _ = localItoMod hB hσ_shift_T u ω := hhω u le_rfl
    _ = itoProcessCLM hB T u (hmem.toLp (Function.uncurry fun s ω => k s * σ s ω)) ω := hp
    _ = itoIntegralCLM hB T φT ω := by rw [← hint_eq, hφT_same]
    _ = itoIntegralCLM hB T (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ) hσ_pred
          hαhalf hα1 hC0 hCbd T u) ω := by rw [hφFam]

lemma volterraSigma_isStronglyPredictable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hXad : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t : ℝ≥0 => X t ω) (j : J) :
    IsStronglyPredictable ℱ (volterraSigma σc X j) := by
  have had : StronglyAdapted ℱ (volterraSigma σc X j) := by
    intro s
    have hcont : Continuous fun x : Unit → ℝ => σc s x () j :=
      (hσ_cont j).comp (continuous_const.prodMk continuous_id)
    exact hcont.comp_stronglyMeasurable (hXad s)
  exact StronglyAdapted.isStronglyPredictable_of_leftContinuous had
    fun ω _ => ((hσ_cont j).comp (continuous_id.prodMk (hXc ω))).continuousWithinAt

/-- At each time `u ≤ T`, the horizon-`u` convolved martingale agrees with the `itoIntegralCLM`
of the shifted-kernel class `K_α(u - ·) σ`. -/
lemma convolvedMartingale_ae_eq_sum_shiftMulLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (C : J → ℝ) (hC0 : ∀ j, 0 ≤ C j)
    (hCbd : ∀ j s ω, |volterraSigma σc X j s ω| ≤ C j)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∀ᵐ ω ∂μ,
      convolvedMartingale hSol u ω =
        ∑ j, itoIntegralCLM (hB.filtered j) T
          (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := volterraSigma σc X j)
            (volterraSigma_isStronglyPredictable (σc := σc) (X := X) hσ_cont
              hSol.adapted hSol.continuous j)
            hαhalf hα1 (hC0 j) (hCbd j) T u) ω := by
  have hpred (j : J) : IsStronglyPredictable ℱ (volterraSigma σc X j) :=
    volterraSigma_isStronglyPredictable hσ_cont hSol.adapted hSol.continuous j
  have hloc (j : J) :
      ∀ᵐ ω ∂μ,
        localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω =
          itoIntegralCLM (hB.filtered j) T
            (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := volterraSigma σc X j)
              (hpred j) hαhalf hα1 (hC0 j) (hCbd j) T u) ω := by
    let σj : ℝ≥0 → Ω → ℝ := volterraSigma σc X j
    let k : ℝ≥0 → ℝ := fun s => fractionalKernel α (u - s)
    have hk_meas : Measurable k :=
      (fractionalKernel_measurable α).comp (measurable_const.sub measurable_id)
    have hmem : MemLp (Function.uncurry fun s ω => k s * σj s ω) 2
        (trimMeasureT (μ := μ) T ℱ) :=
      memLp_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j) hk_meas (hC0 j) (hCbd j) T
        (integrableOn_sq_fractionalKernel_shift hαhalf hα1 hu)
    let φT : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
      (memLp_shift_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j) hαhalf hα1
        (hC0 j) (hCbd j) hu).toLp (Function.uncurry fun s ω => k s * σj s ω)
    have hφT_eq : φT = shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j)
        hαhalf hα1 (hC0 j) (hCbd j) hu := rfl
    have hφFam : shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j)
        hαhalf hα1 (hC0 j) (hCbd j) T u = φT := by
      rw [shiftMulLpFamily_eq_of_le (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j)
        hαhalf hα1 (hC0 j) (hCbd j) hu, hφT_eq]
    have hσ_shift_u : PathwiseSquareIntegrable ℱ u
        (fun s ω => k s * σj s ω) :=
      RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
        (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j) hαhalf hα1 (hC0 j) (hCbd j)
        (T := u) (u := u) le_rfl
    have hσ_shift_T : PathwiseSquareIntegrable ℱ T
        (fun s ω => k s * σj s ω) :=
      RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
        (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j) hαhalf hα1 (hC0 j) (hCbd j)
        (T := T) (u := u) hu
    have hKfun : (fun s ω => k s * σj s ω)
        = fun s ω => (convCoeff (fractionalKernel α) σc) u s (X s ω) () j := by
      funext s ω
      rfl
    have hcongr_diff : ∀ᵐ ω ∂μ, ∀ s,
        localItoMod (hB.filtered j) (hSol.diffusion u hu () j) s ω =
          localItoMod (hB.filtered j) hσ_shift_u s ω := by
      filter_upwards with ω
      intro s
      exact localItoMod_congr_fun (hB := hB.filtered j) (t := s) hKfun
        (hSol.diffusion u hu () j) hσ_shift_u ω
    have hhor : ∀ᵐ ω ∂μ, ∀ s ≤ u,
        localItoMod (hB.filtered j) hσ_shift_u s ω =
          localItoMod (hB.filtered j) hσ_shift_T s ω :=
      localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j) hσ_shift_u hσ_shift_T hu
    have hproc : localItoMod (hB.filtered j) hσ_shift_T u =ᵐ[μ]
        itoProcessCLM (hB.filtered j) T u (hmem.toLp (Function.uncurry fun s ω => k s * σj s ω)) :=
      localItoMod_ae_eq_itoProcessCLM (hB.filtered j) (hBc j) hσ_shift_T hmem hu
    have hvan : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), u < p.1 →
        φT p = 0 := by
      filter_upwards [MemLp.coeFn_toLp (memLp_shift_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σj)
        (hpred j) hαhalf hα1 (hC0 j) (hCbd j) hu),
        ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with p hp hpT hup
      change φT p = 0
      rw [hp]
      have h0 : u - p.1 = 0 := tsub_eq_zero_of_le (le_of_lt hup)
      change k p.1 * σj p.1 p.2 = 0
      simp only [k, h0, fractionalKernel_zero hα1, zero_mul]
    have hint_eq : itoIntegralCLM (hB.filtered j) T φT =
        itoProcessCLM (hB.filtered j) T u φT :=
      itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after (hB.filtered j) T u hu φT hvan
    have hφT_same : φT = hmem.toLp (Function.uncurry fun s ω => k s * σj s ω) := by
      apply MemLp.toLp_congr; filter_upwards with p
      rfl
    filter_upwards [hcongr_diff, hhor, hproc] with ω hcd hh hp
    calc
      localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω
          = localItoMod (hB.filtered j) hσ_shift_u u ω := hcd u
      _ = localItoMod (hB.filtered j) hσ_shift_T u ω := hh u le_rfl
      _ = itoProcessCLM (hB.filtered j) T u (hmem.toLp (Function.uncurry fun s ω => k s * σj s ω)) ω := hp
      _ = itoIntegralCLM (hB.filtered j) T φT ω := by
          rw [← hint_eq, hφT_same]
      _ = itoIntegralCLM (hB.filtered j) T
            (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj) (hpred j)
              hαhalf hα1 (hC0 j) (hCbd j) T u) ω := by
          rw [← hφFam]
  have hall : ∀ᵐ ω ∂μ, ∀ j,
      localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω =
        itoIntegralCLM (hB.filtered j) T
          (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := volterraSigma σc X j)
            (hpred j) hαhalf hα1 (hC0 j) (hCbd j) T u) ω :=
    ae_all_iff.2 hloc
  filter_upwards [hall] with ω hω
  simp only [convolvedMartingale, dite_eq_left hu]
  exact Finset.sum_congr rfl fun j _ => hω j

lemma resolventDensity_nonneg {α : ℝ} (hα1 : α < 1) (r : ℝ≥0) :
    0 ≤ resolventDensity α r := by
  dsimp only [resolventDensity, resolventDensityR]
  exact div_nonneg (Real.rpow_nonneg r.2 _) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le

lemma setIntegral_resolvent_mul_shifted_kernel_eq_ite
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t s : ℝ≥0} :
    (∫ r in Ioc 0 t,
        resolventDensity α r *
          fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (s : ℝ)) ∂timeMeasure)
      = if s < t then 1 else 0 := by
  by_cases hst : s < t
  · rw [if_pos hst]
    have hts : t - s ≤ t := tsub_le_self
    have hsub : Ioc 0 (t - s) ⊆ Ioc 0 t := Ioc_subset_Ioc_right hts
    have hzero : ∀ r ∈ Ioc (0 : ℝ≥0) t \ Ioc (0 : ℝ≥0) (t - s),
        resolventDensity α r *
          fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (s : ℝ)) = 0 := by
      intro r hr
      have hrI : r ∈ Ioc (0 : ℝ≥0) t := hr.1
      have hrnot : r ∉ Ioc (0 : ℝ≥0) (t - s) := hr.2
      have hle : t - s ≤ r := by
        by_contra hlt
        exact hrnot ⟨hrI.1, le_of_not_ge hlt⟩
      have hreal : (t : ℝ) - (r : ℝ) - (s : ℝ) ≤ 0 := by
        have h1 : ((t - s : ℝ≥0) : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hle
        have h2 : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst.le
        linarith
      dsimp only [fractionalKernelExt]
      rw [ite_eq_right (not_lt.mpr hreal), mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc hsub hzero]
    have hcongr : ∀ r ∈ Ioc (0 : ℝ≥0) (t - s),
        resolventDensity α r *
          fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (s : ℝ))
          = resolventDensity α r * fractionalKernel α ((t - s) - r) := by
      intro r hr
      have hle : r ≤ t - s := hr.2
      have hcoesub : ((t - s - r : ℝ≥0) : ℝ) =
          ((t - s : ℝ≥0) : ℝ) - (r : ℝ) := by
        have := NNReal.coe_sub hle
        simpa using this
      have hext := fractionalKernelExt_eq_fractionalKernel (α := α) hα1 (t - s) r
      have hreal : (t : ℝ) - (r : ℝ) - (s : ℝ) =
          ((t - s : ℝ≥0) : ℝ) - (r : ℝ) := by
        have h2 : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst.le
        rw [h2]; ring
      rw [hext, ← hreal]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hαnn0 : (0 : ℝ≥0) < ⟨α, hα0.le⟩ := by
      exact_mod_cast hα0
    have hαnn1 : (⟨α, hα0.le⟩ : ℝ≥0) < 1 := by
      exact_mod_cast hα1
    exact setIntegral_timeMeasure_resolvent_mul_kernel_eq_one (α := ⟨α, hα0.le⟩)
      (t := t - s) hαnn0 hαnn1 (by exact tsub_pos_iff_lt.mpr hst)
  · rw [if_neg hst]
    have hzero : ∀ r ∈ Ioc (0 : ℝ≥0) t,
        resolventDensity α r *
          fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (s : ℝ)) = 0 := by
      intro r hr
      have hsge : t ≤ s := le_of_not_gt hst
      have hrpos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr.1
      have hreal : (t : ℝ) - (r : ℝ) - (s : ℝ) ≤ 0 := by
        have : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hsge
        linarith
      dsimp only [fractionalKernelExt]
      rw [ite_eq_right (not_lt.mpr hreal), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero]
    simp

lemma integral_withDensity_resolvent_eq_setIntegral
    {α : ℝ} (hα1 : α < 1) (t : ℝ≥0) (h : ℝ≥0 → ℝ) :
    (∫ r, h r ∂((timeMeasure.withDensity
        (fun r : ℝ≥0 => ENNReal.ofReal (resolventDensity α r))).restrict (Ioc 0 t)))
      = ∫ r in Ioc 0 t, resolventDensity α r * h r ∂timeMeasure := by
  change (∫ r in Ioc 0 t, h r ∂(timeMeasure.withDensity
      (fun r : ℝ≥0 => ENNReal.ofReal (resolventDensity α r))))
    = ∫ r in Ioc 0 t, resolventDensity α r * h r ∂timeMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (hf := (resolventDensity_measurable α).ennreal_ofReal)
    (hf_top := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (g := h) (s := Ioc 0 t) measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  rw [ENNReal.toReal_ofReal (resolventDensity_nonneg hα1 r), smul_eq_mul]

lemma ae_fst_ne_trimMeasureT
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {ℱ : Filtration ℝ≥0 mΩ} (T t : ℝ≥0) :
    ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), p.1 ≠ t := by
  have hmeas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => p.1) :=
    (isStronglyPredictable_of_time ℱ (stronglyMeasurable_id (α := ℝ≥0))).measurable
  refine ae_trimMeasureT_of_ae_prod T ℱ
    (measurableSet_eq_fun hmeas measurable_const).compl ?_
  rw [ae_iff]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  have hset : {p : ℝ≥0 × Ω | p.1 = t} = {t} ×ˢ (Set.univ : Set Ω) := by
    ext p; simp
  rw [hset, Measure.prod_prod]
  have hnull : timeMeasureT T {t} = 0 := by
    rw [timeMeasureT, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null (fun x hx => hx.1) (ItoIntegralL2.timeMeasure_singleton t)
  rw [hnull, zero_mul]

/-- **Bounded predictable-diffusion stochastic convolution associativity for a jointly
measurable version `V`.** This is the process-level core behind the bounded-coefficient
`StochasticConvolutionIdentityVersion`. -/
theorem stochasticConvolutionIdentityVersion_of_bounded_process
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {σ : J → ℝ≥0 → Ω → ℝ}
    (hpred : ∀ j, IsStronglyPredictable ℱ (σ j))
    (C : J → ℝ) (hC0 : ∀ j, 0 ≤ C j)
    (hCbd : ∀ j s ω, |σ j s ω| ≤ C j)
    (hτ : ∀ j, PathwiseSquareIntegrable ℱ T (σ j))
    (V : ℝ≥0 → Ω → ℝ) (hVmeas : Measurable (Function.uncurry V))
    (hVshift : ∀ u ≤ T, V u =ᵐ[μ] fun ω =>
      ∑ j, itoIntegralCLM (hB.filtered j) T
        (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σ j) (hpred j)
          hαhalf hα1 (hC0 j) (hCbd j) T u) ω) :
    ∀ t ≤ T, ∀ᵐ ω ∂μ,
      (∫ r in Ioc 0 t,
          resolventDensity α r * V (t - r) ω ∂timeMeasure)
        = ∑ j, localItoMod (hB.filtered j) (hτ j) t ω := by
  classical
  have hα0 : 0 < α := by linarith
  let σj : J → ℝ≥0 → Ω → ℝ := σ
  intro t ht
  let density : ℝ≥0 → ℝ≥0∞ := fun r => ENNReal.ofReal (resolventDensity α r)
  let ν : Measure ℝ≥0 := (timeMeasure.withDensity density).restrict (Ioc 0 t)
  have hν_supp : ∀ᵐ r ∂ν, r ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hLint : IntegrableOn (resolventDensity α) (Ioc 0 t) timeMeasure :=
    integrableOn_resolventDensity hα1 t
  have hν_univ : ν Set.univ =
      ENNReal.ofReal (∫ r in Ioc 0 t, resolventDensity α r ∂timeMeasure) := by
    dsimp only [ν]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, withDensity_apply _ measurableSet_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal hLint
      (Filter.Eventually.of_forall fun r => resolventDensity_nonneg hα1 r)).symm
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hν_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hnu_int (h : ℝ≥0 → ℝ) :
      ∫ r, h r ∂ν = ∫ r in Ioc 0 t, resolventDensity α r * h r ∂timeMeasure := by
    dsimp only [ν]
    exact integral_withDensity_resolvent_eq_setIntegral hα1 t h
  -- kernel classes and their Fubini families
  let Φ : J → ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) := fun j r =>
    if hr : r ≤ t then
      shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
        hαhalf hα1 (hC0 j) (hCbd j) T (t - r)
    else 0
  have hΦ_cont (j : J) : ContinuousOn (Φ j) (Icc 0 t) := by
    have hcomp : ContinuousOn (fun r : ℝ≥0 => t - r) (Icc 0 t) := by fun_prop
    have hfam := continuousOn_shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj j)
      (hpred j) hαhalf hα1 (hC0 j) (hCbd j) T
    have h1 : ContinuousOn (fun r : ℝ≥0 =>
        shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
          hαhalf hα1 (hC0 j) (hCbd j) T (t - r)) (Icc 0 t) :=
      hfam.comp hcomp (fun r hr => ⟨zero_le, (tsub_le_self).trans ht⟩)
    refine h1.congr ?_
    intro r hr
    have hrle : r ≤ t := hr.2
    simp only [Φ, dif_pos hrle]
  have hΦ_bound (j : J) :
      ∃ M : ℝ, ∀ r ∈ Icc (0 : ℝ≥0) t, ‖Φ j r‖ ≤ M := by
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn (hΦ_cont j)
    refine ⟨max M 0, fun r hr => (hM r hr).trans (le_max_left _ _)⟩
  have hΦ_ae (j : J) : AEStronglyMeasurable (Φ j) ν := by
    have h := (hΦ_cont j).aestronglyMeasurable_of_subset_isCompact
      (μ := timeMeasure.withDensity density) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    simpa only [ν] using h
  have hΦ_int (j : J) : Integrable (Φ j) ν := by
    obtain ⟨M, hM⟩ := hΦ_bound j
    refine Integrable.mono' (integrable_const M) (hΦ_ae j) ?_
    filter_upwards [hν_supp] with r hr
    exact hM r ⟨le_of_lt hr.1, hr.2⟩
  let ψ : J → ℝ≥0 → ℝ≥0 × Ω → ℝ := fun j r p =>
    if r ∈ Ioc 0 t then
      fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (p.1 : ℝ)) * σj j p.1 p.2
    else 0
  have hφψ (j : J) :
      ∀ᵐ r ∂ν, ⇑(Φ j r) =ᵐ[trimMeasureT (μ := μ) T ℱ] ψ j r := by
    filter_upwards [hν_supp] with r hr
    have hrle : r ≤ t := hr.2
    have hΦr : Φ j r = shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj j)
        (hpred j) hαhalf hα1 (hC0 j) (hCbd j) T (t - r) := by
      simp only [Φ, dif_pos hrle]
    have huT : t - r ≤ T := (tsub_le_self).trans ht
    have hFamEq : shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
        hαhalf hα1 (hC0 j) (hCbd j) T (t - r)
        = shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
            hαhalf hα1 (hC0 j) (hCbd j) huT :=
      shiftMulLpFamily_eq_of_le (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
        hαhalf hα1 (hC0 j) (hCbd j) huT
    filter_upwards [coeFn_shiftMulLp (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
      hαhalf hα1 (hC0 j) (hCbd j) huT] with p hp
    rw [hΦr, hFamEq, hp]
    rcases p with ⟨s, ω⟩
    have hψval : ψ j r (s, ω) =
        fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (s : ℝ)) * σj j s ω := by
      simp only [ψ, hr, if_pos]
    rw [hψval]
    have hkeq : fractionalKernel α ((t - r) - s) =
        fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (s : ℝ)) := by
      rw [fractionalKernelExt_eq_fractionalKernel hα1 (t - r) s, NNReal.coe_sub hrle]
    simp only [Function.uncurry_apply_pair]
    rw [hkeq]
  have hψ_int (j : J) : JointIntegrable (ψ j) ν (trimMeasureT (μ := μ) T ℱ) := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hψm : AEStronglyMeasurable (Function.uncurry (ψ j))
        (ν.prod (trimMeasureT (μ := μ) T ℱ)) := by
      have htime : Measurable fun p : ℝ≥0 × Ω => (p.1 : ℝ) :=
        measurable_subtype_coe.comp
          (isStronglyPredictable_of_time ℱ (stronglyMeasurable_id (α := ℝ≥0))).measurable
      have hq1 : Measurable fun q : ℝ≥0 × (ℝ≥0 × Ω) => (q.1 : ℝ) :=
        measurable_subtype_coe.comp measurable_fst
      have hq2 : Measurable fun q : ℝ≥0 × (ℝ≥0 × Ω) => (q.2.1 : ℝ) :=
        htime.comp measurable_snd
      have hker : Measurable fun q : ℝ≥0 × (ℝ≥0 × Ω) =>
          fractionalKernelExt α ((t : ℝ) - (q.1 : ℝ) - (q.2.1 : ℝ)) :=
        (fractionalKernelExt_measurable α).comp ((measurable_const.sub hq1).sub hq2)
      have hσq : Measurable fun q : ℝ≥0 × (ℝ≥0 × Ω) => σj j q.2.1 q.2.2 :=
        (hpred j).measurable.comp measurable_snd
      have hind : Measurable fun q : ℝ≥0 × (ℝ≥0 × Ω) =>
          if q.1 ∈ Ioc 0 t then (1 : ℝ) else 0 :=
        (Measurable.ite measurableSet_Ioc measurable_const measurable_const).comp measurable_fst
      have hEq : Function.uncurry (ψ j) =
          fun q : ℝ≥0 × (ℝ≥0 × Ω) =>
            (if q.1 ∈ Ioc 0 t then (1 : ℝ) else 0) *
              (fractionalKernelExt α ((t : ℝ) - (q.1 : ℝ) - (q.2.1 : ℝ)) *
                σj j q.2.1 q.2.2) := by
        funext q
        rcases q with ⟨r, s, ω⟩
        by_cases hr : r ∈ Ioc 0 t
        · simp only [Function.uncurry_apply_pair, ψ, if_pos hr, one_mul]
        · simp only [Function.uncurry_apply_pair, ψ, if_neg hr, zero_mul]
      rw [hEq]
      exact (hind.mul (hker.mul hσq)).aestronglyMeasurable
    exact jointIntegrable_of_integrable_lp (Φ j) (hΦ_int j) (ψ j) hψm (hφψ j)
  have hmemσ (j : J) :
      MemLp (Function.uncurry (σj j)) 2 (trimMeasureT (μ := μ) T ℱ) := by
    have hk_int : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Ioc 0 T) timeMeasure := by
      refine integrableOn_const (μ := timeMeasure) (s := Ioc 0 T) (C := (1 : ℝ)) ?_
      rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top
    have hk_int' : IntegrableOn (fun s : ℝ≥0 => ((1 : ℝ) ^ 2)) (Ioc 0 T) timeMeasure := by
      simpa only [one_pow] using hk_int
    have h := memLp_mul_bdd (μ := μ) (ℱ := ℱ) (σ := σj j) (hpred j)
      (k := fun _ => (1 : ℝ)) measurable_const (hC0 j) (hCbd j) T hk_int'
    simpa only [one_mul, Function.uncurry_apply_pair] using h
  let σClass (j : J) : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    (hmemσ j).toLp (Function.uncurry (σj j))
  let g₀ (j : J) : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
    bandRestrict (μ := μ) T 0 t (σClass j)
  have hg (j : J) :
      ⇑(g₀ j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun p : ℝ≥0 × Ω => ∫ r, ψ j r p ∂ν := by
    filter_upwards [coeFn_bandRestrict (μ := μ) T 0 t (by positivity : (0 : ℝ≥0) ≤ t) (σClass j),
      MemLp.coeFn_toLp (hmemσ j),
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ,
      ae_fst_ne_trimMeasureT (μ := μ) (ℱ := ℱ) T t] with p hb hpσ hsupp hne
    rw [hb]
    have hσp : (⇑(σClass j) : ℝ≥0 × Ω → ℝ) p = σj j p.1 p.2 := by
      simpa only [Function.uncurry] using hpσ
    rw [hσp]
    have hint := hnu_int (fun r : ℝ≥0 => ψ j r p)
    rw [hint]
    have hstep : (∫ r in Ioc 0 t, resolventDensity α r * ψ j r p ∂timeMeasure)
        = ∫ r in Ioc 0 t, resolventDensity α r *
            (fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (p.1 : ℝ)) *
              σj j p.1 p.2) ∂timeMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [ψ, hr, if_pos]
    rw [hstep]
    have hfactor : (∫ r in Ioc 0 t, resolventDensity α r *
          (fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (p.1 : ℝ)) *
            σj j p.1 p.2) ∂timeMeasure)
        = (∫ r in Ioc 0 t, resolventDensity α r *
            fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (p.1 : ℝ)) ∂timeMeasure) *
          σj j p.1 p.2 := by
      rw [show (fun r : ℝ≥0 => resolventDensity α r *
            (fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (p.1 : ℝ)) *
              σj j p.1 p.2))
          = fun r : ℝ≥0 => (resolventDensity α r *
              fractionalKernelExt α ((t : ℝ) - (r : ℝ) - (p.1 : ℝ))) *
              σj j p.1 p.2 from by
            funext r; ring]
      rw [integral_mul_const]
    rw [hfactor, setIntegral_resolvent_mul_shifted_kernel_eq_ite hα0 hα1]
    have hI : (Ioc 0 t).indicator (fun _ => (1 : ℝ)) p.1 =
        if p.1 < t then (1 : ℝ) else 0 := by
      by_cases hlt : p.1 < t
      · have hmem : p.1 ∈ Ioc 0 t := ⟨hsupp.1, hlt.le⟩
        simp [Set.indicator_of_mem hmem, hlt]
      · have hnot : p.1 ∉ Ioc 0 t := by
          intro hp
          exact hlt (lt_of_le_of_ne hp.2 hne)
        simp [Set.indicator_of_notMem hnot, hlt]
    rw [hI]
  have hstoch (j : J) :
      (∫ r, itoIntegralCLM (hB.filtered j) T (Φ j r) ∂ν)
        = itoIntegralCLM (hB.filtered j) T (g₀ j) := by
    have h := stochFubini_ito (hB.filtered j) T (Φ j) (hΦ_int j) (ψ j)
      (hψ_int j) (hφψ j) (g₀ j) (hg j)
    have hfun : (fun x : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) =>
        (ItoIntegralCovariation.itoIsometry (hB.filtered j) T) x)
        = fun x => itoIntegralCLM (hB.filtered j) T x := by
      funext x
      rfl
    simpa only [hfun] using h
  let Fsum : ℝ≥0 → Lp ℝ 2 μ := fun r =>
    ∑ j, itoIntegralCLM (hB.filtered j) T (Φ j r)
  have hFsum_ae : AEStronglyMeasurable Fsum ν := by
    have hterm (j : J) : AEStronglyMeasurable
        (fun r : ℝ≥0 => itoIntegralCLM (hB.filtered j) T (Φ j r)) ν :=
      (itoIntegralCLM (hB.filtered j) T).continuous.comp_aestronglyMeasurable (hΦ_ae j)
    have hsum := Finset.aestronglyMeasurable_sum (μ := ν) Finset.univ
      (fun j (_ : j ∈ (Finset.univ : Finset J)) => hterm j)
    have hEqfun : (∑ i : J, fun r : ℝ≥0 => itoIntegralCLM (hB.filtered i) T (Φ i r))
        = Fsum := by
      funext r
      simp only [Fsum, Finset.sum_apply]
    rw [hEqfun] at hsum
    exact hsum
  have hFsum_int : Integrable Fsum ν := by
    have hsum := integrable_finsetSum (μ := ν) Finset.univ
      (f := fun j : J => fun r : ℝ≥0 => itoIntegralCLM (hB.filtered j) T (Φ j r))
      (fun j _ => (itoIntegralCLM (hB.filtered j) T).integrable_comp (hΦ_int j))
    simpa only [Fsum] using hsum
  obtain ⟨f, hf_sm, hf_F⟩ := MeasureTheory.Lp.exists_jointVersion_ae
    (μ := μ) (ν := ν) (F := Fsum) hFsum_ae
  have hf_sm' : AEStronglyMeasurable (Function.uncurry (fun r ω => f (r, ω))) (ν.prod μ) := by
    convert hf_sm.aestronglyMeasurable using 1
    funext p
    rcases p with ⟨r, ω⟩
    rfl
  have hf_F' : ∀ᵐ r ∂ν, (⇑(Fsum r) : Ω → ℝ) =ᵐ[μ] fun ω => f (r, ω) :=
    hf_F.mono fun r hr => hr.symm
  have hf_int : JointIntegrable (fun r ω => f (r, ω)) ν μ :=
    jointIntegrable_of_integrable_lp Fsum hFsum_int (fun r ω => f (r, ω)) hf_sm' hf_F'
  have hcoef := coeFn_integral_ae_eq Fsum hFsum_int (fun r ω => f (r, ω)) hf_int hf_F'
  have hBint : (∫ r, Fsum r ∂ν) =
      ∑ j, itoIntegralCLM (hB.filtered j) T (g₀ j) := by
    dsimp only [Fsum]
    rw [integral_finsetSum Finset.univ (f := fun j : J => fun r : ℝ≥0 =>
      itoIntegralCLM (hB.filtered j) T (Φ j r))
      (fun j _ => (itoIntegralCLM (hB.filtered j) T).integrable_comp (hΦ_int j))]
    exact Finset.sum_congr rfl fun j _ => hstoch j
  have hBint_coe : ⇑(∫ r, Fsum r ∂ν) =ᵐ[μ]
      fun ω => ∑ j, itoIntegralCLM (hB.filtered j) T (g₀ j) ω := by
    rw [hBint]
    filter_upwards [Lp.coeFn_finsetSum (μ := μ) Finset.univ
      (fun j : J => itoIntegralCLM (hB.filtered j) T (g₀ j))] with ω hω
    simpa only [Finset.sum_apply] using hω
  have hVcomp_meas : Measurable (Function.uncurry fun r ω => V (t - r) ω) := by
    have hmap : Measurable fun p : ℝ≥0 × Ω => (t - p.1, p.2) :=
      (measurable_const.sub measurable_fst).prodMk measurable_snd
    exact hVmeas.comp hmap
  have hset_eq : MeasurableSet {p : ℝ≥0 × Ω | V (t - p.1) p.2 = f p} :=
    measurableSet_eq_fun hVcomp_meas hf_sm.measurable
  have hVf_prod : ∀ᵐ p ∂(ν.prod μ), V (t - p.1) p.2 = f p := by
    rw [Measure.ae_prod_iff_ae_ae hset_eq]
    filter_upwards [hν_supp, hf_F'] with r hr hfr
    have hrle : r ≤ t := hr.2
    have huT : t - r ≤ T := (tsub_le_self).trans ht
    filter_upwards [hVshift (t - r) huT, hfr,
      Lp.coeFn_finsetSum (μ := μ) Finset.univ
        (fun i : J => itoIntegralCLM (hB.filtered i) T (Φ i r))] with ω hV hF hSum
    have hV' : V (t - r) ω =
        ∑ i, itoIntegralCLM (hB.filtered i) T (Φ i r) ω := by
      refine hV.trans (Finset.sum_congr rfl fun i _ => ?_)
      congr 1
      dsimp only [Φ]
      rw [dif_pos hrle]
    calc
      V (t - r) ω = ∑ i, itoIntegralCLM (hB.filtered i) T (Φ i r) ω := hV'
      _ = Fsum r ω := by
        simpa only [Finset.sum_apply, Fsum] using hSum.symm
      _ = f (r, ω) := hF
  have hVf_swap : ∀ᵐ ω ∂μ, ∀ᵐ r ∂ν, V (t - r) ω = f (r, ω) := by
    have hstep : ∀ᵐ r ∂ν, ∀ᵐ ω ∂μ, V (t - r) ω = f (r, ω) :=
      (Measure.ae_prod_iff_ae_ae hset_eq).1 hVf_prod
    exact (Measure.ae_ae_comm (μ := ν) (ν := μ) hset_eq).mp hstep
  have hLHS_f : ∀ᵐ ω ∂μ, (∫ r, V (t - r) ω ∂ν) = ∫ r, f (r, ω) ∂ν := by
    filter_upwards [hVf_swap] with ω hω
    exact integral_congr_ae hω
  have hoc (j : J) :
      localItoMod (hB.filtered j)
          (hτ j) t
        =ᵐ[μ] itoIntegralCLM (hB.filtered j) T (g₀ j) := by
    have h1 : localItoMod (hB.filtered j)
          (hτ j) t
        =ᵐ[μ] itoProcessCLM (hB.filtered j) T t (σClass j) :=
      localItoMod_ae_eq_itoProcessCLM (hB.filtered j) (hBc j)
        (hτ j)
        (hmemσ j) ht
    have h2eq : itoIntegralCLM (hB.filtered j) T (g₀ j)
        = itoProcessCLM (hB.filtered j) T t (σClass j) := by
      have hband := itoIntegralCLM_bandRestrict (hB.filtered j) T (σClass j)
        (a := 0) (b := t) (by positivity : (0 : ℝ≥0) ≤ T) ht
      simpa only [g₀, itoProcessCLM_zero_time, sub_zero] using hband
    have h2 : ⇑(itoIntegralCLM (hB.filtered j) T (g₀ j))
        =ᵐ[μ] ⇑(itoProcessCLM (hB.filtered j) T t (σClass j)) := by
      rw [h2eq]
    exact h1.trans h2.symm
  filter_upwards [hLHS_f, hcoef, hBint_coe,
    ae_all_iff.2 hoc] with ω hL hCf hBi hl
  calc
    (∫ r in Ioc 0 t, resolventDensity α r * V (t - r) ω ∂timeMeasure)
        = ∫ r, V (t - r) ω ∂ν := (hnu_int (fun r => V (t - r) ω)).symm
    _ = ∫ r, f (r, ω) ∂ν := hL
    _ = (∫ r, Fsum r ∂ν) ω := hCf.symm
    _ = ∑ j, itoIntegralCLM (hB.filtered j) T (g₀ j) ω := hBi
    _ = ∑ j, localItoMod (hB.filtered j)
          (hτ j) t ω :=
      Finset.sum_congr rfl fun j _ => (hl j).symm

/-- **Bounded-coefficient stochastic convolution associativity for a jointly measurable
version `V` of the convolved martingale.** -/
theorem stochasticConvolutionIdentityVersion_of_bounded
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hσ_bd : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ω, |volterraSigma σc X j s ω| ≤ C)
    (V : ℝ≥0 → Ω → ℝ) (hVmeas : Measurable (Function.uncurry V))
    (hVeq : ∀ t ≤ T, V t =ᵐ[μ] convolvedMartingale hSol t) :
    StochasticConvolutionIdentityVersion hSol V hσ_cont := by
  classical
  choose C hC0 hCbd using hσ_bd
  have hpred (j : J) : IsStronglyPredictable ℱ (volterraSigma σc X j) :=
    volterraSigma_isStronglyPredictable hσ_cont hSol.adapted hSol.continuous j
  have hτ (j : J) : PathwiseSquareIntegrable ℱ T (volterraSigma σc X j) :=
    volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j
  have hVshift (u : ℝ≥0) (hu : u ≤ T) : V u =ᵐ[μ] fun ω =>
      ∑ j, itoIntegralCLM (hB.filtered j) T
        (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := volterraSigma σc X j) (hpred j)
          hαhalf hα1 (hC0 j) (hCbd j) T u) ω := by
    filter_upwards [hVeq u hu,
      convolvedMartingale_ae_eq_sum_shiftMulLp (μ := μ) (ℱ := ℱ) (B := B) (hB := hB)
        hαhalf hα1 hBc hσ_cont hSol C hC0 hCbd (u := u) hu] with ω h1 h2
    exact h1.trans h2
  exact stochasticConvolutionIdentityVersion_of_bounded_process (hB := hB)
    hαhalf hα1 hBc hpred C hC0 hCbd hτ V hVmeas hVshift

/-- **Bounded-state, bounded-continuous-diffusion stochastic convolution identity.** Combines the
peer's jointly measurable version construction with the bounded version theorem above. -/
theorem exists_stochasticConvolutionIdentityVersion_of_bounded
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    {R : ℝ} (hR : 0 ≤ R) (hXbd : ∀ s, s ≤ T → ∀ ω, |X s ω ()| ≤ R)
    (hσ_bd : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ω, |volterraSigma σc X j s ω| ≤ C) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ t ≤ T, V t =ᵐ[μ] convolvedMartingale hSol t) ∧
      StochasticConvolutionIdentityVersion hSol V hσ_cont := by
  obtain ⟨V, hVmeas, hVeq⟩ :=
    RoughLogSVSingularConvolvedMeasurable.exists_jointlyMeasurable_convolvedMartingale_of_bounded
      hB hBc hαhalf hα1 hσ_cont hSol hR hXbd
  refine ⟨V, hVmeas, hVeq, ?_⟩
  exact stochasticConvolutionIdentityVersion_of_bounded hαhalf hα1 hBc hσ_cont hSol hσ_bd
    V hVmeas hVeq

/-- **Unbounded-state stochastic convolution associativity for the global jointly measurable
version.** No boundedness of `X` or of the diffusion coefficient is assumed. -/
theorem exists_stochasticConvolutionIdentityVersion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ t ≤ T, V t =ᵐ[μ] convolvedMartingale hSol t) ∧
      StochasticConvolutionIdentityVersion hSol V hσ_cont := by
  classical
  obtain ⟨V, hVmeas, hVeq⟩ :=
    RoughLogSVConvolvedVersion.exists_jointlyMeasurable_convolvedMartingale
      hαhalf hα1 hBc hσ_cont hSol
  refine ⟨V, hVmeas, hVeq, ?_⟩
  -- stopping times at norm levels
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => X t ω ()
  have hYad : StronglyAdapted ℱ Y := fun t =>
    (continuous_apply ()).comp_stronglyMeasurable (hSol.adapted t)
  have hYc : ∀ ω, Continuous fun t : ℝ≥0 => Y t ω := fun ω =>
    (continuous_apply ()).comp (hSol.continuous ω)
  obtain ⟨τ, hτ_stop, hτ_le, hτ_bound, hτ_event⟩ :=
    exists_isStop_norm_le (ℱ := ℱ) hYad hYc T
  have hτ_meas (n : ℕ) : Measurable (τ n) :=
    measurable_of_Iic fun r => (ℱ.le r) _ (hτ_stop n r)
  let σj : J → ℝ≥0 → Ω → ℝ := fun j => volterraSigma σc X j
  have hσj_ad (j : J) : StronglyAdapted ℱ (σj j) := by
    intro s
    have hcont : Continuous fun x : Unit → ℝ => σc s x () j :=
      (hσ_cont j).comp (continuous_const.prodMk continuous_id)
    exact hcont.comp_stronglyMeasurable (hSol.adapted s)
  have hσj_cont (j : J) : ∀ ω, Continuous fun s : ℝ≥0 => σj j s ω := by
    intro ω
    exact (hσ_cont j).comp (continuous_id.prodMk (hSol.continuous ω))
  have hσj_pred (j : J) : IsStronglyPredictable ℱ (σj j) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (hσj_ad j)
      fun ω _ => (hσj_cont j ω).continuousWithinAt
  let σn : ℕ → J → ℝ≥0 → Ω → ℝ := fun n j s ω =>
    cutIoc (fun ω => (τ n ω : WithTop ℝ≥0)) (Function.uncurry (σj j)) (s, ω)
  have hσn_pred (n : ℕ) (j : J) : IsStronglyPredictable ℱ (σn n j) := by
    have h := stronglyMeasurable_cutIoc (hτ_stop n).isStoppingTime (hσj_pred j)
    have hfun : Function.uncurry (σn n j) =
        cutIoc (fun ω => (τ n ω : WithTop ℝ≥0)) (Function.uncurry (σj j)) := by
      funext p; rfl
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry (σn n j))
    rw [hfun]
    exact h
  have hσn_bd (n : ℕ) (j : J) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ω, |σn n j s ω| ≤ C := by
    obtain ⟨C, hC0, hC⟩ :=
      RoughLogSVSingularConvolvedMeasurable.exists_bound_sigma_coord
        (σc := σc) hσ_cont T (by positivity : (0 : ℝ) ≤ (n : ℝ)) j
    refine ⟨C, hC0, fun s ω => ?_⟩
    have hbound : ∀ ω (t : ℝ≥0), 0 < t →
        (t : WithTop ℝ≥0) ≤ (τ n ω : WithTop ℝ≥0) →
        |Function.uncurry (σj j) (t, ω)| ≤ C := by
      intro ω t ht0 htτ
      have htT : t ≤ T := (WithTop.coe_le_coe.mp htτ).trans (hτ_le n ω)
      have hXt : |X t ω ()| ≤ (n : ℝ) := by
        have hb := hτ_bound n ω t ht0 (WithTop.coe_le_coe.mp htτ)
        simpa [Y, Real.norm_eq_abs] using hb
      have hmem : t ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, htT⟩
      have hle := hC t hmem (X t ω ()) hXt
      have hval : Function.uncurry (σj j) (t, ω) =
          σc t (fun _ : Unit => X t ω ()) () j := by
        simp only [Function.uncurry_apply_pair, σj, volterraSigma]
      rw [hval]
      exact hle
    have hcut := abs_cutIoc_le_max (τ := fun ω => (τ n ω : WithTop ℝ≥0))
      (H := Function.uncurry (σj j)) (c := C) hbound (s, ω)
    rw [max_eq_left hC0] at hcut
    exact hcut
  choose Cn hCn0 hCnbd using hσn_bd
  -- jointly measurable stopped versions W n j and their sums Vn n
  have hW_exists : ∀ n j, ∃ W : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry W) ∧
      ∀ u ≤ T, W u =ᵐ[μ] localItoMod (hB.filtered j)
        (RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
          (μ := μ) (ℱ := ℱ) (σ := σn n j) (hσn_pred n j) hαhalf hα1
          (hCn0 n j) (hCnbd n j) (T := u) (u := u) le_rfl) u := by
    intro n j
    exact RoughLogSVSingularConvolvedMeasurable.exists_jointlyMeasurable_shifted_localIto
      (μ := μ) (ℱ := ℱ) (B := fun t ω => B j t ω) (hB.filtered j) (hBc j)
      hαhalf hα1 (hσn_pred n j) (hCn0 n j) (hCnbd n j) T
  choose W hWmeas hWloc using hW_exists
  let Vn : ℕ → ℝ≥0 → Ω → ℝ := fun n u ω => ∑ j, W n j u ω
  have hVn_meas (n : ℕ) : Measurable (Function.uncurry (Vn n)) := by
    have hsum : Function.uncurry (Vn n) =
        fun p : ℝ≥0 × Ω => ∑ j, (Function.uncurry (W n j)) p := by
      funext p; rfl
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun j _ => hWmeas n j
  have hVn_shift (n : ℕ) (u : ℝ≥0) (hu : u ≤ T) : Vn n u =ᵐ[μ] fun ω =>
      ∑ j, itoIntegralCLM (hB.filtered j) T
        (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σn n j) (hσn_pred n j)
          hαhalf hα1 (hCn0 n j) (hCnbd n j) T u) ω := by
    have hterm (j : J) : W n j u =ᵐ[μ] fun ω =>
        itoIntegralCLM (hB.filtered j) T
          (shiftMulLpFamily (μ := μ) (ℱ := ℱ) (σ := σn n j) (hσn_pred n j)
            hαhalf hα1 (hCn0 n j) (hCnbd n j) T u) ω :=
      (hWloc n j u hu).trans
        (shiftedLocalIto_ae_eq_itoIntegralCLM (hB := hB.filtered j) (hBc := hBc j)
          hαhalf hα1 (hσn_pred n j) (hCn0 n j) (hCnbd n j) hu)
    filter_upwards [ae_all_iff.2 fun j => hterm j] with ω hω
    simp only [Vn]
    exact Finset.sum_congr rfl fun j _ => hω j
  -- bounded identity for each stopped level
  have hIdn (n : ℕ) : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      (∫ r in Ioc 0 t, resolventDensity α r * Vn n (t - r) ω ∂timeMeasure)
        = ∑ j, localItoMod (hB.filtered j)
            (PathwiseSquareIntegrable.of_bounded (T := T) (hσn_pred n j) (hCnbd n j)) t ω :=
    stochasticConvolutionIdentityVersion_of_bounded_process (hB := hB)
      hαhalf hα1 hBc (hσn_pred n) (Cn n) (hCn0 n) (hCnbd n)
      (fun j => PathwiseSquareIntegrable.of_bounded (T := T) (hσn_pred n j) (hCnbd n j))
      (Vn n) (hVn_meas n) (hVn_shift n)
  -- stopped versions equal the original convolution on `{u ≤ τ n}`
  have hVn_eq (n : ℕ) (u : ℝ≥0) (hu : u ≤ T) : ∀ᵐ ω ∂μ, u ≤ τ n ω →
      Vn n u ω = convolvedMartingale hSol u ω := by
    have hterm (j : J) : ∀ᵐ ω ∂μ, u ≤ τ n ω →
        W n j u ω = localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω := by
      have hEq : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc 0 u, t ≤ τ n ω →
          (fun s ω => convCoeff (fractionalKernel α) σc u s (X s ω) () j) t ω =
            (fun s ω => fractionalKernel α (u - s) * σn n j s ω) t ω := by
        refine Filter.Eventually.of_forall fun ω t ht hτ => ?_
        have ht0 : 0 < t := ht.1
        have hcut : σn n j t ω = σj j t ω := by
          dsimp only [σn]
          rw [cutIoc_of_le (H := Function.uncurry (σj j)) ht0 (WithTop.coe_le_coe.2 hτ)]
          rfl
        simp [convCoeff, Pi.smul_apply, smul_eq_mul, hcut, σj, volterraSigma]
      have hUntil := localItoMod_eq_until (hB.filtered j) (hBc j)
        (hSol.diffusion u hu () j)
        (RoughLogSVSingularConvolvedMeasurable.pathwiseSquareIntegrable_shiftMul
          (μ := μ) (ℱ := ℱ) (σ := σn n j) (hσn_pred n j) hαhalf hα1
          (hCn0 n j) (hCnbd n j) (T := u) (u := u) le_rfl)
        (hτ_stop n) hEq
      filter_upwards [hWloc n j u hu, hUntil] with ω hV hU hτ
      rw [hV]
      exact (hU u le_rfl hτ).symm
    have hsum : ∀ᵐ ω ∂μ, u ≤ τ n ω →
        Vn n u ω = ∑ j, localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω := by
      filter_upwards [ae_all_iff.2 fun j => hterm j] with ω hω hτ
      simp only [Vn]
      exact Finset.sum_congr rfl fun j _ => hω j hτ
    filter_upwards [hsum] with ω hω
    intro hτ
    rw [hω hτ]
    simp only [convolvedMartingale, dif_pos hu]
  -- stopped local integrals coincide with the original ones on `{t ≤ τ n}`
  have hLoc_eq (n : ℕ) (j : J) : ∀ᵐ ω ∂μ, ∀ s ≤ T, s ≤ τ n ω →
      localItoMod (hB.filtered j)
          (PathwiseSquareIntegrable.of_bounded (T := T) (hσn_pred n j) (hCnbd n j)) s ω =
        localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) s ω := by
    have hEq : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 T, s ≤ τ n ω → σn n j s ω = σj j s ω := by
      refine Filter.Eventually.of_forall fun ω s hs hτ => ?_
      dsimp only [σn]
      rw [cutIoc_of_le (H := Function.uncurry (σj j)) hs.1 (WithTop.coe_le_coe.2 hτ)]
      rfl
    have hτn_fn : (fun s ω => σn n j s ω) = σn n j := rfl
    exact localItoMod_eq_until (hB.filtered j) (hBc j)
      (PathwiseSquareIntegrable.of_bounded (T := T) (hσn_pred n j) (hCnbd n j))
      (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
      (hτ_stop n) (by
        filter_upwards [hEq] with ω hω s hs hτ
        exact hω s hs hτ)
  -- integrals of V and Vn agree on `{t ≤ τ n}`
  have hInt_eq (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, t ≤ τ n ω →
      (∫ r in Ioc 0 t, resolventDensity α r * V (t - r) ω ∂timeMeasure)
        = (∫ r in Ioc 0 t, resolventDensity α r * Vn n (t - r) ω ∂timeMeasure) := by
    let E : Set Ω := {ω | t ≤ τ n ω}
    have hE : MeasurableSet E := measurableSet_le measurable_const (hτ_meas n)
    let p : ℝ≥0 × Ω → Prop := fun q => V (t - q.1) q.2 = Vn n (t - q.1) q.2
    have hpmeas : MeasurableSet {q : ℝ≥0 × Ω | p q} := by
      have hVc : Measurable fun q : ℝ≥0 × Ω => V (t - q.1) q.2 := hVmeas.comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hVnc : Measurable fun q : ℝ≥0 × Ω => Vn n (t - q.1) q.2 := (hVn_meas n).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      exact measurableSet_eq_fun hVc hVnc
    have hprod : ∀ᵐ q ∂((timeMeasure.restrict (Ioc 0 t)).prod (μ.restrict E)), p q := by
      rw [Measure.ae_prod_iff_ae_ae hpmeas]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrle : r ≤ t := hr.2
      have huT : t - r ≤ T := (tsub_le_self).trans ht
      have hVc_ae : V (t - r) =ᵐ[μ] convolvedMartingale hSol (t - r) := hVeq (t - r) huT
      have hVnc_ae : ∀ᵐ ω ∂μ, t - r ≤ τ n ω →
          Vn n (t - r) ω = convolvedMartingale hSol (t - r) ω := hVn_eq n (t - r) huT
      have hVc' : ∀ᵐ ω ∂μ.restrict E,
          V (t - r) ω = convolvedMartingale hSol (t - r) ω :=
        ae_mono Measure.restrict_le_self hVc_ae
      have hVnc' : ∀ᵐ ω ∂μ.restrict E, t - r ≤ τ n ω →
          Vn n (t - r) ω = convolvedMartingale hSol (t - r) ω :=
        ae_mono Measure.restrict_le_self hVnc_ae
      filter_upwards [ae_restrict_mem hE, hVc', hVnc'] with ω hEω h1 h2
      have htτ : t - r ≤ τ n ω := (tsub_le_self).trans hEω
      exact h1.trans (h2 htτ).symm
    have hstep : ∀ᵐ r ∂(timeMeasure.restrict (Ioc 0 t)),
        ∀ᵐ ω ∂μ.restrict E, V (t - r) ω = Vn n (t - r) ω :=
      (Measure.ae_prod_iff_ae_ae hpmeas).1 hprod
    have hswap : ∀ᵐ ω ∂μ.restrict E,
        ∀ᵐ r ∂(timeMeasure.restrict (Ioc 0 t)), V (t - r) ω = Vn n (t - r) ω :=
      (Measure.ae_ae_comm (μ := timeMeasure.restrict (Ioc 0 t)) (ν := μ.restrict E)
        hpmeas).mp hstep
    have hI_E : ∀ᵐ ω ∂μ.restrict E,
        (∫ r in Ioc 0 t, resolventDensity α r * V (t - r) ω ∂timeMeasure)
          = (∫ r in Ioc 0 t, resolventDensity α r * Vn n (t - r) ω ∂timeMeasure) := by
      filter_upwards [hswap] with ω hω
      refine integral_congr_ae ?_
      filter_upwards [hω] with r hr
      rw [hr]
    exact (ae_restrict_iff' hE).1 hI_E
  -- assemble on each event `{t ≤ τ n}`
  intro t ht
  have hlevel (n : ℕ) : ∀ᵐ ω ∂μ, t ≤ τ n ω →
      (∫ r in Ioc 0 t, resolventDensity α r * V (t - r) ω ∂timeMeasure)
        = ∑ j, localItoMod (hB.filtered j)
            (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω := by
    filter_upwards [hIdn n t ht, hInt_eq n t ht,
      ae_all_iff.2 fun j => hLoc_eq n j] with ω hId hInt hlocj hτn
    have hsum_eq :
        (∑ j, localItoMod (hB.filtered j)
            (PathwiseSquareIntegrable.of_bounded (T := T) (hσn_pred n j) (hCnbd n j)) t ω)
          = ∑ j, localItoMod (hB.filtered j)
              (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω :=
      Finset.sum_congr rfl fun j _ => hlocj j t ht hτn
    calc
      (∫ r in Ioc 0 t, resolventDensity α r * V (t - r) ω ∂timeMeasure)
          = ∫ r in Ioc 0 t, resolventDensity α r * Vn n (t - r) ω ∂timeMeasure :=
            hInt hτn
      _ = ∑ j, localItoMod (hB.filtered j)
            (PathwiseSquareIntegrable.of_bounded (T := T) (hσn_pred n j) (hCnbd n j)) t ω :=
            hId
      _ = ∑ j, localItoMod (hB.filtered j)
            (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω :=
            hsum_eq
  have hAll := ae_all_iff.2 hlevel
  filter_upwards [hAll] with ω hω
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hτ_event ω)
  have htN : t ≤ τ N ω := by
    rw [hN N le_rfl]
    exact ht
  exact hω N htN

/-- Exact-named wrapper for the global unbounded version theorem. -/
theorem stochasticConvolutionIdentityVersion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ t ≤ T, V t =ᵐ[μ] convolvedMartingale hSol t) ∧
      StochasticConvolutionIdentityVersion hSol V hσ_cont :=
  exists_stochasticConvolutionIdentityVersion hαhalf hα1 hBc hσ_cont hSol

end RoughLogSVSingularConvolution
