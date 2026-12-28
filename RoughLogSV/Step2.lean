/-
  RoughLogSV/Step2.lean
  ==============================================================================
  Step 2 of the proof of Conjecture 4.5: the first-kind resolvent inversion.

  This file contains:
  * the fractional Volterra kernel `K_α(r) = r^(α-1) / Γ(α)` and its first-kind
    resolvent density `L_α(r) = r^(-α) / Γ(1-α)` (for `α = H + 1/2 ∈ (1/2, 1]`);
  * the Beta-integral convolutions `K_α * L_α = 1`;
  * the complete deterministic Volterra resolvent inversion for the fractional kernel
    (with the standard `IntegrableOn` triangle hypothesis in the singular branch);
  * the complete stochastic resolvent inversion in the classical case `α = 1` (`K = 1`,
    `L = δ₀`), including a stated localization at the capped hitting times of the path;
  * the reduction of the singular stochastic inversion to the stochastic Fubini
    (Volterra convolution associativity) identity.
-/

import RoughLogSVConjecture45
import RoughLogSV.Resolvent
import RoughLogSV.Assembly
import RoughLogSV.Stochastic
import MathFinLib.Probability.Brownian.SDE.VolterraEquation
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
import MathFinLib.Probability.Brownian.ExitTime
import MathFinLib.Probability.Martingales.DriftPath

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVStep2

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open MathFinLib.ItoLocalMartingale (nullsAlg)

/-! ## Fractional kernel and resolvent density -/

/-- Fractional Volterra kernel on the real line:
`K_α(r) = r^(α - 1) / Γ(α)`. -/
def fractionalKernelR (α : ℝ) (r : ℝ) : ℝ :=
  r ^ (α - 1) / Real.Gamma α

/-- Fractional Volterra kernel on the nonnegative time axis. -/
def fractionalKernel (α : ℝ) : ℝ≥0 → ℝ :=
  fun r => fractionalKernelR α (r : ℝ)

/-- First-kind resolvent density on the real line:
`L_α(r) = r^(-α) / Γ(1 - α)`. -/
def resolventDensityR (α : ℝ) (r : ℝ) : ℝ :=
  r ^ (-α) / Real.Gamma (1 - α)

/-- First-kind resolvent density on the nonnegative time axis. -/
def resolventDensity (α : ℝ) : ℝ≥0 → ℝ :=
  fun r => resolventDensityR α (r : ℝ)

/-- The fractional kernel agrees with the `ModelParams` kernel `t^(H-1/2)/Γ(H+1/2)`. -/
lemma fractionalKernel_ModelParams (p : ModelParams) :
    fractionalKernel p.α =
      fun r : ℝ≥0 => (r : ℝ) ^ (p.H - 1 / 2) / Real.Gamma (p.H + 1 / 2) := by
  funext r
  dsimp only [fractionalKernel, fractionalKernelR, ModelParams.α]
  have hExp : p.H + 1 / 2 - 1 = p.H - 1 / 2 := by ring
  rw [hExp]

/-! ## Beta-integral identities for the kernel and its resolvent -/

/-- The normalized first-kind resolvent density convolves with the fractional kernel to `1`. -/
lemma convolution_resolvent_fractionalKernel_eq_one_R {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ r in (0 : ℝ)..t,
        resolventDensityR α r * fractionalKernelR α (t - r) = 1 := by
  have hΓ1_pos : 0 < Real.Gamma (1 - α) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hΓ1_ne : Real.Gamma (1 - α) ≠ 0 := ne_of_gt hΓ1_pos
  have hΓ_ne : Real.Gamma α ≠ 0 := ne_of_gt hΓ_pos
  have hCongr : ∀ r : ℝ,
      resolventDensityR α r * fractionalKernelR α (t - r) =
        (r ^ (-α) * (t - r) ^ (α - 1)) /
          (Real.Gamma (1 - α) * Real.Gamma α) := by
    intro r
    dsimp only [resolventDensityR, fractionalKernelR]
    field_simp [hΓ1_ne, hΓ_ne]
  calc
    ∫ r in (0 : ℝ)..t,
        resolventDensityR α r * fractionalKernelR α (t - r)
        = ∫ r in (0 : ℝ)..t,
            (r ^ (-α) * (t - r) ^ (α - 1)) /
              (Real.Gamma (1 - α) * Real.Gamma α) := by
          apply intervalIntegral.integral_congr_ae
          exact Filter.Eventually.of_forall (fun r _ => hCongr r)
    _ = (∫ r in (0 : ℝ)..t, r ^ (-α) * (t - r) ^ (α - 1)) /
          (Real.Gamma (1 - α) * Real.Gamma α) := by
          rw [intervalIntegral.integral_div]
    _ = 1 := by
          rw [resolvent_beta_integral_eq hα0 hα1 ht]
          field_simp [hΓ1_ne, hΓ_ne]

/-- Shifted/reversed form of the kernel-resolvent Beta identity on `[s,t]`. -/
lemma integral_resolvent_mul_kernel_eq_one_R {α s t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hst : s < t) :
    ∫ u in s..t,
        resolventDensityR α (t - u) * fractionalKernelR α (u - s) = 1 := by
  let d : ℝ := t - s
  have hd : 0 < d := sub_pos.mpr hst
  have hshift :
      (∫ u in s..t,
          resolventDensityR α (t - u) * fractionalKernelR α (u - s))
        = ∫ v in (0 : ℝ)..d,
            resolventDensityR α (d - v) * fractionalKernelR α v := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => resolventDensityR α (d - v) * fractionalKernelR α v)
      s (a := s) (b := t)
    simpa [d, sub_sub_sub_cancel_right, sub_self, sub_zero] using h
  have hflip :
      (∫ v in (0 : ℝ)..d,
          resolventDensityR α (d - v) * fractionalKernelR α v)
        = ∫ r in (0 : ℝ)..d,
            resolventDensityR α r * fractionalKernelR α (d - r) := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun r : ℝ => resolventDensityR α r * fractionalKernelR α (d - r))
      d (a := (0 : ℝ)) (b := d)
    simpa [sub_sub_cancel, sub_self, sub_zero] using h
  rw [hshift, hflip]
  exact convolution_resolvent_fractionalKernel_eq_one_R hα0 hα1 hd

/-- The same identity as a `timeMeasure` set integral on `(0,t]`. -/
lemma setIntegral_timeMeasure_resolvent_mul_kernel_eq_one {α t : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ r in Ioc 0 t,
        resolventDensity α r * fractionalKernel α (t - r) ∂timeMeasure = 1 := by
  have hEq : ∀ r ∈ Ioc 0 t,
      resolventDensity α r * fractionalKernel α (t - r) =
        resolventDensityR α (r : ℝ) *
          fractionalKernelR α ((t : ℝ) - (r : ℝ)) := by
    intro r hr
    have hcoesub : ((t - r : ℝ≥0) : ℝ) = (t : ℝ) - (r : ℝ) :=
      NNReal.coe_sub hr.2
    dsimp only [resolventDensity, fractionalKernel]
    rw [hcoesub]
  have hset :
      (∫ r in Ioc 0 t,
          resolventDensity α r * fractionalKernel α (t - r) ∂timeMeasure) =
        ∫ r in Ioc 0 t,
          (fun x : ℝ => resolventDensityR α x *
            fractionalKernelR α ((t : ℝ) - x)) (r : ℝ) ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc hEq
  rw [hset]
  have hconv :
      (∫ r in Ioc 0 t,
          (fun x : ℝ => resolventDensityR α x *
            fractionalKernelR α ((t : ℝ) - x)) (r : ℝ) ∂timeMeasure) =
        ∫ x in (0 : ℝ)..(t : ℝ),
          resolventDensityR α x * fractionalKernelR α ((t : ℝ) - x) := by
    simpa only [NNReal.coe_zero] using
      setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := (0 : ℝ≥0)) (b := t) zero_le
        (fun x : ℝ => resolventDensityR α x * fractionalKernelR α ((t : ℝ) - x))
  rw [hconv]
  exact convolution_resolvent_fractionalKernel_eq_one_R hα0 hα1 (NNReal.coe_pos.mpr ht)

/-! ## Integrability of the two-endpoint singular kernel -/

lemma measurable_real_rpow_const (q : ℝ) : Measurable fun x : ℝ => x ^ q := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℝ) ?_
  refine continuousOn_of_forall_continuousAt ?_
  intro x hx
  exact Real.continuousAt_rpow_const x q (Or.inl (by simpa using hx))

/-- The product `(u-s)^(α-1) (t-u)^(-α)` is interval integrable on `[s,t]` for `0 < α < 1`. -/
lemma intervalIntegrable_rpow_endpoint_product {s t α : ℝ}
    (hst : s < t) (hα0 : 0 < α) (hα1 : α < 1) :
    IntervalIntegrable (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) volume s t := by
  let m : ℝ := (s + t) / 2
  have hsm : s < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) volume := by
    have h1 : Measurable fun u : ℝ => (u - s) ^ (α - 1) :=
      (measurable_real_rpow_const (α - 1)).comp (measurable_id.sub measurable_const)
    have h2 : Measurable fun u : ℝ => (t - u) ^ (-α) :=
      (measurable_real_rpow_const (-α)).comp (measurable_const.sub measurable_id)
    exact (h1.mul h2).aestronglyMeasurable
  have hleft :
      IntervalIntegrable (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) volume s m := by
    have hbase : IntervalIntegrable (fun u : ℝ => (u - s) ^ (α - 1)) volume s m := by
      have h0 : IntervalIntegrable (fun v : ℝ => v ^ (α - 1)) volume 0 (m - s) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [zero_add, sub_add_cancel] using h0.comp_sub_right s
    have hdom : IntervalIntegrable
        (fun u : ℝ => (u - s) ^ (α - 1) * (t - m) ^ (-α)) volume s m :=
      hbase.mul_const _
    refine hdom.mono_fun (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hsm.le] at hu
    have hus : 0 < u - s := sub_pos.mpr hu.1
    have htu : 0 < t - u := sub_pos.mpr (lt_of_le_of_lt hu.2 hmt)
    have htm : 0 < t - m := sub_pos.mpr hmt
    have hg0 : 0 ≤ (u - s) ^ (α - 1) * (t - u) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hus) _) (Real.rpow_nonneg (le_of_lt htu) _)
    have hb0 : 0 ≤ (u - s) ^ (α - 1) * (t - m) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hus) _) (Real.rpow_nonneg (le_of_lt htm) _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0, abs_of_nonneg hb0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hus) _)
    exact Real.rpow_le_rpow_of_nonpos htm (sub_le_sub_left hu.2 t) (by linarith : -α ≤ 0)
  have hright :
      IntervalIntegrable (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) volume m t := by
    have hbase : IntervalIntegrable (fun u : ℝ => (t - u) ^ (-α)) volume m t := by
      have h0 : IntervalIntegrable (fun v : ℝ => v ^ (-α)) volume 0 (t - m) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h := h0.comp_sub_left t
      simpa [sub_zero, sub_sub_cancel] using h.symm
    have hdom : IntervalIntegrable
        (fun u : ℝ => (m - s) ^ (α - 1) * (t - u) ^ (-α)) volume m t :=
      hbase.const_mul _
    refine hdom.mono_fun (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hmt.le] at hu
    have hus : 0 < u - s := sub_pos.mpr (lt_trans hsm hu.1)
    have htu_nonneg : 0 ≤ t - u := sub_nonneg.mpr hu.2
    have hms : 0 < m - s := sub_pos.mpr hsm
    have hg0 : 0 ≤ (u - s) ^ (α - 1) * (t - u) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hus) _) (Real.rpow_nonneg htu_nonneg _)
    have hb0 : 0 ≤ (m - s) ^ (α - 1) * (t - u) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hms) _) (Real.rpow_nonneg htu_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0, abs_of_nonneg hb0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htu_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos hms (sub_le_sub_right (le_of_lt hu.1) s)
      (by linarith : α - 1 ≤ 0)
  exact hleft.trans hright

/-! ## Volterra convolution and resolvent convolution operators -/

/-- The convolution integral `(K * f)(t) = ∫₀ᵗ K(t-s) f(s) ds` on `ℝ≥0`. -/
def volterraDrift (K : ℝ≥0 → ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Ioc 0 t, K (t - s) * f s ∂timeMeasure

/-- The first-kind resolvent convolution operator, with `L = δ₀` in the `α = 1` case. -/
def resolventConv (α : ℝ) (F : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if α < 1 then
    ∫ r in Ioc 0 t, resolventDensity α r * F (t - r) ∂timeMeasure
  else F t

lemma fractionalKernel_one : fractionalKernel (1 : ℝ) = fun _ : ℝ≥0 => 1 := by
  funext r
  dsimp only [fractionalKernel, fractionalKernelR]
  rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one]

lemma resolventConv_one (F : ℝ≥0 → ℝ) : resolventConv 1 F = F := by
  funext t
  dsimp only [resolventConv]
  rw [ite_eq_right (show ¬ ((1 : ℝ) < 1) by norm_num)]

/-- The unconvolved semimartingale `Z_t = ∫₀ᵗ a_s ds + ∑_j ∫₀ᵗ σ^j_s dB^j_s`,
where `σ^j` is supplied as a pathwise square-integrable process on `[0,T]`. -/
def itoUnconvolvedProcess {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (a : ℝ≥0 → Ω → ℝ) (σ : J → ℝ≥0 → Ω → ℝ)
    (hσ : ∀ j, PathwiseSquareIntegrable ℱ T (σ j)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  driftPath a t ω + ∑ j, localItoMod (hB.filtered j) (hσ j) t ω

/-- The `Z` associated with a Volterra solution, in the coordinates of the state
`ι = Unit`: unconvolved drift plus unconvolved stochastic integrals. -/
def volterraZ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ)
    (σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ)
    (X : ℝ≥0 → Ω → Unit → ℝ)
    (hσ : ∀ j, PathwiseSquareIntegrable ℱ T
      (fun s ω => σc s (X s ω) () j)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoUnconvolvedProcess hB T (fun s ω => b s (X s ω) ())
    (fun j s ω => σc s (X s ω) () j) hσ t ω

lemma volterraZ_eq_drift_add_sum {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ)
    (σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ)
    (X : ℝ≥0 → Ω → Unit → ℝ)
    (hσ : ∀ j, PathwiseSquareIntegrable ℱ T
      (fun s ω => σc s (X s ω) () j)) (t : ℝ≥0) (ω : Ω) :
    volterraZ hB T b σc X hσ t ω =
      (∫ s in Ioc 0 t, b s (X s ω) () ∂timeMeasure)
        + ∑ j, localItoMod (hB.filtered j) (hσ j) t ω := by
  rfl

/-- **`Z` has the Itô differential `dZ = a dt + ∑ σ^j dB^j`** whenever `a` is continuous adapted
and each `σ^j` is continuous adapted. This makes the semimartingale representation of the
unconvolved process in paper Step 2 available to `step2_test_function_ibp`. -/
theorem hasItoDifferential_itoUnconvolvedProcess
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (ha_ad : StronglyAdapted ℱ a) (ha_c : ∀ ω, Continuous fun s => a s ω)
    (hσ_ad : ∀ j, StronglyAdapted ℱ (σ j)) (hσ_c : ∀ j, ∀ ω, Continuous fun s => σ j s ω) :
    let hσ : ∀ j, PathwiseSquareIntegrable ℱ T (σ j) := fun j =>
      PathwiseSquareIntegrable.ofContinuous (hσ_ad j) (hσ_c j)
    HasItoDifferential hB T (itoUnconvolvedProcess hB T a σ hσ) a σ := by
  intro hσ
  have hap : IsStronglyPredictable ℱ a :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous ha_ad
      (fun ω _ => (ha_c ω).continuousWithinAt)
  have ha : PredictableMemLp ℱ μ T 1 a :=
    PredictableMemLp.of_continuousOn hap (fun ω => (ha_c ω).continuousOn)
  refine HasItoDifferential.of_eq (x := fun _ : Ω => (0 : ℝ)) measurable_const ha hσ
    (fun j => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards with ω
  intro t ht
  simp [itoUnconvolvedProcess]

/-- The unconvolved process `Z` starts at `0`. -/
theorem itoUnconvolvedProcess_zero_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    {a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ j, PathwiseSquareIntegrable ℱ T (σ j)) :
    ∀ᵐ ω ∂μ, itoUnconvolvedProcess hB T a σ hσ 0 ω = 0 := by
  filter_upwards [ae_all_iff.2 fun j =>
    localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ j)] with ω hω
  simp [itoUnconvolvedProcess, driftPath, hω]

/-! ## The classical branch `α = 1` (`K = 1`, `L = δ₀`) -/

/-- `localItoMod` only depends on the integrand function, not on the proof term witnessing
pathwise square integrability. -/
lemma localItoMod_congr_fun
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {hB : IsFilteredPreBrownian B ℱ μ}
    {T t : ℝ≥0} {σ τ : ℝ≥0 → Ω → ℝ} (hστ : σ = τ)
    (hσ : PathwiseSquareIntegrable ℱ T σ) (hτ : PathwiseSquareIntegrable ℱ T τ)
    (ω : Ω) :
    localItoMod hB hσ t ω = localItoMod hB hτ t ω := by
  cases hστ
  exact congrArg (fun h => localItoMod hB h t ω) (Subsingleton.elim hσ hτ)

/-- Pathwise square integrability of the unconvolved Volterra diffusion integrand
`(s,ω) ↦ σc(s, X_s) () j`, from joint continuity of `σc` along continuous adapted `X`. -/
lemma volterraSquareIntegrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    (hXad : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (j : J) :
    PathwiseSquareIntegrable ℱ T (fun s ω => σc s (X s ω) () j) := by
  have had : StronglyAdapted ℱ (fun s ω => σc s (X s ω) () j) := by
    intro s
    have hcont : Continuous fun x : Unit → ℝ => σc s x () j :=
      (hσ_cont j).comp (continuous_const.prodMk continuous_id)
    exact hcont.comp_stronglyMeasurable (hXad s)
  exact PathwiseSquareIntegrable.ofContinuous had
    (fun ω => (hσ_cont j).comp (continuous_id.prodMk (hXc ω)))

/-- The canonical unconvolved process `Z` associated with a continuous adapted state process
`X` and a jointly continuous diffusion coefficient `σc`. -/
noncomputable def volterraSolutionZ
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ)
    (σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ)
    (X : ℝ≥0 → Ω → Unit → ℝ)
    (hXad : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => volterraZ hB T b σc X
    (fun j => volterraSquareIntegrable hXad hXc hσ_cont j) t ω

lemma volterraSolutionZ_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ)
    (σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ)
    (X : ℝ≥0 → Ω → Unit → ℝ)
    (hXad : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (t : ℝ≥0) (ω : Ω) :
    volterraSolutionZ hB T b σc X hXad hXc hσ_cont t ω =
      driftPath (fun s ω => b s (X s ω) ()) t ω
        + ∑ j, localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hXad hXc hσ_cont j) t ω := by
  rfl

/-- **Step 2 stochastic resolvent inversion in the classical branch `K = 1`, `L = δ₀`**:
for an `IsVolterraSolution` of the convolution equation with kernel `1`, the unconvolved process
`Z` equals `X - g` at each time `t ≤ T`, almost surely. -/
theorem resolvent_inversion_convCoeff_one
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (1 : ℝ≥0 → ℝ) b)
      (convCoeff (1 : ℝ≥0 → ℝ) σc) T g X) :
    ∀ t ≤ T, ∀ᵐ ω ∂μ,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
        = X t ω () - g t ω () := by
  intro t ht
  let hσT : ∀ j, PathwiseSquareIntegrable ℱ T
      (fun s ω => σc s (X s ω) () j) :=
    fun j => volterraSquareIntegrable hSol.adapted hSol.continuous hσ_cont j
  let hσt : ∀ j, PathwiseSquareIntegrable ℱ t
      (fun s ω => σc s (X s ω) () j) := fun j => (hσT j).mono_horizon ht
  have hHor (j : J) :
      ∀ᵐ ω ∂μ, ∀ s ≤ t,
        localItoMod (hB.filtered j) (hσt j) s ω =
          localItoMod (hB.filtered j) (hσT j) s ω :=
    localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j) (hσt j) (hσT j) ht
  have hfun_eq (j : J) :
      (fun s ω => (convCoeff (1 : ℝ≥0 → ℝ) σc) t s (X s ω) () j) =
        fun s ω => σc s (X s ω) () j := by
    funext s ω
    simp only [convCoeff, Pi.one_apply, one_smul]
  have hLoc (j : J) :
      ∀ᵐ ω ∂μ,
        localItoMod (hB.filtered j) (hSol.diffusion t ht () j) t ω =
          localItoMod (hB.filtered j) (hσT j) t ω := by
    filter_upwards [hHor j] with ω hω
    have h1 := localItoMod_congr_fun (hB := hB.filtered j) (t := t)
      (hfun_eq j) (hSol.diffusion t ht () j) (hσt j) ω
    exact h1.trans (hω t le_rfl)
  have hIntEq (ω : Ω) :
      (∫ s in Ioc 0 t,
          (convCoeff (1 : ℝ≥0 → ℝ) b) t s (X s ω) () ∂timeMeasure) =
        ∫ s in Ioc 0 t, b s (X s ω) () ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    simp only [convCoeff, Pi.one_apply, one_smul]
  filter_upwards [hSol.equation t ht, ae_all_iff.2 hLoc] with ω hEqω hLocω
  have hEqω' := hEqω ()
  have hsum :
      (∑ j, localItoMod (hB.filtered j) (hSol.diffusion t ht () j) t ω) =
        ∑ j, localItoMod (hB.filtered j) (hσT j) t ω :=
    Finset.sum_congr rfl fun j _ => hLocω j
  rw [hIntEq ω, hsum] at hEqω'
  rw [volterraSolutionZ_eq hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω,
    driftPath]
  linarith

/-- **Simultaneous-in-time version of the classical-branch inversion.** If the forcing `g` also
has continuous paths (in particular for a constant forcing), the identity holds a.s. for all
`t ≤ T` at once. -/
theorem resolvent_inversion_convCoeff_one_ae_forall
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hg_cont : ∀ ω, Continuous fun t => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (1 : ℝ≥0 → ℝ) b)
      (convCoeff (1 : ℝ≥0 → ℝ) σc) T g X) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
        = X t ω () - g t ω () := by
  have hper := resolvent_inversion_convCoeff_one hBc hσ_cont hSol
  let hσT : ∀ j, PathwiseSquareIntegrable ℱ T
      (fun s ω => σc s (X s ω) () j) :=
    fun j => volterraSquareIntegrable hSol.adapted hSol.continuous hσ_cont j
  have hZcont :
      ∀ᵐ ω ∂μ, ContinuousOn (fun t =>
        volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω)
        (Set.Icc 0 T) := by
    have hLocCont : ∀ᵐ ω ∂μ, ∀ j, ContinuousOn (fun t =>
        localItoMod (hB.filtered j) (hσT j) t ω) (Set.Icc 0 T) :=
      ae_all_iff.2 fun j => localItoMod_continuousOn (hB.filtered j) (hBc j) (hσT j)
    filter_upwards [hLocCont] with ω hω
    have ha_path : Continuous fun s => b s (X s ω) () :=
      hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))
    have hInt : IntegrableOn (fun s => b s (X s ω) ()) (Set.Ioc 0 T) timeMeasure :=
      (ha_path.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdrift : ContinuousOn (fun t => driftPath (fun s ω => b s (X s ω) ()) t ω)
        (Set.Icc 0 T) := by
      simpa only [driftPath] using AdaptedDrift.continuousOn_setIntegral_Ioc (T := T) hInt
    have hsum : ContinuousOn (fun t => ∑ j,
        localItoMod (hB.filtered j) (hσT j) t ω) (Set.Icc 0 T) :=
      continuousOn_finsetSum _ fun j _ => hω j
    have hcont := hdrift.add hsum
    have hgoal : (fun t =>
        volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω) =
        fun t => driftPath (fun s ω => b s (X s ω) ()) t ω
          + ∑ j, localItoMod (hB.filtered j) (hσT j) t ω := by
      funext t
      exact volterraSolutionZ_eq hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
    rw [hgoal]
    exact hcont.congr (fun t _ => rfl)
  have hRcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω () - g t ω ()) (Set.Icc 0 T) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hXc : Continuous fun t => X t ω () :=
      (continuous_apply ()).comp (hSol.continuous ω)
    exact hXc.continuousOn.sub (hg_cont ω).continuousOn
  exact ae_forall_eq_of_continuousOn T hZcont hRcont hper

/-! ## Deterministic singular resolvent inversion -/

/-- Real-line Volterra convolution with the fractional kernel `K_α(r) = r^(α-1)/Γ(α)`. -/
def volterraDriftR (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, fractionalKernelR α (t - s) * f s

/-- Real-line first-kind resolvent convolution, with `L = δ₀` in the `α = 1` case. -/
def resolventConvR (α : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α < 1 then
    ∫ r in (0 : ℝ)..t, resolventDensityR α r * F (t - r)
  else F t

/-- **Deterministic Volterra resolvent inversion for the fractional kernel** (singular branch,
with the triangle-integrability hypothesis stated explicitly): for `0 < α < 1` and continuous `f`,
`L_α * (K_α * f) = ∫₀ᵗ f`. -/
theorem resolventConvR_volterraDriftR_eq
    {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (_htT : t ≤ T) {f : ℝ → ℝ} (_hf : ContinuousOn f (Set.Icc 0 T))
    (hInt : IntegrableOn
      (fun p : ℝ × ℝ =>
        resolventDensityR α (t - p.2) * fractionalKernelR α (p.2 - p.1) * f p.1)
      (triangleSet t) volume) :
    resolventConvR α (volterraDriftR α f) t = ∫ s in (0 : ℝ)..t, f s := by
  let G : ℝ → ℝ := fun u =>
    resolventDensityR α (t - u) *
      (∫ s in (0 : ℝ)..u, fractionalKernelR α (u - s) * f s)
  have hLHS : resolventConvR α (volterraDriftR α f) t = ∫ u in (0 : ℝ)..t, G u := by
    dsimp only [resolventConvR, volterraDriftR]
    rw [ite_eq_left hα1]
    have hcomp := intervalIntegral.integral_comp_sub_left (f := G) t
      (a := (0 : ℝ)) (b := t)
    have hfun : (fun r : ℝ => resolventDensityR α r *
        (∫ s in (0 : ℝ)..(t - r),
          fractionalKernelR α ((t - r) - s) * f s)) =
        fun r : ℝ => G (t - r) := by
      funext r
      dsimp only [G]
      have hsub : t - (t - r) = r := by ring
      rw [hsub]
    rw [hfun]
    rw [sub_self, sub_zero] at hcomp
    exact hcomp
  have hPull : (∫ u in (0 : ℝ)..t, G u) =
      ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u,
        resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro u _
    dsimp only [G]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro s _
    ring
  have hSwap := intervalIntegral_triangle_swap (T := t) ht0
    (f := fun s u : ℝ =>
      resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s)
    (by simpa only using hInt)
  have hInner : ∀ s : ℝ, s < t →
      (∫ u in s..t,
        resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s) = f s := by
    intro s hst
    calc
      (∫ u in s..t,
          resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s)
          = (∫ u in s..t,
              resolventDensityR α (t - u) * fractionalKernelR α (u - s)) * f s := by
            rw [intervalIntegral.integral_mul_const]
      _ = 1 * f s := by
            rw [integral_resolvent_mul_kernel_eq_one_R hα0 hα1 hst]
      _ = f s := by ring
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp
    rw [hset, Real.volume_singleton]
  have hLast : (∫ s in (0 : ℝ)..t, ∫ u in s..t,
        resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s)
      = ∫ s in (0 : ℝ)..t, f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with s hsne hsI
    rw [uIoc_of_le ht0] at hsI
    exact hInner s (lt_of_le_of_ne hsI.2 hsne)
  calc
    resolventConvR α (volterraDriftR α f) t
        = ∫ u in (0 : ℝ)..t, G u := hLHS
    _ = ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u,
          resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s := hPull
    _ = ∫ s in (0 : ℝ)..t, ∫ u in s..t,
          resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s := hSwap
    _ = ∫ s in (0 : ℝ)..t, f s := hLast

/-- The `α = 1` branch of the deterministic inversion (`K = 1`, `L = δ₀`). -/
theorem resolventConvR_volterraDriftR_eq_one {T t : ℝ} (_htT : t ≤ T) {f : ℝ → ℝ}
    (_hf : ContinuousOn f (Set.Icc 0 T)) :
    resolventConvR 1 (volterraDriftR 1 f) t = ∫ s in (0 : ℝ)..t, f s := by
  dsimp only [resolventConvR, volterraDriftR]
  rw [ite_eq_right (show ¬ ((1 : ℝ) < 1) by norm_num)]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro s _
  dsimp only [fractionalKernelR]
  rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_mul]

/-! ## Integrability of the two-endpoint triangle kernel -/

/-- The unnormalized two-endpoint kernel integral on `[s,t]`. -/
lemma integral_rpow_endpoint_product_R {α s t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hst : s < t) :
    ∫ u in s..t, (u - s) ^ (α - 1) * (t - u) ^ (-α) =
      Real.Gamma (1 - α) * Real.Gamma α := by
  let d : ℝ := t - s
  have hd : 0 < d := sub_pos.mpr hst
  have hshift :
      (∫ u in s..t, (u - s) ^ (α - 1) * (t - u) ^ (-α)) =
        ∫ v in (0 : ℝ)..d, v ^ (α - 1) * (d - v) ^ (-α) := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => v ^ (α - 1) * (d - v) ^ (-α)) s (a := s) (b := t)
    simpa [d, sub_sub_sub_cancel_right, sub_self, sub_zero] using h
  have hflip :
      (∫ v in (0 : ℝ)..d, v ^ (α - 1) * (d - v) ^ (-α)) =
        ∫ r in (0 : ℝ)..d, r ^ (-α) * (d - r) ^ (α - 1) := by
    calc
      (∫ v in (0 : ℝ)..d, v ^ (α - 1) * (d - v) ^ (-α))
          = ∫ v in (0 : ℝ)..d,
              (fun r : ℝ => r ^ (-α) * (d - r) ^ (α - 1)) (d - v) := by
            apply intervalIntegral.integral_congr_ae
            refine Filter.Eventually.of_forall ?_
            intro v _
            dsimp only
            rw [sub_sub_cancel]
            ring
      _ = ∫ r in (0 : ℝ)..d, r ^ (-α) * (d - r) ^ (α - 1) := by
            have h := intervalIntegral.integral_comp_sub_left
              (f := fun r : ℝ => r ^ (-α) * (d - r) ^ (α - 1)) d
              (a := (0 : ℝ)) (b := d)
            simpa [sub_self, sub_zero] using h
  rw [hshift, hflip]
  exact resolvent_beta_integral_eq hα0 hα1 hd

/-- Product integrability of the unnormalized two-endpoint kernel on the triangle
`0 < s ≤ u ≤ t`, for `0 < α < 1`. -/
lemma integrable_triSwap_rpow_endpoint_product {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    Integrable (triSwap t (fun s u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)))
      (volume.prod volume) := by
  let M0 : ℝ × ℝ → ℝ := fun p =>
    if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t then
      (p.1 - p.2) ^ (α - 1) * (t - p.1) ^ (-α)
    else 0
  have hM0eq : M0 = triSwap t (fun s u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) := by
    funext p
    rcases p with ⟨u, s⟩
    rfl
  have hM0measurable : Measurable M0 := by
    have hcond : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t} := by
      measurability
    dsimp only [M0]
    refine Measurable.ite hcond ?_ measurable_const
    have h1 : Measurable fun p : ℝ × ℝ => (p.1 - p.2) ^ (α - 1) :=
      (measurable_real_rpow_const (α - 1)).comp (measurable_fst.sub measurable_snd)
    have h2 : Measurable fun p : ℝ × ℝ => (t - p.1) ^ (-α) :=
      (measurable_real_rpow_const (-α)).comp (measurable_const.sub measurable_fst)
    exact h1.mul h2
  let μ : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) t)
  have hM0_meas : AEStronglyMeasurable M0 (μ.prod μ) :=
    hM0measurable.aestronglyMeasurable
  have hcond1 : ∀ᵐ s ∂μ, Integrable (fun u => M0 (u, s)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht.le] at hs
    by_cases hst : s < t
    · have hzero_out : ∀ u, u ∉ Set.Ioc s t → M0 (u, s) = 0 := by
        intro u hu
        have hnot : ¬ (s < u ∧ u ≤ t) := by simpa [Set.mem_Ioc] using hu
        by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ t
        · have hsu : s ≤ u := hcond.2.1
          have huT : u ≤ t := hcond.2.2
          have hnot_lt : ¬ s < u := fun hlt => hnot ⟨hlt, huT⟩
          have heq : u = s := le_antisymm (le_of_not_gt hnot_lt) hsu
          have hpow : (u - s) ^ (α - 1) = 0 := by
            rw [heq, sub_self, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
          dsimp only [M0]
          rw [ite_eq_left hcond, hpow, zero_mul]
        · dsimp only [M0]
          rw [ite_eq_right hcond]
      have hIntOn : IntegrableOn (fun u : ℝ => M0 (u, s)) (Set.Ioc s t) volume := by
        have hbase : IntegrableOn
            (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) (Set.Ioc s t) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp
            (intervalIntegrable_rpow_endpoint_product hst hα0 hα1)
        refine hbase.congr_fun ?_ measurableSet_Ioc
        intro u hu
        have hcond : 0 < s ∧ s ≤ u ∧ u ≤ t := ⟨hs.1, le_of_lt hu.1, hu.2⟩
        dsimp only [M0]
        rw [ite_eq_left hcond]
      exact (hIntOn.integrable_of_forall_notMem_eq_zero hzero_out).integrableOn
    · have hst_eq : s = t := le_antisymm hs.2 (le_of_not_gt hst)
      have hzero : ∀ u, M0 (u, s) = 0 := by
        intro u
        by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ t
        · have hu_eq : u = t := le_antisymm hcond.2.2 (hst_eq ▸ hcond.2.1)
          have hpow : (u - s) ^ (α - 1) = 0 := by
            rw [hu_eq, ← hst_eq, sub_self, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
          dsimp only [M0]
          rw [ite_eq_left hcond, hpow, zero_mul]
        · dsimp only [M0]
          rw [ite_eq_right hcond]
      have hfun : (fun u : ℝ => M0 (u, s)) = fun _ => 0 := by
        funext u
        exact hzero u
      rw [hfun]
      exact integrable_zero ℝ ℝ μ
  have hcond2 : Integrable (fun s => ∫ u, ‖M0 (u, s)‖ ∂μ) μ := by
    have hInnerEq : ∀ s : ℝ, 0 < s → s < t →
        (∫ u, ‖M0 (u, s)‖ ∂μ) = Real.Gamma (1 - α) * Real.Gamma α := by
      intro s hs0 hst
      have hpoint : ∀ u ∈ Set.uIoc (0 : ℝ) t,
          ‖M0 (u, s)‖ = (Set.Ioc s t).indicator
            (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) u := by
        intro u hu
        rw [uIoc_of_le ht.le] at hu
        by_cases hIoc : u ∈ Set.Ioc s t
        · have hu_lt : s < u := hIoc.1
          have hu_le_t : u ≤ t := hIoc.2
          have hcond : 0 < s ∧ s ≤ u ∧ u ≤ t := ⟨hs0, le_of_lt hu_lt, hu_le_t⟩
          have hnonneg : 0 ≤ (u - s) ^ (α - 1) * (t - u) ^ (-α) :=
            mul_nonneg (Real.rpow_nonneg (le_of_lt (sub_pos.mpr hu_lt)) _)
              (Real.rpow_nonneg (sub_nonneg.mpr hu_le_t) _)
          dsimp only [M0]
          rw [ite_eq_left hcond, Real.norm_eq_abs, abs_of_nonneg hnonneg]
          simp only [Set.indicator, hIoc, ite_true]
        · have hind : (Set.Ioc s t).indicator
              (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) u = 0 := by
            simp only [Set.indicator, hIoc, ite_false]
          by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ t
          · have hsu : s ≤ u := hcond.2.1
            have huT : u ≤ t := hcond.2.2
            have hu_eq_s : u = s := by
              by_contra hne
              exact hIoc ⟨lt_of_le_of_ne hsu (Ne.symm hne), huT⟩
            have hpow : (u - s) ^ (α - 1) = 0 := by
              rw [hu_eq_s, sub_self, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
            dsimp only [M0]
            rw [ite_eq_left hcond, hpow, zero_mul, norm_zero, hind]
          · dsimp only [M0]
            rw [ite_eq_right hcond, norm_zero, hind]
      have h1 : (∫ u, ‖M0 (u, s)‖ ∂μ) =
          ∫ u in Set.uIoc (0 : ℝ) t, ‖M0 (u, s)‖ := rfl
      calc
        (∫ u, ‖M0 (u, s)‖ ∂μ)
            = ∫ u in Set.uIoc (0 : ℝ) t, ‖M0 (u, s)‖ := h1
        _ = ∫ u in Set.uIoc (0 : ℝ) t, (Set.Ioc s t).indicator
              (fun u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) u :=
            setIntegral_congr_fun measurableSet_uIoc hpoint
        _ = ∫ u in Set.uIoc (0 : ℝ) t ∩ Set.Ioc s t,
              (u - s) ^ (α - 1) * (t - u) ^ (-α) := by
            rw [setIntegral_indicator measurableSet_Ioc]
        _ = ∫ u in Set.Ioc s t, (u - s) ^ (α - 1) * (t - u) ^ (-α) := by
            have hsub : Set.Ioc s t ⊆ Set.uIoc (0 : ℝ) t := by
              intro u hu
              rw [uIoc_of_le ht.le]
              exact ⟨lt_trans hs0 hu.1, hu.2⟩
            rw [Set.inter_eq_right.mpr hsub]
        _ = ∫ u in s..t, (u - s) ^ (α - 1) * (t - u) ^ (-α) := by
            rw [← intervalIntegral.integral_of_le hst.le]
        _ = Real.Gamma (1 - α) * Real.Gamma α :=
            integral_rpow_endpoint_product_R hα0 hα1 hst
    have hfin : volume (Set.uIoc (0 : ℝ) t) ≠ ∞ := by
      rw [uIoc_of_le ht.le, Real.volume_Ioc]
      simp
    have hconst_int : IntegrableOn (fun _ : ℝ => Real.Gamma (1 - α) * Real.Gamma α)
        (Set.uIoc (0 : ℝ) t) volume :=
      integrableOn_const (μ := volume) (s := Set.uIoc (0 : ℝ) t) hfin
    have hnull : μ {t} = 0 := by
      dsimp only [μ]
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      have hzero : (volume : Measure ℝ) {t} = 0 := Real.volume_singleton
      have hsub : {t} ∩ Set.uIoc (0 : ℝ) t ⊆ {t} := fun x hx => hx.1
      exact measure_mono_null hsub hzero
    have hne : ∀ᵐ s ∂μ, s ≠ t := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬ s ≠ t} = {t} := by
        ext s
        simp
      rw [hset, hnull]
    have hEqAe : (fun s => ∫ u, ‖M0 (u, s)‖ ∂μ) =ᵐ[μ]
        fun _ => Real.Gamma (1 - α) * Real.Gamma α := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with s hs hsne
      rw [uIoc_of_le ht.le] at hs
      exact hInnerEq s hs.1 (lt_of_le_of_ne hs.2 hsne)
    have hconstμ : Integrable (fun _ : ℝ => Real.Gamma (1 - α) * Real.Gamma α) μ :=
      hconst_int
    exact hconstμ.congr hEqAe.symm
  have hM0prod : Integrable M0 (μ.prod μ) :=
    (integrable_prod_iff' hM0_meas).2 ⟨hcond1, hcond2⟩
  have hM0OnR : IntegrableOn M0 (Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact hM0prod
  have hzeroR : ∀ p : ℝ × ℝ,
      p ∉ Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t → M0 p = 0 := by
    intro p hp
    rcases p with ⟨u, s⟩
    dsimp only [M0]
    by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ t
    · exfalso
      apply hp
      have hu0 : 0 < u := lt_of_lt_of_le hcond.1 hcond.2.1
      have huT : u ≤ t := hcond.2.2
      have hsT : s ≤ t := hcond.2.1.trans hcond.2.2
      simp only [Set.mem_prod]
      rw [uIoc_of_le ht.le]
      exact ⟨⟨hu0, huT⟩, ⟨hcond.1, hsT⟩⟩
    · rw [ite_eq_right hcond]
  have hM0global : Integrable M0 (volume.prod volume) :=
    hM0OnR.integrable_of_forall_notMem_eq_zero hzeroR
  rw [← hM0eq]
  exact hM0global

/-- Triangle integrability of the normalized resolvent kernel against a continuous function. -/
lemma integrableOn_triangle_resolvent_kernel_real {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 t)) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        resolventDensityR α (t - p.2) * fractionalKernelR α (p.2 - p.1) * f p.1)
      (triangleSet t) volume := by
  classical
  let LKS : ℝ → ℝ → ℝ := fun s u =>
    resolventDensityR α (t - u) * fractionalKernelR α (u - s) * f s
  let Kfun : ℝ × ℝ → ℝ := triSwap t LKS
  let Bfun : ℝ × ℝ → ℝ := fun p =>
    if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t then
      (p.1 - p.2) ^ (α - 1) * (t - p.1) ^ (-α)
    else 0
  have hB_eq : Bfun =
      triSwap t (fun s u : ℝ => (u - s) ^ (α - 1) * (t - u) ^ (-α)) := by
    funext p
    rcases p with ⟨u, s⟩
    rfl
  have hBint : Integrable Bfun (volume.prod volume) := by
    rw [hB_eq]
    exact integrable_triSwap_rpow_endpoint_product hα0 hα1 ht
  have hΓ1_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hΓ1_ne : Real.Gamma (1 - α) ≠ 0 := ne_of_gt hΓ1_pos
  have hΓ_ne : Real.Gamma α ≠ 0 := ne_of_gt hΓ_pos
  let cα : ℝ := (Real.Gamma (1 - α) * Real.Gamma α)⁻¹
  have hc_pos : 0 < cα := by dsimp only [cα]; positivity
  have hcoeff : ∀ u s : ℝ,
      resolventDensityR α (t - u) * fractionalKernelR α (u - s) =
        cα * ((u - s) ^ (α - 1) * (t - u) ^ (-α)) := by
    intro u s
    dsimp only [resolventDensityR, fractionalKernelR, cα]
    field_simp [hΓ1_ne, hΓ_ne]
  have hKfun_point : Kfun = fun p : ℝ × ℝ => cα * Bfun p * f p.2 := by
    funext p
    rcases p with ⟨u, s⟩
    dsimp only [Kfun, triSwap, LKS, Bfun]
    by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ t
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      rw [hcoeff u s]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, zero_mul]
  let fext : ℝ → ℝ := Set.piecewise (Set.Icc (0 : ℝ) t) f (fun _ => 0)
  have hfext_meas : Measurable fext := by
    dsimp only [fext]
    exact hf.measurable_piecewise continuousOn_const measurableSet_Icc
  have hKfun_ext : Kfun = fun p : ℝ × ℝ => cα * Bfun p * fext p.2 := by
    rw [hKfun_point]
    funext p
    rcases p with ⟨u, s⟩
    by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ t
    · have hsIcc : s ∈ Set.Icc (0 : ℝ) t :=
        ⟨le_of_lt hcond.1, hcond.2.1.trans hcond.2.2⟩
      dsimp only [fext]
      rw [Set.piecewise_eq_of_mem (Set.Icc (0 : ℝ) t) f (fun _ => 0) hsIcc]
    · have hB0 : Bfun (u, s) = 0 := by
        dsimp only [Bfun]
        rw [ite_eq_right hcond]
      rw [hB0]
      ring
  have hBmeas : Measurable Bfun := by
    have hcond : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t} := by
      measurability
    dsimp only [Bfun]
    refine Measurable.ite hcond ?_ measurable_const
    exact ((measurable_real_rpow_const (α - 1)).comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_real_rpow_const (-α)).comp (measurable_const.sub measurable_fst))
  have hKmeas : AEStronglyMeasurable Kfun (volume.prod volume) := by
    rw [hKfun_ext]
    have hm : Measurable fun p : ℝ × ℝ => cα * Bfun p * fext p.2 :=
      (measurable_const.mul hBmeas).mul (hfext_meas.comp measurable_snd)
    exact hm.aestronglyMeasurable
  obtain ⟨Mf, hMf⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hf
  let M : ℝ := max Mf 0
  have hf_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ M := fun s hs =>
    le_trans (hMf s hs) (le_max_left _ _)
  have hpoint_bound : ∀ p : ℝ × ℝ, ‖Kfun p‖ ≤ cα * M * ‖Bfun p‖ := by
    intro p
    rw [hKfun_point]
    dsimp only
    by_cases hcond : 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t
    · have hsIcc : p.2 ∈ Set.Icc (0 : ℝ) t :=
        ⟨le_of_lt hcond.1, hcond.2.1.trans hcond.2.2⟩
      have hB_val : Bfun p = (p.1 - p.2) ^ (α - 1) * (t - p.1) ^ (-α) := by
        dsimp only [Bfun]
        rw [ite_eq_left hcond]
      have hB_nonneg : 0 ≤ Bfun p := by
        rw [hB_val]
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hcond.2.1) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hcond.2.2) _)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hc_pos, abs_of_nonneg hB_nonneg]
      have hfM : |f p.2| ≤ M := by
        simpa only [Real.norm_eq_abs] using hf_bound p.2 hsIcc
      have hcB_nonneg : 0 ≤ cα * Bfun p := mul_nonneg hc_pos.le hB_nonneg
      calc
        cα * Bfun p * |f p.2| ≤ cα * Bfun p * M :=
          mul_le_mul_of_nonneg_left hfM hcB_nonneg
        _ = cα * M * Bfun p := by ring
    · have hB0 : Bfun p = 0 := by
        dsimp only [Bfun]
        rw [ite_eq_right hcond]
      rw [hB0]
      simp
  have hKint : Integrable Kfun (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => cα * M * ‖Bfun p‖) (volume.prod volume) :=
      hBint.norm.const_mul (cα * M)
    exact Integrable.mono' hdom hKmeas (Filter.Eventually.of_forall hpoint_bound)
  have htri : Integrable (triSwap t LKS) (volume.prod volume) := by
    simpa only [Kfun] using hKint
  exact (integrableOn_triangle_iff_integrable_triSwap).mpr htri

/-- **Unconditional deterministic Volterra resolvent inversion** for the fractional kernel:
for `0 < α < 1`, continuous `f`, and `0 ≤ t ≤ T`, `L_α * (K_α * f) = ∫₀ᵗ f`. -/
theorem resolventConvR_volterraDriftR_eq_of_continuousOn
    {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) :
    resolventConvR α (volterraDriftR α f) t = ∫ s in (0 : ℝ)..t, f s := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [resolventConvR, volterraDriftR]
  · have hf' : ContinuousOn f (Set.Icc 0 t) :=
      hf.mono (Set.Icc_subset_Icc le_rfl htT)
    exact resolventConvR_volterraDriftR_eq hα0 hα1 hT ht0 htT hf
      (integrableOn_triangle_resolvent_kernel_real hα0 hα1 htpos hf')

/-! ### Bridge to `ℝ≥0` and `timeMeasure` -/

/-- `volterraDrift` on `ℝ≥0` agrees with `volterraDriftR` after extending by `toNNReal`. -/
lemma volterraDrift_fractionalKernel_eq_interval {α : ℝ} {t : ℝ≥0} {f : ℝ≥0 → ℝ} :
    volterraDrift (fractionalKernel α) f t =
      volterraDriftR α (fun x : ℝ => f (Real.toNNReal x)) (t : ℝ) := by
  let g : ℝ → ℝ := fun x => f (Real.toNNReal x)
  have hEq : ∀ s ∈ Ioc 0 t,
      fractionalKernel α (t - s) * f s =
        fractionalKernelR α ((t : ℝ) - (s : ℝ)) * g (s : ℝ) := by
    intro s hs
    have hcoesub : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hs.2
    have hto : Real.toNNReal (s : ℝ) = s := Real.toNNReal_coe
    dsimp only [fractionalKernel, fractionalKernelR, g]
    rw [hcoesub, hto]
  have hset :
      (∫ s in Ioc 0 t, fractionalKernel α (t - s) * f s ∂timeMeasure) =
        ∫ s in Ioc 0 t,
          fractionalKernelR α ((t : ℝ) - (s : ℝ)) * g (s : ℝ) ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc hEq
  dsimp only [volterraDrift]
  rw [hset]
  have hconv := setIntegral_timeMeasure_Ioc_eq_intervalIntegral
    (a := (0 : ℝ≥0)) (b := t) zero_le
    (fun x : ℝ => fractionalKernelR α ((t : ℝ) - x) * g x)
  simpa only [NNReal.coe_zero, volterraDriftR] using hconv

/-- `resolventConv` on `ℝ≥0` agrees with `resolventConvR` after extending by `toNNReal`. -/
lemma resolventConv_eq_resolventConvR {α : ℝ} {t : ℝ≥0} {F : ℝ≥0 → ℝ} (hα1 : α < 1) :
    resolventConv α F t =
      resolventConvR α (fun x : ℝ => F (Real.toNNReal x)) (t : ℝ) := by
  let G : ℝ → ℝ := fun x => F (Real.toNNReal x)
  dsimp only [resolventConv, resolventConvR]
  rw [ite_eq_left hα1, ite_eq_left hα1]
  have hEq : ∀ r ∈ Ioc 0 t,
      resolventDensity α r * F (t - r) =
        resolventDensityR α (r : ℝ) * G ((t : ℝ) - (r : ℝ)) := by
    intro r hr
    have hcoesub : (t : ℝ) - (r : ℝ) = ((t - r : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hr.2]
    have hto : Real.toNNReal ((t - r : ℝ≥0) : ℝ) = t - r := Real.toNNReal_coe
    dsimp only [resolventDensity, resolventDensityR, G]
    rw [hcoesub, hto]
  have hset :
      (∫ r in Ioc 0 t, resolventDensity α r * F (t - r) ∂timeMeasure) =
        ∫ r in Ioc 0 t,
          resolventDensityR α (r : ℝ) * G ((t : ℝ) - (r : ℝ)) ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc hEq
  rw [hset]
  have hconv := setIntegral_timeMeasure_Ioc_eq_intervalIntegral
    (a := (0 : ℝ≥0)) (b := t) zero_le
    (fun x : ℝ => resolventDensityR α x * G ((t : ℝ) - x))
  simpa only [NNReal.coe_zero] using hconv

/-- **Deterministic fractional resolvent inversion on `(0,t]` using `timeMeasure`**:
for `0 < α < 1` and continuous `f` on `[0,T]`,
`resolventConv α (volterraDrift (fractionalKernel α) f) t = ∫₀ᵗ f`.
This is the deterministic drift half of paper Step 2. -/
theorem resolventConv_volterraDrift_fractionalKernel_eq
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) {t : ℝ≥0} (ht : t ≤ T) :
    resolventConv α (volterraDrift (fractionalKernel α) f) t =
      ∫ s in Ioc 0 t, f s ∂timeMeasure := by
  let g : ℝ → ℝ := fun x => f (Real.toNNReal x)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (T : ℝ)) := by
    refine hf.comp continuous_real_toNNReal.continuousOn ?_
    intro x hx
    constructor
    · exact zero_le
    · rw [← NNReal.coe_le_coe]
      have hx0 : 0 ≤ x := hx.1
      have hcoe : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal x hx0
      simpa [hcoe] using hx.2
  have hconv :
      resolventConv α (volterraDrift (fractionalKernel α) f) t =
        resolventConvR α (volterraDriftR α g) (t : ℝ) := by
    rw [resolventConv_eq_resolventConvR (α := α) (t := t)
      (F := volterraDrift (fractionalKernel α) f) hα1]
    simp only [resolventConvR, hα1, ↓reduceIte]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro r hr
    rw [uIoc_of_le t.coe_nonneg] at hr
    have htr_nonneg : 0 ≤ (t : ℝ) - r := sub_nonneg.mpr hr.2
    let u : ℝ≥0 := Real.toNNReal ((t : ℝ) - r)
    have hcoe : (u : ℝ) = (t : ℝ) - r := Real.coe_toNNReal _ htr_nonneg
    have h := volterraDrift_fractionalKernel_eq_interval (α := α) (t := u) (f := f)
    change resolventDensityR α r * volterraDrift (fractionalKernel α) f u =
      resolventDensityR α r * volterraDriftR α g ((t : ℝ) - r)
    rw [h]
    simp only [g, hcoe]
  have hres : resolventConvR α (volterraDriftR α g) (t : ℝ) =
      ∫ x in (0 : ℝ)..(t : ℝ), g x :=
    resolventConvR_volterraDriftR_eq_of_continuousOn hα0 hα1 (T := (T : ℝ)) (t := (t : ℝ))
      T.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.2 ht) hg_cont
  have hback : (∫ s in Ioc 0 t, f s ∂timeMeasure) = ∫ x in (0 : ℝ)..(t : ℝ), g x := by
    have hEq : ∀ s ∈ Ioc 0 t, f s = g (s : ℝ) := by
      intro s _
      dsimp only [g]
      rw [Real.toNNReal_coe]
    calc
      ∫ s in Ioc 0 t, f s ∂timeMeasure =
          ∫ s in Ioc 0 t, g (s : ℝ) ∂timeMeasure :=
        setIntegral_congr_fun measurableSet_Ioc hEq
      _ = ∫ x in (0 : ℝ)..(t : ℝ), g x := by
        have h := setIntegral_timeMeasure_Ioc_eq_intervalIntegral
          (a := (0 : ℝ≥0)) (b := t) zero_le g
        simpa only [NNReal.coe_zero] using h
  rw [hconv, hres, ← hback]

/-! ## Capped hitting times of the state level -/

/-- The capped first hitting time of the level `n` by the state process:
`τ_n = min (inf {t ≤ T : X_t ≥ n}) T`. -/
noncomputable def volterraExit {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Unit → ℝ)
    (n : ℝ) : Ω → ℝ≥0 :=
  fun ω => exitCap T (fun t ω => X t ω ()) (Set.Iio n) ω

lemma volterraExit_le {Ω : Type*} {T : ℝ≥0} {X : ℝ≥0 → Ω → Unit → ℝ} {n : ℝ} {ω : Ω} :
    volterraExit T X n ω ≤ T :=
  exitCap_le _ _ ω

lemma isStop_volterraExit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Unit → ℝ} {T : ℝ≥0} {n : ℝ}
    (hX : Adapted ℱ (fun t ω => X t ω ()))
    (hXc : ∀ ω, Continuous fun t => X t ω ()) :
    IsStop ℱ (volterraExit T X n) :=
  isStop_iff_isStoppingTime.mpr
    (isStoppingTime_exitCap isOpen_Iio hX hXc T)

lemma volterraExit_bound {Ω : Type*} {T : ℝ≥0} {X : ℝ≥0 → Ω → Unit → ℝ} {n : ℝ}
    (hXc : ∀ ω, Continuous fun t => X t ω ()) {s : ℝ≥0} (hs0 : 0 < s) {ω : Ω}
    (h : s ≤ volterraExit T X n ω) :
    X s ω () ≤ n := by
  have h' : s ≤ exitCap T (fun t ω => X t ω ()) (Set.Iio n) ω := by
    simpa only [volterraExit] using h
  exact mem_of_pos_of_le_exitCap (hXc ω) isClosed_Iic
    (fun x hx => show x ≤ n from le_of_lt (by simpa using hx)) hs0 h'

lemma volterraExit_eq_horizon_of_lt {Ω : Type*} {T : ℝ≥0} {X : ℝ≥0 → Ω → Unit → ℝ}
    {n : ℝ} (hXc : ∀ ω, Continuous fun t => X t ω ()) {ω : Ω}
    (h : ∀ s ≤ T, X s ω () < n) :
    volterraExit T X n ω = T := by
  unfold volterraExit
  apply le_antisymm (exitCap_le _ _ ω)
  exact le_exitCap isOpen_Iio (hXc ω) le_rfl h

/-- For a fixed continuous path, the capped hitting times equal the horizon for all large levels. -/
lemma volterraExit_eventually_eq_horizon {Ω : Type*} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → Unit → ℝ} (hXc : ∀ ω, Continuous fun t => X t ω ()) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, volterraExit T X (n : ℝ) ω = T := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hXc ω).continuousOn
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil M)] with n hn
  apply volterraExit_eq_horizon_of_lt hXc
  intro s hs
  have hbound : |X s ω ()| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM s ⟨zero_le, hs⟩
  have hle : X s ω () ≤ M := (le_abs_self _).trans hbound
  have hMlt : M < (n : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith

/-! ## Singular stochastic inversion: reduction to the stochastic convolution identity -/

/-- The horizon-`u` Volterra stochastic integral
`∑_j ∫₀ᵘ K_α(u-s) σc(s, X_s)^j dB^j_s` associated with a Volterra solution. -/
noncomputable def convolvedMartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, if hu : u ≤ T then
    localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω else 0

/-- **Singular Step 2 inversion reduction.** For `0 < α < 1`, assuming:
* the simultaneous-in-time Volterra equation with the horizon-`u` diffusion integrals
  `X_t - g_t = (K_α * f)_t + ∑_j ∫₀ᵗ K_α(t-s) σ^j dB^j`;
* the missing **stochastic convolution associativity**
  `L_α * (convolved martingale) = unconvolved martingale` (Abi Jaber–Larsson–Pulido Lemma 2.1);
* integrability of the drifted resolvent integrand,

the first-kind resolvent inversion `Z = L_α * (X - g)` holds for every `t ≤ T` a.s. -/
theorem resolvent_inversion_of_stochastic_convolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hEqAll : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω () - g t ω () =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) t
          + convolvedMartingale hSol t ω)
    (hStoch : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      Integrable (fun r => resolventDensity α r *
          convolvedMartingale hSol (t - r) ω) (timeMeasure.restrict (Ioc 0 t)) ∧
        (∫ r in Ioc 0 t,
            resolventDensity α r * convolvedMartingale hSol (t - r) ω ∂timeMeasure)
          = ∑ j, localItoMod (hB.filtered j)
              (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
              t ω)
    (hIntD : ∀ t ≤ T, ∀ᵐ ω ∂μ,
      Integrable (fun r => resolventDensity α r *
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) (t - r))
        (timeMeasure.restrict (Ioc 0 t))) :
    ∀ t ≤ T, ∀ᵐ ω ∂μ,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
  intro t ht
  filter_upwards [hEqAll, hStoch t ht, hIntD t ht] with ω hEqω hStochω hIntDω
  let D : ℝ≥0 → ℝ := fun u =>
    volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
  let M : ℝ≥0 → ℝ := fun u => convolvedMartingale hSol u ω
  have hConv : resolventConv α (fun u => X u ω () - g u ω ()) t =
      ∫ r in Ioc 0 t, resolventDensity α r * (D (t - r) + M (t - r)) ∂timeMeasure := by
    dsimp only [resolventConv]
    rw [ite_eq_left hα1]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro r hr
    dsimp only
    have hu : t - r ≤ T := (tsub_le_self).trans ht
    rw [hEqω (t - r) hu]
  have hSplit : (∫ r in Ioc 0 t,
        resolventDensity α r * (D (t - r) + M (t - r)) ∂timeMeasure) =
      (∫ r in Ioc 0 t, resolventDensity α r * D (t - r) ∂timeMeasure)
        + ∫ r in Ioc 0 t, resolventDensity α r * M (t - r) ∂timeMeasure := by
    have hMInt : Integrable (fun r : ℝ≥0 =>
        resolventDensity α r * M (t - r)) (timeMeasure.restrict (Ioc 0 t)) := by
      simpa only [M] using hStochω.1
    have hDInt : Integrable (fun r : ℝ≥0 =>
        resolventDensity α r * D (t - r)) (timeMeasure.restrict (Ioc 0 t)) := by
      simpa only [D] using hIntDω
    rw [← integral_add hDInt hMInt]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro r _
    ring
  have hD_int_eq : (∫ r in Ioc 0 t, resolventDensity α r * D (t - r) ∂timeMeasure) =
      ∫ s in Ioc 0 t, b s (X s ω) () ∂timeMeasure := by
    have hD_eq : D = volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) := by
      funext u
      rfl
    rw [hD_eq]
    have hconv_eq : (∫ r in Ioc 0 t, resolventDensity α r *
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) (t - r) ∂timeMeasure) =
        resolventConv α (volterraDrift (fractionalKernel α)
          (fun s => b s (X s ω) ())) t := by
      dsimp only [resolventConv]
      rw [ite_eq_left hα1]
    rw [hconv_eq]
    have hf_cont : ContinuousOn (fun s : ℝ≥0 => b s (X s ω) ()) (Set.Icc 0 T) :=
      (hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))).continuousOn
    exact resolventConv_volterraDrift_fractionalKernel_eq hα0 hα1 hf_cont ht
  have hM_int_eq : (∫ r in Ioc 0 t, resolventDensity α r * M (t - r) ∂timeMeasure) =
      ∑ j, localItoMod (hB.filtered j)
        (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω := by
    simpa only [M] using hStochω.2
  have hZeq : volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
      driftPath (fun s ω => b s (X s ω) ()) t ω
        + ∑ j, localItoMod (hB.filtered j)
            (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω :=
    volterraSolutionZ_eq hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
  rw [hZeq, hConv, hSplit, hD_int_eq, hM_int_eq]
  simp only [driftPath]

end RoughLogSVStep2
