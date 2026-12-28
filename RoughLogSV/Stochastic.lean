import RoughLogSVConjecture45
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
import MathFinLib.Probability.Brownian.SDE.VolterraExistence
import MathFinLib.Probability.Martingales.StochasticIntegral
import MathFinLib.Probability.Martingales.ContinuousBracket
import MathFinLib.Probability.Martingales.LocalBracket
import MathFinLib.Probability.Martingales.BMOMartingale
import MathFinLib.Probability.Brownian.Girsanov.GirsanovDensityProcess
import MathFinLib.Probability.Martingales.Semimartingale.LeftPointSums
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoMoments
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity
import MathFinLib.Probability.Brownian.Girsanov.GirsanovConstantTheta

/-!
# Stochastic-calculus layer for Conjecture 4.5 (MathFinLib bridge)

This module starts replacing the abstract `VolterraMartingaleInterface` of
`RoughLogSVConjecture45.lean` by concrete stochastic-calculus statements proved from
[MathFinLib](https://github.com/formal-applied-math/mathfinlib) (Lean v4.36.0, the same
Mathlib revision as this project) and its BrownianMotion dependency.

Contents:
* `exists_two_brownian_family`: a filtered probability space carrying two independent
  continuous Brownian motions (the paper's `W^{(0)}, W^{(1)}`).
* `fractionalKernel_isVolterraKernel`: the normalized Riemann–Liouville kernel
  `t^(H - 1/2) / Γ(H + 1/2)` satisfies MathFinLib's `IsVolterraKernel` with exponent `2H`
  for `0 < H ≤ 1/2`; this is the kernel condition of `exists_isVolterraSolution_of_isLipschitzCoeff`.

The full stochastic Layer 2 (Girsanov share measure, tilted Volterra solution, resolvent
localization, Doléans–Dade Fatou bound) is added incrementally in this file.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVStochastic

open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)

/-- There exists a filtered probability space with two independent continuous Brownian
motions starting at zero. -/
theorem exists_two_brownian_family :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Fin 2 → ℝ≥0 → Ω → ℝ),
      IsBrownianFamily B ℱ μ ∧
        (∀ j ω, Continuous fun t => B j t ω) ∧
        (∀ j ω, B j 0 ω = 0) := by
  simpa using MathFinLib.exists_isBrownianFamily (Fin 2)

/-- The normalized Riemann–Liouville fractional kernel
`K_H(t) = t^(H - 1/2) / Γ(H + 1/2)` is a MathFinLib `IsVolterraKernel` with exponent `2H`
for `0 < H ≤ 1/2`. This includes the singular endpoint `H < 1/2` and the classical
`H = 1/2` case. -/
theorem fractionalKernel_isVolterraKernel {H : ℝ} (hH : 0 < H) (hH2 : H ≤ 1 / 2) :
    IsVolterraKernel (fun t : ℝ≥0 => (t : ℝ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2))
      (2 * H) := by
  have hGamma : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := (Real.Gamma (H + 1 / 2))⁻¹
  have hc : 0 < c := inv_pos.mpr hGamma
  have hK_eq : (fun t : ℝ≥0 => (t : ℝ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2))
      = fun t : ℝ≥0 => c * (t : ℝ) ^ (H - 1 / 2) := by
    funext t
    rw [div_eq_mul_inv]
    dsimp only [c]
    ring
  rw [hK_eq]
  have hm : Measurable fun t : ℝ≥0 => c * (t : ℝ) ^ (H - 1 / 2) := by fun_prop
  refine IsVolterraKernel.of_antitoneOn hm
    (fun r _ => mul_nonneg hc.le (Real.rpow_nonneg r.2 _)) ?_ (by linarith) ?_
  · intro a ha b _ hab
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.2 ha) (NNReal.coe_le_coe.2 hab) (by linarith)
  · intro T
    let C : ℝ≥0 := ⟨c ^ 2 * (2 * H)⁻¹, by positivity⟩
    refine ⟨C, fun h _ => ?_⟩
    have hsquare : ∀ r : ℝ≥0, ‖c * (r : ℝ) ^ (H - 1 / 2)‖ₑ ^ 2
        = ENNReal.ofReal (c ^ 2 * (((r : ℝ) ^ (H - 1 / 2)) ^ 2)) := by
      intro r
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      congr 1
      ring
    have hint : IntegrableOn
        (fun r : ℝ≥0 => c ^ 2 * (((r : ℝ) ^ (H - 1 / 2)) ^ 2)) (Ioc 0 h) timeMeasure := by
      have hq := MathFinLib.FilteredIto.integrableOn_sq_rpow_kernel hH c h
      simpa [mul_pow] using hq
    have hcalc :
        ∫⁻ r in Ioc 0 h, ‖c * (r : ℝ) ^ (H - 1 / 2)‖ₑ ^ 2 ∂timeMeasure
          = (C : ℝ≥0∞) * (h : ℝ≥0∞) ^ (2 * H) := by
      calc
        ∫⁻ r in Ioc 0 h, ‖c * (r : ℝ) ^ (H - 1 / 2)‖ₑ ^ 2 ∂timeMeasure
            = ∫⁻ r in Ioc 0 h,
                ENNReal.ofReal (c ^ 2 * (((r : ℝ) ^ (H - 1 / 2)) ^ 2)) ∂timeMeasure := by
              exact lintegral_congr fun r => hsquare r
        _ = ENNReal.ofReal
                (∫ r in Ioc 0 h, c ^ 2 * (((r : ℝ) ^ (H - 1 / 2)) ^ 2) ∂timeMeasure) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
        _ = ENNReal.ofReal (c ^ 2 * ((h : ℝ) ^ (2 * H) / (2 * H))) := by
              congr 1
              rw [integral_const_mul, integral_sq_rpow_kernel hH h]
        _ = (C : ℝ≥0∞) * (h : ℝ≥0∞) ^ (2 * H) := by
              rw [show c ^ 2 * ((h : ℝ) ^ (2 * H) / (2 * H))
                  = (c ^ 2 * (2 * H)⁻¹) * (h : ℝ) ^ (2 * H) by ring,
                ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg h)
                  (by linarith : (0 : ℝ) ≤ 2 * H)]
              change ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (h : ℝ) ^ (2 * H)
                = (C : ℝ≥0∞) * (h : ℝ≥0∞) ^ (2 * H)
              rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    exact le_of_eq hcalc

/-! ### Local-martingale stability under scalar multiples and brackets -/

/-- A scalar multiple of a local martingale is a local martingale. -/
lemma isLocalMartingale_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalMartingale X ℱ P) (c : ℝ) :
    IsLocalMartingale (c • X) ℱ P := by
  obtain ⟨τ, hτ, hXτ⟩ := hX
  refine ⟨τ, hτ, fun n => ?_⟩
  set Y : ℝ≥0 → Ω → ℝ :=
    stoppedProcess (fun i => ({ω | ⊥ < τ n ω}).indicator (X i)) (τ n) with hYdef
  have hY : Martingale Y ℱ P ∧ ∀ ω, IsCadlag (Y · ω) := hXτ n
  have hsm :
      stoppedProcess (fun i => ({ω | ⊥ < τ n ω}).indicator ((c • X) i)) (τ n)
        = c • Y := by
    funext t ω
    simp [hYdef, stoppedProcess, Pi.smul_apply, Set.indicator, mul_ite, mul_zero]
  rw [hsm]
  exact ⟨hY.1.smul c, fun ω => (hY.2 ω).const_smul c⟩

/-- If `A` is a bracket of `M`, then `c² A` is a bracket of `c M`. -/
lemma isLocalBracket_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsLocalBracket ℱ P M A) (c : ℝ) :
    IsLocalBracket ℱ P (fun t ω => c * M t ω) (fun t ω => c ^ 2 * A t ω) := by
  have hAinc : IsIncreasingProcess ℱ (fun t ω => c ^ 2 * A t ω) :=
    { adapted := fun t => by
        simpa using (hA.adapted t).const_mul (c ^ 2)
      rightContinuous := fun ω =>
        (continuous_const.mul (hA.continuous ω)).isRightContinuous
      zero := fun ω => by simp [hA.zero]
      mono := fun ω s t hst =>
        mul_le_mul_of_nonneg_left (hA.mono ω hst) (sq_nonneg c)
      continuous := fun ω => continuous_const.mul (hA.continuous ω) }
  refine ⟨hAinc, ?_⟩
  have hloc := isLocalMartingale_smul hA.localMartingale (c ^ 2)
  convert hloc using 1
  ext t ω
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Doléans–Dade Fatou bound (Eq. 15).** For a continuous local martingale `M` started at `0`
with bracket `A = ⟨M⟩`, every `lam : ℝ` and `T ≥ 0` satisfy
`E[exp(-lam M_T - (lam²/2) A_T)] ≤ 1`, with the exponential integrable. The proof uses
`IsLocalBracket.isLocalMartingale_exp` to see the exponential as a nonnegative local martingale
and `supermartingale_of_isLocalMartingale_of_integrable_le` to turn it into a supermartingale. -/
theorem doleans_dade_supermartingale_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [ℱ.IsComplete P]
    {M A : ℝ≥0 → Ω → ℝ} {lam : ℝ} {T : ℝ≥0}
    (hM : IsLocalMartingale M ℱ P) (had : StronglyAdapted ℱ M)
    (hc : ∀ ω, Continuous fun t => M t ω) (h0 : ∀ ω, M 0 ω = 0)
    (hA : IsLocalBracket ℱ P M A) :
    Integrable (fun ω => Real.exp (-lam * M T ω - (1 / 2) * lam ^ 2 * A T ω)) P ∧
      (∫ ω, Real.exp (-lam * M T ω - (1 / 2) * lam ^ 2 * A T ω) ∂P) ≤ 1 := by
  let c : ℝ := -lam
  let M' : ℝ≥0 → Ω → ℝ := fun t ω => c * M t ω
  let A' : ℝ≥0 → Ω → ℝ := fun t ω => c ^ 2 * A t ω
  let N : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (M' t ω - A' t ω / 2)
  have hAc : IsLocalBracket ℱ P M' A' := isLocalBracket_const_mul hA c
  have hMloc : IsLocalMartingale M' ℱ P := isLocalMartingale_smul hM c
  have hMad : StronglyAdapted ℱ M' := fun t => (had t).const_mul c
  have hMc : ∀ ω, Continuous fun t => M' t ω := fun ω => continuous_const.mul (hc ω)
  have hM0 : ∀ ω, M' 0 ω = 0 := fun ω => by simp [M', h0]
  have hNloc : IsLocalMartingale N ℱ P :=
    hAc.isLocalMartingale_exp hMloc hMad hMc hM0
  have hNad : StronglyAdapted ℱ N := fun t => by
    have h1 : StronglyMeasurable[ℱ t] (fun ω => c * M t ω) := (had t).const_mul c
    have h2 : StronglyMeasurable[ℱ t] (fun ω => c ^ 2 * A t ω) :=
      (hA.adapted t).const_mul (c ^ 2)
    have h2' : StronglyMeasurable[ℱ t] (fun ω => c ^ 2 * A t ω / 2) := by
      simpa [div_eq_mul_inv] using h2.mul_const (1 / 2)
    have hsm : StronglyMeasurable[ℱ t] (fun ω => M' t ω - A' t ω / 2) := by
      convert h1.sub h2' using 1
    simpa [N] using Real.continuous_exp.comp_stronglyMeasurable hsm
  have hone : N 0 = fun _ => (1 : ℝ) := by
    funext ω
    simp [N, M', A', h0, hA.zero]
  have hN0 : Integrable (N 0) P := by
    rw [hone]
    exact integrable_const 1
  have hNsup : Supermartingale N ℱ P :=
    supermartingale_of_isLocalMartingale_of_integrable_le hNloc hNad hN0
      (fun _T => ⟨0, integrable_zero _ _ _, ae_of_all _ fun ω t _ => (Real.exp_pos _).le⟩)
  have hNint : Integrable (N T) P := hNsup.integrable T
  have hle : ∫ ω, N T ω ∂P ≤ ∫ ω, N 0 ω ∂P := by
    simpa only [setIntegral_univ] using
      hNsup.setIntegral_le (zero_le (a := T)) MeasurableSet.univ
  have hN0int : ∫ ω, N 0 ω ∂P = 1 := by
    rw [hone, integral_const, probReal_univ, one_smul]
  have hle' : ∫ ω, N T ω ∂P ≤ 1 := by linarith
  have hfun : (fun ω => Real.exp (-lam * M T ω - (1 / 2) * lam ^ 2 * A T ω))
      = fun ω => N T ω := by
    funext ω
    simp only [N, M', A', c]
    congr 1
    ring
  rw [hfun]
  exact ⟨hNint, hle'⟩

/-- **The stochastic exponential of a continuous local martingale is a supermartingale in
expectation** (paper Step 1: `S/S₀ = ℰ(∫σ dW)` and hence `E[S_T] ≤ S₀`). If `A = ⟨M⟩`, then
`E[exp(M_T - A_T/2)] ≤ 1`. -/
theorem stochasticExp_integral_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [ℱ.IsComplete P]
    {M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hM : IsLocalMartingale M ℱ P) (had : StronglyAdapted ℱ M)
    (hc : ∀ ω, Continuous fun t => M t ω) (h0 : ∀ ω, M 0 ω = 0)
    (hA : IsLocalBracket ℱ P M A) :
    Integrable (fun ω => Real.exp (M T ω - A T ω / 2)) P ∧
      (∫ ω, Real.exp (M T ω - A T ω / 2) ∂P) ≤ 1 := by
  have h := doleans_dade_supermartingale_bound hM had hc h0 hA (lam := -1) (T := T)
  have hfun : (fun ω => Real.exp (M T ω - A T ω / 2))
      = fun ω => Real.exp (-(-1 : ℝ) * M T ω - (1 / 2) * (-1 : ℝ) ^ 2 * A T ω) := by
    funext ω
    congr 1
    ring
  rw [hfun]
  exact h

/-- **Girsanov for a continuous adapted drift.** If `W` is a continuous Brownian motion on a
complete, right-continuous filtration, `θ` is continuous and adapted, `I` is a stochastic-integral
operator for `W`, and the terminal exponential `D = exp(-∫₀ᵀ θ dW - ½ ∫₀ᵀ θ² ds)` has integral
at least `1` (for instance equal to `1`), then `Q = D · P` is a probability measure and
`W_t + ∫₀^{t∧T} θ_s ds` is a Brownian motion on `[0,T]` under `Q`. This is a direct wrapper around
MathFinLib's continuous-density Girsanov theorem with the predictability and local-boundedness
hypotheses discharged from continuity and adaptedness. -/
theorem girsanov_continuous_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [ℱ.IsComplete P] [ℱ.IsRightContinuous]
    {W θ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ P) (hWc : ∀ ω, Continuous fun t => W t ω)
    (hI : IsIntegralOperator ℱ P W I)
    (hθad : StronglyAdapted ℱ θ) (hθc : ∀ ω, Continuous fun t => θ t ω)
    (hmean : 1 ≤ ∫ ω, contDoleansExp (I (Function.uncurry θ) T) θ T ω ∂P) :
    IsProbabilityMeasure
      (P.withDensity fun ω => ENNReal.ofReal (contDoleansExp (I (Function.uncurry θ) T) θ T ω)) ∧
    IsFilteredPreBrownian
      (fun t ω => W t ω + ∫ s in Ioc 0 (min t T), θ s ω ∂timeMeasure) ℱ
      (P.withDensity fun ω => ENNReal.ofReal (contDoleansExp (I (Function.uncurry θ) T) θ T ω)) := by
  have hpred : IsStronglyPredictable ℱ θ :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hθad
      (fun ω a => (hθc ω).continuousWithinAt)
  have hloc : IsLocallyBounded ℱ P (Function.uncurry θ) :=
    isLocallyBounded_of_continuous hθad hθc
  exact ⟨isProbabilityMeasure_withDensity_contDoleansExp_of_one_le hW hWc hI hpred hloc hmean,
    isFilteredPreBrownian_withDensity_contDoleansExp hW hWc hI hpred hloc hmean⟩

/-- **Paper Step 1 (supermartingale estimate for the price).** For a continuous pathwise
square-integrable integrand `σ` against a single Brownian motion `B`, the stochastic exponential
`exp(∫₀ᵀ σ_s dB_s - ½ ∫₀ᵀ σ_s² ds)` has finite expectation at most `1`:
`E[S_T / S_0] ≤ 1`. This instantiates the Doléans–Dade Fatou bound on the Itô integral
`M_t = ∫₀ᵗ σ_s dB_s`, whose bracket is `A_t = ∫₀ᵗ σ_s² ds`. -/
theorem step1_brownian_integral_exponential_le_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ]
    {B : Unit → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
    {σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hσ : PathwiseSquareIntegrable ℱ T σ) :
    Integrable (fun ω => Real.exp (
      localItoMod (hB.filtered ()) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure)) μ ∧
    (∫ ω, Real.exp (
      localItoMod (hB.filtered ()) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) ∂μ) ≤ 1 := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => localItoMod (hB.filtered ()) hσ (min t T) ω
  have hXdiff : HasItoDifferential hB T X (fun _ _ => 0) (fun _ => σ) := by
    refine HasItoDifferential.of_eq (x := fun _ => 0) measurable_const
      (PredictableMemLp.const (0 : ℝ)) (σ' := fun _ => σ) (fun _ => hσ) ?_ ?_
    · exact fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
    · filter_upwards with ω t ht
      simp [X, min_eq_left ht, driftPath]
  obtain ⟨M, hMloc, hMad, hMc, hM0, -, hAbracket, hMX⟩ :=
    hXdiff.exists_isLocalBracket h0 hBc (ψ := fun _ => σ) (fun _ => hσ)
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  have hMT : ∀ᵐ ω ∂μ, M T ω = localItoMod (hB.filtered ()) hσ T ω := by
    filter_upwards [hMX, localItoMod_zero_ae (hB.filtered ()) (hBc ()) hσ] with ω hMXω hzero
    have h := hMXω T
    simpa [X, hzero, driftPath] using h.symm
  let A : ℝ≥0 → Ω → ℝ :=
    fun t ω => driftPath (fun s ω => ∑ j : Unit, (σ s ω) ^ 2) (min t T) ω
  have hbound := stochasticExp_integral_le_one hMloc hMad hMc hM0 hAbracket (T := T)
  have hfun : (fun ω => Real.exp (localItoMod (hB.filtered ()) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure))
      =ᵐ[μ] fun ω => Real.exp (M T ω - A T ω / 2) := by
    filter_upwards [hMT] with ω hω
    have hAω : A T ω = ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure := by
      simp [A, driftPath]
    rw [← hω, hAω]
    congr 1
    ring
  refine ⟨hbound.1.congr hfun.symm, ?_⟩
  calc
    ∫ ω, Real.exp (localItoMod (hB.filtered ()) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) ∂μ
        = ∫ ω, Real.exp (M T ω - A T ω / 2) ∂μ := integral_congr_ae hfun
    _ ≤ 1 := hbound.2

/-- **Paper Step 1 (constant-drift Cameron–Martin tilt, Eq. (6) and following).** For a
continuous Brownian motion `B` and a deterministic constant `M`, the measure
`Q_M = exp(M B_T − ½ M² T) · Q` is a probability measure equivalent to `Q`, and
`B_t − M t` (stopped after `T`) is a Brownian motion under `Q_M`. -/
theorem step1_constant_drift_tilt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (M : ℝ) (T : ℝ≥0) :
    let Q_M : Measure Ω :=
      μ.withDensity fun ω => ENNReal.ofReal (Real.exp (M * B T ω - M ^ 2 * (T : ℝ) / 2))
    IsProbabilityMeasure Q_M ∧
      IsFilteredPreBrownian (fun t ω => B t ω - M * (min t T : ℝ)) ℱ Q_M := by
  intro Q_M
  let θ : ℝ≥0 → Ω → ℝ := fun _ _ => -M
  have hpred : IsStronglyPredictable ℱ θ := isStronglyPredictable_const (-M)
  have hbdd : ∀ t ω, |θ t ω| ≤ |-M| := fun t ω => le_rfl
  have hQ : IsProbabilityMeasure Q_M := by
    have hprob := girsanovMeasure_isProbabilityMeasure (X := B) (P := μ) (𝓕 := ℱ) (-M) T
    have hfun : (fun ω => ENNReal.ofReal (Real.exp (M * B T ω - M ^ 2 * (T : ℝ) / 2)))
        = fun ω => ENNReal.ofReal
            (Real.exp (-(-M) * B T ω - (-M) ^ 2 * (T : ℝ) / 2)) := by
      funext ω
      congr 1
      ring_nf
    have hEq : Q_M = μ.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (-(-M) * B T ω - (-M) ^ 2 * (T : ℝ) / 2))) := by
      simp only [Q_M]
      rw [hfun]
    rw [hEq]
    exact hprob
  have hBF := Btheta_isFilteredPreBrownian_predictable_of_bdd hB hpred hbdd T
  have hZ : (fun ω => ENNReal.ofReal (ZTpred hB T hpred hbdd ω))
      =ᵐ[μ] fun ω => ENNReal.ofReal (Real.exp (M * B T ω - M ^ 2 * (T : ℝ) / 2)) := by
    filter_upwards [ZTpred_const_ae_eq hB (-M) T] with ω hω
    rw [hω]
    congr 1
    ring_nf
  have hQeq : (μ.withDensity fun ω => ENNReal.ofReal (ZTpred hB T hpred hbdd ω)) = Q_M := by
    simpa [Q_M] using withDensity_congr_ae hZ
  rw [hQeq] at hBF
  have hproc : BthetaPred B θ T = fun t ω => B t ω - M * (min t T : ℝ) := by
    funext t ω
    simp only [BthetaPred, θ, driftPath_const]
    push_cast
    ring
  refine ⟨hQ, ?_⟩
  simpa [hproc] using hBF

/-- **Paper Step 1 (share-measure tilt under `E[S_T] = S_0`).** Let `B` be a continuous Brownian
motion, `I` an integral operator for `B`, and `σ` a continuous adapted pathwise square-integrable
integrand. If the price exponential `S_T / S_0 = exp(∫₀ᵀ σ dB − ½∫₀ᵀ σ² ds)` has expectation `1`,
then the measure `Q_hat = (S_T / S_0) · P` is a probability measure and
`B_t − ∫₀^{t∧T} σ_s ds` is a `Q_hat`-Brownian motion. This is the Girsanov step applied to the
true-martingale density. -/
theorem step1_share_measure_tilt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsRightContinuous]
    {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    {σ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t => B t ω)
    (hI : IsIntegralOperator ℱ μ B I)
    (hσad : StronglyAdapted ℱ σ) (hσc : ∀ ω, Continuous fun t => σ t ω)
    (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hmean : (∫ ω, Real.exp (localItoMod hB hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) ∂μ) = 1) :
    let Q_hat : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal
      (Real.exp (localItoMod hB hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure))
    IsProbabilityMeasure Q_hat ∧
      IsFilteredPreBrownian
        (fun t ω => B t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure) ℱ Q_hat := by
  intro Q_hat
  have hloc : IsLocallyBounded ℱ μ (Function.uncurry σ) :=
    isLocallyBounded_of_continuous hσad hσc
  have hθad : StronglyAdapted ℱ (fun s ω => -σ s ω) := fun t => (hσad t).neg
  have hθc : ∀ ω, Continuous fun t => -σ t ω := fun ω => (hσc ω).neg
  have hneg : ∀ᵐ ω ∂μ, ∀ t,
      I (Function.uncurry (fun s ω => -σ s ω)) t ω =
        -I (Function.uncurry σ) t ω := by
    have hnegfun : Function.uncurry (fun s (ω : Ω) => -σ s ω)
        = (-1 : ℝ) • Function.uncurry σ := by
      funext z
      simp [Function.uncurry, Pi.smul_apply]
    simpa [hnegfun] using hI.neg_ae_eq hσ.predictable hloc
  have hloc_eq := hI.localItoMod_ae_eq hB hBc hloc hσ
  have hdens : (fun ω => contDoleansExp
        (I (Function.uncurry (fun s ω => -σ s ω)) T) (fun s ω => -σ s ω) T ω)
      =ᵐ[μ] fun ω => Real.exp (localItoMod hB hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) := by
    filter_upwards [hneg, hloc_eq] with ω hnegω hlocω
    have hT := hlocω T le_rfl
    have hsq : ∫ s in Ioc 0 T, (-σ s ω) ^ 2 ∂timeMeasure
        = ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards with s
      ring
    simp only [contDoleansExp]
    rw [hnegω T, hT, hsq]
    congr 1
    ring
  have hmean' : 1 ≤ ∫ ω, contDoleansExp
      (I (Function.uncurry (fun s ω => -σ s ω)) T) (fun s ω => -σ s ω) T ω ∂μ := by
    rw [integral_congr_ae hdens, hmean]
  have hG := girsanov_continuous_density hB hBc hI hθad hθc hmean'
  have hQeq : (μ.withDensity fun ω => ENNReal.ofReal
      (contDoleansExp (I (Function.uncurry (fun s ω => -σ s ω)) T)
        (fun s ω => -σ s ω) T ω)) = Q_hat := by
    simp only [Q_hat]
    exact withDensity_congr_ae (hdens.mono fun _ h => congrArg ENNReal.ofReal h)
  have hproc : (fun t ω => B t ω +
        ∫ s in Ioc 0 (min t T), (fun s ω => -σ s ω) s ω ∂timeMeasure)
      = fun t ω => B t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure := by
    funext t ω
    simp [integral_neg, sub_eq_add_neg]
  rw [hQeq] at hG
  refine ⟨hG.1, ?_⟩
  simpa [hproc] using hG.2

/-- **Paper Step 2 (Itô integration by parts, differential form).** For a continuous semimartingale
`Z` with differential `dZ = a dt + ∑ σ dB` on `[0, T]`, the product `(T - t)^2 Z_t` has
differential `(T-t)^2 a dt + (T-t)^2 σ dB − 2(T-t) Z_t dt`. This is the Itô formula for the
quadratic test function `φ(t) = (T - t)^2` of Step 2. -/
theorem step2_test_function_differential {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {Z a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ : HasItoDifferential hB T Z a σ) :
    HasItoDifferential hB T
      (fun t ω => ((T : ℝ) - (t : ℝ)) ^ 2 * Z t ω)
      (fun s ω => -2 * ((T : ℝ) - (s : ℝ)) * Z s ω +
        ((T : ℝ) - (s : ℝ)) ^ 2 * a s ω)
      (fun j s ω => ((T : ℝ) - (s : ℝ)) ^ 2 * σ j s ω) := by
  classical
  have hder_t : ∀ t x : ℝ,
      HasDerivAt (fun s : ℝ => ((T : ℝ) - s) ^ 2 * x) (-2 * ((T : ℝ) - t) * x) t := by
    intro t x
    have h1 : HasDerivAt (fun s : ℝ => (T : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (T : ℝ)
    have h2 := (h1.pow 2).mul_const x
    convert h2 using 1
    ring
  have hder_x : ∀ t x : ℝ,
      HasDerivAt (fun u : ℝ => ((T : ℝ) - t) ^ 2 * u) (((T : ℝ) - t) ^ 2) x := by
    intro t x
    simpa using (hasDerivAt_id x).const_mul (((T : ℝ) - t) ^ 2)
  have hder_xx : ∀ t x : ℝ,
      HasDerivAt (fun _ : ℝ => ((T : ℝ) - t) ^ 2) 0 x := by
    intro t x
    simpa using hasDerivAt_const x (((T : ℝ) - t) ^ 2)
  have hfc : Continuous fun p : ℝ × ℝ => ((T : ℝ) - p.1) ^ 2 * p.2 := by fun_prop
  have hftc : Continuous fun p : ℝ × ℝ => -2 * ((T : ℝ) - p.1) * p.2 := by fun_prop
  have hfxc : Continuous fun p : ℝ × ℝ => ((T : ℝ) - p.1) ^ 2 := by fun_prop
  have hfxxc : Continuous fun p : ℝ × ℝ => (0 : ℝ) := continuous_const
  have h := HasItoDifferential.comp_time hBc h0 hZ
    (f := fun t x => ((T : ℝ) - t) ^ 2 * x)
    (f_t := fun t x => -2 * ((T : ℝ) - t) * x)
    (f_x := fun t x => ((T : ℝ) - t) ^ 2)
    (f_xx := fun _ _ => 0)
    hder_t hder_x hder_xx hfc hftc hfxc hfxxc
  simpa using h

/-- **Paper Step 2 (Itô integration by parts, endpoint form).** With `φ(t) = (T-t)^2`, `Z_0 = 0`
and `φ(T) = 0`, the stochastic integral `∫₀ᵀ φ dZ` equals `2∫₀ᵀ (T-u) Z_u du`; written in terms of
the drift and noise coefficients:
`∫₀ᵀ [(T-u)^2 a_u − 2(T-u) Z_u] du + ∑ⱼ ∫₀ᵀ (T-u)^2 σⱼ,u dBʲ = 0`. -/
theorem step2_test_function_ibp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {Z a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ : HasItoDifferential hB T Z a σ)
    (hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = 0)
    (hσφ : ∀ j, PathwiseSquareIntegrable ℱ T
      (fun s ω => ((T : ℝ) - (s : ℝ)) ^ 2 * σ j s ω)) :
    ∀ᵐ ω ∂μ,
      driftPath (fun s ω => -2 * ((T : ℝ) - (s : ℝ)) * Z s ω +
        ((T : ℝ) - (s : ℝ)) ^ 2 * a s ω) T ω +
        ∑ j, localItoMod (hB.filtered j) (hσφ j) T ω = 0 := by
  have hX := step2_test_function_differential hBc h0 hZ
  have hXae := HasItoDifferential.ae_forall_eq hBc hX hσφ
    (fun j => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  filter_upwards [hXae, hZ0] with ω hω hZ0ω
  have hT := hω T le_rfl
  simp at hT
  simpa [hZ0ω] using hT.symm

end RoughLogSVStochastic
