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

end RoughLogSVStochastic
