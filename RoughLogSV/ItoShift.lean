import RoughLogSV.Stochastic
import RoughLogSV.Model
import MathFinLib.Probability.Martingales.FiniteVariationIntegral
import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral

/-!
# Local Itô drift-shift identities under an equivalent change of measure

Let `W` be a Brownian motion under `μ`, and let `B = W + V` be a Brownian motion under an
equivalent probability measure `Q`, where `V` is a continuous adapted process of finite
variation with `V 0 = 0`.  For a predictable integrand `σ` which is pathwise square
integrable and locally bounded under both measures, the local Itô integrals transform as

`localItoMod B σ t = localItoMod W σ t + ∫₀ᵗ σ dV`,

`Q`-almost surely for every `t ≤ T`.

The proof transfers the integral operator of `W` from `μ` to `Q` by
`IsIntegralOperator.of_absolutelyContinuous`, adds the Stieltjes integral operator of `V`,
and identifies the resulting local Itô integral by
`IsIntegralOperator.localItoMod_ae_eq` under each measure.

The file also proves the pathwise identity for drift paths:

* if `V t ω = -a * driftPath b (min t T) ω`, then
  `∫₀ᵗ σ dV = -a * ∫₀ᵗ σ(s,ω) * b(s,ω) ds`;
* the integral operator for `driftPath b (min t T)` is constructed from the integral
  operator for the deterministic clock `t` by `IsIntegralOperator.assoc` and stopping at
  `T`, avoiding any appeal to differentiation of the variation measure.

This directly yields the constant-drift shift with rate `1`, and the drift-path shift
used in the paper's share and constant-drift tilts.  The latter is conditional on local
boundedness of the Volterra integrand: for a singular fractional kernel at `H < 1/2`, the
convolution integrand is not locally bounded near the diagonal, so the singular-kernel
truncation-comparison gap remains (see the final section of this file).
-/

noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVItoShift

open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)

/-! ### Integral operator for a drift path -/

/-- **The Stieltjes integral against `t ↦ driftPath b (t ∧ T)` is the Lebesgue integral of
`K * b`.** For a complete finite measure and a predictable locally bounded rate `b`, there
is an integral operator `J` for the stopped drift path `t ↦ ∫₀^{t∧T} b(s,ω) ds`, and for
every predictable locally bounded `K`, `J K t ω = ∫₀^{t∧T} K(s,ω) b(s,ω) ds`.

The operator is built from the clock `t` using associativity
(`IsIntegralOperator.assoc`) and stopping (`IsIntegralOperator.stopped`). -/
theorem exists_integralOperator_driftPath_min
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P]
    {b : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hb : IsStronglyPredictable ℱ b)
    (hb_loc : IsLocallyBounded ℱ P (Function.uncurry b)) :
    ∃ J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ,
      IsIntegralOperator ℱ P (fun t ω => driftPath b (min t T) ω) J ∧
      ∀ K, StronglyMeasurable[ℱ.predictable] K → IsLocallyBounded ℱ P K →
        ∀ᵐ ω ∂P, ∀ t,
          J K t ω =
            ∫ s in Ioc 0 (min t T), K (s, ω) * b s ω ∂timeMeasure := by
  let hTimeFV : IsCadlagFiniteVariation ℱ (fun (t : ℝ≥0) (_ : Ω) => (t : ℝ)) :=
    (isCadlagIncreasing_time (𝓕 := ℱ)).isCadlagFiniteVariation
  let Itime : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := hTimeFV.stieltjesOperator
  have hItime : IsIntegralOperator ℱ P (fun (t : ℝ≥0) (_ : Ω) => (t : ℝ)) Itime :=
    hTimeFV.isIntegralOperator (P := P)
  have hbmeas : StronglyMeasurable[ℱ.predictable] (Function.uncurry b) := hb
  have hAssoc : IsIntegralOperator ℱ P (Itime (Function.uncurry b))
      (fun K => Itime (K * Function.uncurry b)) :=
    hItime.assoc hbmeas hb_loc
  have hItimeVal : ∀ᵐ ω ∂P, ∀ t,
      Itime (Function.uncurry b) t ω = driftPath b t ω := by
    have h := hItime.time_ae_eq (X := fun (t : ℝ≥0) (_ : Ω) => (t : ℝ))
      (ae_of_all _ fun _ _ => rfl) hbmeas hb_loc
    filter_upwards [h] with ω hω t
    simpa [driftPath] using hω t
  have hInc : ∀ᵐ ω ∂P, ∀ t,
      Itime (Function.uncurry b) t ω - Itime (Function.uncurry b) 0 ω
        = driftPath b t ω - driftPath b 0 ω := by
    filter_upwards [hItimeVal] with ω hω t
    rw [hω t, hω 0]
  have hDrift : IsIntegralOperator ℱ P (driftPath b)
      (fun K => Itime (K * Function.uncurry b)) :=
    (hAssoc.iff_of_sub_zero (Y := driftPath b)).2 hInc
  let τ : Ω → WithTop ℝ≥0 := fun _ => (T : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ T
  have hStop : IsIntegralOperator ℱ P
      (fun t ω => driftPath b (min t T) ω)
      (fun K => stoppedProcess (fun t ω => Itime (K * Function.uncurry b) t ω) τ) := by
    have h := hDrift.stopped hτ
    have hfun : stoppedProcess (driftPath b) τ =
        fun t ω => driftPath b (min t T) ω := by
      funext t ω
      simp only [MeasureTheory.stoppedProcess, τ, ← WithTop.coe_min, WithTop.untopA_coe]
    rw [hfun] at h
    exact h
  refine ⟨fun K => stoppedProcess (fun t ω => Itime (K * Function.uncurry b) t ω) τ,
    hStop, ?_⟩
  intro K hK hK_loc
  have hKb_meas : StronglyMeasurable[ℱ.predictable] (K * Function.uncurry b) :=
    hK.mul hbmeas
  have hKb_loc : IsLocallyBounded ℱ P (K * Function.uncurry b) :=
    hK_loc.mul hb_loc
  have hKVal : ∀ᵐ ω ∂P, ∀ t,
      Itime (K * Function.uncurry b) t ω =
        ∫ s in Ioc 0 t, (K * Function.uncurry b) (s, ω) ∂timeMeasure :=
    hItime.time_ae_eq (X := fun (t : ℝ≥0) (_ : Ω) => (t : ℝ))
      (ae_of_all _ fun _ _ => rfl) hKb_meas hKb_loc
  filter_upwards [hKVal] with ω hω t
  have hstop : stoppedProcess (fun t ω => Itime (K * Function.uncurry b) t ω) τ t ω
      = Itime (K * Function.uncurry b) (min t T) ω := by
    simp only [MeasureTheory.stoppedProcess, τ, ← WithTop.coe_min, WithTop.untopA_coe]
  rw [hstop, hω (min t T)]
  apply integral_congr_ae
  filter_upwards with s
  simp [Function.uncurry, Pi.mul_apply]

/-! ### General local-Itô shift theorem -/

/-- **Local Itô shift by a finite-variation process.** Let `W` be a Brownian motion under
`μ`, let `Q` be equivalent to `μ`, and let `B = W + V` pathwise, where `V` has an integral
operator `JV` under `Q`. For a predictable locally bounded pathwise square-integrable
integrand `σ`,

`localItoMod B σ t = localItoMod W σ t + JV σ t`

`Q`-almost surely for every `t ≤ T`. -/
theorem localItoMod_eq_add_of_integralOperator
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    {W V B : ℝ≥0 → Ω → ℝ} {JV : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (hWμ : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t => W t ω)
    (hBQ : IsFilteredPreBrownian B ℱ Q)
    (hBc : ∀ ω, Continuous fun t => B t ω)
    (hBeq : ∀ t ω, B t ω = W t ω + V t ω)
    (hIV : IsIntegralOperator ℱ Q V JV)
    {σ : ℝ≥0 → Ω → ℝ} {S : ℝ≥0}
    (hσ : PathwiseSquareIntegrable ℱ S σ)
    (hbμ : IsLocallyBounded ℱ μ (Function.uncurry σ))
    (hbQ : IsLocallyBounded ℱ Q (Function.uncurry σ)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ hσ t ω =
        localItoMod hWμ hσ t ω + JV (Function.uncurry σ) t ω := by
  obtain ⟨I, hI⟩ := (isIntegrator_brownian hWμ hWc).exists_isIntegralOperator
  have hIQ : IsIntegralOperator ℱ Q W I :=
    hI.of_absolutelyContinuous hQμ hμQ
  let J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun H => I H + JV H
  have hJsum : IsIntegralOperator ℱ Q (W + V) J := hIQ.add hIV
  have hJB : IsIntegralOperator ℱ Q B J := by
    refine hJsum.iff_of_sub_zero (Y := B) |>.2 ?_
    exact ae_of_all _ fun ω t => by
      simp [Pi.add_apply, hBeq t ω, hBeq 0 ω]
  have hBJ : ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ hσ t ω = J (Function.uncurry σ) t ω :=
    hJB.localItoMod_ae_eq hBQ hBc hbQ hσ
  have hWI : ∀ᵐ ω ∂μ, ∀ t ≤ S,
      localItoMod hWμ hσ t ω = I (Function.uncurry σ) t ω :=
    hI.localItoMod_ae_eq hWμ hWc hbμ hσ
  filter_upwards [hBJ, hQμ.ae_le hWI] with ω hBJω hWIω
  intro t ht
  rw [hBJω t ht]
  change I (Function.uncurry σ) t ω + JV (Function.uncurry σ) t ω = _
  rw [← hWIω t ht]

/-- **Local Itô shift by a continuous finite-variation process.** This is the general
measure-change identity with the pathwise Stieltjes integral on the right-hand side. -/
theorem localItoMod_eq_add_integral_of_finiteVariation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    {W V B : ℝ≥0 → Ω → ℝ}
    (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (hWμ : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t => W t ω)
    (hV : IsFiniteVariationProcess ℱ V)
    (hBQ : IsFilteredPreBrownian B ℱ Q)
    (hBeq : ∀ t ω, B t ω = W t ω + V t ω)
    {σ : ℝ≥0 → Ω → ℝ} {S : ℝ≥0}
    (hσ : PathwiseSquareIntegrable ℱ S σ)
    (hbμ : IsLocallyBounded ℱ μ (Function.uncurry σ))
    (hbQ : IsLocallyBounded ℱ Q (Function.uncurry σ)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ hσ t ω =
        localItoMod hWμ hσ t ω +
          hV.toIsCadlagFiniteVariation.integral (Function.uncurry σ) t ω := by
  have hBc : ∀ ω, Continuous fun t => B t ω := by
    intro ω
    have h : (fun t => B t ω) = fun t => W t ω + V t ω := funext fun t => hBeq t ω
    rw [h]
    exact (hWc ω).add (hV.continuous ω)
  let IV : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ :=
    hV.toIsCadlagFiniteVariation.stieltjesOperator
  have hIV : IsIntegralOperator ℱ Q V IV :=
    hV.toIsCadlagFiniteVariation.isIntegralOperator (P := Q)
  have hCore := localItoMod_eq_add_of_integralOperator (V := V) (JV := IV)
    hQμ hμQ hWμ hWc hBQ hBc hBeq hIV hσ hbμ hbQ
  have hCore' : ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ hσ t ω =
        localItoMod hWμ hσ t ω +
          hV.toIsCadlagFiniteVariation.stieltjesOperator (Function.uncurry σ) t ω := by
    simpa [IV] using hCore
  have hSte := hV.toIsCadlagFiniteVariation.stieltjesOperator_ae_eq (P := Q)
    (H := Function.uncurry σ) hbQ
  filter_upwards [hCore', hSte] with ω hCoreω hSteω
  intro t ht
  rw [hCoreω t ht, hSteω t]

/-! ### Shift by a drift path `-a * ∫₀^{t∧T} b ds` -/

/-- **Local Itô shift by `-a * ∫₀^{t∧T} b ds`.** If `B = W - a * driftPath b (t ∧ T)`
is a Brownian motion under `Q`, then for a locally bounded pathwise square-integrable
predictable integrand `σ`,

`localItoMod B σ t = localItoMod W σ t - a * ∫₀ᵗ σ(s,ω) b(s,ω) ds`

`Q`-almost surely for every `t ≤ T`. Here `b` is predictable, pathwise integrable on
`(0,T]`, and locally bounded under `Q`. -/
theorem localItoMod_sub_driftPath
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    {W : ℝ≥0 → Ω → ℝ} {a : ℝ} {b : ℝ≥0 → Ω → ℝ} {T S : ℝ≥0}
    (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (hWμ : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t => W t ω)
    (hbpred : IsStronglyPredictable ℱ b)
    (hbint : ∀ ω, IntegrableOn (fun s => b s ω) (Ioc 0 T) timeMeasure)
    (hbQ : IsLocallyBounded ℱ Q (Function.uncurry b))
    (hBQ : IsFilteredPreBrownian
      (fun t ω => W t ω - a * driftPath b (min t T) ω) ℱ Q)
    (hST : S ≤ T)
    {σ : ℝ≥0 → Ω → ℝ}
    (hσ : PathwiseSquareIntegrable ℱ S σ)
    (hbμ : IsLocallyBounded ℱ μ (Function.uncurry σ))
    (hbQσ : IsLocallyBounded ℱ Q (Function.uncurry σ)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ hσ t ω =
        localItoMod hWμ hσ t ω
          - a * ∫ s in Ioc 0 t, σ s ω * b s ω ∂timeMeasure := by
  let F : ℝ≥0 → Ω → ℝ := fun t ω => driftPath b (min t T) ω
  let V : ℝ≥0 → Ω → ℝ := (-a) • F
  have hF : IsFiniteVariationProcess ℱ F :=
    isFiniteVariationProcess_driftPath_min (T := T) hbpred hbint
  have hVc : ∀ ω, Continuous fun t => V t ω := fun ω => by
    change Continuous fun t => -a * driftPath b (min t T) ω
    exact continuous_const.mul (hF.continuous ω)
  let B : ℝ≥0 → Ω → ℝ := fun t ω => W t ω - a * driftPath b (min t T) ω
  have hBc : ∀ ω, Continuous fun t => B t ω := by
    intro ω
    have h : (fun t => B t ω) = fun t => W t ω + V t ω := by
      funext t
      simp [B, V, F, Pi.smul_apply]
      ring
    rw [h]
    exact (hWc ω).add (hVc ω)
  have hBeq : ∀ t ω, B t ω = W t ω + V t ω := by
    intro t ω
    simp [B, V, F, Pi.smul_apply]
    ring
  -- an integral operator for the drift path `F`, with value `∫₀^{t∧T} K b ds`
  obtain ⟨JF, hJF, hJFval⟩ :=
    exists_integralOperator_driftPath_min (P := Q) (T := T) hbpred hbQ
  let JV : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun K => (-a) • JF K
  have hJV : IsIntegralOperator ℱ Q V JV := hJF.const_smul (-a)
  have hCore := localItoMod_eq_add_of_integralOperator (V := V) (JV := JV)
    hQμ hμQ hWμ hWc hBQ hBc hBeq hJV hσ hbμ hbQσ
  -- evaluate `JV` on the integrand `σ`
  have hKb_meas : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry σ * Function.uncurry b) :=
    hσ.predictable.mul hbpred
  have hKb_loc : IsLocallyBounded ℱ Q
      (Function.uncurry σ * Function.uncurry b) :=
    hbQσ.mul hbQ
  have hJVval : ∀ᵐ ω ∂Q, ∀ t,
      JV (Function.uncurry σ) t ω =
        -a * ∫ s in Ioc 0 (min t T), σ s ω * b s ω ∂timeMeasure := by
    have hVF := hJFval (Function.uncurry σ) hσ.predictable hbQσ
    filter_upwards [hVF] with ω hω t
    simp only [JV, Pi.smul_apply, smul_eq_mul]
    have hEq := congrArg (fun x : ℝ => -a * x) (hω t)
    simpa [Function.uncurry, Pi.mul_apply] using hEq
  filter_upwards [hCore, hJVval] with ω hCoreω hJVω
  intro t ht
  rw [hCoreω t ht, hJVω t]
  have hmin : min t T = t := min_eq_left (ht.trans hST)
  rw [hmin]
  ring

/-- **Local Itô shift by a deterministic continuous drift rate.** If
`B = W - ∫₀^{t∧T} r(s) ds` is a Brownian motion under `Q`, for a continuous deterministic
rate `r`, then the same shift formula holds with the ordinary time integral of
`σ(s,ω) r(s)`; this is the deterministic-rate specialisation of
`localItoMod_sub_driftPath`. -/
theorem localItoMod_sub_deterministicRate
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    {W : ℝ≥0 → Ω → ℝ} {r : ℝ≥0 → ℝ} {T S : ℝ≥0}
    (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (hWμ : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t => W t ω)
    (hr : Continuous r)
    (hBQ : IsFilteredPreBrownian
      (fun t ω => W t ω - ∫ s in Ioc 0 (min t T), r s ∂timeMeasure) ℱ Q)
    (hST : S ≤ T)
    {σ : ℝ≥0 → Ω → ℝ}
    (hσ : PathwiseSquareIntegrable ℱ S σ)
    (hbμ : IsLocallyBounded ℱ μ (Function.uncurry σ))
    (hbQσ : IsLocallyBounded ℱ Q (Function.uncurry σ)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ hσ t ω =
        localItoMod hWμ hσ t ω
          - ∫ s in Ioc 0 t, σ s ω * r s ∂timeMeasure := by
  let b : ℝ≥0 → Ω → ℝ := fun s _ => r s
  have hbpred : IsStronglyPredictable ℱ b :=
    isStronglyPredictable_of_time ℱ hr.stronglyMeasurable
  have hbint : ∀ ω, IntegrableOn (fun s => b s ω) (Ioc 0 T) timeMeasure := by
    intro ω
    simpa [b] using ((hr.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self : Ioc 0 T ⊆ Icc 0 T))
  have hbQ : IsLocallyBounded ℱ Q (Function.uncurry b) := by
    have hbd (n : ℕ) : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ≥0) (n : ℝ≥0), |r s| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (n : ℝ≥0)))
        |>.exists_bound_of_continuousOn hr.continuousOn
      exact ⟨C, fun s hs => by simpa [Real.norm_eq_abs] using hC s hs⟩
    choose C hC using hbd
    refine ⟨fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0), C,
      isLocalizingSequence_natCast ℱ Q, ?_⟩
    intro n _ t ht hle
    have ht_le : t ≤ (n : ℝ≥0) := WithTop.coe_le_coe.mp hle
    simpa [Function.uncurry, b] using hC n t ⟨le_of_lt ht, ht_le⟩
  have hBQeq : IsFilteredPreBrownian
      (fun t ω => W t ω - 1 * driftPath b (min t T) ω) ℱ Q := by
    have hfun : (fun t ω => W t ω - 1 * driftPath b (min t T) ω)
        = fun t ω => W t ω - ∫ s in Ioc 0 (min t T), r s ∂timeMeasure := by
      funext t ω
      simp [b, driftPath]
    rw [hfun]
    exact hBQ
  have hmain := localItoMod_sub_driftPath (a := 1) (b := b) (T := T) (S := S)
    hQμ hμQ hWμ hWc hbpred hbint hbQ hBQeq hST hσ hbμ hbQσ
  have hgoal : ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQeq hσ t ω =
        localItoMod hWμ hσ t ω
          - ∫ s in Ioc 0 t, σ s ω * r s ∂timeMeasure := by
    filter_upwards [hmain] with ω hω t ht
    simpa [b] using hω t ht
  simpa [b, driftPath] using hgoal

/-! ### Specialisation to the concrete share and constant-drift tilts -/

section ModelSpecializations

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVModel

/-- **Share-tilt local-Itô comparison, conditional on local boundedness of the integrand.**
For the concrete model `M`, under the share measure `M.shareMeasure`, the local Itô integral
of the Volterra diffusion integrand against the tilted driver `shareBrownian p M.B M.σ`
differs from the original local integral against `weightedDriver p M.B` by
`shareDelta p M.σ t i j = -∫₀ᵗ K(t-s) β σ_s² ds`.

The hypothesis `hμQ : M.μ ≪ M.shareMeasure` and the two local-boundedness hypotheses on
the convolution integrand are explicit. For a singular fractional kernel at `H < 1/2`,
the convolution integrand is not locally bounded near `s = t`, which is exactly the
truncation gap left open here. -/
theorem shareIto_of_locallyBounded
    {p : ModelParams} (M : RoughVolterraModel p)
    (hμQ : M.μ ≪ M.shareMeasure)
    (hQprob : IsProbabilityMeasure M.shareMeasure)
    (hBhat : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
      M.ℱ M.shareMeasure)
    (t : ℝ≥0) (ht : t ≤ horizon p) (i j : Unit)
    (hLocμ : IsLocallyBounded M.ℱ M.μ
      (Function.uncurry fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) i j))
    (hLocQ : IsLocallyBounded M.ℱ M.shareMeasure
      (Function.uncurry fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) i j)) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    letI : IsProbabilityMeasure M.shareMeasure := hQprob
    ∀ᵐ ω ∂M.shareMeasure,
      localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω =
        localItoMod ((weightedFamily (p := p) M.hB).filtered j)
          (M.hSol.diffusion t ht i j) t ω + shareDelta p M.σ t i j ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  have hcompleteQ : M.ℱ.IsComplete M.shareMeasure :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQ
  letI : M.ℱ.IsComplete M.shareMeasure := hcompleteQ
  have hQμ : M.shareMeasure ≪ M.μ :=
    withDensity_absolutelyContinuous M.μ _
  -- data of the source Brownian driver `W^σ = weightedDriver p M.B`
  have hWμ : IsFilteredPreBrownian (weightedDriver p M.B) M.ℱ M.μ :=
    (weightedFamily (p := p) M.hB).filtered ()
  have hWc : ∀ ω, Continuous fun s => weightedDriver p M.B s ω := by
    intro ω
    simp only [weightedDriver]
    exact (continuous_const.mul (M.hBc 0 ω)).add
      (continuous_const.mul (M.hBc 1 ω))
  have hbpred : IsStronglyPredictable M.ℱ M.σ := M.pathwiseSquareIntegrable.predictable
  have hbint : ∀ ω, IntegrableOn (fun s => M.σ s ω)
      (Ioc 0 (horizon p)) timeMeasure := by
    intro ω
    exact ((M.hσc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self : Ioc 0 (horizon p) ⊆ Icc 0 (horizon p))
  have hbQrate : IsLocallyBounded M.ℱ M.shareMeasure (Function.uncurry M.σ) :=
    isLocallyBounded_of_continuous M.hσad M.hσc
  -- `shareBrownian` as a driftPath-shifted driver
  have hBQ : IsFilteredPreBrownian
      (fun s ω => weightedDriver p M.B s ω
        - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω)
      M.ℱ M.shareMeasure := by
    have hfun : (fun s ω => weightedDriver p M.B s ω
        - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω)
        = shareBrownian p M.B M.σ := by
      funext s ω
      simp [shareBrownian, driftPath]
    rw [hfun]
    exact hBhat.filtered ()
  -- the local-Itô shift theorem
  have hmain := localItoMod_sub_driftPath
    (μ := M.μ) (Q := M.shareMeasure) (ℱ := M.ℱ)
    (W := weightedDriver p M.B) (a := p.β / p.ϑ) (b := M.σ)
    (T := horizon p) (S := t) hQμ hμQ hWμ hWc hbpred hbint hbQrate hBQ ht
    (M.hSol.diffusion t ht i j) hLocμ hLocQ
  -- identify the finite-variation integral with `shareDelta`
  have hdelta : ∀ ω : M.Ω,
      -((p.β / p.ϑ) * ∫ s in Ioc 0 t,
          kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure)
        = shareDelta p M.σ t i j ω := by
    intro ω
    calc
      -((p.β / p.ϑ) * ∫ s in Ioc 0 t,
          kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure)
          = (-(p.β / p.ϑ)) * ∫ s in Ioc 0 t,
              kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure := by
              rw [neg_mul]
      _ = ∫ s in Ioc 0 t, (-(p.β / p.ϑ)) *
            (kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω) ∂timeMeasure := by
              rw [integral_const_mul]
      _ = ∫ s in Ioc 0 t,
            -(kernel p (t - s) * p.β * (M.σ s ω) ^ 2) ∂timeMeasure := by
              apply integral_congr_ae
              filter_upwards with s
              have hϑ : p.ϑ ≠ 0 := ne_of_gt p.ϑ_pos
              field_simp [hϑ]
      _ = -∫ s in Ioc 0 t,
            kernel p (t - s) * p.β * (M.σ s ω) ^ 2 ∂timeMeasure := by
              rw [integral_neg]
      _ = shareDelta p M.σ t i j ω := rfl
  filter_upwards [hmain] with ω hω
  have hωt := hω t le_rfl
  have hωt' : localItoMod hBQ (M.hSol.diffusion t ht i j) t ω =
      localItoMod ((weightedFamily (p := p) M.hB).filtered j)
        (M.hSol.diffusion t ht i j) t ω
      - (p.β / p.ϑ) * ∫ s in Ioc 0 t,
          kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure := by
    simpa [convCoeff, scalarVolVec, sigmaProcess] using hωt
  have hB_eq : (fun s (ω : M.Ω) => weightedDriver p M.B s ω
      - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω)
        = shareBrownian p M.B M.σ := by
    funext s ω
    simp [shareBrownian, driftPath]
  have hleft : localItoMod hBQ (M.hSol.diffusion t ht i j) t ω =
      localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω := by
    simp only [localItoMod]
    rw [hB_eq]
  rw [hleft] at hωt'
  rw [hωt']
  rw [sub_eq_add_neg, hdelta ω]

/-- **Constant-drift tilt local-Itô comparison, conditional on local boundedness.**
Under the constant-drift tilted measure `constTiltMeasure p M Mconst`, the local Itô
integral of the Volterra diffusion integrand against `constBrownian p M.B M.σ Mconst`
differs from the local integral against the share-tilted driver `shareBrownian p M.B M.σ`
by `constDelta p M.σ Mconst t i j = -Mconst ∫₀ᵗ K(t-s) (ϑ σ_s) ds`.

Again `hQhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst` and local boundedness of
the convolution integrand under both measures are explicit; for a singular kernel the
integrand is not locally bounded near the diagonal. -/
theorem constIto_of_locallyBounded
    {p : ModelParams} (M : RoughVolterraModel p)
    (hμQhat : M.μ ≪ M.shareMeasure)
    (Mconst : ℝ)
    (hQhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst)
    (hQprob : IsProbabilityMeasure M.shareMeasure)
    (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
    (hBhat : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
      M.ℱ M.shareMeasure)
    (hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
      M.ℱ (constTiltMeasure p M Mconst))
    (t : ℝ≥0) (ht : t ≤ horizon p) (i j : Unit)
    (hLocQhat : IsLocallyBounded M.ℱ M.shareMeasure
      (Function.uncurry fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) i j))
    (hLocQM : IsLocallyBounded M.ℱ (constTiltMeasure p M Mconst)
      (Function.uncurry fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) i j)) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    letI : IsProbabilityMeasure M.shareMeasure := hQprob
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
      localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω =
        localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω
          + constDelta p M.σ Mconst t i j ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  have hcompleteShare : M.ℱ.IsComplete M.shareMeasure :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQhat
  letI : M.ℱ.IsComplete M.shareMeasure := hcompleteShare
  have hμQM : M.μ ≪ constTiltMeasure p M Mconst := hμQhat.trans hQhatQM
  have hcompleteQM : M.ℱ.IsComplete (constTiltMeasure p M Mconst) :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQM
  letI : M.ℱ.IsComplete (constTiltMeasure p M Mconst) := hcompleteQM
  -- reverse absolute continuity: the constant tilt density is strictly positive
  have hQMhat : constTiltMeasure p M Mconst ≪ M.shareMeasure :=
    withDensity_absolutelyContinuous M.shareMeasure _
  -- data of the source Brownian driver `shareBrownian p M.B M.σ`
  have hWμ : IsFilteredPreBrownian (shareBrownian p M.B M.σ) M.ℱ M.shareMeasure :=
    hBhat.filtered ()
  have hbpredσ : IsStronglyPredictable M.ℱ M.σ := M.pathwiseSquareIntegrable.predictable
  have hbintσ : ∀ ω, IntegrableOn (fun s => M.σ s ω)
      (Ioc 0 (horizon p)) timeMeasure := by
    intro ω
    exact ((M.hσc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self : Ioc 0 (horizon p) ⊆ Icc 0 (horizon p))
  have hσFV : IsFiniteVariationProcess M.ℱ
      (fun s ω => driftPath M.σ (min s (horizon p)) ω) :=
    isFiniteVariationProcess_driftPath_min (T := horizon p) hbpredσ hbintσ
  have hWc : ∀ ω, Continuous fun s => shareBrownian p M.B M.σ s ω := by
    intro ω
    have hweighted : Continuous fun s => weightedDriver p M.B s ω := by
      simp only [weightedDriver]
      exact (continuous_const.mul (M.hBc 0 ω)).add
        (continuous_const.mul (M.hBc 1 ω))
    have hfun : (fun s => shareBrownian p M.B M.σ s ω) =
        fun s => weightedDriver p M.B s ω
          - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω := by
      funext s
      simp [shareBrownian, driftPath]
    rw [hfun]
    exact hweighted.sub (continuous_const.mul (hσFV.continuous ω))
  -- the drift rate `1`, whose drift path is `t ↦ t ∧ T`
  let b1 : ℝ≥0 → M.Ω → ℝ := fun _ _ => (1 : ℝ)
  have hbpred : IsStronglyPredictable M.ℱ b1 :=
    isStronglyPredictable_const (ℱ := M.ℱ) (c := 1)
  have hbint : ∀ ω, IntegrableOn (fun s => b1 s ω)
      (Ioc 0 (horizon p)) timeMeasure := by
    intro ω
    exact ((continuous_const (y := (1 : ℝ))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set (Ioc_subset_Icc_self : Ioc 0 (horizon p) ⊆ Icc 0 (horizon p))
  have hbQM : IsLocallyBounded M.ℱ (constTiltMeasure p M Mconst)
      (Function.uncurry b1) :=
    isLocallyBounded_of_bounded (c := 1) fun z => by simp [Function.uncurry, b1]
  -- `constBrownian` as a driftPath-shifted `shareBrownian`
  have hBQ : IsFilteredPreBrownian
      (fun s ω => shareBrownian p M.B M.σ s ω
        - Mconst * driftPath b1 (min s (horizon p)) ω)
      M.ℱ (constTiltMeasure p M Mconst) := by
    have hfun : (fun s ω => shareBrownian p M.B M.σ s ω
        - Mconst * driftPath b1 (min s (horizon p)) ω)
        = constBrownian p M.B M.σ Mconst := by
      funext s ω
      simp [b1, constBrownian, driftPath_one]
    rw [hfun]
    exact hBM.filtered ()
  -- the local-Itô shift theorem
  have hmain := localItoMod_sub_driftPath
    (μ := M.shareMeasure) (Q := constTiltMeasure p M Mconst) (ℱ := M.ℱ)
    (W := shareBrownian p M.B M.σ) (a := Mconst) (b := b1)
    (T := horizon p) (S := t) hQMhat hQhatQM hWμ hWc hbpred hbint hbQM hBQ ht
    (M.hSol.diffusion t ht i j) hLocQhat hLocQM
  filter_upwards [hmain] with ω hω
  have hωt := hω t le_rfl
  have hωt' : localItoMod hBQ (M.hSol.diffusion t ht i j) t ω =
      localItoMod (hBhat.filtered ()) (M.hSol.diffusion t ht i j) t ω
        - Mconst * ∫ s in Ioc 0 t,
            kernel p (t - s) * (p.ϑ * M.σ s ω) ∂timeMeasure := by
    have h := hωt
    -- `b1 s ω = 1`, so the integrand product is the convolution coefficient itself
    simpa [b1, convCoeff, scalarVolVec, sigmaProcess] using h
  have hB_eq : (fun s (ω : M.Ω) => shareBrownian p M.B M.σ s ω
      - Mconst * driftPath b1 (min s (horizon p)) ω)
        = constBrownian p M.B M.σ Mconst := by
    funext s ω
    simp [b1, constBrownian, driftPath_one]
  have hleft : localItoMod hBQ (M.hSol.diffusion t ht i j) t ω =
      localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω := by
    simp only [localItoMod]
    rw [hB_eq]
  have hright : localItoMod (hBhat.filtered ()) (M.hSol.diffusion t ht i j) t ω =
      localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω := by
    -- the `Unit` index is a subsingleton, so both filtered proofs have the same driver
    rfl
  have hdelta : ∀ ω : M.Ω,
      -(Mconst * ∫ s in Ioc 0 t,
          kernel p (t - s) * (p.ϑ * M.σ s ω) ∂timeMeasure)
        = constDelta p M.σ Mconst t i j ω := by
    intro ω
    simp [constDelta, neg_mul]
  rw [hleft] at hωt'
  rw [hright] at hωt'
  rw [hωt']
  rw [sub_eq_add_neg, hdelta ω]

end ModelSpecializations

end RoughLogSVItoShift
