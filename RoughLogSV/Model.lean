import RoughLogSVConjecture45
import RoughLogSV.Stochastic
import RoughLogSV.Girsanov
import RoughLogSV.Invariance
import RoughLogSV.Resolvent
import RoughLogSV.Assembly
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise

/-!
# Concrete stochastic Volterra model for Conjecture 4.5

The model is the paper's rough log-normal volatility equation in its single-driver form:
`W^σ = (β/ϑ) B⁰ + (ε/ϑ) B¹`, `ϑ = √(β² + ε²)`, and the volatility solves the scalar Volterra
equation driven by `W^σ` with drift `c₀ + c₁ x − κ₂ x²` and diffusion `ϑ x`.

The genuinely analytic stochastic inputs not yet present in MathFinLib (the singular-kernel
truncation comparison for `localItoMod`, and the stopped Volterra resolvent inversion giving
`Z`) are isolated in `RoughVolterraBridge`, so that the concrete model and all deterministic /
Girsanov / quadratic-test conclusions can be stated without `sorry` or new axioms.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVModel

open RoughLogSVConjecture45 RoughLogSVStochastic RoughLogSVAssembly
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)

set_option maxHeartbeats 1200000

/-! ## Model coefficients -/

/-- The normalized Riemann–Liouville fractional kernel `K(t) = t^(H - 1/2) / Γ(H + 1/2)`. -/
noncomputable def kernel (p : ModelParams) : ℝ≥0 → ℝ :=
  fun t : ℝ≥0 => (t : ℝ) ^ (p.H - 1 / 2) / Real.Gamma (p.H + 1 / 2)

lemma kernel_measurable (p : ModelParams) : Measurable (kernel p) := by
  have hK := RoughLogSVStochastic.fractionalKernel_isVolterraKernel p.hH_pos p.hH_le
  exact hK.measurable

lemma kernel_integrable_sq (p : ModelParams) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => kernel p s ^ 2) (Ioc 0 T) timeMeasure := by
  have hK := RoughLogSVStochastic.fractionalKernel_isVolterraKernel p.hH_pos p.hH_le
  exact hK.integrableOn_sq T

/-- The fractional kernel is locally integrable on `(0,T]` (its square is integrable and the
measure is finite). -/
lemma kernel_integrableOn (p : ModelParams) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => kernel p s) (Ioc 0 T) timeMeasure := by
  have hK2 := kernel_integrable_sq p T
  have hmem : MemLp (kernel p) 2 (timeMeasure.restrict (Ioc 0 T)) :=
    (memLp_two_iff_integrable_sq (kernel_measurable p).aestronglyMeasurable).2 hK2
  haveI : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFinLib.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  exact hmem.integrable one_le_two

/-- Reversal of time preserves integrability of the kernel on `(0,t]`. -/
lemma kernel_sub_integrableOn (p : ModelParams) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => kernel p (t - s)) (Ioc 0 t) timeMeasure := by
  have h := (MathFinLib.ItoIntegralL2.measurePreserving_sub_left_timeMeasure t)
    |>.integrable_comp_of_integrable (g := kernel p) (kernel_integrableOn p t)
  change Integrable (fun s : ℝ≥0 => kernel p (t - s)) (timeMeasure.restrict (Ioc 0 t)) at h
  exact h

/-- Product of the shifted fractional kernel with a continuous function is integrable on `(0,t]`. -/
lemma integrableOn_kernel_sub_mul_continuous (p : ModelParams) {t : ℝ≥0}
    {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun s : ℝ≥0 => kernel p (t - s) * g s) (Ioc 0 t) timeMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hg.continuousOn
  set C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hK := kernel_sub_integrableOn p t
  have hdom : Integrable (fun s : ℝ≥0 => C' * ‖kernel p (t - s)‖)
      (timeMeasure.restrict (Ioc 0 t)) := hK.norm.const_mul C'
  have hmeas : AEStronglyMeasurable (fun s : ℝ≥0 => kernel p (t - s) * g s)
      (timeMeasure.restrict (Ioc 0 t)) := by
    apply Measurable.aestronglyMeasurable
    exact ((kernel_measurable p).comp (measurable_const.sub measurable_id)).mul hg.measurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul]
  have hgC : ‖g s‖ ≤ C' := (hC s ⟨zero_le, hs.2⟩).trans (le_max_left _ _)
  calc
    ‖kernel p (t - s)‖ * ‖g s‖ ≤ ‖kernel p (t - s)‖ * C' :=
      mul_le_mul_of_nonneg_left hgC (norm_nonneg _)
    _ = C' * ‖kernel p (t - s)‖ := mul_comm _ _

/-- The scalar polynomial drift `c₀ + c₁ x − κ₂ x²`. -/
def driftScalar (p : ModelParams) (x : ℝ) : ℝ :=
  p.c₀ + p.c₁ * x - p.κ₂ * x ^ 2

/-- The drift after the share tilt: `c₀ + c₁ x + q x²`, with `q = β − κ₂`. -/
def driftShareScalar (p : ModelParams) (x : ℝ) : ℝ :=
  p.c₀ + p.c₁ * x + p.q * x ^ 2

/-- The drift after the constant-drift tilt: `c₀ + A_M x + q x²`, with `A_M = c₁ + ϑ M`. -/
def driftTiltScalar (p : ModelParams) (M : ℝ) (x : ℝ) : ℝ :=
  p.c₀ + p.A_M M * x + p.q * x ^ 2

def driftVec (p : ModelParams) (s : ℝ≥0) (x : Unit → ℝ) : Unit → ℝ :=
  fun _ => driftScalar p (x ())

def driftShareVec (p : ModelParams) (s : ℝ≥0) (x : Unit → ℝ) : Unit → ℝ :=
  fun _ => driftShareScalar p (x ())

def driftTiltVec (p : ModelParams) (M : ℝ) (s : ℝ≥0) (x : Unit → ℝ) : Unit → ℝ :=
  fun _ => driftTiltScalar p M (x ())

/-- The scalar diffusion coefficient `ϑ x`. -/
def scalarVolVec (p : ModelParams) (s : ℝ≥0) (x : Unit → ℝ) : Unit → Unit → ℝ :=
  fun _ _ => p.ϑ * x ()

/-- The scalar volatility process viewed as a state process `X : ℝ≥0 → Ω → Unit → ℝ`. -/
def sigmaProcess {Ω : Type*} (σ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → Unit → ℝ :=
  fun t ω _ => σ t ω

/-- The unit coefficient vector `(β/ϑ, ε/ϑ)`. -/
noncomputable def unitCoeff (p : ModelParams) : Fin 2 → ℝ :=
  ![p.β / p.ϑ, p.ε / p.ϑ]

lemma unitCoeff_sq_sum (p : ModelParams) : ∑ j, unitCoeff p j ^ 2 = 1 := by
  have hϑ : p.ϑ ≠ 0 := ne_of_gt p.ϑ_pos
  have hsq : p.ϑ ^ 2 = p.β ^ 2 + p.ε ^ 2 := by
    rw [ModelParams.ϑ, Real.sq_sqrt]
    positivity
  simp only [unitCoeff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
  rw [← add_div, ← hsq]
  exact div_self (pow_ne_zero 2 hϑ)

/-- The scalar Brownian driver `W^σ = (β/ϑ) B⁰ + (ε/ϑ) B¹`. -/
noncomputable def weightedDriver (p : ModelParams) {Ω : Type*}
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (p.β / p.ϑ) * B 0 t ω + (p.ε / p.ϑ) * B 1 t ω

/-- `W^σ` is a one-member Brownian family on the model filtration. -/
noncomputable def weightedFamily {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p : ModelParams} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) :
    IsBrownianFamily (fun _ : Unit => weightedDriver p B) ℱ μ := by
  have hlin : IsFilteredPreBrownian
      (fun t ω => ∑ j, unitCoeff p j * B j t ω) ℱ μ :=
    hB.linearCombination (unitCoeff p) (unitCoeff_sq_sum p)
  have hfun : weightedDriver p B = fun t ω => ∑ j, unitCoeff p j * B j t ω := by
    funext t ω
    simp [weightedDriver, unitCoeff, Fin.sum_univ_two]
  rw [hfun]
  exact IsBrownianFamily.singleton hlin

/-! ## The concrete model structure -/

/-- **The paper's stochastic Volterra model in concrete form.**  It carries the probability
space, two independent Brownian drivers, the continuous non-negative volatility process starting
at `σ₀`, and the continuous solution of the scalar Volterra equation driven by
`W^σ = (β/ϑ) B⁰ + (ε/ϑ) B¹`, with coefficients `convCoeff K (c₀ + c₁ x − κ₂ x²)` and
`convCoeff K (ϑ x)`. -/
structure RoughVolterraModel (p : ModelParams) where
  Ω : Type*
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [hprob : IsProbabilityMeasure μ]
  ℱ : Filtration ℝ≥0 mΩ
  hcomplete : ℱ.IsComplete μ
  hright : ℱ.IsRightContinuous
  B : Fin 2 → ℝ≥0 → Ω → ℝ
  hB : IsBrownianFamily B ℱ μ
  hBc : ∀ j ω, Continuous fun t => B j t ω
  hBzero : ∀ j ω, B j 0 ω = 0
  σ : ℝ≥0 → Ω → ℝ
  hσad : StronglyAdapted ℱ σ
  hσc : ∀ ω, Continuous fun t => σ t ω
  hσnonneg : ∀ t ω, 0 ≤ σ t ω
  hσ0 : σ 0 =ᵐ[μ] fun _ => p.σ₀
  hSol : IsVolterraSolution (weightedFamily (p := p) hB)
    (convCoeff (kernel p) (driftVec p))
    (convCoeff (kernel p) (scalarVolVec p))
    (horizon p)
    (fun _ _ _ => p.σ₀)
    (sigmaProcess σ)

namespace RoughVolterraModel

variable {p : ModelParams} (M : RoughVolterraModel p)

/-- The model volatility has finite pathwise energy on the model horizon. -/
lemma pathwiseSquareIntegrable :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    PathwiseSquareIntegrable M.ℱ (horizon p) M.σ := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  exact PathwiseSquareIntegrable.ofContinuous M.hσad M.hσc

/-- The density `S_T / S_0 = exp(∫₀ᵀ σ dW⁰ − ½∫₀ᵀ σ²)`. -/
noncomputable def priceDensity : M.Ω → ℝ :=
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  fun ω => Real.exp (localItoMod (M.hB.filtered 0) M.pathwiseSquareIntegrable (horizon p) ω -
    (1 / 2) * ∫ s in Ioc 0 (horizon p), (M.σ s ω) ^ 2 ∂timeMeasure)

/-- The terminal price `S_T = S_0 * exp(∫₀ᵀ σ dW⁰ − ½∫₀ᵀ σ²)`. -/
noncomputable def S_T (S0 : ℝ) : M.Ω → ℝ :=
  fun ω => S0 * M.priceDensity ω

/-- The share-tilted measure `Qhat = (S_T/S_0) · μ`. -/
noncomputable def shareMeasure : @Measure M.Ω M.mΩ :=
  letI : MeasurableSpace M.Ω := M.mΩ
  M.μ.withDensity fun ω => ENNReal.ofReal (M.priceDensity ω)

/-- **Supermartingale estimate** `E[S_T] ≤ S₀` using the scalar Doléans–Dade bound. -/
theorem price_expectation_le (S0 : ℝ) (hS0 : 0 ≤ S0) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    Integrable (M.S_T S0) M.μ ∧ (∫ ω, M.S_T S0 ω ∂M.μ) ≤ S0 := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  have h0 : nullsAlg M.mΩ M.μ ≤ M.ℱ 0 :=
    MathFinLib.ItoLocalMartingale.nullsAlg_le_of_isComplete (μ := M.μ) (𝓕 := M.ℱ) 0
  have hBone : IsBrownianFamily (fun _ : Unit => M.B 0) M.ℱ M.μ :=
    IsBrownianFamily.singleton (M.hB.filtered 0)
  have hBcOne : ∀ j : Unit, ∀ ω, Continuous fun t => (fun _ : Unit => M.B 0) j t ω :=
    fun _ ω => M.hBc 0 ω
  have hbound := RoughLogSVStochastic.step1_brownian_integral_exponential_le_one
    (B := fun _ : Unit => M.B 0) (hB := hBone) (σ := M.σ) (T := horizon p)
    h0 hBcOne M.pathwiseSquareIntegrable
  have hfun : M.priceDensity = fun ω => Real.exp
      (localItoMod (M.hB.filtered 0) M.pathwiseSquareIntegrable (horizon p) ω -
        (1 / 2) * ∫ s in Ioc 0 (horizon p), (M.σ s ω) ^ 2 ∂timeMeasure) := rfl
  have hint : Integrable M.priceDensity M.μ := by
    rw [hfun]
    exact hbound.1
  have hle : ∫ ω, M.priceDensity ω ∂M.μ ≤ 1 := by
    rw [hfun]
    exact hbound.2
  refine ⟨hint.const_mul S0, ?_⟩
  calc
    ∫ ω, M.S_T S0 ω ∂M.μ = ∫ ω, S0 * M.priceDensity ω ∂M.μ := rfl
    _ = S0 * ∫ ω, M.priceDensity ω ∂M.μ := integral_const_mul S0 _
    _ ≤ S0 * 1 := mul_le_mul_of_nonneg_left hle hS0
    _ = S0 := mul_one S0

end RoughVolterraModel

/-! ## Measure-change and resolvent hypotheses -/

/-- The tilted scalar Brownian driver `Bhat = W^σ − (β/ϑ) ∫ σ ds` (frozen after `T`). -/
noncomputable def shareBrownian (p : ModelParams) {Ω : Type*}
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => weightedDriver p B t ω -
    (p.β / p.ϑ) * ∫ s in Ioc 0 (min t (horizon p)), σ s ω ∂timeMeasure

/-- The share-tilt correction in the local Itô integral of the diffusion integrand:
`Δ = −β ∫₀ᵗ K(t−s) σ_s² ds`. -/
noncomputable def shareDelta (p : ModelParams) {Ω : Type*} (σ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (i j : Unit) (ω : Ω) : ℝ :=
  - ∫ s in Ioc 0 t, kernel p (t - s) * p.β * (σ s ω) ^ 2 ∂timeMeasure

/-- The scalar Brownian driver after the constant-drift tilt by `M`:
`B_M = Bhat − M min(t,T)`. -/
noncomputable def constBrownian (p : ModelParams) {Ω : Type*}
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → ℝ) (Mconst : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => shareBrownian p B σ t ω - Mconst * (min t (horizon p) : ℝ)

/-- The constant-drift Cameron–Martin density relative to `Qhat`. -/
noncomputable def constTiltDensity (p : ModelParams) {Ω : Type*}
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → ℝ) (Mconst : ℝ) (ω : Ω) : ℝ :=
  Real.exp (Mconst * shareBrownian p B σ (horizon p) ω
    - Mconst ^ 2 * (horizon p : ℝ) / 2)

/-- The constant-drift tilted measure `Q_M ≈ Qhat`. -/
noncomputable def constTiltMeasure (p : ModelParams) (M1 : RoughVolterraModel p) (Mconst : ℝ) :
    @Measure M1.Ω M1.mΩ :=
  letI : MeasurableSpace M1.Ω := M1.mΩ
  M1.shareMeasure.withDensity fun ω =>
    ENNReal.ofReal (constTiltDensity p M1.B M1.σ Mconst ω)

/-- The drift rate of the paper's semimartingale `Z` after the constant tilt:
`c₀ + A_M σ + q σ²`. -/
noncomputable def rateZ (p : ModelParams) (M1 : RoughVolterraModel p) (Mconst : ℝ) :
    ℝ≥0 → M1.Ω → ℝ :=
  fun s ω => driftTiltScalar p Mconst (M1.σ s ω)

/-- The noise coefficient of `Z`: `ϑ σ`, indexed by one `Unit` Brownian driver. -/
noncomputable def noiseZ (p : ModelParams) (M1 : RoughVolterraModel p) :
    Unit → ℝ≥0 → M1.Ω → ℝ :=
  fun _ s ω => p.ϑ * M1.σ s ω

/-- The local Itô correction in the constant-drift tilt:
`Δ_M = −ϑ M ∫₀ᵗ K(t−s) σ_s ds`. -/
noncomputable def constDelta (p : ModelParams) {Ω : Type*} (σ : ℝ≥0 → Ω → ℝ) (Mconst : ℝ)
    (t : ℝ≥0) (i j : Unit) (ω : Ω) : ℝ :=
  - Mconst * ∫ s in Ioc 0 t, kernel p (t - s) * (p.ϑ * σ s ω) ∂timeMeasure

/-- The stochastic inputs isolated while `RoughLogSVStep2` is completed:
* `shareIto` is the singular-kernel truncated comparison of local Itô integrals under the
  share tilt, with the drift compensation `Δ = −β ∫ K(t−s) σ_s² ds`;
* `constIto` is the corresponding comparison under the constant-drift tilt, with correction
  `Δ_M = −ϑ M ∫ K(t−s) σ_s ds`;
* `resolventZ` is the stopped Volterra resolvent identity producing the semimartingale
  `Z = L * (σ − σ₀)` with Itô differential `dZ = (c₀ + A_M σ + q σ²) dt + ϑ σ dB_M`. -/
structure RoughVolterraBridge (p : ModelParams) (M : RoughVolterraModel p) where
  shareIto :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    ∀ (hQprob : IsProbabilityMeasure M.shareMeasure)
      (hBhat : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
        M.ℱ M.shareMeasure)
      (t : ℝ≥0) (ht : t ≤ horizon p) (i j : Unit),
      letI : IsProbabilityMeasure M.shareMeasure := hQprob
      ∀ᵐ ω ∂M.shareMeasure,
        localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω =
          localItoMod ((weightedFamily (p := p) M.hB).filtered j)
            (M.hSol.diffusion t ht i j) t ω + shareDelta p M.σ t i j ω
  constIto :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    ∀ (Mconst : ℝ) (_hAM : 0 < p.A_M Mconst)
      (hQprob : IsProbabilityMeasure M.shareMeasure)
      (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
      (hBhat : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
        M.ℱ M.shareMeasure)
      (hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
        M.ℱ (constTiltMeasure p M Mconst))
      (t : ℝ≥0) (ht : t ≤ horizon p) (i j : Unit),
      letI : IsProbabilityMeasure M.shareMeasure := hQprob
      letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
        localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω =
          localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω
            + constDelta p M.σ Mconst t i j ω
  resolventZ :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    ∀ (Mconst : ℝ) (_hAM : 0 < p.A_M Mconst)
      (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
      (hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
        M.ℱ (constTiltMeasure p M Mconst)),
      letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      ∃ Z : ℝ≥0 → M.Ω → ℝ,
        HasItoDifferential hBM (horizon p) Z (rateZ p M Mconst) (noiseZ p M) ∧
        (∀ᵐ ω ∂(constTiltMeasure p M Mconst), Z 0 ω = 0) ∧
        (∀ᵐ ω ∂(constTiltMeasure p M Mconst), ∀ u ∈ Icc (0 : ℝ) p.T,
          Z (Real.toNNReal u) ω =
            if p.α < 1 then resolventZ p.α (fun r => M.σ (Real.toNNReal r) ω - p.σ₀) u
            else M.σ (Real.toNNReal u) ω - p.σ₀)

namespace RoughVolterraModel

variable {p : ModelParams} (M : RoughVolterraModel p)

/-! ## Kernel-convolution integrability for the concrete drifts -/

lemma continuous_driftScalar (p : ModelParams) : Continuous (driftScalar p) := by
  unfold driftScalar
  fun_prop

lemma continuous_driftShareScalar (p : ModelParams) : Continuous (driftShareScalar p) := by
  unfold driftShareScalar
  fun_prop

lemma continuous_driftTiltScalar (p : ModelParams) (Mconst : ℝ) :
    Continuous (driftTiltScalar p Mconst) := by
  unfold driftTiltScalar
  fun_prop

lemma integrableOn_conv_scalarDrift (p : ModelParams) {Ω : Type*} {X : ℝ≥0 → Ω → Unit → ℝ}
    {t : ℝ≥0} (ω : Ω) (hX : Continuous fun s : ℝ≥0 => X s ω) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn
      (fun s : ℝ≥0 => convCoeff (kernel p) (fun s x => fun _ => f (x ())) t s (X s ω) ())
      (Ioc 0 t) timeMeasure := by
  have hcont : Continuous fun s : ℝ≥0 => f (X s ω ()) :=
    hf.comp ((continuous_apply ()).comp hX)
  have h := integrableOn_kernel_sub_mul_continuous (p := p) (t := t) hcont
  simpa [convCoeff] using h

/-- Kernel-convolution integrability for the un-tilted drift along a continuous path. -/
lemma integrableOn_driftVec (p : ModelParams) {Ω : Type*} {X : ℝ≥0 → Ω → Unit → ℝ} {t : ℝ≥0}
    (ω : Ω) (hX : Continuous fun s : ℝ≥0 => X s ω) :
    IntegrableOn (fun s : ℝ≥0 => convCoeff (kernel p) (driftVec p) t s (X s ω) ())
      (Ioc 0 t) timeMeasure :=
  integrableOn_conv_scalarDrift p (X := X) (t := t) ω hX
    (continuous_driftScalar p)

lemma integrableOn_driftShareVec (p : ModelParams) {Ω : Type*} {X : ℝ≥0 → Ω → Unit → ℝ}
    {t : ℝ≥0} (ω : Ω) (hX : Continuous fun s : ℝ≥0 => X s ω) :
    IntegrableOn (fun s : ℝ≥0 => convCoeff (kernel p) (driftShareVec p) t s (X s ω) ())
      (Ioc 0 t) timeMeasure :=
  integrableOn_conv_scalarDrift p (X := X) (t := t) ω hX
    (continuous_driftShareScalar p)

lemma integrableOn_driftTiltVec (p : ModelParams) {Ω : Type*} {X : ℝ≥0 → Ω → Unit → ℝ}
    {t : ℝ≥0} (ω : Ω) (hX : Continuous fun s : ℝ≥0 => X s ω) (Mconst : ℝ) :
    IntegrableOn
      (fun s : ℝ≥0 => convCoeff (kernel p) (driftTiltVec p Mconst) t s (X s ω) ())
      (Ioc 0 t) timeMeasure :=
  integrableOn_conv_scalarDrift p (X := X) (t := t) ω hX
    (continuous_driftTiltScalar p Mconst)

/-- **Step 1: Brownian law after the share tilt.**  Assuming the price density has mean one,
`Qhat = (S_T/S_0)·μ` is a probability measure and `Bhat = W^σ − (β/ϑ)∫σ` is a Brownian motion
under `Qhat`. -/
theorem share_tilt_brownian (hMean : ∫ ω, M.priceDensity ω ∂M.μ = 1) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    IsProbabilityMeasure M.shareMeasure ∧
      IsFilteredPreBrownian (shareBrownian p M.B M.σ) M.ℱ M.shareMeasure := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  letI : M.ℱ.IsRightContinuous := M.hright
  have hmain := RoughLogSVStochastic.step1_multi_driver_linear_combination
    (B := M.B) (hB := M.hB) M.hBc M.hBzero M.hσad M.hσc M.pathwiseSquareIntegrable hMean
    (p.β / p.ϑ) (p.ε / p.ϑ)
    (by
      have hϑ : p.ϑ ≠ 0 := ne_of_gt p.ϑ_pos
      have hsq : p.ϑ ^ 2 = p.β ^ 2 + p.ε ^ 2 := by
        rw [ModelParams.ϑ, Real.sq_sqrt]; positivity
      field_simp [hϑ]
      linarith [hsq])
  have hproc : (fun t ω =>
      (p.β / p.ϑ) * M.B 0 t ω + (p.ε / p.ϑ) * M.B 1 t ω -
        (p.β / p.ϑ) * ∫ s in Ioc 0 (min t (horizon p)), M.σ s ω ∂timeMeasure)
      = shareBrownian p M.B M.σ := by
    funext t ω
    rfl
  have hQeq : (M.μ.withDensity fun ω => ENNReal.ofReal
      (Real.exp (localItoMod (M.hB.filtered 0) M.pathwiseSquareIntegrable (horizon p) ω -
        (1 / 2) * ∫ s in Ioc 0 (horizon p), (M.σ s ω) ^ 2 ∂timeMeasure)))
      = M.shareMeasure := rfl
  rw [hQeq, hproc] at hmain
  exact hmain

/-- **Step 1: transfer of the Volterra equation under the share tilt.**  The local-Itô
comparison is the explicit `bridge.shareIto`; the drift compensation `−β∫Kσ²` is exactly
cancelled by changing `−κ₂σ²` to `+q σ² = +(β−κ₂)σ²`. -/
theorem volterra_share_tilt
    (bridge : RoughVolterraBridge p M)
    (hQprob : IsProbabilityMeasure M.shareMeasure)
    (hBhat : IsFilteredPreBrownian (shareBrownian p M.B M.σ) M.ℱ M.shareMeasure) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    IsVolterraSolution (IsBrownianFamily.singleton hBhat)
      (convCoeff (kernel p) (driftShareVec p))
      (convCoeff (kernel p) (scalarVolVec p))
      (horizon p)
      (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  let hBhatFam : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
      M.ℱ M.shareMeasure := IsBrownianFamily.singleton hBhat
  -- integrability of the target drift
  have hDrift' : ∀ t (_ht : t ≤ horizon p) (i : Unit) (ω : M.Ω),
      IntegrableOn
        (fun s : ℝ≥0 => convCoeff (kernel p) (driftShareVec p) t s
          (sigmaProcess M.σ s ω) i) (Ioc 0 t) timeMeasure := by
    intro t ht i ω
    cases i
    exact integrableOn_driftShareVec p ω (M.hSol.continuous ω)
  -- the algebraic cancellation between the new drift and the correction
  have hAlg : ∀ t (_ht : t ≤ horizon p), ∀ᵐ ω ∂M.shareMeasure, ∀ i,
      (fun _ _ _ => p.σ₀) t ω i
          + (∫ s in Ioc 0 t, convCoeff (kernel p) (driftShareVec p) t s
              (sigmaProcess M.σ s ω) i ∂timeMeasure)
          + ∑ j : Unit, shareDelta p M.σ t i j ω
        = (fun _ _ _ => p.σ₀) t ω i
          + ∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
              (sigmaProcess M.σ s ω) i ∂timeMeasure := by
    intro t ht
    filter_upwards with ω i
    cases i
    have hσpath : Continuous fun s : ℝ≥0 => M.σ s ω :=
      (continuous_apply ()).comp (M.hSol.continuous ω)
    let b0 : ℝ≥0 → ℝ := fun s => convCoeff (kernel p) (driftVec p) t s
      (sigmaProcess M.σ s ω) ()
    let extra : ℝ≥0 → ℝ := fun s => kernel p (t - s) * p.β * (M.σ s ω) ^ 2
    have hb0 : IntegrableOn b0 (Ioc 0 t) timeMeasure :=
      M.hSol.drift t ht () ω
    have hextra : IntegrableOn extra (Ioc 0 t) timeMeasure := by
      have hcont : Continuous fun s : ℝ≥0 => p.β * (M.σ s ω) ^ 2 :=
        continuous_const.mul (hσpath.pow 2)
      have h := integrableOn_kernel_sub_mul_continuous (p := p) (t := t) hcont
      refine h.congr_fun ?_ measurableSet_Ioc
      intro s hs
      dsimp [extra]
      ring
    have hpoint : (fun s : ℝ≥0 => convCoeff (kernel p) (driftShareVec p) t s
          (sigmaProcess M.σ s ω) ()) = fun s => b0 s + extra s := by
      funext s
      simp only [b0, extra, convCoeff, driftShareVec, driftVec, sigmaProcess,
        Pi.smul_apply, smul_eq_mul, driftShareScalar, driftScalar, ModelParams.q]
      ring
    have hsum : (∑ j : Unit, shareDelta p M.σ t () j ω) = -∫ s in Ioc 0 t, extra s ∂timeMeasure := by
      simp [shareDelta, extra]
    have hInt : (∫ s in Ioc 0 t, convCoeff (kernel p) (driftShareVec p) t s
          (sigmaProcess M.σ s ω) () ∂timeMeasure)
        = (∫ s in Ioc 0 t, b0 s ∂timeMeasure) + ∫ s in Ioc 0 t, extra s ∂timeMeasure := by
      rw [hpoint]
      exact integral_add hb0 hextra
    rw [hsum, hInt]
    ring
  -- transfer using the explicit bridge comparison
  have hSol' : IsVolterraSolution hBhatFam
      (convCoeff (kernel p) (driftShareVec p))
      (convCoeff (kernel p) (scalarVolVec p))
      (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
    refine isVolterraSolution_of_localItoMod_ae_eq (Q := M.shareMeasure)
      (B' := fun _ : Unit => shareBrownian p M.B M.σ)
      (b' := convCoeff (kernel p) (driftShareVec p))
      (σ' := convCoeff (kernel p) (scalarVolVec p))
      (Δ := fun t i j ω => shareDelta p M.σ t i j ω)
      ?hQμ M.hSol hDrift' (fun t ht i j => M.hSol.diffusion t ht i j) ?hDiff hAlg
    · -- `Qhat ≪ μ`
      simp only [RoughVolterraModel.shareMeasure]
      exact withDensity_absolutelyContinuous M.μ _
    · intro t ht i j
      exact bridge.shareIto hQprob hBhatFam t ht i j
  exact hSol'

/-- **Constant-drift Cameron–Martin tilt on `Bhat`.**  It produces a probability measure
`Q_M = exp(M Bhat_T − ½ M² T)·Qhat` under which `B_M = Bhat − M min(t,T)` is Brownian. -/
theorem const_tilt_brownian
    (hQprob : IsProbabilityMeasure M.shareMeasure)
    (hBhat : IsFilteredPreBrownian (shareBrownian p M.B M.σ) M.ℱ M.shareMeasure)
    (Mconst : ℝ) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.shareMeasure := hQprob
    IsProbabilityMeasure (constTiltMeasure p M Mconst) ∧
      IsFilteredPreBrownian (constBrownian p M.B M.σ Mconst) M.ℱ
        (constTiltMeasure p M Mconst) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  have h := RoughLogSVStochastic.step1_constant_drift_tilt (hB := hBhat) Mconst (horizon p)
  have hQeq : (M.shareMeasure.withDensity fun ω => ENNReal.ofReal
      (Real.exp (Mconst * shareBrownian p M.B M.σ (horizon p) ω
        - Mconst ^ 2 * (horizon p : ℝ) / 2)))
      = constTiltMeasure p M Mconst := by
    simp only [constTiltMeasure, constTiltDensity]
  have hBeq : (fun t ω => shareBrownian p M.B M.σ t ω - Mconst * (min t (horizon p) : ℝ))
      = constBrownian p M.B M.σ Mconst := by
    funext t ω
    rfl
  rw [hQeq, hBeq] at h
  exact h

/-- **Constant-drift transfer of the Volterra equation.**  The explicit bridge comparison
`bridge.constIto` has correction `−ϑ M ∫ K(t−s)σ_s ds`, cancelled by replacing `c₁ σ` with
`A_M σ = (c₁ + ϑ M)σ`. -/
theorem volterra_const_tilt
    (Mconst : ℝ) (hAM : 0 < p.A_M Mconst)
    (bridge : RoughVolterraBridge p M)
    (hQprob : IsProbabilityMeasure M.shareMeasure)
    (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
    (hBhat : IsFilteredPreBrownian (shareBrownian p M.B M.σ) M.ℱ M.shareMeasure)
    (hBM : IsFilteredPreBrownian (constBrownian p M.B M.σ Mconst) M.ℱ
      (constTiltMeasure p M Mconst)) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    IsVolterraSolution (IsBrownianFamily.singleton hBM)
      (convCoeff (kernel p) (driftTiltVec p Mconst))
      (convCoeff (kernel p) (scalarVolVec p))
      (horizon p)
      (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
  let hBhatFam : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
      M.ℱ M.shareMeasure := IsBrownianFamily.singleton hBhat
  let hBMFam : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
      M.ℱ (constTiltMeasure p M Mconst) := IsBrownianFamily.singleton hBM
  have hSolShare : IsVolterraSolution hBhatFam
      (convCoeff (kernel p) (driftShareVec p))
      (convCoeff (kernel p) (scalarVolVec p))
      (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) :=
    volterra_share_tilt (p := p) (M := M) bridge hQprob hBhat
  -- integrability of the new drift
  have hDrift' : ∀ t (_ht : t ≤ horizon p) (i : Unit) (ω : M.Ω),
      IntegrableOn
        (fun s : ℝ≥0 => convCoeff (kernel p) (driftTiltVec p Mconst) t s
          (sigmaProcess M.σ s ω) i) (Ioc 0 t) timeMeasure := by
    intro t ht i ω
    cases i
    exact integrableOn_driftTiltVec p ω (M.hSol.continuous ω) Mconst
  -- algebraic cancellation: target drift plus correction equals source drift
  have hAlg : ∀ t (_ht : t ≤ horizon p), ∀ᵐ ω ∂(constTiltMeasure p M Mconst), ∀ i,
      (fun _ _ _ => p.σ₀) t ω i
          + (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
              (sigmaProcess M.σ s ω) i ∂timeMeasure)
          + ∑ j : Unit, constDelta p M.σ Mconst t i j ω
        = (fun _ _ _ => p.σ₀) t ω i
          + ∫ s in Ioc 0 t, convCoeff (kernel p) (driftShareVec p) t s
              (sigmaProcess M.σ s ω) i ∂timeMeasure := by
    intro t ht
    filter_upwards with ω i
    cases i
    have hσpath : Continuous fun s : ℝ≥0 => M.σ s ω :=
      (continuous_apply ()).comp (M.hSol.continuous ω)
    let bSrc : ℝ≥0 → ℝ := fun s => convCoeff (kernel p) (driftShareVec p) t s
      (sigmaProcess M.σ s ω) ()
    let extra : ℝ≥0 → ℝ := fun s => kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω)
    have hbSrc : IntegrableOn bSrc (Ioc 0 t) timeMeasure :=
      integrableOn_driftShareVec p ω (M.hSol.continuous ω)
    have hextra : IntegrableOn extra (Ioc 0 t) timeMeasure := by
      have hcont : Continuous fun s : ℝ≥0 => p.ϑ * Mconst * M.σ s ω :=
        continuous_const.mul hσpath
      have h := integrableOn_kernel_sub_mul_continuous (p := p) (t := t) hcont
      refine h.congr_fun ?_ measurableSet_Ioc
      intro s hs
      dsimp [extra]
    have hpoint : (fun s : ℝ≥0 => convCoeff (kernel p) (driftTiltVec p Mconst) t s
          (sigmaProcess M.σ s ω) ()) = fun s => bSrc s + extra s := by
      funext s
      simp only [bSrc, extra, convCoeff, driftTiltVec, driftShareVec, sigmaProcess,
        Pi.smul_apply, smul_eq_mul, driftTiltScalar, driftShareScalar, ModelParams.A_M]
      ring
    have hsum : (∑ j : Unit, constDelta p M.σ Mconst t () j ω)
        = -∫ s in Ioc 0 t, extra s ∂timeMeasure := by
      simp only [Finset.univ_unique, Finset.sum_singleton, constDelta, extra]
      have hg : (fun s : ℝ≥0 => kernel p (t - s) * (p.ϑ * M.σ s ω))
          = fun s => kernel p (t - s) * (p.ϑ * M.σ s ω) := rfl
      have hmul : (fun s : ℝ≥0 => kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω))
          = fun s => Mconst * (kernel p (t - s) * (p.ϑ * M.σ s ω)) := by
        funext s
        ring
      rw [hmul, integral_const_mul]
      ring
    have hInt : (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
          (sigmaProcess M.σ s ω) () ∂timeMeasure)
        = (∫ s in Ioc 0 t, bSrc s ∂timeMeasure) + ∫ s in Ioc 0 t, extra s ∂timeMeasure := by
      rw [hpoint]
      exact integral_add hbSrc hextra
    rw [hsum, hInt]
    ring
  refine isVolterraSolution_of_localItoMod_ae_eq (Q := constTiltMeasure p M Mconst)
    (B' := fun _ : Unit => constBrownian p M.B M.σ Mconst)
    (b' := convCoeff (kernel p) (driftTiltVec p Mconst))
    (σ' := convCoeff (kernel p) (scalarVolVec p))
    (Δ := fun t i j ω => constDelta p M.σ Mconst t i j ω)
    ?hQμ hSolShare hDrift' (fun t ht i j => M.hSol.diffusion t ht i j) ?hDiff hAlg
  · -- `Q_M ≪ Qhat`
    simp only [constTiltMeasure]
    exact withDensity_absolutelyContinuous _ _
  · intro t ht i j
    exact bridge.constIto Mconst hAM hQprob hQMprob hBhatFam hBMFam t ht i j

lemma W₂_continuousOn_model (p : ModelParams) : ContinuousOn p.W₂ (Icc 0 p.T) := by
  have h1 : ContinuousOn (fun s : ℝ => p.T - s) (Icc 0 p.T) :=
    continuousOn_const.sub continuousOn_id
  have h2 : ContinuousOn (fun s : ℝ => (p.T - s) ^ (2 - p.α)) (Icc 0 p.T) :=
    h1.rpow_const (fun s _ => Or.inr (by linarith [p.α_le_one]))
  have h : ContinuousOn (fun s : ℝ => 2 * (p.T - s) ^ (2 - p.α) / Real.Gamma (3 - p.α))
      (Icc 0 p.T) := (continuousOn_const.mul h2).div_const _
  refine h.congr ?_
  intro s hs
  exact resolvent_test_weight_eq p hs.2

lemma intervalIntegral_sq_shift (p : ModelParams) :
    ∫ x in (0 : ℝ)..p.T, (p.T - x) ^ 2 = p.T ^ 3 / 3 := by
  have h := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ 2) p.T
    (a := (0 : ℝ)) (b := p.T)
  have hsub : (∫ x in (0 : ℝ)..p.T, (p.T - x) ^ 2) =
      ∫ x in (0 : ℝ)..p.T, x ^ 2 := by
    simpa using h
  rw [hsub, integral_pow]
  ring

/-- The right-hand side of the pathwise resolvent quadratic test identity (Eq. (12)). -/
noncomputable def quadRHS (p : ModelParams) (M : RoughVolterraModel p) (Mconst : ℝ)
    (ω : M.Ω) : ℝ :=
  p.σ₀ * (∫ s in (0 : ℝ)..p.T, p.W₂ s) + p.c₀ * p.T ^ 3 / 3 +
    ∫ s in (0 : ℝ)..p.T,
      (p.q * (p.T - s) ^ 2 * (RoughLogSVAssembly.σR M.σ ω s) ^ 2 +
        (p.A_M Mconst * (p.T - s) ^ 2 - p.W₂ s) * RoughLogSVAssembly.σR M.σ ω s)

/-- The Doléans–Dade exponent in the supermartingale bound (Eq. (15)). -/
noncomputable def ddExponent (p : ModelParams) (σpath : ℝ → ℝ) (MT : ℝ) : ℝ :=
  -(p.lam * MT) - (1 / 2) * p.lam ^ 2 * p.ϑ ^ 2 *
    (∫ u in (0 : ℝ)..p.T, (p.T - u) ^ 4 * (σpath u) ^ 2)

/-- If the stopped resolvent satisfies `bridge.resolventZ`, has continuous paths and satisfies the
Itô integration-by-parts identity, then the pathwise quadratic test identity (Eq. (12)) holds. -/
private lemma quadratic_identity_of_good
    (p : ModelParams) (M : RoughVolterraModel p) (Mconst : ℝ)
    {Z : ℝ≥0 → M.Ω → ℝ} {MT : M.Ω → ℝ} {ω : M.Ω}
    (hσc : Continuous fun t : ℝ≥0 => M.σ t ω)
    (hZc : ContinuousOn (fun t : ℝ≥0 => Z t ω) (Icc 0 (horizon p)))
    (hZinv : ∀ u ∈ Icc (0 : ℝ) p.T,
      Z (Real.toNNReal u) ω =
        if p.α < 1 then resolventZ p.α (fun r => M.σ (Real.toNNReal r) ω - p.σ₀) u
        else M.σ (Real.toNNReal u) ω - p.σ₀)
    (hIBP : driftPath (fun s ω => -2 * ((horizon p : ℝ) - (s : ℝ)) * Z s ω +
        ((horizon p : ℝ) - (s : ℝ)) ^ 2 * rateZ p M Mconst s ω) (horizon p) ω = -MT ω) :
    -MT ω = quadRHS p M Mconst ω := by
  let T : ℝ := p.T
  let σpath : ℝ → ℝ := RoughLogSVAssembly.σR M.σ ω
  let ZR : ℝ → ℝ := fun x => Z (Real.toNNReal x) ω
  have hTpos : 0 < T := p.hT_pos
  have hTnonneg : 0 ≤ T := le_of_lt hTpos
  have hσcont : Continuous σpath := hσc.comp continuous_real_toNNReal
  have hσcontOn : ContinuousOn σpath (Icc 0 T) := hσcont.continuousOn
  have hWcontOn : ContinuousOn p.W₂ (Icc 0 T) := W₂_continuousOn_model p
  have hZRcontOn : ContinuousOn ZR (Icc 0 T) := by
    have hto : ContinuousOn (fun x : ℝ => Real.toNNReal x) (Icc 0 T) :=
      continuous_real_toNNReal.continuousOn
    have hmaps : MapsTo (fun x : ℝ => Real.toNNReal x) (Icc 0 T)
        (Icc (0 : ℝ≥0) (horizon p)) := by
      intro x hx
      refine ⟨zero_le, ?_⟩
      have hx0 : 0 ≤ x := hx.1
      have hxle : (Real.toNNReal x : ℝ) ≤ (horizon p : ℝ) := by
        rw [show (Real.toNNReal x : ℝ) = x from Real.coe_toNNReal x hx0]
        simpa [T, RoughLogSVAssembly.horizon_coe] using hx.2
      exact NNReal.coe_le_coe.mp hxle
    exact hZc.comp hto hmaps
  -- continuous interval integrands
  have hIntW : IntervalIntegrable p.W₂ volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact hWcontOn
  have hIntσW : IntervalIntegrable (fun x : ℝ => σpath x * p.W₂ x) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact hσcontOn.mul hWcontOn
  have hIntWconst : IntervalIntegrable (fun x : ℝ => p.σ₀ * p.W₂ x) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact continuousOn_const.mul hWcontOn
  have hIntZ : IntervalIntegrable (fun x : ℝ => (T - x) * ZR x) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact (continuousOn_const.sub continuousOn_id).mul hZRcontOn
  have hP2cont : ContinuousOn (fun x : ℝ => (T - x) ^ 2) (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  have hIntP2 : IntervalIntegrable (fun x : ℝ => (T - x) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact hP2cont
  have hIntP3 : IntervalIntegrable (fun x : ℝ => (T - x) ^ 2 * σpath x) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact hP2cont.mul hσcontOn
  have hIntP4 : IntervalIntegrable (fun x : ℝ => (T - x) ^ 2 * σpath x ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact hP2cont.mul (hσcontOn.pow 2)
  have hIntF1 : IntervalIntegrable (fun x : ℝ => (-2) * ((T - x) * ZR x)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul hZRcontOn)
  have hIntF2 : IntervalIntegrable (fun x : ℝ => p.c₀ * (T - x) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact continuousOn_const.mul hP2cont
  have hIntF3 : IntervalIntegrable (fun x : ℝ => p.A_M Mconst * ((T - x) ^ 2 * σpath x))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact continuousOn_const.mul (hP2cont.mul hσcontOn)
  have hIntF4 : IntervalIntegrable (fun x : ℝ => p.q * ((T - x) ^ 2 * σpath x ^ 2))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTnonneg]
    exact continuousOn_const.mul (hP2cont.mul (hσcontOn.pow 2))
  -- deterministic Fubini weight identity
  have hfcont : ContinuousOn (fun r : ℝ => σpath r - p.σ₀) (Icc 0 T) :=
    hσcontOn.sub continuousOn_const
  have hZweight :
      2 * (∫ x in (0 : ℝ)..T, (T - x) * ZR x) =
        ∫ s in (0 : ℝ)..T, (σpath s - p.σ₀) * p.W₂ s := by
    have h := p.resolvent_weight_identity hfcont
    have hcongr : (∫ x in (0 : ℝ)..T, (T - x) * ZR x) =
        ∫ x in (0 : ℝ)..T,
          (T - x) * (if p.α < 1 then
            resolventZ p.α (fun r => σpath r - p.σ₀) x else σpath x - p.σ₀) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hTnonneg] at hx
      have hxIcc : x ∈ Icc (0 : ℝ) p.T := ⟨hx.1, hx.2⟩
      have hZx := hZinv x hxIcc
      have hZx' : Z (Real.toNNReal x) ω =
          if p.α < 1 then resolventZ p.α (fun r => σpath r - p.σ₀) x
          else σpath x - p.σ₀ := by
        simpa [σpath, RoughLogSVAssembly.σR] using hZx
      simp only [ZR]
      rw [hZx']
    rw [hcongr]
    simpa [T, σpath] using h
  have hσW_sub :
      (∫ s in (0 : ℝ)..T, (σpath s - p.σ₀) * p.W₂ s) =
        (∫ s in (0 : ℝ)..T, σpath s * p.W₂ s) - p.σ₀ * (∫ s in (0 : ℝ)..T, p.W₂ s) := by
    have hfun : (fun s : ℝ => (σpath s - p.σ₀) * p.W₂ s) =
        fun s => σpath s * p.W₂ s - p.σ₀ * p.W₂ s := by
      funext s
      ring
    rw [hfun, intervalIntegral.integral_sub hIntσW hIntWconst,
      intervalIntegral.integral_const_mul]
  -- convert the Itô integration-by-parts identity to a real interval integral
  have hIBP_int : (∫ x in (0 : ℝ)..p.T,
      (-2 * (p.T - x) * ZR x +
        (p.T - x) ^ 2 * rateZ p M Mconst (Real.toNNReal x) ω)) = -MT ω := by
    have h := hIBP
    simp only [AdaptedDrift.driftPath] at h
    rw [MathFinLib.ItoIntegralL2.timeMeasure_Ioc_eq_interval] at h
    have hcongr : (∫ x in (0 : ℝ)..p.T,
        (-2 * (p.T - x) * ZR x +
          (p.T - x) ^ 2 * rateZ p M Mconst (Real.toNNReal x) ω)) =
        ∫ x in (0 : ℝ)..(horizon p : ℝ),
          (-2 * ((horizon p : ℝ) - (Real.toNNReal x : ℝ)) * Z (Real.toNNReal x) ω +
            ((horizon p : ℝ) - (Real.toNNReal x : ℝ)) ^ 2 *
              rateZ p M Mconst (Real.toNNReal x) ω) := by
      rw [RoughLogSVAssembly.horizon_coe]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hTnonneg] at hx
      have hcoe : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal x hx.1
      simp only [hcoe, ZR]
    rw [hcongr]
    exact h
  -- split the integral into its four linear pieces
  have hsplit_fun : (fun x : ℝ => -2 * (p.T - x) * ZR x +
        (p.T - x) ^ 2 * rateZ p M Mconst (Real.toNNReal x) ω) =
      fun x => (-2) * ((T - x) * ZR x) + p.c₀ * (T - x) ^ 2 +
        p.A_M Mconst * ((T - x) ^ 2 * σpath x) + p.q * ((T - x) ^ 2 * σpath x ^ 2) := by
    funext x
    simp only [rateZ, driftTiltScalar, σpath, RoughLogSVAssembly.σR]
    ring
  have hIBP_sum :
      (-2) * (∫ x in (0 : ℝ)..T, (T - x) * ZR x) +
        p.c₀ * (∫ x in (0 : ℝ)..T, (T - x) ^ 2) +
        p.A_M Mconst * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x) +
        p.q * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x ^ 2) = -MT ω := by
    have hsum_int :
        (∫ x in (0 : ℝ)..T,
          ((-2) * ((T - x) * ZR x) + p.c₀ * (T - x) ^ 2 +
            p.A_M Mconst * ((T - x) ^ 2 * σpath x) +
            p.q * ((T - x) ^ 2 * σpath x ^ 2))) =
          (-2) * (∫ x in (0 : ℝ)..T, (T - x) * ZR x) +
            p.c₀ * (∫ x in (0 : ℝ)..T, (T - x) ^ 2) +
            p.A_M Mconst * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x) +
            p.q * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x ^ 2) := by
      rw [show (fun x : ℝ => (-2) * ((T - x) * ZR x) + p.c₀ * (T - x) ^ 2 +
            p.A_M Mconst * ((T - x) ^ 2 * σpath x) +
            p.q * ((T - x) ^ 2 * σpath x ^ 2)) =
          fun x => ((-2) * ((T - x) * ZR x) + p.c₀ * (T - x) ^ 2) +
            (p.A_M Mconst * ((T - x) ^ 2 * σpath x) +
              p.q * ((T - x) ^ 2 * σpath x ^ 2)) by
        funext x; ring]
      rw [intervalIntegral.integral_add (hIntF1.add hIntF2) (hIntF3.add hIntF4),
        intervalIntegral.integral_add hIntF1 hIntF2,
        intervalIntegral.integral_add hIntF3 hIntF4]
      simp only [intervalIntegral.integral_const_mul]
      ring
    have hIBP_T : (∫ x in (0 : ℝ)..T,
        (-2 * (T - x) * ZR x +
          (T - x) ^ 2 * rateZ p M Mconst (Real.toNNReal x) ω)) = -MT ω := by
      simpa [T] using hIBP_int
    rw [← hsum_int]
    rw [← hIBP_T]
    apply intervalIntegral.integral_congr
    intro x _
    exact (congrFun hsplit_fun x).symm
  -- assemble the quadratic identity
  have hI2 : (∫ x in (0 : ℝ)..T, (T - x) ^ 2) = p.T ^ 3 / 3 := by
    simpa [T] using intervalIntegral_sq_shift p
  have hZexpand : 2 * (∫ x in (0 : ℝ)..T, (T - x) * ZR x) =
      (∫ s in (0 : ℝ)..T, σpath s * p.W₂ s) - p.σ₀ * (∫ s in (0 : ℝ)..T, p.W₂ s) := by
    rw [hZweight, hσW_sub]
  have hMT_eq : -MT ω =
      p.σ₀ * (∫ x in (0 : ℝ)..T, p.W₂ x) +
        p.c₀ * (p.T ^ 3 / 3) +
        (p.q * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x ^ 2) +
          p.A_M Mconst * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x) -
          ∫ x in (0 : ℝ)..T, σpath x * p.W₂ x) := by
    rw [← hIBP_sum, hI2]
    linarith [hZexpand]
  have hTarg :
      (∫ x in (0 : ℝ)..T,
        (p.q * (T - x) ^ 2 * σpath x ^ 2 +
          (p.A_M Mconst * (T - x) ^ 2 - p.W₂ x) * σpath x)) =
        p.q * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x ^ 2) +
          p.A_M Mconst * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x) -
          ∫ x in (0 : ℝ)..T, σpath x * p.W₂ x := by
    have hfun : (fun x : ℝ =>
          p.q * (T - x) ^ 2 * σpath x ^ 2 +
            (p.A_M Mconst * (T - x) ^ 2 - p.W₂ x) * σpath x) =
        fun x => p.q * ((T - x) ^ 2 * σpath x ^ 2) +
          (p.A_M Mconst * ((T - x) ^ 2 * σpath x) - σpath x * p.W₂ x) := by
      funext x
      ring
    have hIntWσ : IntervalIntegrable (fun x : ℝ => σpath x * p.W₂ x) volume 0 T := hIntσW
    rw [hfun, intervalIntegral.integral_add hIntF4 (hIntF3.sub hIntWσ),
      intervalIntegral.integral_sub hIntF3 hIntWσ]
    simp only [intervalIntegral.integral_const_mul]
    ring
  have hTarg' :
      (∫ x in (0 : ℝ)..p.T,
        (p.q * (p.T - x) ^ 2 * (RoughLogSVAssembly.σR M.σ ω x) ^ 2 +
          (p.A_M Mconst * (p.T - x) ^ 2 - p.W₂ x) * RoughLogSVAssembly.σR M.σ ω x)) =
        p.q * (∫ x in (0 : ℝ)..p.T,
          (p.T - x) ^ 2 * (RoughLogSVAssembly.σR M.σ ω x) ^ 2) +
          p.A_M Mconst * (∫ x in (0 : ℝ)..p.T,
            (p.T - x) ^ 2 * RoughLogSVAssembly.σR M.σ ω x) -
          ∫ x in (0 : ℝ)..p.T, RoughLogSVAssembly.σR M.σ ω x * p.W₂ x := by
    simpa [T, σpath, RoughLogSVAssembly.σR] using hTarg
  have hquad : quadRHS p M Mconst ω =
      p.σ₀ * (∫ x in (0 : ℝ)..T, p.W₂ x) + p.c₀ * (p.T ^ 3 / 3) +
        (p.q * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x ^ 2) +
          p.A_M Mconst * (∫ x in (0 : ℝ)..T, (T - x) ^ 2 * σpath x) -
          ∫ x in (0 : ℝ)..T, σpath x * p.W₂ x) := by
    simp only [quadRHS, T, σpath]
    rw [hTarg']
    ring
  rw [hquad]
  exact hMT_eq

private lemma continuous_shareBrownian (p : ModelParams) (M : RoughVolterraModel p) (ω : M.Ω) :
    Continuous fun t : ℝ≥0 => shareBrownian p M.B M.σ t ω := by
  have hweighted : Continuous fun t : ℝ≥0 => weightedDriver p M.B t ω := by
    unfold weightedDriver
    convert (continuous_const.mul (M.hBc 0 ω)).add
      (continuous_const.mul (M.hBc 1 ω)) using 1
  have hσint : IntegrableOn (fun s : ℝ≥0 => M.σ s ω) (Ioc 0 (horizon p)) timeMeasure := by
    have hcontOn : ContinuousOn (fun s : ℝ≥0 => M.σ s ω) (Icc 0 (horizon p)) :=
      (M.hσc ω).continuousOn
    exact (hcontOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint : Continuous fun t : ℝ≥0 =>
      ∫ s in Ioc 0 (min t (horizon p)), M.σ s ω ∂timeMeasure :=
    MathFinLib.continuous_setIntegral_Ioc_min_timeMeasure hσint
  unfold shareBrownian
  convert hweighted.sub (continuous_const.mul hint) using 1

private lemma continuous_constBrownian (p : ModelParams) (M : RoughVolterraModel p)
    (Mconst : ℝ) (ω : M.Ω) :
    Continuous fun t : ℝ≥0 => constBrownian p M.B M.σ Mconst t ω := by
  have hmin : Continuous fun t : ℝ≥0 => (min t (horizon p) : ℝ) :=
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  unfold constBrownian
  convert (continuous_shareBrownian p M ω).sub (continuous_const.mul hmin) using 1

/-- **Steps 1–3 from the model and bridge.**  Under the unit-mean hypothesis, the constant-drift
tilt `Q_M` is a probability measure and there are a terminal local martingale `M_T` and a full
`Q_M`-measure event on which the pathwise quadratic test identity Eq. (12) holds and the
Doléans–Dade supermartingale bound Eq. (15) is integrable with expectation at most `1`. -/
theorem tilted_system_from_mean (M : RoughVolterraModel p) (bridge : RoughVolterraBridge p M)
    (Mconst : ℝ) (hAM : 0 < p.A_M Mconst)
    (hMean : (∫ ω, M.priceDensity ω ∂M.μ) = 1) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    IsProbabilityMeasure (constTiltMeasure p M Mconst) ∧
      ∃ (MT : M.Ω → ℝ) (Good : Set M.Ω),
        (∀ᵐ ω ∂(constTiltMeasure p M Mconst), ω ∈ Good) ∧
        (∀ ω ∈ Good,
          ContinuousOn (RoughLogSVAssembly.σR M.σ ω) (Icc 0 p.T) ∧
            ∀ u ∈ Icc 0 p.T, 0 ≤ RoughLogSVAssembly.σR M.σ ω u) ∧
        (∀ ω ∈ Good, -MT ω = quadRHS p M Mconst ω) ∧
        Integrable (fun ω => Real.exp
            (ddExponent p (RoughLogSVAssembly.σR M.σ ω) (MT ω)))
          (constTiltMeasure p M Mconst) ∧
        (∫ ω, Real.exp (ddExponent p (RoughLogSVAssembly.σR M.σ ω) (MT ω))
          ∂(constTiltMeasure p M Mconst)) ≤ 1 := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  letI : M.ℱ.IsRightContinuous := M.hright
  -- Steps 1 and 2 measure tilts
  have hshare := share_tilt_brownian (p := p) M hMean
  obtain ⟨hQprob, hBhat⟩ := hshare
  have hconst := const_tilt_brownian (p := p) M hQprob hBhat Mconst
  obtain ⟨hQMprob, hBM⟩ := hconst
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
  -- absolute continuity and completeness of Q_M
  have hIntPrice : Integrable M.priceDensity M.μ := by
    by_contra h
    rw [integral_undef h] at hMean
    norm_num at hMean
  have hPriceAEMeas : AEMeasurable (fun ω => ENNReal.ofReal (M.priceDensity ω)) M.μ :=
    hIntPrice.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hPriceNe : ∀ᵐ ω ∂M.μ, ENNReal.ofReal (M.priceDensity ω) ≠ 0 := by
    filter_upwards with ω
    simp only [ENNReal.ofReal_ne_zero_iff]
    exact Real.exp_pos _
  have hμQhat : M.μ ≪ M.shareMeasure := by
    change M.μ ≪ M.μ.withDensity (fun ω => ENNReal.ofReal (M.priceDensity ω))
    exact withDensity_absolutelyContinuous' hPriceAEMeas hPriceNe
  have hShareMeas : Measurable (shareBrownian p M.B M.σ (horizon p)) :=
    ((hBhat.stronglyAdapted (horizon p)).mono (M.ℱ.le (horizon p))).measurable
  have hConstMeas : Measurable (constTiltDensity p M.B M.σ Mconst) := by
    unfold constTiltDensity
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul hShareMeas).sub measurable_const)
  have hConstNe : ∀ᵐ ω ∂M.shareMeasure,
      ENNReal.ofReal (constTiltDensity p M.B M.σ Mconst ω) ≠ 0 := by
    filter_upwards with ω
    simp only [ENNReal.ofReal_ne_zero_iff, constTiltDensity]
    exact Real.exp_pos _
  have hQhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst := by
    change M.shareMeasure ≪ M.shareMeasure.withDensity
      (fun ω => ENNReal.ofReal (constTiltDensity p M.B M.σ Mconst ω))
    exact withDensity_absolutelyContinuous' hConstMeas.ennreal_ofReal.aemeasurable hConstNe
  have hμQM : M.μ ≪ constTiltMeasure p M Mconst := hμQhat.trans hQhatQM
  have hQMcomplete : M.ℱ.IsComplete (constTiltMeasure p M Mconst) :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQM
  letI : M.ℱ.IsComplete (constTiltMeasure p M Mconst) := hQMcomplete
  have h0QM : nullsAlg M.mΩ (constTiltMeasure p M Mconst) ≤ M.ℱ 0 :=
    MathFinLib.ItoLocalMartingale.nullsAlg_le_of_isComplete
      (μ := constTiltMeasure p M Mconst) (𝓕 := M.ℱ) 0
  -- volatility square integrability and the terminal martingale
  let hBMFam : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
      M.ℱ (constTiltMeasure p M Mconst) := IsBrownianFamily.singleton hBM
  have hBMc : ∀ j : Unit, ∀ ω : M.Ω,
      Continuous fun t : ℝ≥0 => (fun _ : Unit => constBrownian p M.B M.σ Mconst) j t ω :=
    fun _ ω => continuous_constBrownian p M Mconst ω
  obtain ⟨Z, hZdiff, hZ0, hZinv⟩ :=
    bridge.resolventZ Mconst hAM hQMprob hBMFam
  let ψ : Unit → ℝ≥0 → M.Ω → ℝ := fun j s ω =>
    ((horizon p : ℝ) - (s : ℝ)) ^ 2 * noiseZ p M j s ω
  let φ : ℝ≥0 → M.Ω → ℝ := ψ ()
  have hφ : PathwiseSquareIntegrable M.ℱ (horizon p) φ := by
    have hnoise_ad : StronglyAdapted M.ℱ (noiseZ p M ()) :=
      fun t => (M.hσad t).const_mul p.ϑ
    have hφad : StronglyAdapted M.ℱ φ := by
      intro t
      have hconst : StronglyMeasurable[M.ℱ t]
          (fun _ : M.Ω => ((horizon p : ℝ) - (t : ℝ)) ^ 2) := stronglyMeasurable_const
      exact hconst.mul (hnoise_ad t)
    have hφc : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 => φ s ω := by
      intro ω
      have h1 : Continuous fun s : ℝ≥0 => ((horizon p : ℝ) - (s : ℝ)) :=
        continuous_const.sub NNReal.continuous_coe
      have hnoise : Continuous fun s : ℝ≥0 => noiseZ p M () s ω :=
        continuous_const.mul (M.hσc ω)
      exact (h1.pow 2).mul hnoise
    exact PathwiseSquareIntegrable.ofContinuous hφad hφc
  have hσφ : ∀ j : Unit, PathwiseSquareIntegrable M.ℱ (horizon p) (ψ j) := by
    intro j
    cases j
    exact hφ
  have hIBPraw := RoughLogSVStochastic.step2_test_function_ibp
    (μ := constTiltMeasure p M Mconst) (ℱ := M.ℱ)
    (B := fun _ : Unit => constBrownian p M.B M.σ Mconst) (hB := hBMFam)
    hBMc h0QM hZdiff hZ0 hσφ
  let MT : M.Ω → ℝ := fun ω =>
    localItoMod (hBMFam.filtered ()) (hσφ ()) (horizon p) ω
  have hIBP : ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
      driftPath (fun s ω => -2 * ((horizon p : ℝ) - (s : ℝ)) * Z s ω +
        ((horizon p : ℝ) - (s : ℝ)) ^ 2 * rateZ p M Mconst s ω) (horizon p) ω = -MT ω := by
    filter_upwards [hIBPraw] with ω hω
    have hsum : (∑ j : Unit, localItoMod (hBMFam.filtered j) (hσφ j) (horizon p) ω) = MT ω := by
      simp only [Finset.univ_unique, Finset.sum_singleton, MT]
    rw [hsum] at hω
    linarith
  have hZcont : ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
      ContinuousOn (fun t : ℝ≥0 => Z t ω) (Icc 0 (horizon p)) :=
    hZdiff.ae_continuousOn hBMc
  let Good : Set M.Ω := {ω | (∀ u ∈ Icc (0 : ℝ) p.T,
      Z (Real.toNNReal u) ω =
        if p.α < 1 then resolventZ p.α (fun r => M.σ (Real.toNNReal r) ω - p.σ₀) u
        else M.σ (Real.toNNReal u) ω - p.σ₀) ∧
      ContinuousOn (fun t : ℝ≥0 => Z t ω) (Icc 0 (horizon p)) ∧
      driftPath (fun s ω => -2 * ((horizon p : ℝ) - (s : ℝ)) * Z s ω +
        ((horizon p : ℝ) - (s : ℝ)) ^ 2 * rateZ p M Mconst s ω) (horizon p) ω = -MT ω}
  have hGood_ae : ∀ᵐ ω ∂(constTiltMeasure p M Mconst), ω ∈ Good := by
    filter_upwards [hZinv, hZcont, hIBP] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hReg : ∀ ω ∈ Good,
      ContinuousOn (RoughLogSVAssembly.σR M.σ ω) (Icc 0 p.T) ∧
        ∀ u ∈ Icc 0 p.T, 0 ≤ RoughLogSVAssembly.σR M.σ ω u := by
    intro ω _
    exact ⟨RoughLogSVAssembly.σR_continuousOn p M.σ ω (M.hσc ω),
      RoughLogSVAssembly.σR_nonneg p M.σ ω (fun t => M.hσnonneg t ω)⟩
  have hQuad : ∀ ω ∈ Good, -MT ω = quadRHS p M Mconst ω := by
    intro ω hω
    obtain ⟨hZinvω, hZcω, hIBPω⟩ := hω
    exact quadratic_identity_of_good p M Mconst (M.hσc ω) hZcω hZinvω hIBPω
  -- Doléans–Dade bound for the local martingale ∫ φ dB_M
  let Xcal : ℝ≥0 → M.Ω → ℝ := fun t ω =>
    localItoMod (hBMFam.filtered ()) (hσφ ()) (min t (horizon p)) ω
  have hXcalDiff : HasItoDifferential hBMFam (horizon p) Xcal (fun _ _ => 0) ψ := by
    refine HasItoDifferential.of_eq (x := fun _ => (0 : ℝ)) measurable_const
      (PredictableMemLp.const (0 : ℝ)) (σ' := ψ) hσφ ?_ ?_
    · exact fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
    · filter_upwards with ω t ht
      simp [Xcal, min_eq_left ht, ψ, φ, driftPath]
  obtain ⟨Lm, hLmloc, hLmad, hLmc, hLm0, hLmd, hAbr, hLmX⟩ :=
    hXcalDiff.exists_isLocalBracket h0QM hBMc hσφ
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  let A : ℝ≥0 → M.Ω → ℝ := fun t ω =>
    driftPath (fun s ω => ∑ j : Unit, (ψ j s ω) ^ 2) (min t (horizon p)) ω
  have hA : IsLocalBracket M.ℱ (constTiltMeasure p M Mconst) Lm A := by
    simpa [A, ψ] using hAbr
  have hAT : ∀ ω : M.Ω, A (horizon p) ω =
      ∫ s in Ioc 0 (horizon p), (φ s ω) ^ 2 ∂timeMeasure := by
    intro ω
    have hsum : (fun s ω => ∑ j : Unit, (ψ j s ω) ^ 2) = fun s ω => (φ s ω) ^ 2 := by
      funext s ω
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rfl
    simp only [A, min_self]
    rw [hsum, AdaptedDrift.driftPath]
  have hLmT : ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
      Lm (horizon p) ω = MT ω := by
    filter_upwards [hLmX, localItoMod_zero_ae (hBMFam.filtered ()) (hBMc ()) (hσφ ())]
      with ω hω hzero
    have h := hω (horizon p)
    simp [Xcal, MT, hzero, driftPath, min_self] at h
    exact h.symm
  have hATpow : ∀ ω : M.Ω, A (horizon p) ω =
      p.ϑ ^ 2 * (∫ u in (0 : ℝ)..p.T,
        (p.T - u) ^ 4 * (RoughLogSVAssembly.σR M.σ ω u) ^ 2) := by
    intro ω
    rw [hAT ω, MathFinLib.ItoIntegralL2.timeMeasure_Ioc_eq_interval,
      RoughLogSVAssembly.horizon_coe]
    rw [← intervalIntegral.integral_const_mul]
    have hTnonneg : (0 : ℝ) ≤ p.T := le_of_lt p.hT_pos
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hTnonneg] at hu
    have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1
    simp only [φ, ψ, noiseZ, RoughLogSVAssembly.horizon_coe, RoughLogSVAssembly.σR, hcoe]
    ring
  have hDDraw := RoughLogSVStochastic.doleans_dade_supermartingale_bound
    (P := constTiltMeasure p M Mconst) (ℱ := M.ℱ) (M := Lm) (A := A)
    (lam := p.lam) (T := horizon p) hLmloc hLmad hLmc hLm0 hA
  have hExp_ae :
      (fun ω => Real.exp (-p.lam * Lm (horizon p) ω -
          (1 / 2) * p.lam ^ 2 * A (horizon p) ω)) =ᵐ[constTiltMeasure p M Mconst]
        fun ω => Real.exp (ddExponent p (RoughLogSVAssembly.σR M.σ ω) (MT ω)) := by
    filter_upwards [hLmT] with ω hω
    rw [hATpow ω, hω]
    simp only [ddExponent]
    congr 1
    ring
  have hIntDD : Integrable (fun ω => Real.exp
      (ddExponent p (RoughLogSVAssembly.σR M.σ ω) (MT ω)))
      (constTiltMeasure p M Mconst) :=
    hDDraw.1.congr hExp_ae
  have hIntBound : (∫ ω, Real.exp
      (ddExponent p (RoughLogSVAssembly.σR M.σ ω) (MT ω))
      ∂(constTiltMeasure p M Mconst)) ≤ 1 := by
    rw [← integral_congr_ae hExp_ae]
    exact hDDraw.2
  exact ⟨hQMprob, MT, Good, hGood_ae, hReg, hQuad, hIntDD, hIntBound⟩

/-- The concrete Layer 2 interface for a `RoughVolterraModel` equipped with a
`RoughVolterraBridge`.  The expectation functional uses the Bochner integral on integrable
test functions and the pointwise lower-bound supremum otherwise, which makes the lower-bound
monotonicity requirement of `VolterraMartingaleInterface` total. -/
noncomputable def concreteVolterraMartingaleInterface (p : ModelParams)
    (M : RoughVolterraModel p) (bridge : RoughVolterraBridge p M) :
    VolterraMartingaleInterface p := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  refine
    { Ω := M.Ω
      E_S_T := ∫ ω, M.priceDensity ω ∂M.μ
      S₀ := 1
      hS₀_pos := by norm_num
      supermartingale_le := ?_
      tilted_system := ?_ }
  · have h := (M.price_expectation_le 1 (by norm_num)).2
    simpa [RoughVolterraModel.S_T] using h
  · intro hEq Mconst hAM
    classical
    have hMean : (∫ ω, M.priceDensity ω ∂M.μ) = 1 := hEq
    have hsys := tilted_system_from_mean (p := p) M bridge Mconst hAM hMean
    obtain ⟨hQMprob, MT, Good, hGood_ae, hReg, hQuad, hIntDD, hIntBound⟩ := hsys
    let QM : Measure M.Ω := constTiltMeasure p M Mconst
    letI : IsProbabilityMeasure QM := hQMprob
    let σpath : M.Ω → ℝ → ℝ := fun ω => RoughLogSVAssembly.σR M.σ ω
    let E_M : (M.Ω → ℝ) → ℝ := fun X =>
      if h : Integrable X QM then ∫ ω, X ω ∂QM
      else sSup {c : ℝ | ∀ ω ∈ Good, c ≤ X ω}
    have hGood_nonempty : Good.Nonempty := by
      by_contra hEmpty
      have hcompl0 : QM Goodᶜ = 0 := ae_iff.mp hGood_ae
      have hcompl_univ : Goodᶜ = Set.univ := by
        rw [Set.not_nonempty_iff_eq_empty] at hEmpty
        simp [hEmpty]
      rw [hcompl_univ, measure_univ] at hcompl0
      norm_num at hcompl0
    refine ⟨E_M, σpath, MT, Good, hReg, hQuad, ?_, ?_⟩
    · -- Doléans–Dade bound
      have hXint : Integrable (fun ω => Real.exp
          (-(p.lam * MT ω) - (1 / 2) * p.lam ^ 2 * p.ϑ ^ 2 *
            ∫ u in (0 : ℝ)..p.T, (p.T - u) ^ 4 * (σpath ω u) ^ 2)) QM := by
        simpa [QM, ddExponent] using hIntDD
      dsimp only [E_M]
      rw [dif_pos hXint]
      simpa [QM, ddExponent] using hIntBound
    · -- lower-bound monotonicity
      intro c X hc
      by_cases hInt : Integrable X QM
      · dsimp only [E_M]
        rw [dif_pos hInt]
        have hconst : Integrable (fun _ : M.Ω => c) QM := integrable_const c
        have hae_le : ∀ᵐ ω ∂QM, c ≤ X ω := by
          filter_upwards [hGood_ae] with ω hω
          exact hc ω hω
        have hmono : (∫ ω, c ∂QM) ≤ ∫ ω, X ω ∂QM :=
          integral_mono_ae hconst hInt hae_le
        simpa using hmono
      · dsimp only [E_M]
        rw [dif_neg hInt]
        let s : Set ℝ := {c : ℝ | ∀ ω ∈ Good, c ≤ X ω}
        have hBdd : BddAbove s := by
          obtain ⟨ω0, hω0⟩ := hGood_nonempty
          exact ⟨X ω0, fun c hc => hc ω0 hω0⟩
        exact le_csSup hBdd hc

/-- **Conjecture 4.5 for the concrete Volterra model (conditional on the bridge).**
Under the model and the three stochastic bridge inputs, the price density has strict mean less
than one, equivalently the asset price is a strict local martingale. -/
theorem volterra_strict_local_martingale (p : ModelParams) (M : RoughVolterraModel p)
    (bridge : RoughVolterraBridge p M) :
    (∫ ω, M.priceDensity ω ∂M.μ) < 1 := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  let I := concreteVolterraMartingaleInterface p M bridge
  have h := conjecture_4_5 p I
  change (∫ ω, M.priceDensity ω ∂M.μ) < 1
  exact h

/-- Alias of `volterra_strict_local_martingale` under the paper's naming convention. -/
theorem conjecture_4_5_model (p : ModelParams) (M : RoughVolterraModel p)
    (bridge : RoughVolterraBridge p M) :
    (∫ ω, M.priceDensity ω ∂M.μ) < 1 :=
  volterra_strict_local_martingale p M bridge

end RoughVolterraModel

end RoughLogSVModel
