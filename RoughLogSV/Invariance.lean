import RoughLogSV.Stochastic
import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
import MathFinLib.Probability.Martingales.Semimartingale.IntegralOperator

/-!
# Invariance of stochastic Volterra equations under equivalent changes of measure

This file formalizes the measure-change invariance step used in Step 1 and Step 2 of the
paper: if the same continuous adapted process `X` solves a stochastic Volterra equation
under a probability measure `μ`, and `Q` is another probability measure on the same
filtration (with `Q ≪ μ`), then the equation persists under `Q` on all locally bounded
predictable integrands.

## Main results

* `localItoMod_ae_eq_of_absolutelyContinuous_of_operators`: the local Itô integrals of a
  locally bounded predictable integrand against the same filtered Brownian motion agree
  `Q`-almost surely under an absolutely continuous change `Q ≪ μ`, provided integral
  operators for both measures are supplied.
* `localItoMod_ae_eq_of_absolutelyContinuous`: the same statement with the integral
  operators constructed from complete filtrations.
* `isVolterraSolution_of_localItoMod_ae_eq`: a general transfer criterion for a Volterra
  solution: if the target local Itô integrals differ from the source local Itô integrals by
  an explicit correction `Δ`, and the target drift plus that correction equals the source
  drift `Q`-a.s., then the same process solves the target Volterra equation.
* `isVolterraSolution_of_absolutelyContinuous_of_operators`: a concrete version discharging
  the local-Itô comparison hypothesis of the previous theorem from explicit
  `IsIntegralOperator` comparison and local boundedness of the integrands under both
  measures.
* `isVolterraSolution_of_absolutelyContinuous_sameDriver`: invariance of a Volterra
  solution when the same Brownian family drives both equations, the coefficients are
  unchanged, the filtration is complete for both measures and the stochastic integrands
  are locally bounded under `μ` (hence under `Q ≪ μ`).
* `isVolterraSolution_of_absolutelyContinuous_sameDriver_of_continuous`: the same result
  when the Volterra diffusion coefficient is jointly continuous in `(s, x)` for each fixed
  reading time `t`, so the local boundedness hypotheses hold automatically.

## Singular kernels: the exact remaining localization obstruction

The paper's fractional kernel `K(t-s)` is singular at the diagonal `s = t` for `H < 1/2`.
For the convolution coefficient `σ(t,s,x) = K(t-s) σ₀(s,x)`, the integrand
`s ↦ σ(t,s,X_s) i j` is pathwise square integrable on `(0,t]`, so `PathwiseSquareIntegrable`
and `localItoMod` are available, but it is *not* `IsLocallyBounded` in the sense of
MathFinLib: a localizing sequence `ρ_n ↑ ⊤` eventually exceeds `t` on a set of full
probability, while `|K(t-s) σ₀(s,X_s)| → ∞` as `s ↑ t` whenever `σ₀(t,X_t) ≠ 0`. Hence
`isVolterraSolution_of_absolutelyContinuous_sameDriver` does not apply directly to the
rough fractional model.

What is needed to close that gap is a **change-of-measure L² truncation theorem** for
pathwise square-integrable predictable integrands: a sequence of locally bounded
predictable integrands `H_n` (for the fractional kernel, typically
`H_n(s,ω) = K_n(t-s) σ₀(s,X_s)^{τ_n}` where `K_n` is a bounded truncation of `K` and
`τ_n = inf {u ≤ T : |σ₀(u,X_u)| ≥ n} ∧ T`) such that

1. `H_n = H` on `(0, τ_n ∧ T]` (or `H_n → H` in pathwise `L²(0,t)` with a common
   `L²`-dominator), and both `localItoMod` processes converge at each `t ≤ T` in
   `Q`-probability to the local Itô integrals of `H`;
2. the truncated integral-operator comparison `J_Q H'_n = I_μ H_n + Δ_n` holds `Q`-a.s.
   for every `n` (this is what our local-bounded operator theorem supplies);
3. one can pass to the limit `n → ∞` in `Q`-probability (or along a `Q`-a.s. convergent
   subsequence) inside the Volterra equation, using sample-path continuity of `X`.

Without such a truncation-and-limit theorem, localizing only the state `σ` by `τ_n` leaves
the factor `K(t-s)` unbounded near the diagonal and cannot invoke
`IsIntegralOperator.localItoMod_ae_eq` or
`IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous`. We do not postulate this missing
step as an axiom or a vacuous hypothesis; the general transfer theorem
`isVolterraSolution_of_localItoMod_ae_eq` records the exact local-Itô comparison hypothesis
that such a future theorem must produce.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVStochastic

open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)

/-! ### Agreement of local Itô integrals under an absolutely continuous change of measure -/

/-- **Local Itô integrals do not depend on an absolutely continuous change of measure** on
integrands that are locally bounded under both measures. The integral operators `I` and `J`
are supplied explicitly for the same integrator `X` under `P` and `Q`; `Q ≪ P` is the only
measure-theoretic relation between the two laws. -/
theorem localItoMod_ae_eq_of_absolutelyContinuous_of_operators
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hQP : Q ≪ P)
    (hI : IsIntegralOperator ℱ P B I) (hJ : IsIntegralOperator ℱ Q B J)
    (hBP : IsFilteredPreBrownian B ℱ P) (hBQ : IsFilteredPreBrownian B ℱ Q)
    (hBc : ∀ ω, Continuous fun t => B t ω)
    {σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hbP : IsLocallyBounded ℱ P (Function.uncurry σ))
    (hbQ : IsLocallyBounded ℱ Q (Function.uncurry σ)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T,
      localItoMod hBQ hσ t ω = localItoMod hBP hσ t ω := by
  have hIP : ∀ᵐ ω ∂P, ∀ t ≤ T,
      localItoMod hBP hσ t ω = I (Function.uncurry σ) t ω :=
    hI.localItoMod_ae_eq hBP hBc hbP hσ
  have hJQ : ∀ᵐ ω ∂Q, ∀ t ≤ T,
      localItoMod hBQ hσ t ω = J (Function.uncurry σ) t ω :=
    hJ.localItoMod_ae_eq hBQ hBc hbQ hσ
  have hIJ : ∀ᵐ ω ∂Q, ∀ t,
      J (Function.uncurry σ) t ω = I (Function.uncurry σ) t ω :=
    hI.ae_eq_of_le_of_absolutelyContinuous hJ le_rfl hQP hσ.predictable hbP hbQ
  filter_upwards [hJQ, hQP.ae_le hIP, hIJ] with ω hJQω hIPω hIJω
  intro t ht
  rw [hJQω t ht, hIJω t, ← hIPω t ht]

/-- **Local Itô integrals under an equivalent change of measure**, with the integral
operators produced from complete filtrations. -/
theorem localItoMod_ae_eq_of_absolutelyContinuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] [ℱ.IsComplete Q]
    {B : ℝ≥0 → Ω → ℝ}
    (hQP : Q ≪ P)
    (hBP : IsFilteredPreBrownian B ℱ P) (hBQ : IsFilteredPreBrownian B ℱ Q)
    (hBc : ∀ ω, Continuous fun t => B t ω)
    {σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hbP : IsLocallyBounded ℱ P (Function.uncurry σ))
    (hbQ : IsLocallyBounded ℱ Q (Function.uncurry σ)) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T,
      localItoMod hBQ hσ t ω = localItoMod hBP hσ t ω := by
  obtain ⟨I, hI⟩ := (isIntegrator_brownian hBP hBc).exists_isIntegralOperator
  obtain ⟨J, hJ⟩ := (isIntegrator_brownian hBQ hBc).exists_isIntegralOperator
  exact localItoMod_ae_eq_of_absolutelyContinuous_of_operators hQP hI hJ hBP hBQ hBc
    hσ hbP hbQ

/-! ### Local boundedness of continuous Volterra integrands -/

/-- For a fixed reading time `t`, a Volterra diffusion coefficient continuous in `(s, x)`
and evaluated along a continuous adapted path `X` is strongly adapted in `s`. -/
lemma stronglyAdapted_volterraIntegrand_of_continuous
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ι → ℝ}
    {σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (hXad : StronglyAdapted ℱ X)
    (hσ_cont : ∀ t i j, Continuous fun p : ℝ≥0 × (ι → ℝ) => σ t p.1 p.2 i j)
    (t : ℝ≥0) (i : ι) (j : J) :
    StronglyAdapted ℱ fun s ω => σ t s (X s ω) i j := by
  intro s
  have hcont : Continuous fun x : ι → ℝ => σ t s x i j :=
    (hσ_cont t i j).comp (continuous_const.prodMk continuous_id)
  exact hcont.comp_stronglyMeasurable (hXad s)

/-- A continuous Volterra diffusion integrand is locally bounded for every probability
measure. -/
lemma isLocallyBounded_volterraIntegrand_of_continuous
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ι → ℝ}
    {σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (hXad : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun s => X s ω)
    (hσ_cont : ∀ t i j, Continuous fun p : ℝ≥0 × (ι → ℝ) => σ t p.1 p.2 i j)
    (t : ℝ≥0) (i : ι) (j : J) :
    IsLocallyBounded ℱ P (Function.uncurry fun s ω => σ t s (X s ω) i j) := by
  refine isLocallyBounded_of_continuous
    (stronglyAdapted_volterraIntegrand_of_continuous hXad hσ_cont t i j) ?_
  intro ω
  have hmap : Continuous fun s : ℝ≥0 => (s, X s ω) :=
    continuous_id.prodMk (hXc ω)
  exact (hσ_cont t i j).comp hmap

/-! ### Transfer of a stochastic Volterra equation across measures -/

/-- **General Volterra transfer criterion.** Let `X` solve the Volterra equation on `[0, T]`
with coefficients `(b, σ, g)` driven by the Brownian family `B` under `μ`. Suppose `Q ≪ μ`
and `B'` is a Brownian family under `Q`. If, under `Q`, the target local Itô integrals
differ from the source ones by an explicit correction `Δ` and the target drift plus `Δ`
equals the source drift, then the same continuous adapted process `X` solves the target
Volterra equation under `Q`.

This is the common core of the paper's Step 1 and Step 2 invariance arguments. The
hypothesis `hDiff` is exactly where the Girsanov drift shift (for different drivers) or
the measure-change integral comparison (for the same driver) enters. -/
theorem isVolterraSolution_of_localItoMod_ae_eq
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {μ Q : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J]
    {B B' : J → ℝ≥0 → Ω → ℝ}
    {b b' : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ σ' : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {T : ℝ≥0} {g g' X : ℝ≥0 → Ω → ι → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {hB' : IsBrownianFamily B' ℱ Q}
    (hQμ : Q ≪ μ)
    (hSol : IsVolterraSolution hB b σ T g X)
    (hDrift' : ∀ t ≤ T, ∀ i ω,
      IntegrableOn (fun s => b' t s (X s ω) i) (Ioc 0 t) timeMeasure)
    (hDiff' : ∀ t ≤ T, ∀ i j,
      PathwiseSquareIntegrable ℱ t (fun s ω => σ' t s (X s ω) i j))
    (Δ : ℝ≥0 → ι → J → Ω → ℝ)
    (hDiff : ∀ t (ht : t ≤ T), ∀ i j, ∀ᵐ ω ∂Q,
      localItoMod (hB'.filtered j) (hDiff' t ht i j) t ω =
        localItoMod (hB.filtered j) (hSol.diffusion t ht i j) t ω + Δ t i j ω)
    (hAlg : ∀ t (_ht : t ≤ T), ∀ᵐ ω ∂Q, ∀ i,
      g' t ω i + (∫ s in Ioc 0 t, b' t s (X s ω) i ∂timeMeasure)
          + ∑ j, Δ t i j ω
        = g t ω i + (∫ s in Ioc 0 t, b t s (X s ω) i ∂timeMeasure)) :
    IsVolterraSolution hB' b' σ' T g' X where
  adapted := hSol.adapted
  continuous := hSol.continuous
  drift := hDrift'
  diffusion := hDiff'
  equation t ht := by
    have hEqμ : ∀ᵐ ω ∂μ, ∀ i,
        X t ω i = g t ω i + (∫ s in Ioc 0 t, b t s (X s ω) i ∂timeMeasure)
          + ∑ j, localItoMod (hB.filtered j) (hSol.diffusion t ht i j) t ω :=
      hSol.equation t ht
    have hEqQ := hQμ.ae_le hEqμ
    have hItoQ : ∀ᵐ ω ∂Q, ∀ i, ∀ j,
        localItoMod (hB'.filtered j) (hDiff' t ht i j) t ω =
          localItoMod (hB.filtered j) (hSol.diffusion t ht i j) t ω + Δ t i j ω :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => hDiff t ht i j
    filter_upwards [hEqQ, hAlg t ht, hItoQ] with ω hEqω hAlgω hItoω
    intro i
    have hsum :
        (∑ j, localItoMod (hB'.filtered j) (hDiff' t ht i j) t ω)
          = (∑ j, localItoMod (hB.filtered j) (hSol.diffusion t ht i j) t ω)
            + ∑ j, Δ t i j ω := by
      rw [Finset.sum_congr rfl fun j _ => hItoω i j, Finset.sum_add_distrib]
    calc
      X t ω i
          = g t ω i + (∫ s in Ioc 0 t, b t s (X s ω) i ∂timeMeasure)
              + ∑ j, localItoMod (hB.filtered j) (hSol.diffusion t ht i j) t ω :=
            hEqω i
      _ = (g' t ω i + (∫ s in Ioc 0 t, b' t s (X s ω) i ∂timeMeasure)
              + ∑ j, Δ t i j ω)
            + ∑ j, localItoMod (hB.filtered j) (hSol.diffusion t ht i j) t ω := by
            rw [← hAlgω i]
      _ = g' t ω i + (∫ s in Ioc 0 t, b' t s (X s ω) i ∂timeMeasure)
              + ∑ j, localItoMod (hB'.filtered j) (hDiff' t ht i j) t ω := by
            rw [hsum]
            ring

/-- **Volterra invariance with explicit integral-operator comparison.** Suppose `X` solves
the source Volterra equation under `μ`, `Q ≪ μ`, and the target diffusion `σ'` is driven by
`B'` under `Q`. If integral operators `I j` of `B j` under `μ` and `J j` of `B' j` under `Q`
satisfy the explicit correction identity
`J j H' + Δ = I j H` `Q`-a.s. for all locally bounded predictable integrands and the target
drift plus `Δ` matches the source drift, then `X` solves the target Volterra equation under
`Q`. -/
theorem isVolterraSolution_of_absolutelyContinuous_of_operators
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {μ Q : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J]
    {B B' : J → ℝ≥0 → Ω → ℝ}
    {b b' : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ σ' : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {T : ℝ≥0} {g g' X : ℝ≥0 → Ω → ι → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {hB' : IsBrownianFamily B' ℱ Q}
    (hQμ : Q ≪ μ)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hB'c : ∀ j ω, Continuous fun t => B' j t ω)
    (hSol : IsVolterraSolution hB b σ T g X)
    (hDrift' : ∀ t ≤ T, ∀ i ω,
      IntegrableOn (fun s => b' t s (X s ω) i) (Ioc 0 t) timeMeasure)
    (hDiff' : ∀ t ≤ T, ∀ i j,
      PathwiseSquareIntegrable ℱ t (fun s ω => σ' t s (X s ω) i j))
    {I Jop : J → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ j, IsIntegralOperator ℱ μ (B j) (I j))
    (hJop : ∀ j, IsIntegralOperator ℱ Q (B' j) (Jop j))
    (hLocμ : ∀ t ≤ T, ∀ i j,
      IsLocallyBounded ℱ μ (Function.uncurry fun s ω => σ t s (X s ω) i j))
    (hLocQ : ∀ t ≤ T, ∀ i j,
      IsLocallyBounded ℱ Q (Function.uncurry fun s ω => σ' t s (X s ω) i j))
    {Δ : ℝ≥0 → ι → J → Ω → ℝ}
    (hComp : ∀ t (_ht : t ≤ T), ∀ i j, ∀ᵐ ω ∂Q,
      Jop j (Function.uncurry fun s ω => σ' t s (X s ω) i j) t ω =
        I j (Function.uncurry fun s ω => σ t s (X s ω) i j) t ω + Δ t i j ω)
    (hAlg : ∀ t (_ht : t ≤ T), ∀ᵐ ω ∂Q, ∀ i,
      g' t ω i + (∫ s in Ioc 0 t, b' t s (X s ω) i ∂timeMeasure)
          + ∑ j, Δ t i j ω
        = g t ω i + (∫ s in Ioc 0 t, b t s (X s ω) i ∂timeMeasure)) :
    IsVolterraSolution hB' b' σ' T g' X := by
  refine isVolterraSolution_of_localItoMod_ae_eq hQμ hSol hDrift' hDiff' Δ ?_ hAlg
  intro t ht i j
  have hIeq : ∀ᵐ ω ∂Q, ∀ s ≤ t,
      localItoMod (hB.filtered j) (hSol.diffusion t ht i j) s ω =
        I j (Function.uncurry fun s ω => σ t s (X s ω) i j) s ω :=
    hQμ.ae_le ((hI j).localItoMod_ae_eq (hB.filtered j) (hBc j)
      (hLocμ t ht i j) (hSol.diffusion t ht i j))
  have hJeq : ∀ᵐ ω ∂Q, ∀ s ≤ t,
      localItoMod (hB'.filtered j) (hDiff' t ht i j) s ω =
        Jop j (Function.uncurry fun s ω => σ' t s (X s ω) i j) s ω :=
    (hJop j).localItoMod_ae_eq (hB'.filtered j) (hB'c j)
      (hLocQ t ht i j) (hDiff' t ht i j)
  filter_upwards [hJeq, hIeq, hComp t ht i j] with ω hJω hIω hCω
  rw [hJω t le_rfl, hCω, ← hIω t le_rfl]

/-- **Invariance of a Volterra solution when the driving Brownian family is unchanged.**
Under equivalent probability measures on a filtration complete for both measures, the same
continuous adapted process `X` solving the Volterra equation under `μ` also solves the
same equation under `Q`, provided the stochastic integrands are locally bounded under `μ`
(and hence under `Q ≪ μ`). -/
theorem isVolterraSolution_of_absolutelyContinuous_sameDriver
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {μ Q : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    [Fintype ι] [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {T : ℝ≥0} {g X : ℝ≥0 → Ω → ι → ℝ}
    {hBμ : IsBrownianFamily B ℱ μ} (hBQ : IsBrownianFamily B ℱ Q)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hQμ : Q ≪ μ)
    (hSol : IsVolterraSolution hBμ b σ T g X)
    (hLocμ : ∀ t ≤ T, ∀ i j,
      IsLocallyBounded ℱ μ (Function.uncurry fun s ω => σ t s (X s ω) i j)) :
    IsVolterraSolution hBQ b σ T g X := by
  refine isVolterraSolution_of_localItoMod_ae_eq (Q := Q) (B' := B)
    (b' := b) (σ' := σ) (g' := g) (Δ := fun _ _ _ _ => 0)
    hQμ hSol hSol.drift hSol.diffusion ?_ ?_
  · intro t ht i j
    have hLocQ : IsLocallyBounded ℱ Q
        (Function.uncurry fun s ω => σ t s (X s ω) i j) :=
      (hLocμ t ht i j).of_absolutelyContinuous hQμ
    have hEq := localItoMod_ae_eq_of_absolutelyContinuous
      (P := μ) (Q := Q) hQμ (hBμ.filtered j) (hBQ.filtered j) (hBc j)
      (hSol.diffusion t ht i j) (hLocμ t ht i j) hLocQ
    filter_upwards [hEq] with ω hω
    simpa using hω t le_rfl
  · intro t ht
    exact ae_of_all _ fun ω i => by simp

/-- **Continuous-coefficient invariance.** If the Volterra diffusion coefficient is jointly
continuous in `(s, x)` for each fixed reading time `t`, then the stochastic integrands are
locally bounded automatically and the solution transfers under an equivalent change of
measure leaving the driving Brownian family unchanged. This covers the classical
`H = 1/2` and smooth-kernel cases; see the module docstring for the singular-kernel
localization obstruction. -/
theorem isVolterraSolution_of_absolutelyContinuous_sameDriver_of_continuous
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {μ Q : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    [Fintype ι] [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {T : ℝ≥0} {g X : ℝ≥0 → Ω → ι → ℝ}
    {hBμ : IsBrownianFamily B ℱ μ} (hBQ : IsBrownianFamily B ℱ Q)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hQμ : Q ≪ μ)
    (hSol : IsVolterraSolution hBμ b σ T g X)
    (hσ_cont : ∀ t i j, Continuous fun p : ℝ≥0 × (ι → ℝ) => σ t p.1 p.2 i j) :
    IsVolterraSolution hBQ b σ T g X :=
  isVolterraSolution_of_absolutelyContinuous_sameDriver hBQ hBc hQμ hSol
    fun _ _ i j =>
      isLocallyBounded_volterraIntegrand_of_continuous hSol.adapted hSol.continuous
        hσ_cont _ i j

/-- **Bounded-coefficient invariance.** If the diffusion coefficient is uniformly bounded
in `(t, s, x)`, local boundedness of every stochastic integrand is immediate and the
solution transfers under an equivalent change of measure leaving the driver unchanged. -/
theorem isVolterraSolution_of_absolutelyContinuous_sameDriver_of_bounded
    {Ω ι J : Type*} [mΩ : MeasurableSpace Ω]
    {μ Q : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    [Fintype ι] [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ : ℝ≥0 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {T : ℝ≥0} {g X : ℝ≥0 → Ω → ι → ℝ}
    {hBμ : IsBrownianFamily B ℱ μ} (hBQ : IsBrownianFamily B ℱ Q)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hQμ : Q ≪ μ)
    (hSol : IsVolterraSolution hBμ b σ T g X)
    {C : ℝ} (hσ_bdd : ∀ t s x i j, |σ t s x i j| ≤ C) :
    IsVolterraSolution hBQ b σ T g X :=
  isVolterraSolution_of_absolutelyContinuous_sameDriver hBQ hBc hQμ hSol
    fun _ _ i j =>
      isLocallyBounded_of_bounded (c := C) fun z =>
        hσ_bdd _ z.1 (X z.1 z.2) i j

end RoughLogSVStochastic
