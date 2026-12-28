import RoughLogSV.Classical
import RoughLogSV.Singular.Shift
import RoughLogSV.Singular.Fubini

/-!
# Singular-kernel bridge (`H < 1 / 2`) for the concrete Volterra model

This file assembles the `H < 1 / 2` fields of `RoughVolterraBridge`.  The singular local-Itô
comparisons are supplied by `RoughLogSVSingularShift`; the resolvent step is reduced to the
explicit stochastic-convolution identity in `RoughLogSVSingularFubini`.
-/

noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularBridge

open RoughLogSVConjecture45 RoughLogSVStochastic RoughLogSVAssembly RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVItoShift
  RoughLogSVClassical RoughLogSVSingularShift RoughLogSVSingularFubini
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

lemma singular_correction_eq {p : ModelParams} (M : RoughVolterraModel p)
    (Mconst : ℝ) {t : ℝ≥0} (_ht : t ≤ horizon p) (i j : Unit) (ω : M.Ω) :
    - (1 * ∫ s in Ioc 0 t,
        (fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
          (sigmaProcess M.σ s ω) i j) s ω
        * (fun s ω => (p.β / p.ϑ) * M.σ s ω + Mconst) s ω ∂timeMeasure) =
      shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  cases i
  cases j
  have hσ_cont : Continuous fun s : ℝ≥0 => M.σ s ω := M.hσc ω
  have hσ_int : IntegrableOn (fun s : ℝ≥0 => M.σ s ω) (Ioc 0 t) timeMeasure :=
    (hσ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hσ2_int : IntegrableOn (fun s : ℝ≥0 => (M.σ s ω) ^ 2) (Ioc 0 t) timeMeasure :=
    ((hσ_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hf : Continuous fun s : ℝ≥0 => p.β * (M.σ s ω) ^ 2 :=
    continuous_const.mul (hσ_cont.pow 2)
  have hg : Continuous fun s : ℝ≥0 => p.ϑ * Mconst * M.σ s ω := by
    have h1 : Continuous fun s : ℝ≥0 => M.σ s ω := hσ_cont
    exact (continuous_const.mul h1)
  have hkerβ : IntegrableOn (fun s : ℝ≥0 => kernel p (t - s) * (p.β * (M.σ s ω) ^ 2))
      (Ioc 0 t) timeMeasure :=
    integrableOn_kernel_sub_mul_continuous (p := p) (t := t) hf
  have hkerϑ : IntegrableOn
      (fun s : ℝ≥0 => kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω))
      (Ioc 0 t) timeMeasure :=
    integrableOn_kernel_sub_mul_continuous (p := p) (t := t) hg
  have hprod : (∫ s in Ioc 0 t,
        (fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
          (sigmaProcess M.σ s ω) () ()) s ω
        * (fun s ω => (p.β / p.ϑ) * M.σ s ω + Mconst) s ω ∂timeMeasure) =
      ∫ s in Ioc 0 t,
        (kernel p (t - s) * (p.β * (M.σ s ω) ^ 2)
          + kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω)) ∂timeMeasure := by
    apply integral_congr_ae
    filter_upwards with s
    simp only [convCoeff, scalarVolVec, sigmaProcess, Pi.smul_apply, smul_eq_mul]
    have hϑ : p.ϑ ≠ 0 := ne_of_gt p.ϑ_pos
    field_simp [hϑ]
  have hshare : shareDelta p M.σ t () () ω =
      - ∫ s in Ioc 0 t, kernel p (t - s) * (p.β * (M.σ s ω) ^ 2) ∂timeMeasure := by
    simp [shareDelta, mul_assoc]
  have hconst : constDelta p M.σ Mconst t () () ω =
      - ∫ s in Ioc 0 t, kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω) ∂timeMeasure := by
    simp only [constDelta]
    -- factor `-Mconst` out
    rw [show (fun s : ℝ≥0 => kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω)) =
        fun s => Mconst * (kernel p (t - s) * (p.ϑ * M.σ s ω)) by
      funext s; ring]
    rw [integral_const_mul]
    ring
  rw [hprod, hshare, hconst, integral_add hkerβ hkerϑ]
  ring

lemma singular_drift_algebra {p : ModelParams} (M : RoughVolterraModel p)
    (Mconst : ℝ) {t : ℝ≥0} (_ht : t ≤ horizon p) (ω : M.Ω) :
    (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure)
      + (shareDelta p M.σ t () () ω + constDelta p M.σ Mconst t () () ω) =
      ∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  have hσ_cont : Continuous fun s : ℝ≥0 => M.σ s ω := M.hσc ω
  have hextra_cont : Continuous fun s : ℝ≥0 =>
      p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω :=
    (continuous_const.mul (hσ_cont.pow 2)).add (continuous_const.mul hσ_cont)
  have hb_int : IntegrableOn
      (fun s => convCoeff (kernel p) (driftVec p) t s (sigmaProcess M.σ s ω) ())
      (Ioc 0 t) timeMeasure :=
    integrableOn_driftVec p (t := t) ω (M.hSol.continuous ω)
  have hextra_kernel_int : IntegrableOn
      (fun s : ℝ≥0 => kernel p (t - s) *
        (p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω)) (Ioc 0 t) timeMeasure :=
    integrableOn_kernel_sub_mul_continuous (p := p) (t := t) hextra_cont
  have hpoint : ∀ s : ℝ≥0,
      convCoeff (kernel p) (driftTiltVec p Mconst) t s (sigmaProcess M.σ s ω) () =
        convCoeff (kernel p) (driftVec p) t s (sigmaProcess M.σ s ω) ()
          + kernel p (t - s) *
            (p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω) := by
    intro s
    simp only [convCoeff, driftTiltVec, driftVec, sigmaProcess, Pi.smul_apply,
      smul_eq_mul, driftTiltScalar, driftScalar, ModelParams.q, ModelParams.A_M,
      ModelParams.c₀, ModelParams.c₁]
    ring
  have hIntTilt : (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure) =
      (∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
        (sigmaProcess M.σ s ω) () ∂timeMeasure) +
        ∫ s in Ioc 0 t, kernel p (t - s) *
          (p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω) ∂timeMeasure := by
    rw [show (fun s => convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) ()) =
      fun s => convCoeff (kernel p) (driftVec p) t s (sigmaProcess M.σ s ω) ()
        + kernel p (t - s) *
          (p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω) by
        funext s; exact hpoint s]
    exact integral_add hb_int hextra_kernel_int
  have hshare : shareDelta p M.σ t () () ω =
      - ∫ s in Ioc 0 t, kernel p (t - s) * (p.β * (M.σ s ω) ^ 2) ∂timeMeasure := by
    simp [shareDelta, mul_assoc]
  have hconst : constDelta p M.σ Mconst t () () ω =
      - ∫ s in Ioc 0 t, kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω) ∂timeMeasure := by
    simp only [constDelta]
    rw [show (fun s : ℝ≥0 => kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω)) =
        fun s => Mconst * (kernel p (t - s) * (p.ϑ * M.σ s ω)) by
      funext s; ring]
    rw [integral_const_mul]
    ring
  have hsplit : (∫ s in Ioc 0 t, kernel p (t - s) *
        (p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω) ∂timeMeasure) =
      (∫ s in Ioc 0 t, kernel p (t - s) * (p.β * (M.σ s ω) ^ 2) ∂timeMeasure) +
        ∫ s in Ioc 0 t, kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω) ∂timeMeasure := by
    have h1 : IntegrableOn (fun s : ℝ≥0 => kernel p (t - s) * (p.β * (M.σ s ω) ^ 2))
        (Ioc 0 t) timeMeasure := by
      exact integrableOn_kernel_sub_mul_continuous (p := p) (t := t)
        (continuous_const.mul (hσ_cont.pow 2))
    have h2 : IntegrableOn (fun s : ℝ≥0 => kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω))
        (Ioc 0 t) timeMeasure := by
      exact integrableOn_kernel_sub_mul_continuous (p := p) (t := t)
        (continuous_const.mul hσ_cont)
    have hsum : (fun s : ℝ≥0 => kernel p (t - s) *
        (p.β * (M.σ s ω) ^ 2 + p.ϑ * Mconst * M.σ s ω)) =
        fun s => kernel p (t - s) * (p.β * (M.σ s ω) ^ 2)
          + kernel p (t - s) * (p.ϑ * Mconst * M.σ s ω) := by
      funext s; ring
    rw [hsum]
    exact integral_add h1 h2
  rw [hIntTilt, hshare, hconst, hsplit]
  ring

/-- The constant-drift tilted solution of the fractional Volterra equation for `H < 1 / 2`,
constructed from the original model solution using the singular-kernel local-Itô shift. -/
theorem singularTiltedSolution {p : ModelParams} (M : RoughVolterraModel p)
    (_hH : p.H < 1 / 2) (Mconst : ℝ)
    (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
    (hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
      M.ℱ (constTiltMeasure p M Mconst)) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    IsVolterraSolution hBM
      (convCoeff (kernel p) (driftTiltVec p Mconst))
      (convCoeff (kernel p) (scalarVolVec p))
      (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  let Q : Measure M.Ω := constTiltMeasure p M Mconst
  letI : IsProbabilityMeasure Q := hQMprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  have hμQhat : M.μ ≪ M.shareMeasure :=
    RoughLogSVClassical.mu_absolutelyContinuous_shareMeasure M
  have hQhatQM : M.shareMeasure ≪ Q :=
    RoughLogSVClassical.shareMeasure_absolutelyContinuous_constTiltMeasure M Mconst
  have hμQ : M.μ ≪ Q := hμQhat.trans hQhatQM
  have hQμ : Q ≪ M.μ := by
    have h1 : Q ≪ M.shareMeasure := withDensity_absolutelyContinuous M.shareMeasure _
    have h2 : M.shareMeasure ≪ M.μ := withDensity_absolutelyContinuous M.μ _
    exact h1.trans h2
  have hcompQ : M.ℱ.IsComplete Q :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQ
  letI : M.ℱ.IsComplete Q := hcompQ
  let bcomb : ℝ≥0 → M.Ω → ℝ :=
    fun s ω => (p.β / p.ϑ) * M.σ s ω + Mconst
  have hb_ad : StronglyAdapted M.ℱ bcomb := by
    intro s
    have h1 : StronglyMeasurable[M.ℱ s]
        (fun ω : M.Ω => (p.β / p.ϑ) * M.σ s ω) :=
      (M.hσad s).const_mul (p.β / p.ϑ)
    exact h1.add stronglyMeasurable_const
  have hb_c : ∀ ω, Continuous fun s : ℝ≥0 => bcomb s ω := by
    intro ω
    exact (continuous_const.mul (M.hσc ω)).add continuous_const
  have hbpred : IsStronglyPredictable M.ℱ bcomb :=
    isStronglyPredictable_of_bdd_adapted_cont hb_ad hb_c
  have hbint : ∀ ω, IntegrableOn (fun s : ℝ≥0 => bcomb s ω)
      (Ioc 0 (horizon p)) timeMeasure := by
    intro ω
    have hσ := RoughLogSVClassical.integrableOn_sigma_model M ω
    have h1 : IntegrableOn (fun s : ℝ≥0 => (p.β / p.ϑ) * M.σ s ω)
        (Ioc 0 (horizon p)) timeMeasure := hσ.const_mul (p.β / p.ϑ)
    have hne : timeMeasure (Ioc (0 : ℝ≥0) (horizon p)) ≠ ∞ := by
      rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top
    have h2 : IntegrableOn (fun _ : ℝ≥0 => Mconst)
        (Ioc 0 (horizon p)) timeMeasure := integrableOn_const hne
    have hsum := h1.add h2
    refine hsum.congr_fun ?_ measurableSet_Ioc
    intro s _
    simp [bcomb]
  have hbQ : IsLocallyBounded M.ℱ Q (Function.uncurry bcomb) :=
    RoughLogSVClassical.isLocallyBounded_combined_rate M Mconst Q
  have hWμ : IsFilteredPreBrownian (weightedDriver p M.B) M.ℱ M.μ :=
    (weightedFamily (p := p) M.hB).filtered ()
  have hWc : ∀ ω, Continuous fun s : ℝ≥0 => weightedDriver p M.B s ω :=
    fun ω => RoughLogSVClassical.continuous_weightedDriver M ω
  have hB_eq : (fun t ω => weightedDriver p M.B t ω
      - 1 * driftPath bcomb (min t (horizon p)) ω) =
      constBrownian p M.B M.σ Mconst := by
    have h := RoughLogSVClassical.constBrownian_eq_weighted_sub_driftPath M Mconst
    simpa [bcomb] using h
  have hBQ : IsFilteredPreBrownian
      (fun t ω => weightedDriver p M.B t ω
        - 1 * driftPath bcomb (min t (horizon p)) ω) M.ℱ Q := by
    rw [hB_eq]
    exact hBM.filtered ()
  have hDiff : ∀ t (ht : t ≤ horizon p), ∀ i j : Unit, ∀ᵐ ω ∂Q,
      localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω =
        localItoMod ((weightedFamily (p := p) M.hB).filtered j)
          (M.hSol.diffusion t ht i j) t ω
          + (shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω) := by
    intro t ht i j
    cases i
    cases j
    let σ : ℝ≥0 → M.Ω → ℝ := fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
      (sigmaProcess M.σ s ω) () ()
    have hσ : PathwiseSquareIntegrable M.ℱ t σ := M.hSol.diffusion t ht () ()
    let k : ℝ≥0 → ℝ := kernel p
    let g : ℝ≥0 → M.Ω → ℝ := fun s ω => p.ϑ * M.σ s ω
    by_cases ht0 : t = 0
    · subst t
      have hQ0 : ∀ᵐ ω ∂Q,
          localItoMod (hBM.filtered ()) (M.hSol.diffusion 0 ht () ()) 0 ω = 0 :=
        localItoMod_zero_ae (hBM.filtered ())
          (fun ω => RoughLogSVClassical.continuous_constBrownian M Mconst ω)
          (M.hSol.diffusion 0 ht () ())
      have hμ0 : ∀ᵐ ω ∂M.μ,
          localItoMod ((weightedFamily (p := p) M.hB).filtered ())
            (M.hSol.diffusion 0 ht () ()) 0 ω = 0 :=
        localItoMod_zero_ae ((weightedFamily (p := p) M.hB).filtered ())
          (fun ω => RoughLogSVClassical.continuous_weightedDriver M ω)
          (M.hSol.diffusion 0 ht () ())
      filter_upwards [hQ0, hQμ.ae_le hμ0] with ω h0 h1
      rw [h0, h1]
      simp [shareDelta, constDelta]
    · have hSpos : 0 < t := pos_iff_ne_zero.mpr ht0
      have hk_bdd : ∀ ε > 0, ∃ C, ∀ r ∈ Icc ε t, |k r| ≤ C := by
        intro ε hε
        obtain ⟨C, hC⟩ := exists_bound_kernel_Icc (p := p) (ε := ε) (S := t) hε
        exact ⟨C, fun r hr => hC r hr⟩
      have hk_sq : IntegrableOn (fun s : ℝ≥0 => k (t - s) ^ 2)
          (Ioc 0 t) timeMeasure :=
        kernel_sub_integrable_sq p t
      have hgad : StronglyAdapted M.ℱ g := by
        intro s
        exact (M.hσad s).const_mul p.ϑ
      have hgc : ∀ ω, Continuous fun s : ℝ≥0 => g s ω := by
        intro ω
        exact continuous_const.mul (M.hσc ω)
      have hσ_eq : ∀ s ω, σ s ω = k (t - s) * g s ω := by
        intro s ω
        simp only [σ, k, g, convCoeff, scalarVolVec, sigmaProcess, Pi.smul_apply,
          smul_eq_mul]
      have hShift := localItoMod_sub_driftPath_of_kernel
        (μ := M.μ) (Q := Q) (ℱ := M.ℱ)
        (W := weightedDriver p M.B) (a := 1) (b := bcomb)
        (Tdrift := horizon p) (S := t) (g := g) (k := k) (σ := σ)
        (hQμ := hQμ) (hμQ := hμQ) (hWμ := hWμ) (hWc := hWc)
        (hbpred := hbpred) (hbint := hbint) (hbQ := hbQ) (hBQ := hBQ)
        (hST := ht) (hSpos := hSpos) (hgad := hgad) (hgc := hgc)
        (hk_meas := kernel_measurable p) (hk_bdd := hk_bdd) (hk_sq := hk_sq)
        (hσ := hσ) (hσ_eq := hσ_eq)
      have hcorr : ∀ ω,
          - (1 * ∫ s in Ioc 0 t, (k (t - s) * g s ω) * bcomb s ω ∂timeMeasure) =
            shareDelta p M.σ t () () ω + constDelta p M.σ Mconst t () () ω := by
        intro ω
        simpa [k, g, bcomb, convCoeff, scalarVolVec, sigmaProcess] using
          singular_correction_eq (p := p) M Mconst ht () () ω
      filter_upwards [hShift] with ω hω
      have hleft : localItoMod hBQ hσ t ω =
          localItoMod (hBM.filtered ()) (M.hSol.diffusion t ht () ()) t ω := by
        simp only [localItoMod]
        rw [hB_eq]
      have hright : localItoMod hWμ hσ t ω =
          localItoMod ((weightedFamily (p := p) M.hB).filtered ())
            (M.hSol.diffusion t ht () ()) t ω := rfl
      rw [← hleft, hω, sub_eq_add_neg, hcorr ω, hright]

  have hDrift' : ∀ t (_ht : t ≤ horizon p), ∀ i ω,
      IntegrableOn (fun s => convCoeff (kernel p) (driftTiltVec p Mconst) t s
        (sigmaProcess M.σ s ω) i) (Ioc 0 t) timeMeasure := by
    intro t ht i ω
    cases i
    exact integrableOn_driftTiltVec p ω (M.hSol.continuous ω) Mconst
  have hAlg : ∀ t (ht : t ≤ horizon p),
      ∀ᵐ ω ∂Q, ∀ i,
      (fun _ _ _ => p.σ₀) t ω i
        + (∫ s in Ioc 0 t, convCoeff (kernel p) (driftTiltVec p Mconst) t s
            (sigmaProcess M.σ s ω) i ∂timeMeasure)
        + ∑ j : Unit, (shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω)
      = (fun _ _ _ => p.σ₀) t ω i
        + ∫ s in Ioc 0 t, convCoeff (kernel p) (driftVec p) t s
            (sigmaProcess M.σ s ω) i ∂timeMeasure := by
    intro t ht
    filter_upwards with ω i
    cases i
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have h := singular_drift_algebra (p := p) M Mconst ht ω
    rw [add_assoc, h]
  refine isVolterraSolution_of_localItoMod_ae_eq
    (Q := Q)
    (B := fun _ : Unit => weightedDriver p M.B)
    (B' := fun _ : Unit => constBrownian p M.B M.σ Mconst)
    (b := convCoeff (kernel p) (driftVec p))
    (b' := convCoeff (kernel p) (driftTiltVec p Mconst))
    (σ := convCoeff (kernel p) (scalarVolVec p))
    (σ' := convCoeff (kernel p) (scalarVolVec p))
    (g := fun _ _ _ => p.σ₀) (g' := fun _ _ _ => p.σ₀)
    (X := sigmaProcess M.σ)
    (Δ := fun t i j ω => shareDelta p M.σ t i j ω + constDelta p M.σ Mconst t i j ω)
    hQμ M.hSol hDrift'
    (fun t ht i j => M.hSol.diffusion t ht i j)
    hDiff hAlg

end RoughLogSVSingularBridge
