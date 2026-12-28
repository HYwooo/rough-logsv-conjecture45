/-
  RoughLogSV/Singular/ResolventVersion.lean
  ==============================================================================
  Version-based singular-kernel `resolventZ` bridge field: replace the canonical
  `convolvedMartingale` by an arbitrary jointly measurable version `V`.
-/

import RoughLogSV.Singular.Fubini
import RoughLogSV.Singular.VersionNoSim
import RoughLogSV.Singular.Convolution

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularResolventVersion

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVSingularFubini
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

section ModelWrapper

variable {p : ModelParams} {M : RoughVolterraModel p}
local instance instMSModel : MeasurableSpace M.Ω := M.mΩ
local instance instProbModel : IsProbabilityMeasure M.μ := M.hprob

/-- **Version-based singular-kernel `resolventZ` bridge field.** This is the
same construction as `RoughLogSVSingularFubini.exists_resolventZ_of_singular_solution`,
but uses a jointly measurable version `V` of `convolvedMartingale` and the
corresponding stochastic-Fubini identity `StochasticConvolutionIdentityVersion`. -/
theorem exists_resolventZ_of_singular_solution_version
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
    (V : ℝ≥0 → M.Ω → ℝ)
    (hVmeas : letI : MeasurableSpace M.Ω := M.mΩ
      Measurable (Function.uncurry V))
    (hVeq : letI : MeasurableSpace M.Ω := M.mΩ
      letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      ∀ t ≤ horizon p, V t =ᵐ[constTiltMeasure p M Mconst]
        convolvedMartingale hSol t)
    (hStochV : letI : MeasurableSpace M.Ω := M.mΩ
      letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      RoughLogSVSingularConvolution.StochasticConvolutionIdentityVersion hSol V
        (scalarVolVec_continuous p)) :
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
  have hg_meas : Measurable (Function.uncurry fun u (ω : M.Ω) =>
      (fun (_ : ℝ≥0) (_ : M.Ω) (_ : Unit) => p.σ₀) u ω ()) := measurable_const
  have hBMc : ∀ j : Unit, ∀ ω : M.Ω, Continuous fun t : ℝ≥0 =>
      (fun _ : Unit => constBrownian p M.B M.σ Mconst) j t ω :=
    fun _ ω => continuous_constBrownian_model p M Mconst ω
  have hInv := RoughLogSVSingularVersionNoSim.resolvent_inversion_ae_forall_of_version
    (hB := hBM) (T := horizon p) (α := p.α) (hBc := hBMc)
    p.α_pos hα1 hb_cont hσ_cont hg_cont (g := fun _ _ _ => p.σ₀) hSol hg_meas V hVmeas hVeq hStochV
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

end RoughLogSVSingularResolventVersion
