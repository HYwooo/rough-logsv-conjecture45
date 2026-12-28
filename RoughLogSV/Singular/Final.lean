/-
  RoughLogSV/Singular/Final.lean
  ==============================================================================
  Final `H < 1/2` assembly: construct the `RoughVolterraBridge` fields from
  the singular-kernel local-Itô shifts, the tilted-solution invariance and the
  version-based stochastic-Fubini identity, then obtain the strict local
  martingale inequality for the concrete rough log-normal model.
-/

import RoughLogSV.Model
import RoughLogSV.Singular.Shift
import RoughLogSV.Singular.Bridge
import RoughLogSV.Singular.Fubini
import RoughLogSV.Singular.ResolventVersion
import RoughLogSV.Singular.Convolution

noncomputable section

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularFinal

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVSingularFubini
  RoughLogSVSingularShift RoughLogSVSingularResolventVersion
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

section ModelWrapper

variable {p : ModelParams} {M : RoughVolterraModel p}
local instance instMSModel : MeasurableSpace M.Ω := M.mΩ
local instance instProbModel : IsProbabilityMeasure M.μ := M.hprob

/-- Build the full `RoughVolterraBridge` for the singular fractional kernel (`H < 1/2`). -/
def singularBridge (p : ModelParams) (M : RoughVolterraModel p) (hH : p.H < 1 / 2) :
    RoughVolterraBridge p M where
  shareIto := RoughLogSVSingularShift.singular_shareIto (p := p) M hH
  constIto := RoughLogSVSingularShift.singular_constIto (p := p) M hH
  resolventZ := by
    intro Mconst hAM hQMprob hBM
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
    have hSolK : IsVolterraSolution hBM
        (convCoeff (kernel p) (driftTiltVec p Mconst))
        (convCoeff (kernel p) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) :=
      RoughLogSVSingularBridge.singularTiltedSolution (p := p) M hH Mconst hQMprob hBM
    have hSolF : IsVolterraSolution hBM
        (convCoeff (fractionalKernel p.α) (driftTiltVec p Mconst))
        (convCoeff (fractionalKernel p.α) (scalarVolVec p))
        (horizon p) (fun _ _ _ => p.σ₀) (sigmaProcess M.σ) :=
      RoughLogSVSingularFubini.isVolterraSolution_fractionalKernel_of_kernel
        (p := p) (M := M) (Mconst := Mconst) (hQMprob := hQMprob) (hBM := hBM) hSolK
    have hα1 : p.α < 1 := by
      unfold ModelParams.α
      linarith [hH]
    have hσ_cont : ∀ j : Unit, Continuous fun q : ℝ≥0 × (Unit → ℝ) =>
        scalarVolVec p q.1 q.2 () j := scalarVolVec_continuous p
    have hBMc : ∀ j : Unit, ∀ ω : M.Ω, Continuous fun t : ℝ≥0 =>
        (fun _ : Unit => constBrownian p M.B M.σ Mconst) j t ω :=
      fun _ ω => continuous_constBrownian_model p M Mconst ω
    obtain ⟨V, hVmeas, hVeq, hStochV⟩ :=
      RoughLogSVSingularConvolution.exists_stochasticConvolutionIdentityVersion
        (hB := hBM) (T := horizon p) (α := p.α) (hBc := hBMc)
        p.α_gt_half hα1 hσ_cont hSolF
    exact RoughLogSVSingularResolventVersion.exists_resolventZ_of_singular_solution_version
      p M Mconst hAM hQMprob hBM hα1 hSolF V hVmeas hVeq hStochV

/-- **Conjecture 4.5 for the concrete model in the singular regime `H < 1/2`.** -/
theorem conjecture_4_5_singular (p : ModelParams) (M : RoughVolterraModel p)
    (hH : p.H < 1 / 2) :
    (∫ ω, M.priceDensity ω ∂M.μ) < 1 :=
  RoughLogSVModel.RoughVolterraModel.conjecture_4_5_model p M (singularBridge p M hH)

/-- **Conjecture 4.5 for the concrete model for all `0 < H ≤ 1/2`.** -/
theorem conjecture_4_5_all (p : ModelParams) (M : RoughVolterraModel p) :
    (∫ ω, M.priceDensity ω ∂M.μ) < 1 := by
  rcases lt_or_eq_of_le p.hH_le with hH | hH
  · exact conjecture_4_5_singular p M hH
  · exact RoughLogSVClassical.conjecture_4_5_classical p hH M

end ModelWrapper

end RoughLogSVSingularFinal
