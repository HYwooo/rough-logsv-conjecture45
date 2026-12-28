import RoughLogSVContinuity.Fractional.Variation
import RoughLogSVContinuity.Fractional.Exponential

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

open RoughLogSVAudit (DD Stopped)
variable {p : ModelParams}

def pathExp (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ) (hv : Nice ℱ v) : Proc Ω :=
  fun t ω => Real.exp (-(p.lam * Ito hW (endT p) (nice_test p hv) t ω) -
    (1/2) * p.lam^2 * qv (integrand p v) t ω)

def stoppedExp (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ) (hv : Nice ℱ v)
    (n : ℕ) : Proc Ω :=
  fun t ω => pathExp p hW hv (min t (tau (endT p) v n ω)) ω

theorem novikov (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe p μ v) (n : ℕ) :
    (∫ ω, stoppedExp p hW hv n (endT p) ω ∂μ) = 1 ∧
    ∃ Z : Proc Ω, Martingale Z ℱ μ ∧ ∀ᵐ ω ∂μ, ∀ t, Z t ω = stoppedExp p hW hv n t ω := by
  let T := endT p
  let f := integrand p v
  let τ := tau T v n
  let g := stoppedRate τ p.lam f
  have ht := stop hv T n
  have hf := nice_test p hv
  have hl := nc p.lam hf
  have hg : PathwiseSquareIntegrable ℱ T g := (hl.square T).stopFactor_mul ht
  have hn : ∀ᵐ ω ∂μ, qv g T ω ≤ p.lam^2 * (p.ϑ^2 * (n:ℝ)^2 * p.T^5 / 5) := by
    filter_upwards [stopped_variation p hv hs n] with ω h
    have hle : τ ω ≤ T := exitCap_le _ _ _
    rw [show g = stoppedRate τ p.lam f from rfl,qv_stop,min_eq_right hle]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  obtain ⟨he,Z,hZ,hze⟩ := true_dd hW hw h₀ hg hn
  have heq : ∀ᵐ ω ∂μ, ∀ t, expo hW hg (min t T) ω = stoppedExp p hW hv n t ω := by
    filter_upwards [localItoMod_stop hW hw (hl.square T) hg ht
        (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl),
      localItoMod_const_mul hW hw p.lam (hf.square T) (hl.square T)] with ω h1 h2 t
    have hle : τ ω ≤ T := exitCap_le _ _ _
    change Real.exp (-localItoMod hW hg (min t T) ω -
      (2:ℝ)⁻¹ * qv (stoppedRate τ p.lam f) (min t T) ω) = _
    rw [h1 _ (min_le_right t T),qv_stop,h2 _ ((min_le_left _ _).trans (min_le_right t T))]
    simp only [T,τ,stoppedExp,pathExp,Ito,min_assoc,min_eq_right (show tau (endT p) v n ω ≤
      endT p from hle), f]
    congr 1
    ring
  refine ⟨?_,Z,hZ,?_⟩
  · refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [heq] with ω h
    simpa only [min_self] using (h T).symm
  · filter_upwards [heq,hze] with ω h₁ h₂ t
    exact (h₂ t).trans (h₁ t)

theorem before_fatou (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe p μ v) :
    Stopped μ (DD p.T p.lam p.ϑ (asReal v) (terminal p hW hv)) 1 := by
  refine ⟨fun n => stoppedExp p hW hv n (endT p),fun n => ?_,?_⟩
  · obtain ⟨h,Z,hm,hZ⟩ := novikov p hW hw h₀ hv hs n
    exact ⟨(hm.integrable _).congr (hZ.mono fun _ hz => hz _),
      ae_of_all _ fun _ => (Real.exp_pos _).le,h.le⟩
  · filter_upwards with ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [exhaust (endT p) v ω (hv.cont ω)] with n hn
    rw [stoppedExp,hn,min_self,pathExp,qv_formula,DD,terminal]
    ring_nf

theorem eq15 (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe p μ v) :
    Integrable (DD p.T p.lam p.ϑ (asReal v) (terminal p hW hv)) μ ∧
      (∫ ω, DD p.T p.lam p.ϑ (asReal v) (terminal p hW hv) ω ∂μ) ≤ 1 :=
  (before_fatou p hW hw h₀ hv hs).bound zero_le_one

end Paper
