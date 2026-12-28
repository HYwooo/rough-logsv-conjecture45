import RoughLogSVContinuity.Core.DirectTheorem
import RoughLogSVContinuity.Core.FractionalKernel

/-! The singular fractional kernel, including the ordinary diffusion H = 1/2. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 RoughLogSVAudit
open scoped Topology
noncomputable section
namespace DirectSV

def fractional (p : ModelParams) : Params where
  σ₀ := p.σ₀
  κ₁ := p.κ₁
  κ₂ := p.κ₂
  θ := p.θ
  β := p.β
  ε := p.ε
  T := p.T
  L := RL p
  K := K p
  hσ₀_pos := p.hσ₀_pos
  hκ₁_nonneg := p.hκ₁_nonneg
  hκ₂_nonneg := p.hκ₂_nonneg
  hθ_nonneg := p.hθ_nonneg
  hβ_gt_κ₂ := p.hβ_gt_κ₂
  hT_pos := p.hT_pos
  hL_fin := RL_finite p
  hK_memLp := by
    have hm : Measurable (K p) := by unfold K; fun_prop
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (K_square_integrable p)
  hKL_ae := (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => resolvent_identity p ht.1

theorem K_measurable (p : ModelParams) : Measurable (K p) := by
  unfold K
  fun_prop

theorem fractional_resolves (p : ModelParams) : Resolves p.T (K p) (RL p) := by
  refine ⟨p.hT_pos, ?_, RL_finite p, ?_⟩
  · have h := (integrable_const (μ := volume.restrict (Icc 0 p.T)) (1 : ℝ)).add
      (K_square_integrable p).integrable
    apply h.mono' (K_measurable p).aestronglyMeasurable
    filter_upwards with t
    simp only [Real.norm_eq_abs, Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (K p t + 1)], by nlinarith [sq_nonneg (K p t - 1)]⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact resolvent_identity p ht.1

theorem strict_fractional {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (p : ModelParams) (B : Drivers Q) {σ : Ω → ℝ → ℝ} {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    (h : Solution (fractional p) B σ S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ :=
  strict_general (p := fractional p) (fractional_resolves p) B h₀ h

end DirectSV
