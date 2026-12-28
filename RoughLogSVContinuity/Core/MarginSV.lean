import RoughLogSVContinuity.Core.GridLaw

/-! The deterministic positive lower bound, uniform in the sample path. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV

theorem cost_continuous (p : Params) (M : ℝ) {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 p.T)) :
    ContinuousOn (fun t => cost p M t (x t)) (Icc 0 p.T) := by
  have hf : ContinuousOn (phi p) (Icc 0 p.T) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  exact ((continuousOn_const.mul hf).mul
      ((continuousOn_const.add (continuousOn_const.mul hx)).add (continuousOn_const.mul (hx.pow 2)))).sub
    ((continuousOn_const.mul (hf.pow 2)).mul (hx.pow 2))

private def mix (p : Params) (M : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  (p.q / 2) * (p.T-t)^2 * (x t)^2 + (p.A_M M * (p.T-t)^2 - p.W₂ t) * x t

private theorem cost_lower (p : Params) (M : ℝ) (x : ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    p.lam * (p.σ₀ * p.W₂ t + mix p M x t) ≤
    cost p M t (x t) - p.lam * (p.W₂ t * (x t - p.σ₀)) := by
  have hl := p.lam_pos
  have he : p.lam * p.ϑ^2 * p.T^2 = p.q := by
    have hv := p.ϑ_pos
    have hp := p.hT_pos
    unfold GeneralKernelParams.lam
    field_simp
  have h1 := mul_le_mul_of_nonneg_left (quartic_le_sq_mul_sq ht.1 ht.2)
    (show 0 ≤ (1/2)*p.lam^2*p.ϑ^2*(x t)^2 by positivity)
  have h2 : 0 ≤ p.lam*(p.T-t)^2*p.c₀ := mul_nonneg (by positivity) p.c₀_nonneg
  unfold cost phi mix
  linear_combination h1 + h2 + (p.lam*(p.T-t)^2*(x t)^2/2) * he

theorem margin (p : Params) :
    ∃ M d : ℝ, 0 < d ∧ ∀ x : ℝ → ℝ, ContinuousOn x (Icc 0 p.T) →
      (∀ t ∈ Icc 0 p.T, 0 ≤ x t) →
      d ≤ (∫ t in Icc 0 p.T, cost p M t (x t)) -
        p.lam * (∫ t in Icc 0 p.T, p.W₂ t * (x t - p.σ₀)) := by
  obtain ⟨δ,M,hδ,hA,hB,htail⟩ := p.exists_general_M_contradiction_margin
  refine ⟨M, p.lam * (p.σ₀ * p.I₀ / 2), ?_, ?_⟩
  · have := p.I₀_pos
    have := p.hσ₀_pos
    have := p.lam_pos
    positivity
  intro x hx hn
  have hs := p.general_split_integral_lower_bound hδ hA hB x hx hn
  rw [intervalIntegral.integral_of_le p.hT_pos.le, ← integral_Icc_eq_integral_Ioc] at hs
  change -p.tail δ ≤ ∫ t in Icc 0 p.T, mix p M x t at hs
  have hw := p.W₂_continuousOn
  have hw' := hw.integrableOn_compact (μ := volume) isCompact_Icc
  have hf : ContinuousOn (phi p) (Icc 0 p.T) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  have hm : ContinuousOn (mix p M x) (Icc 0 p.T) :=
    ((continuousOn_const.mul hf).mul (hx.pow 2)).add (((continuousOn_const.mul hf).sub hw).mul hx)
  have hm' := hm.integrableOn_compact (μ := volume) isCompact_Icc
  have hc := (cost_continuous p M hx).integrableOn_compact (μ := volume) isCompact_Icc
  have hz : IntegrableOn (fun t => p.W₂ t * (x t - p.σ₀)) (Icc 0 p.T) := (hw.mul (hx.sub (continuousOn_const (c := p.σ₀)))).integrableOn_compact
    (μ := volume) isCompact_Icc
  have hi : (∫ t in Icc 0 p.T, p.lam * (p.σ₀ * p.W₂ t + mix p M x t)) ≤
      ∫ t in Icc 0 p.T, (cost p M t (x t) - p.lam * (p.W₂ t * (x t - p.σ₀))) := by
    apply integral_mono_ae (((hw'.const_mul p.σ₀).add hm').const_mul p.lam)
      (hc.sub (hz.const_mul p.lam))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact cost_lower p M x t ht
  rw [integral_const_mul, integral_add (hw'.const_mul _) hm', integral_const_mul,
    integral_sub hc (hz.const_mul _), integral_const_mul] at hi
  apply le_trans _ hi
  apply mul_le_mul_of_nonneg_left _ p.lam_pos.le
  rw [show (∫ t in Icc 0 p.T, p.W₂ t) = p.I₀ by
    rw [GeneralKernelParams.I₀, intervalIntegral.integral_of_le p.hT_pos.le,
      integral_Icc_eq_integral_Ioc]]
  linarith

end DirectSV
