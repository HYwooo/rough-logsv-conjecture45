import RoughLogSVContinuity.Fractional.Fatou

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

open RoughLogSVAudit (Tested DD weight_continuous)

def rhs (p : ModelParams) (M : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  p.q / 2 * (p.T-t)^2 * (x t)^2 + (p.A_M M * (p.T-t)^2 - p.W₂ t) * x t

def logDD (p : ModelParams) (x : ℝ → ℝ) (m : ℝ) :=
  -(p.lam*m) - (1/2)*p.lam^2*p.ϑ^2 * (∫ u in (0:ℝ)..p.T, (p.T-u)^4 * (x u)^2)

lemma eq17 (p : ModelParams) (M : ℝ) (x : ℝ → ℝ) (m : ℝ)
    (h : Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ x m) :
    p.lam * (p.leadingTerm + p.c₀*p.T^3/3 + (∫ u in (0:ℝ)..p.T, rhs p M x u)) ≤ logDD p x m := by
  have hw := weight_continuous p
  have he := h.balance p.hT_pos hw
  rw [constant_test_weight_integral_eq] at he
  have hqv := quadratic_variation_domination p x h.1
  have hd : ContinuousOn (fun u => p.T-u) (Icc 0 p.T) := continuousOn_const.sub continuousOn_id
  have hi : IntervalIntegrable (fun u => p.q/2 * ((p.T-u)^2 * (x u)^2)) volume 0 p.T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.hT_pos.le]
    exact continuousOn_const.mul ((hd.pow 2).mul (h.1.pow 2))
  have hj : IntervalIntegrable (rhs p M x) volume 0 p.T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.hT_pos.le]
    exact ((continuousOn_const.mul (hd.pow 2)).mul (h.1.pow 2)).add
      (((continuousOn_const.mul (hd.pow 2)).sub hw).mul h.1)
  have hr : (∫ u in (0:ℝ)..p.T, p.q * (p.T-u)^2 * x u ^ 2 +
      (p.A_M M * (p.T-u)^2 - p.W₂ u)*x u) =
      p.q/2 * (∫ u in (0:ℝ)..p.T, (p.T-u)^2 * x u ^ 2) +
      ∫ u in (0:ℝ)..p.T, rhs p M x u := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hi hj]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold rhs
    ring
  rw [hr] at he
  unfold logDD
  linarith only [hqv, congrArg (fun y => p.lam*y) he]

lemma eq22 (p : ModelParams) (M : ℝ) (hA : 0 < p.A_M M) (hd : p.δ_M M ≤ p.T)
    (x : ℝ → ℝ) (m : ℝ) (h : Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ x m) :
    p.lam * (p.leadingTerm - p.tailTerm M) ≤ logDD p x m := by
  have hl : -p.tailTerm M ≤ ∫ u in (0:ℝ)..p.T, rhs p M x u := by
    refine (split_integral_lower_bound p hA hd x h.1 h.2.1).trans_eq ?_
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le p.hT_pos.le] at hu
    rw [rhs,resolvent_test_weight_eq p hu.2]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ p.lam_pos.le) (eq17 p M x m h)
  linarith only [hl,mul_nonneg p.c₀_nonneg (pow_nonneg p.hT_pos.le 3)]

lemma eq23 (p : ModelParams) (M : ℝ) (hA : 0 < p.A_M M) (hd : p.δ_M M ≤ p.T)
    (x : ℝ → ℝ) (m : ℝ) (h : Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ x m)
    (hH : p.H = 1 / 2) :
    p.lam * (p.σ₀*p.T^2 - 4/(p.q*p.A_M M)) ≤ logDD p x m := by
  rw [← classical_endpoint_specialization p hH hA]
  exact eq22 p M hA hd x m h

lemma large_M (p : ModelParams) :
    Tendsto p.δ_M atTop (𝓝 0) ∧ Tendsto p.tailTerm atTop (𝓝 0) ∧
    ∀ᶠ M in atTop, 0 < M ∧ 0 < p.A_M M ∧ p.δ_M M ≤ p.T ∧ p.tailTerm M < p.leadingTerm := by
  have hA : Tendsto p.A_M atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop p.ϑ_pos)
  have hB : Tendsto (fun x => (2:ℝ)/(p.A_M x * Real.Gamma (3-p.α))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hA.atTop_mul_const p.Gamma_three_sub_α_pos)
  have hi := one_div_pos.mpr p.α_pos
  have hδ : Tendsto p.δ_M atTop (𝓝 0) := by
    unfold ModelParams.δ_M
    simpa only [Real.zero_rpow hi.ne'] using hB.rpow_const (p := 1/p.α) (Or.inr hi.le)
  have hp : 0 < 2-2*p.H := by linarith [p.two_sub_twoH_ge_one]
  have ht : Tendsto p.tailTerm atTop (𝓝 0) := by
    unfold ModelParams.tailTerm
    simpa only [Real.zero_rpow hp.ne',zero_div] using
      (hδ.rpow_const (p := 2-2*p.H) (Or.inr hp.le)).div_const
        (p.q * (1-p.H) * Real.Gamma (3-p.α)^2)
  refine ⟨hδ,ht,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hA.eventually (eventually_gt_atTop 0),
    hδ.eventually (gt_mem_nhds p.hT_pos),ht.eventually (gt_mem_nhds p.leadingTerm_pos)]
    with M h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,le_of_lt h₃,h₄⟩

lemma eq24 (p : ModelParams) (M : ℝ) (hA : 0 < p.A_M M) (hd : p.δ_M M ≤ p.T)
    (hmargin : p.tailTerm M < p.leadingTerm) (x : Ω → ℝ → ℝ) (m : Ω → ℝ)
    (h : ∀ᵐ ω ∂μ, Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ (x ω) (m ω))
    (he : Integrable (DD p.T p.lam p.ϑ x m) μ ∧
        (∫ ω, DD p.T p.lam p.ϑ x m ω ∂μ) ≤ 1) : False := by
  let ε := p.lam * (p.leadingTerm - p.tailTerm M)
  have h₁ : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr (mul_pos p.lam_pos (sub_pos.mpr hmargin))
  have h₂ : (fun _ => Real.exp ε) ≤ᵐ[μ] DD p.T p.lam p.ϑ x m :=
    h.mono fun _ hω => Real.exp_le_exp.mpr (eq22 p M hA hd _ _ hω)
  have h₃ := integral_mono_ae (integrable_const _) he.1 h₂
  rw [integral_const,probReal_univ,one_smul] at h₃
  exact h₁.not_ge (h₃.trans he.2)

end Paper
