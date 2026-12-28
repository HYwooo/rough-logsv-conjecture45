import RoughLogSVContinuity.Resolvent.GeneralSplit

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

open RoughLogSVAudit (Tested DD)
variable {δ M : ℝ}

theorem I_pos (g : G) : 0 < g.I₀ := (leading_mass g).1.trans_le (leading_mass g).2

/-- The order matters. Fix the layer first and then make the tilt large. -/
theorem select_layer (g : G) :
    ∃ δ ∈ Ioo 0 g.T, g.tail δ ≤ 1/2*g.σ₀*g.I₀ ∧
      ∀ᶠ M in atTop, 0 < M ∧ max 1 (Bsup g δ) ≤ g.A_M M := by
  have hσ := g.hσ₀_pos
  have hi := I_pos g
  have hp : 0 < 1/2*g.σ₀*g.I₀ := by positivity
  have hl : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 g.T := Ioo_mem_nhdsGT g.hT_pos
  obtain ⟨δ,hd,ht⟩ := (hl.and ((eq27 g).2.2.eventually (gt_mem_nhds hp))).exists
  have hA : Tendsto g.A_M atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop g.ϑ_pos)
  exact ⟨δ,hd,le_of_lt ht,(eventually_gt_atTop 0).and
    (hA.eventually (eventually_ge_atTop (max 1 (Bsup g δ))))⟩

def eps₀ (g : G) := 1/2 * g.lam * g.σ₀ * g.I₀

theorem eq34 (g : G) (hd : δ ∈ Ioo 0 g.T) (ht : g.tail δ ≤ 1/2*g.σ₀*g.I₀)
    (hA : max 1 (Bsup g δ) ≤ g.A_M M)
    (x : ℝ → ℝ) (m : ℝ) (h : Tested g.T g.σ₀ g.c₀ (g.A_M M) g.q g.W₂ x m) :
    0 < eps₀ g ∧ eps₀ g ≤ g.lam * (g.σ₀*g.I₀-g.tail δ) ∧
    g.lam * (g.σ₀*g.I₀-g.tail δ) ≤ log4 g x m := by
  have h₁ := g.lam_pos
  have h₂ := g.hσ₀_pos
  have h₃ := I_pos g
  refine ⟨by unfold eps₀; positivity,?_,?_⟩
  · unfold eps₀
    linarith only [mul_le_mul_of_nonneg_left ht h₁.le]
  · have hl := split_bound g hd hA x h.1 h.2.1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h₁.le) (eq32 g M x m h)
    linarith only [hl,mul_nonneg g.c₀_nonneg (pow_nonneg g.hT_pos.le 3)]

theorem exponential_lower (g : G) (hd : δ ∈ Ioo 0 g.T) (ht : g.tail δ ≤ 1/2*g.σ₀*g.I₀)
    (hA : max 1 (Bsup g δ) ≤ g.A_M M)
    (x : Ω → ℝ → ℝ) (m : Ω → ℝ)
    (h : ∀ᵐ ω ∂μ, Tested g.T g.σ₀ g.c₀ (g.A_M M) g.q g.W₂ (x ω) (m ω))
    (he : Integrable (DD g.T g.lam g.ϑ x m) μ) :
    1 < Real.exp (eps₀ g) ∧ Real.exp (eps₀ g) ≤ ∫ ω, DD g.T g.lam g.ϑ x m ω ∂μ := by
  have hl : (fun _ => Real.exp (eps₀ g)) ≤ᵐ[μ] DD g.T g.lam g.ϑ x m := by
    filter_upwards [h] with ω hω
    obtain ⟨_,h₁,h₂⟩ := eq34 g hd ht hA _ _ hω
    exact Real.exp_le_exp.mpr (h₁.trans h₂)
  have h' := integral_mono_ae (integrable_const _) he hl
  rw [integral_const,probReal_univ,one_smul] at h'
  obtain ⟨ω,hω⟩ := h.exists
  exact ⟨Real.one_lt_exp_iff.mpr (eq34 g hd ht hA _ _ hω).1,h'⟩

theorem impossible_tilt (g : G) (hd : δ ∈ Ioo 0 g.T) (ht : g.tail δ ≤ 1/2*g.σ₀*g.I₀)
    (hA : max 1 (Bsup g δ) ≤ g.A_M M)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hv : Nice ℱ v) (hs : Safe (par g) μ v)
    (he : afterTilt g M hW hv) : False := by
  have hup := eq15 (par g) hW hw h₀ hv hs
  have hlo := exponential_lower g hd ht hA _ _ (tested_general g M hW hw h₀ hv hs he) hup.1
  exact hlo.1.not_ge (hlo.2.trans hup.2)

end General
