import RoughLogSVContinuity.Entropy.IntegralTest

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

theorem log_iff : LogReal k ↔ Tendsto (fun x => x * curve k x) atTop (𝓝 0) := by
  constructor
  · intro h
    have hl : Tendsto (fun x : ℝ => Real.exp (-(x^2))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))),?_⟩
      exact Eventually.of_forall fun x => Real.exp_pos _
    have he := (Tendsto.sqrt (Tendsto.comp h hl))
    rw [Real.sqrt_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,one_div,Real.log_inv,Real.log_exp,neg_neg,curve,depth]
    rw [mul_comm _ (x^2),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx]
  intro h
  have h1 := Real.tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have he := (h.comp h1).pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at he
  refine he.congr' ?_
  filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (one_pos : (0:ℝ)<1))] with x hx hx1
  have h2 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le (le_of_lt hx1))
  have hi : 0 ≤ ∫ s in Ioc 0 x, k s ^ 2 := integral_nonneg fun s => sq_nonneg _
  simp only [Function.comp_apply,curve,depth,mul_pow,Real.sq_sqrt h2,neg_neg,Real.exp_log hx,
    Real.sq_sqrt hi,one_div,Real.log_inv]
  exact mul_comm _ _

end Entropy
