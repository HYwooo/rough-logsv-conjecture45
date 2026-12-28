import RoughLogSVContinuity.Entropy.Chances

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

lemma side (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hf : PathwiseSquareIntegrable ℱ T f)
    (hr : 0 < r) (hR : 0 < R) (hb : ∀ ω, qv f T ω ≤ R^2)
    (c : ℝ) (hc : c^2 = 1) :
    Safe μ (fun ω => c * localItoMod hW hf T ω ≤ r*R) (Real.exp (-(r^2/2))) := by
  let a := -c*(r/R)
  have hq (ω : Ω) : qv (fun s ω => a * f s ω) T ω ≤ r^2 := by
    change (∫ s, (a * f s ω)^2 ∂timeMeasureT T) ≤ r^2
    simp only [mul_pow,integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (hb ω) (sq_nonneg a)) ?_
    rw [show a = -c*(r/R) by rfl,mul_pow,neg_sq,hc,one_mul,div_pow,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨he,Z,hz,heq⟩ := true_dd hW hw h0 (hf.const_mul a) (ae_of_all _ hq)
  have hi : Integrable (expo hW (hf.const_mul a) T) μ := (hz.integrable T).congr (heq.mono fun _ h => by simpa using h T)
  have hm := mul_meas_ge_le_integral_of_nonneg (f := expo hW (hf.const_mul a) T) (ae_of_all _ fun ω => (Real.exp_pos _).le) hi
    (Real.exp (r^2/2))
  rw [he] at hm
  rw [Safe,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (real_mono_ae ?_) (Real.exp_pos _).le) hm
  filter_upwards [localItoMod_const_mul hW hw a hf (hf.const_mul a)] with ω hh hω
  have hh' := mul_le_mul_of_nonneg_left (le_of_not_ge hω) (div_pos hr hR).le
  rw [show r/R*(r*R) = r^2 by field_simp] at hh'
  change Real.exp _ ≤ Real.exp _
  apply Real.exp_le_exp.mpr
  rw [exponent,hh T le_rfl]
  unfold a at *
  linarith only [hh',hq ω]

lemma tails (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hf : PathwiseSquareIntegrable ℱ T f)
    (hr : 0 < r) (hR : 0 < R) (hb : ∀ ω, qv f T ω ≤ R^2) :
    Safe μ (fun ω => |localItoMod hW hf T ω| ≤ r*R) (2*Real.exp (-(r^2/2))) := by
  rw [two_mul]
  refine ((side hW hw h0 hf hr hR hb 1 (by norm_num)).and
    (side hW hw h0 hf hr hR hb (-1) (by norm_num))).imp ?_
  intro ω h
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

end Entropy
