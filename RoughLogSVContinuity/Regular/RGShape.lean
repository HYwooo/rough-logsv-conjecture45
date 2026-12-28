import RoughLogSVContinuity.Regular.RGModel

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
open Paper Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

/-- Symmetrizing the two Laplace integrals gives the required
four-point inequality without differentiation of the mixing measure. -/
lemma exp_pair (x y a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    expK x (a+b) * expK y (a+c) + expK x (a+c) * expK y (a+b) ≤
    expK x a * expK y (a+b+c) + expK x (a+b+c) * expK y a := by
  have h (u v r : ℝ) (hu : u ≤ v) (hr : 0 ≤ r) : expK v r ≤ expK u r :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) hr)
  have h0 : 0 ≤ (expK x b - expK y b)*(expK x c - expK y c) := by
    rcases le_total x y with hxy | hxy
    · exact mul_nonneg (sub_nonneg.mpr (h _ _ _ hxy hb)) (sub_nonneg.mpr (h _ _ _ hxy hc))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h _ _ _ hxy hb))
        (sub_nonpos.mpr (h _ _ _ hxy hc))
  have add (r t u : ℝ) : expK r (t+u) = expK r t * expK r u := by
    unfold expK; rw [mul_add, Real.exp_add]
  simp only [add]
  linarith only [mul_nonneg (mul_nonneg (expK_pos x a).le (expK_pos y a).le) h0]

lemma mix_pair {M : Measure ℝ} (hM : Rates M) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    mix M (a+b) * mix M (a+c) ≤ mix M a * mix M (a+b+c) := by
  have h1 := hM.int _ ha
  have h2 := hM.int (a+b) (by linarith)
  have h3 := hM.int (a+c) (by linarith)
  have h4 := hM.int (a+b+c) (by linarith)
  have step (y : ℝ) : mix M (a+b) * expK y (a+c) + mix M (a+c) * expK y (a+b) ≤
      mix M a * expK y (a+b+c) + mix M (a+b+c) * expK y a := by
    have hl := h2.mul_const (expK y (a+c))
    have hr := h3.mul_const (expK y (a+b))
    have hl' := h1.mul_const (expK y (a+b+c))
    have hr' := h4.mul_const (expK y a)
    have h := integral_mono (hl.add hr) (hl'.add hr') (fun x => exp_pair x y a b c hb hc)
    simp only [Pi.add_apply,integral_add hl hr,integral_add hl' hr',integral_mul_const] at h
    exact h
  have hl := h3.const_mul (mix M (a+b))
  have hr := h2.const_mul (mix M (a+c))
  have hl' := h4.const_mul (mix M a)
  have hr' := h1.const_mul (mix M (a+b+c))
  have h := integral_mono (hl.add hr) (hl'.add hr') step
  simp only [Pi.add_apply,integral_add hl hr,integral_add hl' hr',integral_const_mul] at h
  unfold mix at *
  linarith only [h]

/-- Fix the value at the one irrelevant point r = 0. -/
def onAxis (K : ℝ → ℝ) (r : ℝ≥0) := if r = 0 then (0:ℝ) else K r
theorem onAxis_pos (K : ℝ → ℝ) {r : ℝ≥0} (hr : 0 < r) : onAxis K r = K r :=
  ite_eq_right hr.ne'

theorem cm_shape {K : ℝ → ℝ} {H : ℝ} (hc : CM K) (hn : Nonzero K)
    (hg : Growth (onAxis K) H) : Shape (onAxis K) H := by
  obtain ⟨M,hnM,_,hM,he⟩ := eq39 hc hn
  have hm {r : ℝ≥0} (hr : 0 < r) : onAxis K r = mix M r :=
    (onAxis_pos _ hr).trans (he _ (NNReal.coe_pos.mpr hr))
  have hp {r : ℝ≥0} (hr : 0 < r) : 0 < onAxis K r := by
    rw [hm hr]; exact hM.mix_pos hnM (NNReal.coe_pos.mpr hr)
  refine ⟨ite_eq_left rfl,?_,hp,?_,?_,?_,hg⟩
  · intro r
    rcases (zero_le (a := r)).eq_or_lt with e|e
    · simp [onAxis,← e]
    · exact (hp e).le
  · intro r hr
    refine ((hc r (NNReal.coe_pos.mpr hr)).1.continuousAt.comp
      NNReal.continuous_coe.continuousAt).congr ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    exact (onAxis_pos K hs).symm
  · intro x hx y hy h
    rw [hm hx,hm hy]
    exact integral_mono_ae (hM.int _ (NNReal.coe_pos.mpr hy)) (hM.int _ (NNReal.coe_pos.mpr hx))
      (hM.supp.mono fun _ ha => expK_anti ha (NNReal.coe_le_coe.mpr h))
  · intro u v y z huv hvy hyz
    have h1 := tsub_pos_of_lt hvy
    have h2 := tsub_pos_of_lt (huv.trans_lt hvy)
    rw [div_le_div_iff₀ (hp h1) (hp h2),hm h1,hm h2,
      hm (tsub_pos_of_lt (hvy.trans_le hyz)),hm (tsub_pos_of_lt ((huv.trans_lt hvy).trans_le hyz))]
    have ht := mix_pair hM (NNReal.coe_pos.mpr h1)
      (NNReal.coe_nonneg (z-y)) (NNReal.coe_nonneg (v-u))
    rw [← NNReal.coe_add, ← NNReal.coe_add, ← NNReal.coe_add,
      show y-v+(z-y) = z-v by rw [add_comm,tsub_add_tsub_cancel hyz hvy.le],
      tsub_add_tsub_cancel hvy.le huv,tsub_add_tsub_cancel (hvy.le.trans hyz) huv,
      mul_comm (mix M ↑(y-v))] at ht
    exact ht

end RegularSV
