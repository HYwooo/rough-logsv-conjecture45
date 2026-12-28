import RoughLogSVContinuity.Resolvent.EndpointTail
import RoughLogSVContinuity.Resolvent.GeneralBalance
import RoughLogSVContinuity.Fractional.Fatou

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
variable {δ M u : ℝ}

def rhs4 (p : G) (M : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  p.q / 2 * (p.T-t)^2 * (x t)^2 + (p.A_M M * (p.T-t)^2 - p.W₂ t) * x t

def log4 (p : G) (x : ℝ → ℝ) (m : ℝ) :=
  -(p.lam*m) - (1/2)*p.lam^2*p.ϑ^2 * (∫ u in (0:ℝ)..p.T, (p.T-u)^4 * (x u)^2)

lemma eq32 (p : G) (M : ℝ) (x : ℝ → ℝ) (m : ℝ)
    (h : Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ x m) :
    p.lam * (p.σ₀ * p.I₀ + p.c₀*p.T^3/3 + (∫ u in (0:ℝ)..p.T, rhs4 p M x u)) ≤ log4 p x m := by
  have hw := p.W₂_continuousOn
  have he := h.balance p.hT_pos hw
  unfold GeneralKernelParams.I₀
  have hqv := p.quadratic_variation_domination_general x h.1
  have hd : ContinuousOn (fun u => p.T-u) (Icc 0 p.T) := continuousOn_const.sub continuousOn_id
  have hi : IntervalIntegrable (fun u => p.q/2 * ((p.T-u)^2 * (x u)^2)) volume 0 p.T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.hT_pos.le]
    exact continuousOn_const.mul ((hd.pow 2).mul (h.1.pow 2))
  have hj : IntervalIntegrable (rhs4 p M x) volume 0 p.T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.hT_pos.le]
    exact ((continuousOn_const.mul (hd.pow 2)).mul (h.1.pow 2)).add
      (((continuousOn_const.mul (hd.pow 2)).sub hw).mul h.1)
  have hr : (∫ u in (0:ℝ)..p.T, p.q * (p.T-u)^2 * x u ^ 2 +
      (p.A_M M * (p.T-u)^2 - p.W₂ u)*x u) =
      p.q/2 * (∫ u in (0:ℝ)..p.T, (p.T-u)^2 * x u ^ 2) +
      ∫ u in (0:ℝ)..p.T, rhs4 p M x u := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hi hj]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold rhs4
    ring
  rw [hr] at he
  unfold log4
  linarith only [hqv, congrArg (fun y => p.lam*y) he]

/-- The displayed quotient is used only strictly before the terminal time. -/
theorem eq33 (g : G) (hu : u < g.T) (x : ℝ) :
    -(g.W₂ u ^ 2 / (2*g.q*(g.T-u)^2)) ≤ g.q/2*(g.T-u)^2*x^2 - g.W₂ u*x := by
  have ht := sub_pos.mpr hu
  have hq := g.q_pos
  field_simp
  nlinarith only [sq_nonneg (g.q*(g.T-u)^2*x-g.W₂ u)]

theorem terminal_value (g : G) (M : ℝ) (x : ℝ → ℝ) :
    g.W₂ g.T = 0 ∧ 2*g.q*(g.T-g.T)^2 = 0 ∧ loss g g.T = 0 ∧ rhs4 g M x g.T = 0 := by
  simp [W_end g,loss,rhs4]

theorem endpoint_irrelevant (g : G) (hd : δ ∈ Ioo 0 g.T) (f : ℝ → ℝ)
    (hf : ∀ s ∈ Ico (g.T-δ) g.T, f s = loss g s) :
    (∫ s in (g.T-δ)..g.T, f s) = g.tail δ := by
  unfold GeneralKernelParams.tail
  rw [intervalIntegral.integral_of_le (sub_le_self _ hd.1.le),
      intervalIntegral.integral_of_le (sub_le_self _ hd.1.le),
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico hf

lemma split_bound (g : G) (hd : δ ∈ Ioo 0 g.T) (hA : max 1 (Bsup g δ) ≤ g.A_M M)
    (x : ℝ → ℝ) (hc : ContinuousOn x (Icc 0 g.T)) (hn : ∀ u ∈ Icc 0 g.T, 0 ≤ x u) :
    -g.tail δ ≤ ∫ u in (0:ℝ)..g.T, rhs4 g M x u := by
  have hl := sub_nonneg.mpr hd.2.le
  have hr := sub_le_self g.T hd.1.le
  have hp := (le_max_left _ _).trans hA
  have hb := (le_max_right _ _).trans hA
  have hf : ContinuousOn (rhs4 g M x) (Icc 0 g.T) := by
    have h : ContinuousOn (fun u => g.T-u) (Icc 0 g.T) := continuousOn_const.sub continuousOn_id
    exact ((continuousOn_const.mul (h.pow 2)).mul (hc.pow 2)).add
      (((continuousOn_const.mul (h.pow 2)).sub g.W₂_continuousOn).mul hc)
  have h₁ : IntervalIntegrable (rhs4 g M x) volume 0 (g.T-δ) :=
    (hf.mono (by rw [uIcc_of_le hl]; exact Icc_subset_Icc_right hr)).intervalIntegrable
  have h₂ : IntervalIntegrable (rhs4 g M x) volume (g.T-δ) g.T :=
    (hf.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Icc_left hl)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hl ?_) ?_
  · intro s hs
    have hq := g.q_pos
    have hu : 0 < g.T-s := by linarith [hd.1,hs.2]
    have hco := (div_le_iff₀ (sq_pos_of_pos hu)).mp (((eq26 g hd).2.2.2 s hs).trans hb)
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hco)
      (hn s ⟨hs.1,hs.2.trans hr⟩))
  · unfold GeneralKernelParams.tail
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hr (g.integrable_tail hd).neg h₂ ?_
    intro s hs
    rcases hs.2.eq_or_lt with rfl|hlt
    · change -loss g g.T ≤ rhs4 g M x g.T
      rw [(terminal_value g M x).2.2.1,(terminal_value g M x).2.2.2,neg_zero]
    have hdrop := mul_nonneg (mul_nonneg (zero_le_one.trans hp) (sq_nonneg (g.T-s)))
      (hn s ⟨hl.trans hs.1,hs.2⟩)
    unfold rhs4
    linarith only [eq33 g hlt (x s),hdrop]

end General
