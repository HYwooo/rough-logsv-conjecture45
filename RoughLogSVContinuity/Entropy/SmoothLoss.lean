import RoughLogSVContinuity.Entropy.NoExit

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

lemma smooth_limit (hk : LocSq k) (hc : CM k) (hn : Nonzero k) (T : ℝ≥0) :
    Tendsto (fun m => RegularSV.residual (onAxis k) (onAxis (smooth k m)) T) atTop (𝓝 0) := by
  let f := fun m (r : ℝ≥0) => ‖onAxis k r - onAxis (smooth k m) r‖ₑ^2
  have hm (m : ℕ) : Measurable (onAxis (smooth k m)) :=
    ((shape_smooth hc hn m).ok (by norm_num) le_rfl).measurable
  have hf (m : ℕ) : Measurable (f m) := ((axis_meas hc).sub (hm m)).eNorm.pow_const _
  have hh := tendsto_lintegral_of_dominated_convergence (μ := timeMeasureT T)
    (f := fun _ => 0) (fun r => ‖onAxis k r‖ₑ^2) hf
  simp only [lintegral_zero] at hh
  refine hh ?_ (ws_fin hk T) ?_
  · intro m
    filter_upwards with r
    have hs := (shape_smooth hc hn m).nonneg r
    unfold f
    have hl := eNorm_le_iff_norm_le.mp (axis_le hc hn m r)
    rw [Real.norm_of_nonneg hs] at hl
    refine pow_le_pow_left' (eNorm_le_iff_norm_le.mpr ?_) _
    rw [Real.norm_eq_abs,abs_le]
    have h0 : 0 ≤ onAxis k r := by
      rcases (zero_le (a := r)).eq_or_lt with e|e
      · simp [onAxis,← e]
      · rw [onAxis_pos _ e];exact ((cm_order hc hn).1 _ (NNReal.coe_pos.mpr e)).le
    rw [Real.norm_of_nonneg h0] at hl ⊢
    constructor <;> linarith
  · filter_upwards [ae_open T] with r hs
    have h1 := (hc _ (NNReal.coe_pos.mpr hs.1)).1.continuousAt.tendsto
    have h2 := off_lim.const_add (r:ℝ)
    rw [add_zero] at h2
    have h3 := (ENNReal.continuous_rpow_const (y := (2:ℝ))).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := k r)).sub (h1.comp h2)).eNorm
    simpa only [ENNReal.rpow_two,f,onAxis_pos _ hs.1,smooth,sub_self,eNorm_zero,zero_pow,
      Function.comp_def,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using h3

def sep (k : ℝ → ℝ) (T : ℝ≥0) (m i : ℕ) :=
  RegularSV.residual (onAxis (smooth k m)) (onAxis (smooth k i)) T

lemma sep_bound (a : Kernel k) (T : ℝ≥0) (m i : ℕ) :
    sep k T m i ≤
    4 * (RegularSV.residual (onAxis k) (onAxis (smooth k m)) T +
          RegularSV.residual (onAxis k) (onAxis (smooth k i)) T) := by
  have hm := axis_meas (sm_cm a.cm m)
  have hi := axis_meas (sm_cm a.cm i)
  have hk := axis_meas a.cm
  unfold RegularSV.residual
  rw [← lintegral_add_left (f := fun r => ‖onAxis k r-onAxis (smooth k m) r‖ₑ^2) ((hk.sub hm).eNorm.pow_const 2),← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun r => le_trans (pow_le_pow_left' ?_ 2) (RegularSV.Euler.square _ _)
  rw [eNorm_sub_rev (onAxis k r) (onAxis (smooth k m) r)]
  exact le_trans (le_of_eq (congrArg (fun x : ℝ => ‖x‖ₑ)
    (sub_add_sub_cancel (onAxis (smooth k m) r) (onAxis k r) (onAxis (smooth k i) r)).symm)) (eNorm_add_le _ _)

lemma sep_small (a : Kernel k) (T : ℝ≥0) {D r : ℝ≥0∞} (hD : D ≠ ∞) (hr : 0 < r) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i ≥ N, D * sep k T m i ≤ r := by
  have hl := smooth_limit a.sq a.cm a.ne T
  have h1 := ENNReal.Tendsto.const_mul (a := D) (ENNReal.Tendsto.const_mul (a := 4)
    (hl.add hl) (Or.inr (by norm_num))) (Or.inr hD)
  simp only [add_zero,mul_zero] at h1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.eventually_lt_const hr)
  refine ⟨N,fun m hm i hi => (mul_le_mul' le_rfl (sep_bound a T m i)).trans ?_⟩
  rcases le_total (RegularSV.residual (onAxis k) (onAxis (smooth k m)) T)
      (RegularSV.residual (onAxis k) (onAxis (smooth k i)) T) with h|h
  · exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add h le_rfl))).trans (hN i hi).le
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl h))).trans (hN m hm).le

end Entropy
