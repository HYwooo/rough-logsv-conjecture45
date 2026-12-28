/-
Partly adapted from MathFinLib/Probability/Brownian/SDE/VolterraExistence.lean.
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes include inhomogeneous forcing and a bound for different kernels.
-/
import RoughLogSVContinuity.Regular.RGComplete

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

/-- Inhomogeneous version of MathFinLib's convolution contraction.
The final constant is independent of the a priori bound M. -/
lemma convolution_estimate {w : ℝ≥0 → ℝ≥0∞} (hw : Measurable w)
    (hwt : ∀ r, w r ≠ ∞) (hfin : ∫⁻ r in Ioc 0 T, w r ∂timeMeasure ≠ ∞) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ {u : ℝ≥0 → ℝ≥0∞} {M D : ℝ≥0∞},
    M ≠ ∞ → (∀ t, 0 < t → t ≤ T → u t ≤ M) →
    (∀ t ≤ T, u t ≤ D + c * ∫⁻ s in Ioc 0 t, w (t - s) * u s ∂timeMeasure) →
    ∀ t, 0 < t → t ≤ T → u t ≤ R * D := by
  obtain ⟨β,hβ0,hβ⟩ := Volterra.exists_forall_mul_lintegral_exp_le hw hwt hfin hc
  let e : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (β * s))
  have he (t : ℝ≥0) : 1 ≤ e t := ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hβ0 t.2))
  refine ⟨2 * e T,by unfold e; finiteness,?_⟩
  intro u M D hM huM h
  have hb (n : ℕ) : ∀ t, 0 < t → t ≤ T → u t ≤ (2*D + M * 2⁻¹ ^ n) * e t := by
    induction n with
    | zero =>
      intro t ht0 ht
      rw [pow_zero, mul_one]
      exact (huM t ht0 ht).trans (le_add_self.trans (le_mul_of_one_le_right zero_le (he t)))
    | succ n ih =>
      intro t ht0 ht
      let U := 2*D + M * 2⁻¹ ^ n
      have hm : Measurable fun s => w (t - s) * e s :=
        (hw.comp (measurable_const.sub measurable_id)).mul (by unfold e; fun_prop)
      calc
        u t ≤ D + c * ∫⁻ s in Ioc 0 t, w (t - s) * u s ∂timeMeasure := h t ht
        _ ≤ D * e t + c * ∫⁻ s in Ioc 0 t, U * (w (t - s) * e s) ∂timeMeasure :=
          add_le_add (le_mul_of_one_le_right zero_le (he t)) (mul_le_mul' le_rfl
            (setLIntegral_mono' measurableSet_Ioc fun s hs =>
              (mul_le_mul' le_rfl (ih s hs.1 (hs.2.trans ht))).trans_eq (by unfold U; ring)))
        _ = D * e t + U * (c * ∫⁻ s in Ioc 0 t, w (t - s) * e s ∂timeMeasure) := by
          rw [lintegral_const_mul _ hm]
          ring
        _ ≤ D * e t + U * (2⁻¹ * e t) := add_le_add le_rfl (mul_le_mul' le_rfl (hβ t ht))
        _ = _ := by
          have hhalf : (2:ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
          unfold U
          rw [add_mul, mul_mul_mul_comm 2 D, hhalf,one_mul,pow_succ]
          ring
  intro t ht0 ht
  have h1 := ENNReal.Tendsto.const_mul (a := M)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹)
      (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)) (Or.inr hM)
  rw [mul_zero] at h1
  have h2 := ENNReal.Tendsto.mul_const (b := e t)
    ((tendsto_const_nhds (x := 2*D)).add h1) (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero] at h2
  have ht' : e t ≤ e T := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hβ0))
  exact (ge_of_tendsto' h2 fun n => hb n t ht0 ht).trans
    ((mul_le_mul' le_rfl ht').trans_eq (by ring))

def diff (τ : Ω → ℝ≥0) (X Y : Vol Ω) (s : ℝ≥0) (ω : Ω) : State :=
  stopFactor τ (s,ω) • (X s ω - Y s ω)
def loss (μ : Measure Ω) (τ : Ω → ℝ≥0) (X Y : Vol Ω) (s : ℝ≥0) :=
  ∫⁻ ω, ‖diff τ X Y s ω‖ₑ ^ 2 ∂μ

lemma loss_bound {X Y : Vol Ω} {n : ℕ} (hτb : ∀ ω s, 0 < s → s ≤ τ ω → ‖X s ω‖ ≤ n)
    (hm : Euler.Moment μ T Y) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ t, 0 < t → t ≤ T → loss μ τ X Y t ≤ M := by
  obtain ⟨M,hM,hm⟩ := hm
  refine ⟨4*((n:ℝ≥0∞)^2+M),by finiteness,?_⟩
  intro t ht0 ht
  have hy := hm t ht
  simp only [ENNReal.rpow_two] at hy
  calc
    loss μ τ X Y t ≤ ∫⁻ ω, 4 * ((n:ℝ≥0∞)^2+‖Y t ω‖ₑ^2) ∂μ := by
      refine lintegral_mono fun ω => ?_
      simp only [diff,stopFactor_apply]
      split_ifs with h
      · rw [one_smul]
        have he : ‖X t ω‖ₑ ≤ (n:ℝ≥0∞) := by
          rw [← ofReal_norm,← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hτb ω t ht0 h)
        refine (pow_le_pow_left' eNorm_sub_le 2).trans ?_
        exact (Euler.square _ _).trans (mul_le_mul' le_rfl (add_le_add (pow_le_pow_left' he _) le_rfl))
      · simp
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one]
      exact mul_le_mul' le_rfl (add_le_add le_rfl hy)

end RegularSV
