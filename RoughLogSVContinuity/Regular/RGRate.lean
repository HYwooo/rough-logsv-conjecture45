import RoughLogSVContinuity.Regular.RGPointError

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
open scoped BigOperators
namespace Euler
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {d : ℝ → ℝ}
  {X : Vol Ω} {n : ℕ} {t : ℝ≥0}

def e (β : ℝ) (r : ℝ≥0) := ENNReal.ofReal (Real.exp (β * r))

lemma split_bound {L : ℝ≥0} {C M K U : ℝ≥0∞} {β : ℝ} (ht : t ≤ T) (hb : 0 ≤ β)
    (hk : ∫⁻ s in Ioc 0 T, shift p (mesh T n) s ∂timeMeasure ≤ K * rate p T n)
    (he : C * 36 * ((L:ℝ≥0∞)^2 * 4) *
      (∫⁻ s in Ioc 0 t, w p (t-s) * e β s ∂timeMeasure) ≤ 2⁻¹ * e β t) :
    C * (∫⁻ s in Ioc 0 t, 36 * (shift p (mesh T n) (t-s) * M +
      (w p (t-s) * L^2 * 4) * (M * rate p T n + U * e β s)) ∂timeMeasure) ≤
    (C * 36 * (K*M + ((L:ℝ≥0∞)^2*4) * M * (∫⁻ s in Ioc 0 T, w p s ∂timeMeasure))) *
      rate p T n * e β t + U * (2⁻¹ * e β t) := by
  let A := (L:ℝ≥0∞)^2*4
  let J := fun s : ℝ≥0 => shift p (mesh T n) (t-s)
  let W := fun s : ℝ≥0 => w p (t-s)
  have hJ : Measurable J := (sh_meas _ _).comp (by fun_prop)
  have hW : Measurable W := (w_meas p).comp (by fun_prop)
  have hE : Measurable (fun s => W s * e β s) := by unfold e; fun_prop
  have h1 : ∫⁻ s in Ioc 0 t, J s ∂timeMeasure ≤ K * rate p T n :=
    (flipped t (sh_meas _ _)).le.trans ((lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans hk)
  have h2 : ∫⁻ s in Ioc 0 t, W s ∂timeMeasure ≤ ∫⁻ s in Ioc 0 T, w p s ∂timeMeasure :=
    (flipped t (w_meas _)).le.trans (lintegral_mono_set (Ioc_subset_Ioc_right ht))
  have h3 : 1 ≤ e β t := ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hb t.2))
  have eq (s : ℝ≥0) : 36 * (shift p (mesh T n) (t-s) * M +
      (w p (t-s) * L^2 * 4) * (M * rate p T n + U * e β s)) =
      (36*M)*J s + (36*A*M*rate p T n)*W s + (36*A*U)*(W s * e β s) := by
    unfold J W A; ring
  simp_rw [eq]
  rw [lintegral_add_right _ (show Measurable fun s => (36*A*U)*(W s * e β s) from
        measurable_const.mul hE),
    lintegral_add_left (show Measurable fun s => (36*M)*J s from measurable_const.mul hJ),
    lintegral_const_mul _ hJ,lintegral_const_mul _ hW,lintegral_const_mul _ hE,mul_add C]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h1)
      (mul_le_mul' le_rfl h2))).trans ((le_mul_of_one_le_right zero_le h3).trans_eq ?_)
    unfold A; ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl U) he)
    unfold A W; ring

set_option maxHeartbeats 800000 in
theorem loss_rate (hw : ∀ j ω, Continuous fun t => B j t ω) (hT : 0 < T)
    (hd : Continuous d) (hL : Good p d) (hx : Law p d hB T X) (hm : Moment μ T X) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ n : ℕ, loss μ p d X B T n (n+1) ≤ D * rate p T n := by
  obtain ⟨M₀,hM₀,hb₀⟩ := hm
  obtain ⟨M,hM,hm,hi⟩ := solution_regularity (x := fun _ => p.σ₀)
    hw (kernel_ok p) hL hx hM₀ hb₀
  obtain ⟨L,hLip⟩ := hL.exists_lipschitzWith T
  obtain ⟨C,hC,hc⟩ := loss_bound hw hT hd hx
  obtain ⟨K,hk⟩ := (kernel_ok p).bound T
  let W := ∫⁻ s in Ioc 0 T, w p s ∂timeMeasure
  have hW : W ≠ ∞ := (kernel_ok p).lintegral_sq_ne_top T
  let A := C * 36 * ((L:ℝ≥0∞)^2 * 4)
  have hA : A ≠ ∞ := by unfold A; finiteness
  obtain ⟨β,hβ,he⟩ := Volterra.exists_forall_mul_lintegral_exp_le (w_meas p)
    (fun r => by unfold w; finiteness) hW hA
  let D := C * 36 * (K*M + ((L:ℝ≥0∞)^2*4) * M * W)
  have hD : D ≠ ∞ := by unfold D; finiteness
  refine ⟨2 * D * e β T,by unfold e; finiteness,fun n => ?_⟩
  let U := 2 * D * rate p T n
  have ind (k : ℕ) (h : k ≤ n+1) : loss μ p d X B T n k ≤ U * e β (q T n k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let t := q T n k
      have ht : t ≤ T := q_le h
      have hh : C * (∫⁻ s in Ioc 0 t, 36 * (shift p (mesh T n) (t-s) * M +
          (w p (t-s) * L^2 * 4) * (M * rate p T n + U * e β s)) ∂timeMeasure) ≤
          D * rate p T n * e β t + U * (2⁻¹ * e β t) :=
        split_bound ht hβ (hk _ (mesh_le T n)).2 (he t ht)
      refine (hc n k h).trans (le_trans (mul_le_mul' le_rfl (lintegral_mono_ae ?_))
        (hh.trans_eq ?_))
      · filter_upwards [ae_open t] with s hs
        obtain ⟨i,hi',hcell⟩ := cell (show s ∈ Ioc 0 T from ⟨hs.1,hs.2.le.trans ht⟩) n
        have hik : i < k := (q_strict hT n).lt_iff_lt.mp (hcell.1.trans hs.2)
        have hst := hs.2.le.trans ht
        have hem : e β (q T n i) ≤ e β s := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hcell.1.le) hβ))
        refine (error_mean (B := B) (X := X) (μ := μ) (p := p) (d := d) (M := M) hx.adapted hs hi' hcell (hLip s hst) hT
          (hm s hst) (hi _ _ hcell.1.le hst)).trans ?_
        exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl
          ((ih i hik hi'.le).trans (mul_le_mul' le_rfl hem)))))
      · change D * rate p T n * e β t + U * (2⁻¹ * e β t) = U * e β t
        have h2 : (2:ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
        unfold U
        calc
          _ = D * rate p T n * e β t + (2 * 2⁻¹) * (D * rate p T n * e β t) := by ring
          _ = _ := by rw [h2]; ring
  refine (ind (n+1) le_rfl).trans_eq ?_
  rw [q,unifPart_self _ (Nat.succ_ne_zero n)]
  unfold U; ring

theorem endpoint_converges (hw : ∀ j ω, Continuous fun t => B j t ω) (hT : 0 < T)
    (hd : Continuous d) (hL : Good p d) (hx : Law p d hB T X) (hm : Moment μ T X) :
    TendstoInMeasure μ (fun n => approx p d B T n (n+1)) atTop (coord X T) := by
  obtain ⟨R,hR,h⟩ := loss_rate hw hT hd hL hx hm
  have hr : Tendsto (rate p T) atTop (𝓝 0) := by
    have hh := (ENNReal.continuous_rpow_const (y := 2*p.H)).tendsto
      ((0:ℝ≥0):ℝ≥0∞) |>.comp (ENNReal.tendsto_coe.mpr (mesh_zero T))
    simp only [Function.comp_def,ENNReal.coe_zero,ENNReal.zero_rpow_of_pos (kernel_ok p).pos] at hh
    unfold rate
    exact hh
  have hl := ENNReal.Tendsto.const_mul (a := R) hr (Or.inr hR)
  rw [mul_zero] at hl
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hε'
  have he : ε^2 ≠ 0 := pow_ne_zero _ hε.ne'
  have hh := ENNReal.Tendsto.div_const hl (Or.inr he)
  rw [ENNReal.zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
    (fun n => ?_)
  have hX : Measurable (coord X T) := (measurable_pi_apply ()).comp
    ((hx.adapted T).measurable.mono (ℱ.le _) le_rfl)
  have hA := (adapt p hd hB T n (n+1)).mono (ℱ.le _) le_rfl
  have hm' : Measurable (fun ω => ‖coord X T ω - approx p d B T n (n+1) ω‖ₑ ^ 2) :=
    (hX.sub hA).eNorm.pow_const 2
  have hu := h n
  unfold loss mse at hu
  rw [q,unifPart_self _ (Nat.succ_ne_zero n)] at hu
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hm'.aemeasurable he
    (by finiteness)).trans (ENNReal.div_le_div_right hu _))
  intro ω hω
  change ε ^ 2 ≤ ‖coord X T ω - approx p d B T n (n+1) ω‖ₑ ^ 2
  rw [eNorm_sub_rev]
  exact pow_le_pow_left' hω _
end Euler
end RegularSV
