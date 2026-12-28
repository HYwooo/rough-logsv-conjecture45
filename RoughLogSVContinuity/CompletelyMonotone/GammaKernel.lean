import RoughLogSVContinuity.CompletelyMonotone.ShiftedPower

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

theorem exp_cm (hη : 0 ≤ η) : CM (expK η) := by
  have h : PositiveAxis (Measure.dirac η) := by simp [PositiveAxis,hη]
  exact (finite_rates h).cm.congr fun t _ => by simp [mix]

theorem gamma_cm (ha : 0 < a) (hb : a ≤ 1) (hη : 0 ≤ η) : CM (gammaK a η) := by
  have hp := Real.Gamma_pos_of_pos ha
  have hc : CM (fun t => t^(a-1)) := by
    rcases hb.eq_or_lt with rfl|hl
    · exact (exp_cm le_rfl).congr fun _ _ => by simp [expK]
    exact (shifted_cm hl le_rfl).congr fun _ _ => by simp [shifted]
  exact ((hc.mul (exp_cm hη)).scale (inv_nonneg.mpr hp.le)).congr fun _ _ => by
    unfold gammaK;ring

lemma gamma_dec (ha : 0 < a) (hb : a ≤ 1) (hη : 0 ≤ η) : Decreasing (gammaK a η) :=
  (gamma_cm ha hb hη).decreasing ⟨1,one_pos,(gamma_pos ha _ one_pos).ne'⟩
    (gamma_int ha hη)

lemma gamma_sq (ha : 1/2 < a) (hη : 0 ≤ η) : LocSq (gammaK a η) := by
  intro t ht
  have hp : 0 < a := by linarith
  have hi : IntegrableOn (fun u : ℝ => u ^ ((a - 1) * 2)) (Icc 0 t) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hm := (gamma_density hp η).meas
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hi.integrable.div_const ((Real.Gamma a)^2)).mono'
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _),gammaK,div_pow,Real.rpow_mul hu.1,Real.rpow_two,
    mul_pow]
  have he : expK η u ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) hu.1)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (expK_pos _ _).le he)) (sq_nonneg _)

theorem gamma_singular (ha : 0 < a) (hb : a < 1) (η : ℝ) :
    Tendsto (gammaK a η) (𝓝[>] 0) atTop := by
  have hh := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hb)
  have hc : Tendsto (expK η) (𝓝[>] 0) (𝓝 (expK η 0)) :=
    (show Continuous (expK η) by unfold expK;fun_prop).continuousWithinAt
  unfold gammaK
  simpa only [div_eq_mul_inv] using
    (hh.atTop_mul_pos (expK_pos η 0) hc).atTop_mul_const (inv_pos.mpr (Real.Gamma_pos_of_pos ha))

theorem eq35 (ha : 1/2 < a) (hb : a < 1) (hη : 0 ≤ η) :
    CM (gammaK a η) ∧ Nonzero (gammaK a η) ∧ LocSq (gammaK a η) := by
  have hp : 0 < a := by linarith
  exact ⟨gamma_cm hp hb.le hη,⟨1,one_pos,(gamma_pos hp _ one_pos).ne'⟩,gamma_sq ha hη⟩

theorem normalized_limit (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun η => shifted a η t / Real.Gamma a) (𝓝[>] 0) (𝓝 (gammaK a 0 t)) ∧
      gammaK a 0 t * Real.Gamma a = t^(a-1) := by
  constructor
  · simpa [gammaK,expK] using (shift_limit a ht).div_const (Real.Gamma a)
  simp [gammaK,expK,(Real.Gamma_pos_of_pos ha).ne']

end Kernels
