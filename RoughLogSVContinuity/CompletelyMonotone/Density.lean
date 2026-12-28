import RoughLogSVContinuity.CompletelyMonotone.ExponentialMix

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def D (f : ℝ → ℝ) := (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (f x))
structure Density (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 < x → 0 ≤ f x

variable {f : ℝ → ℝ}
lemma D_supp (f : ℝ → ℝ) : PositiveAxis (D f) :=
  ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => le_of_lt hx)))

lemma Density.eval (h : Density f) (g : ℝ → ℝ) :
    (∫ x, g x ∂D f) = ∫ x in Ioi 0, f x * g x := by
  rw [D,integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (h.nn _ hx),smul_eq_mul]

lemma D_interval (f : ℝ → ℝ) (t : ℝ) :
    (D f).restrict (Icc 0 t) = (volume.restrict (Ioc 0 t)).withDensity
      (fun x => ENNReal.ofReal (f x)) := by
  rw [D,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    show Icc 0 t ∩ Ioi 0 = Ioc 0 t by ext;simp;grind]

lemma Density.box (h : Density f) (ht : 0 ≤ t) (g : ℝ → ℝ) :
    (∫ x in Icc 0 t, g x ∂D f) = ∫ x in (0:ℝ)..t, f x * g x := by
  rw [D_interval,intervalIntegral.integral_of_le ht,integral_withDensity_eq_integral_toReal_smul
    h.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [ENNReal.toReal_ofReal (h.nn _ hx.1),smul_eq_mul]

lemma Density.fin (h : Density f) (hi : LocInt f) (t : ℝ) : D f (Icc 0 t) ≠ ∞ := by
  rw [← Measure.restrict_apply_univ,D_interval,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left 0 t)).mp
    (hi _ (le_max_left _ _))
  have hi' := (hj.mono_set (Ioc_subset_Ioc_right (le_max_right _ _))).integrable
  exact (lintegral_ofReal_ne_top_iff_integrable hi'.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => h.nn _ hx.1)).mpr hi'

def gammaK (a η t : ℝ) := t^(a-1) * expK η t / Real.Gamma a

lemma gamma_pos (ha : 0 < a) (η : ℝ) (ht : 0 < t) : 0 < gammaK a η t :=
  div_pos (mul_pos (Real.rpow_pos_of_pos ht _) (expK_pos _ _)) (Real.Gamma_pos_of_pos ha)

lemma gamma_density (ha : 0 < a) (η : ℝ) : Density (gammaK a η) :=
  ⟨by unfold gammaK expK;fun_prop,fun _ ht => (gamma_pos ha η ht).le⟩

lemma exp_sum (η t x : ℝ) : expK η x * expK x t = Real.exp (-((t+η)*x)) := by
  rw [expK,expK,← Real.exp_add];congr 1;ring

theorem gamma_transform (ha : 0 < a) (ht : 0 < t+η) :
    (∫ x in Ioi 0, gammaK a η x * expK x t) = (t+η)^(-a) := by
  have he (x) : gammaK a η x * expK x t =
      x^(a-1)*Real.exp (-((t+η)*x)) / Real.Gamma a := by
    rw [gammaK,div_mul_eq_mul_div,mul_assoc,exp_sum]
  simp_rw [he]
  rw [integral_div,Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha).ne',one_div,Real.inv_rpow ht.le,
    Real.rpow_neg ht.le]

lemma gamma_int (ha : 0 < a) (hη : 0 ≤ η) : LocInt (gammaK a η) := by
  intro t ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1))
  refine ((hi.integrable).div_const (Real.Gamma a)).mono'
    (gamma_density ha η).meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (gamma_pos ha η hu.1).le,gammaK]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right
    (Real.rpow_nonneg hu.1.le _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) hu.1.le))) (Real.Gamma_pos_of_pos ha).le

end Kernels
