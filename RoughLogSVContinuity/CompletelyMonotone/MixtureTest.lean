import RoughLogSVContinuity.CompletelyMonotone.LaplaceCM

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def phi (T x : ℝ) := ∫ t in Ioc 0 T, expK x t
lemma phi_zero (hT : 0 ≤ T) : phi T 0 = T := by
  simp [phi,expK,Real.volume_real_Ioc,hT]
lemma expDer (x t : ℝ) : HasDerivAt (expK x) (-x*expK x t) t := by
  unfold expK;simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-x)).exp
theorem phi_eq (hT : 0 ≤ T) (hx : x ≠ 0) : phi T x = (1-expK x T)/x := by
  rw [phi,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => expK x t / (-x))]
  · simp [expK];ring
  · intro t _
    convert (expDer x t).div_const (-x) using 1
    field_simp
  exact (show Continuous (expK x) by unfold expK;fun_prop).intervalIntegrable _ _

lemma phi_bounds (hT : 0 < T) (hx : 0 ≤ x) :
    min T 1 ≤ (1+x)*phi T x ∧ (1+x)*phi T x ≤ T+1 := by
  rcases hx.eq_or_lt with rfl|hp
  · rw [phi_zero hT.le];constructor <;> linarith [min_le_left T 1]
  have hb : x*phi T x = 1-expK x T := by rw [phi_eq hT.le hp.ne'];field_simp
  have hu : phi T x ≤ T := by
    refine le_trans (b := phi T 0) ?_ (phi_zero hT.le).le
    unfold phi
    apply setIntegral_mono_on ((Continuous.integrableOn_Icc (by unfold expK;fun_prop :
      Continuous (expK x))).mono_set Ioc_subset_Icc_self)
      ((Continuous.integrableOn_Icc (by unfold expK;fun_prop : Continuous (expK 0))).mono_set
        Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) ht.1.le)
  refine ⟨?_,by linarith [expK_pos x T]⟩
  have hl : (x*T+1)*expK x T ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (expK_pos _ _).le)
    rw [expK,neg_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hj : T ≤ (1+x*T)*phi T x := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [congrArg (fun z => (1+x*T)*z) hb]
  have hm := mul_le_mul_of_nonneg_left (min_le_right T 1) hT.le
  have hi : min T 1 * (1+x*T) ≤ T*(1+x) := by
    nlinarith [min_le_left T 1,mul_le_mul_of_nonneg_right hm hx]
  apply le_of_mul_le_mul_right _ (show 0 < 1+x*T by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ 1+x by positivity)]

def test (z : ℝ × ℝ) := 1 / (1+(z.1+z.2))
def Energy (μ : Measure ℝ) := Integrable test (μ.prod μ)
def F (z : ℝ × ℝ) (t : ℝ) := expK z.1 t * expK z.2 t
lemma F_eq (z : ℝ × ℝ) (t : ℝ) : F z t = expK (z.1+z.2) t := by
  rw [F,expK,expK,expK,← Real.exp_add];congr 1;ring
lemma F_norm (z : ℝ × ℝ) (t : ℝ) : ‖F z t‖ = F z t := by
  rw [F_eq,Real.norm_of_nonneg (expK_pos _ _).le]

lemma supp₂ (hs : PositiveAxis μ) : ∀ᵐ z ∂μ.prod μ, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hs).and (Measure.quasiMeasurePreserving_snd.ae hs)

lemma test_compare (hs : PositiveAxis μ) (hT : 0 < T) :
    Integrable (fun z => phi T (z.1+z.2)) (μ.prod μ) ↔ Integrable test (μ.prod μ) := by
  constructor
  · intro h
    refine (h.div_const (min T 1)).mono' (by apply Measurable.aestronglyMeasurable;unfold test;fun_prop) ?_
    filter_upwards [supp₂ hs] with z hz
    have hq := add_nonneg hz.1 hz.2
    have hr := phi_bounds hT hq
    unfold test
    rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    simpa [mul_comm] using hr.1
  intro h
  refine (h.const_mul (T+1)).mono' ?_ ?_
  · exact (show Continuous (Function.uncurry fun (z : ℝ × ℝ) t => expK (z.1+z.2) t)
      by unfold Function.uncurry expK;fun_prop).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc 0 T)) |>.aestronglyMeasurable
  filter_upwards [supp₂ hs] with z hz
  have hq := add_nonneg hz.1 hz.2
  have hp : 0 ≤ phi T (z.1+z.2) := integral_nonneg fun _ => (expK_pos _ _).le
  rw [Real.norm_of_nonneg hp,test,← mul_div_assoc,le_div_iff₀ (by positivity)]
  simpa [mul_comm] using (phi_bounds hT hq).2

lemma fubini_test (hs : PositiveAxis μ) (hT : 0 < T) :
    Integrable (Function.uncurry F) ((μ.prod μ).prod (volume.restrict (Ioc 0 T))) ↔ Energy μ := by
  have hm : Continuous (Function.uncurry F) := by unfold Function.uncurry F expK;fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  simp only [Function.uncurry,F_norm]
  simp only [F_eq]
  have hi : ∀ᵐ z ∂μ.prod μ, Integrable (fun t => expK (z.1+z.2) t)
      (volume.restrict (Ioc 0 T)) := ae_of_all _ fun z =>
    ((show Continuous (expK (z.1+z.2)) by unfold expK;fun_prop).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [and_iff_right hi]
  exact test_compare hs hT

end Kernels
