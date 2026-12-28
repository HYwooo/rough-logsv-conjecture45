import RoughLogSVContinuity.CompletelyMonotone.BernsteinShift

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def tilt (μ : Measure ℝ) (a : ℝ) := μ.withDensity (fun y => ENNReal.ofReal (y^a))
lemma tilt_ac (μ : Measure ℝ) (a : ℝ) : tilt μ a ≪ μ := withDensity_absolutelyContinuous _ _
lemma tilt_integral (hm : UnitSupp μ) (a : ℝ) (f : ℝ → ℝ) :
    (∫ y, f y ∂tilt μ a) = ∫ y, y^a * f y ∂μ := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hm] with y hy
  rw [smul_eq_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hy.1 _)]

def ShiftRep (K : ℝ → ℝ) (a : ℝ) (μ : Measure ℝ) :=
  UnitSupp μ ∧ ∀ t : ℝ, 0 < t → (∫ y, y^t ∂μ) = K (a+t)

lemma ShiftRep.finite [IsFiniteMeasure μ] (h : ShiftRep K a μ) (ha : a < 2) :
    IsFiniteMeasure (tilt μ (2-a)) :=
  isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (h.1.int (Real.continuous_rpow_const (sub_nonneg.mpr ha.le)))
      (h.1.mono fun _ hy => Real.rpow_nonneg hy.1 _)]
    exact ENNReal.ofReal_ne_top)

lemma ShiftRep.moment (h : ShiftRep K a μ) (ha : a < 2) (n : ℕ) :
    (∫ y, y^n ∂tilt μ (2-a)) = K (2+n) := by
  have hp := sub_pos.mpr ha
  rw [tilt_integral h.1,show (2:ℝ)+n = a+(2-a+n) by ring,← h.2 _ (by positivity)]
  apply integral_congr_ae
  filter_upwards [h.1] with y hy
  rcases hy.1.eq_or_lt with rfl|hy'
  · rw [Real.zero_rpow hp.ne',zero_mul,Real.zero_rpow (by positivity)]
  rw [Real.rpow_add hy',Real.rpow_natCast]

def expK (x t : ℝ) := Real.exp (-x*t)
def mix (μ : Measure ℝ) (t : ℝ) := ∫ x, expK x t ∂μ
def rate (y : ℝ) := -Real.log y
def untilt (ν : Measure ℝ) := (tilt ν (-2)).map rate

lemma ShiftRep.untilt (h : ShiftRep K a μ) (ha : a < 2) (ht : a < t) :
    mix (Kernels.untilt (tilt μ (2-a))) t = K t := by
  have hr : Measurable rate := by unfold rate;fun_prop
  have hm : UnitSupp (tilt μ (2-a)) := (tilt_ac _ _).ae_le h.1
  unfold mix Kernels.untilt
  rw [integral_map hr.aemeasurable (by unfold expK;fun_prop),tilt_integral hm,
    tilt_integral h.1,← show K (a+(t-a)) = K t by rw [add_sub_cancel],← h.2 _ (sub_pos.mpr ht)]
  apply integral_congr_ae
  filter_upwards [h.1] with y hy
  rcases hy.1.eq_or_lt with rfl|hy'
  · rw [Real.zero_rpow (sub_pos.mpr ha).ne',zero_mul,Real.zero_rpow (sub_pos.mpr ht).ne']
  simp only [expK,rate,neg_neg]
  rw [← Real.rpow_def_of_pos hy',← Real.rpow_add hy',← Real.rpow_add hy']
  congr 1
  ring

theorem bernstein_rep (h : CM K) :
    ∃ μ : Measure ℝ, (∀ᵐ x ∂μ, 0 ≤ x) ∧ ∀ t, 0 < t → mix μ t = K t := by
  obtain ⟨ν,hν,hs,he⟩ := shifted_bernstein h zero_lt_one
  have hn : ShiftRep K 1 ν := ⟨hs,he⟩
  have h₁ : (1:ℝ) < 2 := by norm_num
  let D := tilt ν (2-1)
  have hd : IsFiniteMeasure D := hn.finite h₁
  refine ⟨untilt D,?_,?_⟩
  · have hr : Measurable rate := by unfold rate;fun_prop
    apply (ae_map_iff hr.aemeasurable (by exact measurableSet_Ici)).mpr
    filter_upwards [(tilt_ac D (-2)).ae_le ((tilt_ac ν _).ae_le hs)] with y hy
    exact neg_nonneg.mpr (Real.log_nonpos hy.1 hy.2)
  intro t ht
  let a := min t 1 / 2
  have ha : 0 < a := half_pos (lt_min ht zero_lt_one)
  have ha' : a < t := (half_lt_self (lt_min ht zero_lt_one)).trans_le (min_le_left _ _)
  have ha'' : a < 2 := by unfold a;linarith [min_le_right t 1]
  obtain ⟨μ,hμ,hk,hf⟩ := shifted_bernstein h ha
  have hm : ShiftRep K a μ := ⟨hk,hf⟩
  have : IsFiniteMeasure (tilt μ (2-a)) := hm.finite ha''
  have heq : D = tilt μ (2-a) :=
    moment_unique ((tilt_ac ν _).ae_le hs) ((tilt_ac μ _).ae_le hk)
      fun n => (hn.moment h₁ n).trans (hm.moment ha'' n).symm
  rw [heq]
  exact hm.untilt ha'' ha'

end Kernels
