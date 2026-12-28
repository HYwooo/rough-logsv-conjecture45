import RoughLogSVContinuity.CompletelyMonotone.Bernstein

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def PositiveAxis (μ : Measure ℝ) := ∀ᵐ x ∂μ, 0 ≤ x
structure Rates (μ : Measure ℝ) : Prop where
  supp : PositiveAxis μ
  int : ∀ t, 0 < t → Integrable (fun x => expK x t) μ

lemma expK_pos (x t : ℝ) : 0 < expK x t := Real.exp_pos _
lemma expK_anti (hx : 0 ≤ x) (h : s ≤ t) : expK x t ≤ expK x s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hx))

lemma Rates.localFinite (h : Rates μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨Iio (x+1),Iio_mem_nhds (by linarith),?_⟩⟩
  apply lt_of_le_of_lt _ ((h.int 1 zero_lt_one).measure_ge_lt_top (expK_pos (x+1) 1))
  apply measure_mono
  intro y hy
  exact Real.exp_le_exp.mpr (by linarith [show y < x+1 from hy])

theorem eq39 (h : CM K) (hn : Nonzero K) :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ IsLocallyFiniteMeasure μ ∧ Rates μ ∧ ∀ t, 0 < t → K t = mix μ t := by
  obtain ⟨μ,hs,he⟩ := bernstein_rep h
  obtain ⟨r,hr,hp⟩ := hn
  have ha : AntitoneOn K (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun x hx =>
      (h x hx).1.continuousAt.continuousWithinAt) ?_ ?_ <;> rw [isOpen_Ioi.interior_eq]
    · exact fun x hx => ((h x hx).1.differentiableAt (by simp)).differentiableWithinAt
    intro x hx
    simpa using (h x hx).2 1
  have hd : Rates μ := by
    refine ⟨hs,fun t ht => ?_⟩
    have h₀ : 0 ≤ K r := by simpa using (h r hr).2 0
    have hm := lt_min hr ht
    have hi : Integrable (fun x => expK x (min r t)) μ :=
      Integrable.of_integral_ne_zero ((he _ hm).trans_ne
        (lt_of_lt_of_le (h₀.lt_of_ne hp.symm) (ha hm hr (min_le_left _ _))).ne')
    refine hi.mono' (by unfold expK;fun_prop) (hs.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (expK_pos x _).le]
    exact expK_anti hx (min_le_right _ _)
  refine ⟨μ,?_,hd.localFinite,hd,fun _ ht => (he _ ht).symm⟩
  intro hz
  have hh := he r hr
  simp [hz,mix,hp.symm] at hh

lemma Rates.mix_pos (h : Rates μ) (hn : μ ≠ 0) (ht : 0 < t) : 0 < mix μ t := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (expK_pos x t).le) (h.int t ht)).mpr
  have he : Function.support (fun x => expK x t) = univ := Set.eq_univ_of_forall
    fun x => (expK_pos x t).ne'
  rw [he]
  exact Measure.measure_univ_pos.mpr hn

def dExp (n : ℕ) (t x : ℝ) := (-x)^n * expK x t
lemma Rates.momentInt (h : Rates μ) (n : ℕ) (ht : 0 < t) :
    Integrable (dExp n t) μ := by
  induction n generalizing t with
  | zero => unfold dExp;simpa using h.int t ht
  | succ n ih =>
    have hh := half_pos ht
    refine ((ih hh).norm.div_const (t/2)).mono' (by unfold dExp expK;fun_prop) ?_
    filter_upwards [h.supp] with x hx
    simp only [dExp,norm_mul,norm_pow,Real.norm_of_nonneg (expK_pos _ _).le,
      norm_neg,Real.norm_of_nonneg hx,pow_succ]
    rw [le_div_iff₀ hh]
    have he := (Real.add_one_le_exp (x*(t/2)))
    have heq : Real.exp (x*(t/2))*expK x t = expK x (t/2) := by
      rw [expK,← Real.exp_add,expK];congr 1;ring
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show x*(t/2) ≤ Real.exp (x*(t/2)) by linarith) (expK_pos x t).le) (pow_nonneg hx n)
    rw [heq] at hu
    linarith only [hu]

def moment (μ : Measure ℝ) (n : ℕ) (t : ℝ) := ∫ x, dExp n t x ∂μ
lemma Rates.der (h : Rates μ) (n : ℕ) (ht : 0 < t) :
    HasDerivAt (moment μ n) (moment μ (n+1) t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := dExp n)
    (F' := dExp (n+1)) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun _ => by unfold dExp expK; fun_prop) (h.momentInt n ht)
    (h.momentInt (n+1) ht).aestronglyMeasurable ?_
    (h.momentInt (n+1) (half_pos ht)).norm ?_).2
  · filter_upwards [h.supp] with x hx s hs
    simp only [dExp,norm_mul,Real.norm_of_nonneg (expK_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (expK_anti hx (le_of_lt hs)) (norm_nonneg _)
  filter_upwards with x s _
  have hd := (((hasDerivAt_id' s).const_mul (-x)).exp).const_mul ((-x)^n)
  simp only [dExp,expK,pow_succ]
  convert hd using 1
  ring

lemma Rates.iter (h : Rates μ) (n : ℕ) :
    EqOn (iteratedDeriv n (mix μ)) (moment μ n) (Ioi 0) := by
  induction n with
  | zero => intro x _;simp [moment,dExp,mix]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    exact ((h.der n hx).congr_of_eventuallyEq
      (ih.eventuallyEq_of_mem (Ioi_mem_nhds hx))).deriv

theorem Rates.cm (h : Rates μ) : CM (mix μ) := by
  have hc (m n : ℕ) : ContDiffOn ℝ m (moment μ n) (Ioi 0) := by
    induction m generalizing n with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun t ht => (h.der n ht).continuousAt.continuousWithinAt
    | succ m ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun t ht => (h.der n ht).differentiableAt.differentiableWithinAt,
        by simp,(ih (n+1)).congr fun t ht => (h.der n ht).deriv⟩
  intro t ht
  constructor
  · have hh : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (mix μ) (Ioi 0) :=
      contDiffOn_infty.mpr fun n => (hc n 0).congr (fun x hx => by simpa using h.iter 0 hx)
    exact hh.contDiffAt (Ioi_mem_nhds ht)
  intro n
  rw [h.iter n ht,moment,← integral_const_mul]
  apply integral_nonneg_of_ae
  filter_upwards [h.supp] with x hx
  dsimp only [dExp]
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul]
  exact mul_nonneg (pow_nonneg hx n) (expK_pos _ _).le

end Kernels
