import RoughLogSVContinuity.CompletelyMonotone.MixtureTest

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

lemma spatial (μ : Measure ℝ) [SFinite μ] (t : ℝ) :
    (∫ z, F z t ∂μ.prod μ) = (mix μ t)^2 := by
  unfold F mix
  rw [sq,integral_prod_mul (fun x => expK x t) (fun x => expK x t)]

lemma Energy.rates [SFinite μ] (h : Energy μ) (hs : PositiveAxis μ) (hn : μ ≠ 0) : Rates μ := by
  refine ⟨hs,fun t ht => ?_⟩
  have hh := (fubini_test hs ht).mpr h
  have hm : (volume.restrict (Ioc 0 t)) ≠ 0 := by
    rw [Ne,Measure.restrict_eq_zero,Real.volume_Ioc,sub_zero]
    exact (ENNReal.ofReal_pos.mpr ht).ne'
  let : NeZero (volume.restrict (Ioc 0 t)) := ⟨hm⟩
  let : NeZero μ := ⟨hn⟩
  obtain ⟨u,hu,hi⟩ := ((ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := t))).and
    hh.prod_left_ae).exists
  obtain ⟨x,hx⟩ := hi.prod_right_ae.exists
  refine (hx.div_const (expK x u)).mono' (by unfold expK;fun_prop) ?_
  filter_upwards [hs] with y hy
  simp only [Function.uncurry,F,Real.norm_of_nonneg (expK_pos _ _).le,
    mul_div_cancel_left₀ _ (expK_pos x u).ne']
  exact expK_anti hy hu.2

theorem Rates.eq40_at (h : Rates μ) (hT : 0 < T) :
    MemLp (mix μ) 2 (volume.restrict (Icc 0 T)) ↔ Energy μ := by
  let := h.localFinite
  have hm : Continuous (Function.uncurry F) := by unfold Function.uncurry F expK;fun_prop
  have ha : AEStronglyMeasurable (mix μ) (volume.restrict (Ioc 0 T)) :=
    ContinuousOn.aestronglyMeasurable (fun _ ht =>
      (h.cm _ ht.1).1.continuousAt.continuousWithinAt) measurableSet_Ioc
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,memLp_two_iff_integrable_sq ha,
    ← fubini_test h.supp hT,integrable_prod_iff' hm.aestronglyMeasurable]
  simp only [Function.uncurry,F_norm,spatial]
  exact (and_iff_right (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (h.int _ hu.1).mul_prod (h.int _ hu.1))).symm

theorem Rates.eq40 (h : Rates μ) : LocSq (mix μ) ↔ Energy μ :=
  ⟨fun he => (h.eq40_at zero_lt_one).mp (he _ zero_lt_one),
    fun he _ ht => (h.eq40_at ht).mpr he⟩

theorem tonelli [SFinite μ] (h : Energy μ) (hs : PositiveAxis μ) (hT : 0 < T) :
    (∫ t in Ioc 0 T, mix μ t ^ 2) = ∫ z, phi T (z.1+z.2) ∂μ.prod μ := by
  have he := integral_integral_swap (f := F) ((fubini_test hs hT).mpr h)
  simp_rw [spatial] at he
  rw [← he]
  simp only [phi,F_eq]

def halfTest (x : ℝ) := (1+x)^(-(1/2:ℝ))
theorem energy_sufficient (hs : PositiveAxis μ) (h : Integrable halfTest μ) : Energy μ := by
  refine (h.mul_prod h).mono' (by apply Measurable.aestronglyMeasurable;unfold test;fun_prop) ?_
  filter_upwards [supp₂ hs] with z hz
  obtain ⟨hx,hy⟩ := hz
  have hh : Real.sqrt ((1+z.1)*(1+z.2)) ≤ 1+(z.1+z.2) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  simp only [test,halfTest,Real.rpow_neg (by positivity : 0 ≤ 1+z.1),
    Real.rpow_neg (by positivity : 0 ≤ 1+z.2),← Real.sqrt_eq_rpow]
  rw [Real.norm_of_nonneg (by positivity),← mul_inv,← Real.sqrt_mul (by positivity),← one_div]
  exact one_div_le_one_div_of_le (by positivity) hh

end Kernels
