import RoughLogSVContinuity.CompletelyMonotone.GammaKernel

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def two (a b w q t : ℝ) := w * gammaK a 0 t + q * gammaK b 0 t

theorem two_scale (ha : 1/2 < a) (hb : a < b) (hc : b ≤ 1) (hw : 0 < w) (hq : 0 < q) :
    CM (two a b w q) ∧ Nonzero (two a b w q) ∧ LocSq (two a b w q) ∧
    Tendsto (two a b w q) (𝓝[>] 0) atTop := by
  have hp : 0 < a := by linarith
  have hr := hp.trans hb
  have hs := hb.trans_le hc
  refine ⟨((gamma_cm hp hs.le le_rfl).scale hw.le).add
    ((gamma_cm hr hc le_rfl).scale hq.le),⟨1,one_pos,?_⟩,fun t ht => ?_,?_⟩
  · exact (add_pos (mul_pos hw (gamma_pos hp 0 one_pos))
      (mul_pos hq (gamma_pos hr 0 one_pos))).ne'
  · exact ((gamma_sq ha le_rfl _ ht).const_mul w).add
      ((gamma_sq (ha.trans hb) le_rfl _ ht).const_mul q)
  refine tendsto_atTop_mono' _ ?_ ((gamma_singular hp hs 0).const_mul_atTop hw)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_add_of_nonneg_right (mul_pos hq (gamma_pos hr 0 ht)).le

theorem infinite_rep (h : CM K) (hn : Nonzero K) (hs : LocSq K)
    (ht : Tendsto K (𝓝[>] 0) atTop) :
    ∃ μ : Measure ℝ, μ univ = ∞ ∧ Rates μ ∧ Energy μ ∧ ∀ t, 0 < t → K t = mix μ t := by
  obtain ⟨m,_,_,hr,he⟩ := eq39 h hn
  refine ⟨m,?_,hr,hr.eq40.mp ?_,he⟩
  · by_contra hm
    let : IsFiniteMeasure m := ⟨lt_top_iff_ne_top.mpr hm⟩
    obtain ⟨t,h₁,h₂⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
      (ht.eventually (eventually_gt_atTop (∫ _ : ℝ, (1:ℝ) ∂m)))).exists
    rw [he _ h₁] at h₂
    exact h₂.not_ge (integral_mono_ae (hr.int _ h₁) (integrable_const _)
      (hr.supp.mono fun x hx => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (le_of_lt h₁))))
  intro t ht
  refine (hs t ht).ae_eq ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => he _ hu.1

theorem two_scale_infinite (ha : 1/2 < a) (hb : a < b) (hc : b ≤ 1)
    (hw : 0 < w) (hq : 0 < q) :
    ∃ μ : Measure ℝ, μ univ = ∞ ∧ Rates μ ∧ Energy μ ∧
      ∀ t, 0 < t → two a b w q t = mix μ t := by
  obtain ⟨h,h₁,h₂,h₃⟩ := two_scale ha hb hc hw hq
  exact infinite_rep h h₁ h₂ h₃

end Kernels
