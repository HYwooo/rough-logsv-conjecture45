import RoughLogSVContinuity.Criterion.CostLimit

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open RegularSV
variable {k : ℝ → ℝ}

def AboveTwo (k : ℝ → ℝ) :=
  ∃ q : ℝ, 2 < q ∧ IntegrableOn (fun t => |k t| ^ q) (Ioc (0:ℝ) 1)

lemma near_from_above (hc : CM k) (hn : Nonzero k) (ha : AboveTwo k) :
    ∃ H, 0 < H ∧ H ≤ 1/2 ∧ NearZero k H := by
  obtain ⟨q,hq,hi⟩ := ha
  obtain ⟨hp,hd⟩ := cm_order hc hn
  let D := ∫ s in Ioc (0:ℝ) 1, |k s| ^ q
  have hD : 0 ≤ D := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hq0 : 0 < q := by linarith
  have hq1 : q⁻¹ < 1/2 := by rw [← one_div];exact one_div_lt_one_div_of_lt zero_lt_two hq
  refine ⟨1/2 - q⁻¹,by linarith,sub_le_self _ (by positivity),
    (D ^ q⁻¹).toNNReal,fun t ht ht' => ?_⟩
  have hb : t * |k t|^q ≤ D := by
    have hs : Ioc 0 t ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right ht'
    have h : (∫ _ in Ioc (0:ℝ) t, |k t|^q) ≤ ∫ u in Ioc (0:ℝ) t, |k u|^q := by
      refine integral_mono_ae (integrable_const _) (hi.mono_set hs) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [abs_of_pos (hp t ht),abs_of_pos (hp u hu.1)]
      exact Real.rpow_le_rpow (hp _ ht).le (hd hu.1 ht hu.2) hq0.le
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left ht.le] at h
    exact h.trans (integral_mono_measure (Measure.restrict_mono_set _ hs)
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hi)
  have h' := Real.rpow_le_rpow (by positivity) hb (inv_pos.mpr hq0).le
  rw [Real.mul_rpow ht.le (by positivity),← Real.rpow_mul (abs_nonneg _),
    mul_inv_cancel₀ hq0.ne', Real.rpow_one,abs_of_pos (hp _ ht)] at h'
  rw [Real.coe_toNNReal _ (by positivity),show 1/2-q⁻¹-1/2 = -q⁻¹ by ring,Real.rpow_neg ht.le,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h'

lemma above_from_near (hc : CM k) (hn : Nonzero k) {H : ℝ} (hp : 0 < H) (h : NearZero k H) :
    AboveTwo k := by
  obtain ⟨C,hC⟩ := h
  let q := 2+H
  have hq : 2 < q := lt_add_of_pos_right _ hp
  have he : -1 < (H-1/2)*q := by unfold q; nlinarith [sq_nonneg H]
  have hi : IntegrableOn (fun u : ℝ => u ^ ((H-1/2)*q)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' he
  have hm : ContinuousOn (fun t => |k t|^q) (Ioc (0:ℝ) 1) := by
    have hh : ContinuousOn k (Ioc (0:ℝ) 1) := fun x hx => (hc x hx.1).1.continuousAt.continuousWithinAt
    exact hh.abs.rpow_const (fun _ _ => Or.inr (by linarith))
  refine ⟨q,hq,(hi.const_mul ((C:ℝ)^q)).mono' (hm.aestronglyMeasurable measurableSet_Ioc) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (by positivity),abs_of_pos ((cm_order hc hn).1 _ ht.1),Real.rpow_mul ht.1.le,
    ← Real.mul_rpow C.coe_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact Real.rpow_le_rpow ((cm_order hc hn).1 _ ht.1).le (hC t ht.1 ht.2) (by linarith)

theorem near_iff_above_two (hc : CM k) (hn : Nonzero k) :
    (∃ H, 0 < H ∧ H ≤ 1/2 ∧ NearZero k H) ↔ AboveTwo k :=
  ⟨fun ⟨_,hh,_,h⟩ => above_from_near hc hn hh h,near_from_above hc hn⟩

end Criterion
