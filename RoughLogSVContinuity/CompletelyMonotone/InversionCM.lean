import RoughLogSVContinuity.CompletelyMonotone.Interpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def zeroExt (K : ℝ → ℝ) : ℝ → ℝ := (Ici 0).indicator K
def resConv (K : ℝ → ℝ) (L : Measure ℝ) (t : ℝ) := ∫ r in Icc 0 t, K (t-r) ∂L

namespace Decreasing
variable (h : Decreasing K)
include h

lemma measExt : Measurable (zeroExt K) := by
  classical
  have he : zeroExt K = fun x => if x = 0 then K 0 else
      (Ioi (0:ℝ)).piecewise K (fun _ => 0) x := by
    funext x
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp [zeroExt,h.ne,h.not_ge,h.not_gt,Set.piecewise]
    · simp [zeroExt]
    simp [zeroExt,h.ne',h.le,h,Set.piecewise]
  rw [he]
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (h.cont.measurable_piecewise continuousOn_const measurableSet_Ioi)

lemma translate (ht : 0 ≤ t) (hx : 0 ≤ x) :
    IntegrableOn (fun s => zeroExt K (s-x)) (Ioc 0 t) ∧
    (∫ s in Ioc 0 t, zeroExt K (s-x)) = testH K t x := by
  have he : Ici (0:ℝ) ∩ Icc (0-x) (t-x) = Icc 0 (t-x) := by
    ext r
    simp only [mem_inter_iff,mem_Ici,mem_Icc]
    constructor
    · tauto
    rintro ⟨hr,hs⟩
    exact ⟨hr,by linarith,hs⟩
  have hi : IntegrableOn (zeroExt K) (Icc (0-x) (t-x)) := by
    rw [zeroExt,IntegrableOn,integrable_indicator_iff measurableSet_Ici,
      IntegrableOn,Measure.restrict_restrict measurableSet_Ici,he]
    have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right (t-x) 0)).mp
      (h.localInt _ (le_max_right _ _))
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hi'
    exact hi'.mono_set (Icc_subset_Icc_right (le_max_left _ _))
  have hle : 0-x ≤ t-x := by linarith
  constructor
  · rw [integrableOn_Icc_iff_integrableOn_Ioc,← intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hi
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simpa using hi.comp_sub_right x
  rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le hle,← integral_Icc_eq_integral_Ioc,
    zeroExt,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    he,testH,max_eq_left hx]
  rcases le_total 0 (t-x) with hh|hh
  · rw [H_of_pos hh,intervalIntegral.integral_of_le hh,integral_Icc_eq_integral_Ioc]
  rw [H_of_neg hh,integral_Icc_eq_integral_Ioc,Ioc_eq_empty_of_le hh]
  simp

lemma primitive_convolution [IsFiniteMeasure L] (hs : ∀ᵐ r ∂L, 0 ≤ r) (ht : 0 ≤ t) :
    IntervalIntegrable (resConv K L) volume 0 t ∧
    (∫ u in (0:ℝ)..t, resConv K L u) = J K L t := by
  let F := fun r s => zeroExt K (s-r)
  have hm : Measurable (Function.uncurry F) := h.measExt.comp (measurable_snd.sub measurable_fst)
  have hi : Integrable (Function.uncurry F) (L.prod (volume.restrict (Ioc 0 t))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨hs.mono (fun r hr => (h.translate ht hr).1),(h.testInt L t).congr ?_⟩
    filter_upwards [hs] with r hr
    rw [← (h.translate ht hr).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff])] with s hne
    change zeroExt K (s-r) = ‖zeroExt K (s-r)‖
    rw [Real.norm_of_nonneg]
    rcases hne.lt_or_gt with hlt|hlt
    · simp [zeroExt,(sub_neg.mpr hlt).not_ge]
    rw [zeroExt,indicator_of_mem (show s-r ∈ Ici (0:ℝ) from sub_nonneg.mpr hlt.le)]
    exact h.nonneg _ (sub_pos.mpr hlt)
  have he (s : ℝ) : resConv K L s = ∫ r, F r s ∂L := by
    rw [resConv,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hs] with r hr
    by_cases hh : r ≤ s <;> simp [F,zeroExt,hr,hh,sub_nonneg]
  simp_rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  constructor
  · exact hi.integral_prod_right.congr (ae_of_all _ fun u => (he u).symm)
  simp_rw [he]
  rw [← integral_integral_swap hi]
  exact integral_congr_ae (hs.mono fun _ hr => (h.translate ht hr).2)

theorem resolves [IsFiniteMeasure L] (hs : ∀ᵐ r ∂L, 0 ≤ r)
    (ht : 0 < T) (he : ∀ t ∈ Icc 0 T, J K L t = t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), resConv K L t = 1 := by
  have hd := (h.primitive_convolution hs ht.le).1.ae_hasDerivAt_integral
  rw [uIcc_of_le ht.le] at hd
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Ioo] with t hdt ht'
  have hh := hdt ⟨ht'.1.le,ht'.2.le⟩ 0 (left_mem_Icc.mpr ht.le)
  have hd' : HasDerivAt (fun s : ℝ => s) (resConv K L t) t := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with x hx
    exact ((h.primitive_convolution hs hx.1).2.trans (he x hx)).symm
  exact hd'.unique (hasDerivAt_id' _)

theorem exists_local (ht : 0 < T) :
    ∃ (L : Measure ℝ) (_ : IsFiniteMeasure L), (∀ᵐ r ∂L, r ∈ Icc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), resConv K L t = 1 := by
  obtain ⟨L,hL,hs,he⟩ := h.primitive_solution ht
  exact ⟨L,hL,hs,h.resolves (hs.mono fun _ hr => hr.1) ht he⟩

end Decreasing

end Kernels
