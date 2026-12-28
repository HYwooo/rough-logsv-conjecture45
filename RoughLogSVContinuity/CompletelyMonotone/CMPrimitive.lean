import RoughLogSVContinuity.Resolvent.Theorem3

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

/-- Only the first two signs of complete monotonicity are needed for inversion. -/
structure Decreasing (K : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 < t → 0 ≤ K t
  anti : AntitoneOn K (Ioi 0)
  cont : ContinuousOn K (Ioi 0)
  nonzero : ∃ t, 0 < t ∧ 0 < K t
  localInt : ∀ t, 0 ≤ t → IntervalIntegrable K volume 0 t

def H (K : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..max t 0, K u

lemma H_of_neg (h : t ≤ 0) : H K t = 0 := by simp [H,max_eq_right h]
lemma H_of_pos (h : 0 ≤ t) : H K t = ∫ u in (0:ℝ)..t, K u := by rw [H,max_eq_left h]
@[simp] lemma H_zero (K : ℝ → ℝ) : H K 0 = 0 := H_of_neg le_rfl

namespace Decreasing
variable (h : Decreasing K)
include h

lemma monoH : Monotone (H K) := by
  intro x y hxy
  exact intervalIntegral.integral_mono_interval le_rfl (le_max_right x 0) (max_le_max hxy le_rfl)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => h.nonneg u hu.1)
    (h.localInt _ (le_max_right _ _))

lemma posH (ht : 0 < t) : 0 < H K t := by
  obtain ⟨r,hr,hp⟩ := h.nonzero
  let b := min r t
  have hb : 0 < b := lt_min hr ht
  refine lt_of_lt_of_le ?_ (h.monoH (min_le_right r t))
  rw [H_of_pos hb.le,intervalIntegral.integral_of_le hb.le]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp (h.localInt _ hb.le)
  have he := setIntegral_mono_on (integrableOn_const (C := K r) (measure_Ioc_lt_top.ne)) hi
    measurableSet_Ioc (fun u hu => h.anti hu.1 hr (hu.2.trans (min_le_left r t)))
  refine lt_of_lt_of_le ?_ he
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left hb.le]
  exact mul_pos hb hp

lemma contH : Continuous (H K) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hn : 0 ≤ max t 0 := le_max_right _ _
  have hh : 0 ≤ max t 0 + 1 := by linarith
  have hc := intervalIntegral.continuousOn_primitive_interval' (h.localInt _ hh)
    (left_mem_uIcc (a := (0:ℝ)) (b := max t 0+1))
  rw [uIcc_of_le hh] at hc
  have hm : ContinuousAt (fun x : ℝ => max x 0) t := by fun_prop
  exact (hc (max t 0) ⟨hn,by linarith⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hm, (hm.eventually (gt_mem_nhds (show max t 0 < max t 0 + 1 by linarith))).mono
      (fun x hx => ⟨le_max_right _ _,le_of_lt hx⟩)⟩)

lemma derH (ht : 0 < t) : HasDerivAt (H K) (K t) t := by
  have ha := intervalIntegral.integral_hasDerivAt_right (h.localInt t ht.le)
    (h.cont.stronglyMeasurableAtFilter isOpen_Ioi t ht) (h.cont.continuousAt (Ioi_mem_nhds ht))
  exact ha.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun _ hu => H_of_pos hu.le)

lemma concH : ConcaveOn ℝ (Ici 0) (H K) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) h.contH.continuousOn
  · rw [interior_Ici]
    exact fun _ hx => (h.derH hx).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(h.derH hx).deriv,(h.derH hy).deriv]
  exact h.anti hx hy hxy

end Decreasing

end Kernels
