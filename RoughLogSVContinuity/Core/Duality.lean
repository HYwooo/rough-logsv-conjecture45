import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic adjoint identity for a finite first-kind resolvent.
    K need not be bounded or positive. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DirectSV

def causal (T : ℝ) (K : ℝ → ℝ) := (Icc 0 T).indicator K
def W (T : ℝ) (L : Measure ℝ) (s : ℝ) := 2 * ∫ r in Icc 0 (T-s), (T-s-r) ∂L

structure Resolves (T : ℝ) (K : ℝ → ℝ) (L : Measure ℝ) : Prop where
  pos : 0 < T
  int : IntegrableOn K (Icc 0 T)
  fin : L (Icc 0 T) ≠ ⊤
  convolution : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ r in Icc 0 t, K (t-r) ∂L) = 1

variable {T : ℝ} {K : ℝ → ℝ} {L : Measure ℝ}

theorem shifted_int (hk : IntegrableOn K (Icc 0 T)) (s : ℝ) :
    Integrable (fun t => causal T K (t-s)) volume :=
  (measurePreserving_sub_right volume s).integrable_comp_of_integrable
    (hk.integrable_indicator measurableSet_Icc)

private def ramp (T x : ℝ) := 2 * min T (max 0 (T-x))

private lemma ramp_norm (ht : 0 < T) (x : ℝ) : ‖ramp T x‖ ≤ 2*T := by
  have h : 0 ≤ ramp T x := mul_nonneg (by norm_num) (le_min ht.le (le_max_left _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)

private lemma ramp_zero (ht : 0 < T) {x : ℝ} (hx : T ≤ x) : ramp T x = 0 := by
  simp [ramp, max_eq_left (sub_nonpos.mpr hx), min_eq_right ht.le]

private lemma ramp_eq (x : ℝ) (h : x ∈ Icc 0 T) : ramp T x = 2*(T-x) := by
  rw [ramp, max_eq_right (sub_nonneg.mpr h.2), min_eq_right (sub_le_self _ h.1)]

private lemma weight_extend (ht : 0 < T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    (∫ r in Icc 0 T, ramp T (x+r) ∂L) = W T L x := by
  unfold W
  rw [← integral_const_mul]
  trans ∫ r in Icc 0 (T-x), ramp T (x+r) ∂L
  · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_right (sub_le_self _ hx.1)) ?_
    rintro r ⟨hr,hr'⟩
    have hb : T-x < r := lt_of_not_ge (fun h => hr' ⟨hr.1,h⟩)
    exact ramp_zero ht (by linarith)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    dsimp only
    rw [ramp_eq _ (show x+r ∈ Icc 0 T from ⟨add_nonneg hx.1 hr.1, by linarith [hr.2]⟩)]
    ring

private theorem conv_extend {x : ℝ} (hx : x ∈ Icc 0 T) :
    (∫ r in Icc 0 T, causal T K (x-r) ∂L) = ∫ r in Icc 0 x, K (x-r) ∂L := by
  trans ∫ r in Icc 0 x, causal T K (x-r) ∂L
  · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_right hx.2) ?_
    rintro r ⟨hr,hr'⟩
    have hb : x < r := lt_of_not_ge (fun h => hr' ⟨hr.1,h⟩)
    exact indicator_of_notMem (show x-r ∉ Icc 0 T from fun h => by linarith [h.1]) _
  · apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    exact indicator_of_mem (show x-r ∈ Icc 0 T from
      ⟨sub_nonneg.mpr hr.2,(sub_le_self _ hr.1).trans hx.2⟩) _

private lemma right_mass (h : Resolves T K L) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∫ u : ℝ, ramp T (s+u) * (∫ r in Icc 0 T, causal T K (u-r) ∂L)) = (T-s)^2 := by
  let H := fun u => ramp T (s+u) * (∫ r in Icc 0 T, causal T K (u-r) ∂L)
  have ht := sub_nonneg.mpr hs.2
  have eq : (∫ u : ℝ, H u) = ∫ u in Icc 0 (T-s), H u := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rcases lt_or_ge u 0 with hu0 | hu0
    · have hz : (∫ r in Icc 0 T, causal T K (u-r) ∂L) = 0 := by
        trans ∫ _r in Icc 0 T, (0:ℝ) ∂L
        · apply setIntegral_congr_fun measurableSet_Icc
          intro r hr
          exact indicator_of_notMem (show u-r ∉ Icc 0 T from
            fun h' => by linarith [h'.1, hr.1]) _
        · simp
      simp [H,hz]
    · have hu' : T-s < u := lt_of_not_ge (fun h' => hu ⟨hu0,h'⟩)
      simp [H, ramp_zero h.pos (show T ≤ s+u by linarith)]
  change (∫ u : ℝ, H u) = _
  rw [eq, integral_Icc_eq_integral_Ioc]
  trans ∫ u in Ioc 0 (T-s), (2*(T-s-u))
  · apply integral_congr_ae
    have hi := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (sub_le_self _ hs.1)) h.convolution
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hi] with u hu hiu
    have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans (sub_le_self _ hs.1)⟩
    dsimp only [H]
    rw [conv_extend huT, hiu, mul_one, ramp_eq _ (show s+u ∈ Icc 0 T from
      ⟨add_nonneg hs.1 hu.1.le, by linarith [hu.2]⟩)]
    ring
  · rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (T-s),
        sub_self, sub_zero, integral_id]
    ring

/-- Testing a single impulse at s produces exactly the quadratic weight. -/
theorem adjoint (h : Resolves T K L) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∫ t in Icc 0 T, W T L t * causal T K (t-s)) = (T-s)^2 := by
  let ν := L.restrict (Icc 0 T)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr h.fin
  let F := fun t r : ℝ => ramp T (t+r) * causal T K (t-s)
  let G := fun u r : ℝ => ramp T (s+u) * causal T K (u-r)
  have hF : Integrable (Function.uncurry F) (volume.prod ν) :=
    ((shifted_int h.int s).comp_fst ν).bdd_mul
      (f := fun z : ℝ × ℝ => ramp T (z.1+z.2)) (by unfold ramp; fun_prop)
      (Eventually.of_forall fun _ => ramp_norm h.pos _)
  have hk : Integrable (causal T K) volume := h.int.integrable_indicator measurableSet_Icc
  have hG : Integrable (Function.uncurry G) (volume.prod ν) :=
    ((measurePreserving_sub_prod volume ν).integrable_comp_of_integrable
      (hk.comp_fst ν)).bdd_mul (f := fun z : ℝ × ℝ => ramp T (s+z.1))
        (by unfold ramp; fun_prop) (Eventually.of_forall fun _ => ramp_norm h.pos _)
  have hslice (r : ℝ) : (∫ t, F t r) = ∫ u, G u r := by
    rw [← integral_add_right_eq_self (fun t => F t r) (s-r)]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    dsimp only [F,G]
    rw [show u + (s-r) + r = s + u by ring, show u + (s-r) - s = u - r by ring]
  calc
    _ = ∫ t in Icc 0 T, ∫ r, F t r ∂ν := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [F,ν]
      rw [integral_mul_const, weight_extend h.pos ht]
    _ = ∫ t : ℝ, ∫ r, F t r ∂ν := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rcases lt_or_ge t 0 with ht0|ht0
      · have hn : t-s ∉ Icc 0 T := fun hh => by linarith [hh.1,hs.1]
        simp [F, causal, indicator_of_notMem hn]
      · have hgt : T < t := lt_of_not_ge (fun ht' => ht ⟨ht0,ht'⟩)
        trans ∫ _r, (0 : ℝ) ∂ν
        · apply setIntegral_congr_fun measurableSet_Icc
          intro r hr
          simp [F, ramp_zero h.pos (show T ≤ t+r by linarith [hr.1])]
        · simp
    _ = ∫ u : ℝ, ∫ r, G u r ∂ν := by
      rw [integral_integral_swap hF, integral_integral_swap hG]
      simp_rw [hslice]
    _ = _ := by
      simp only [G, integral_const_mul, ν]
      exact right_mass h hs

end DirectSV
