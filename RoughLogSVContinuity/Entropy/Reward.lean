import RoughLogSVContinuity.Entropy.Bands
import RoughLogSVContinuity.Entropy.ChooseShift

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

lemma reward (hc : CM k) (hn : Nonzero k) (hk : LocSq k) (ht : t ≤ 1) (hl : rad n ≤ t)
    (hs : s ∈ Ioc (t-rad (n+1)) t) :
    wgt k n ≤ ip (shift k n t) (lagAt k s) := by
  have hb : 0 ≤ band k n := by
    rw [← arm_energy hc hk ht hl,energy_sq]
    exact integral_nonneg fun _ => sq_nonneg _
  have he : wgt k n = height k n * en (arm k n t) := by
    rw [arm_energy hc hk ht hl,wgt,height]
    rcases hb.eq_or_lt with h|h
    · simp [← h]
    have hh := Real.sqrt_pos.mpr h
    field_simp
    rw [Real.sq_sqrt hb]
  rw [he,energy_sq,← integral_const_mul]
  refine integral_mono_ae (((arm_ok hc hk ht n).sq.integrable_sq).const_mul _)
    ((shift_ok hc hk ht n).sq.integrable_mul (lag_ok hc hk (hs.2.trans ht)).sq) ?_
  refine ae_of_all _ fun u => ?_
  by_cases h : u ∈ Ioc (t-rad n) (t-rad (n+1))
  · have hu := h.2.trans_lt hs.1
    have hut := hu.trans_le hs.2
    have hpos := tsub_pos_of_lt hu
    have hpos' := tsub_pos_of_lt hut
    have ha : lagAt k t u ≤ lagAt k s u := by
      rw [lagAt,lagAt,onAxis_pos _ hpos',onAxis_pos _ hpos]
      exact (cm_order hc hn).2 (NNReal.coe_pos.mpr hpos) (NNReal.coe_pos.mpr hpos')
        (NNReal.coe_le_coe.mpr (tsub_le_tsub_right hs.2 _))
    have hx := mul_le_mul_of_nonneg_left ha (shift_pos hc hn n t u)
    rw [shift,arm,indicator_of_mem h] at hx
    simp only [shift,arm,indicator_of_mem h,sq,mul_assoc] at *
    exact hx
  simp [shift,arm,indicator_of_notMem h]

def tip (u : ℝ≥0) (n : ℕ) (i : Fin (N n)) := u + ((i.val:ℝ≥0)+1)*rad n
lemma tip_right (u : ℝ≥0) (i : Fin (N (n+1))) : tip u (n+1) i ≤ u + rad n := by
  have h : (i.val:ℝ≥0)+1 ≤ N (n+1) := by exact_mod_cast i.isLt
  exact add_le_add_right ((mul_le_mul_left h _).trans (fit n)) _
lemma tip_sub (u : ℝ≥0) (i : Fin (N n)) : tip u n i - rad n = u + (i.val:ℝ≥0)*rad n := by
  rw [tip,add_mul,one_mul,← add_assoc,add_tsub_cancel_right]
lemma tip_lo (u : ℝ≥0) (i : Fin (N n)) : rad n ≤ tip u n i := by
  rw [tip,add_mul,one_mul];exact le_add_self.trans le_add_self
lemma tip_order (u : ℝ≥0) {i j : Fin (N n)} (h : i < j) : tip u n i ≤ tip u n j - rad n := by
  rw [tip_sub,tip]
  have hi : (i.val:ℝ≥0)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  gcongr
lemma sep_ip (k : ℝ → ℝ) (ha : ∀ x, u < x → a x = 0) (i : Fin (N n)) :
    ip a (shift k n (tip u n i)) = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
  simp only [Pi.zero_apply]
  rcases lt_or_ge u s with h|h
  · rw [ha s h,zero_mul]
  rw [outside (t := tip u n i) (s := s) (n := n) k (fun h' => h'.1.not_ge (by rw [tip_sub];exact h.trans le_self_add)),mul_zero]

lemma sep_pair (k : ℝ → ℝ) (u : ℝ≥0) (i j : Fin (N n)) (h : i ≠ j) :
    ip (shift k n (tip u n i)) (shift k n (tip u n j)) = 0 := by
  wlog h' : i < j generalizing i j
  · rw [ip_comm];exact this j i h.symm (lt_of_le_of_ne (le_of_not_gt h') h.symm)
  refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
  simp only [Pi.zero_apply]
  by_cases hs : s ∈ Ioc (tip u n i-rad n) (tip u n i-rad (n+1))
  · rw [outside (s := s) (t := tip u n j) (n := n) k (fun hh =>
      hh.1.not_ge ((hs.2.trans tsub_le_self).trans (tip_order u h'))),mul_zero]
  rw [outside k hs,zero_mul]

end Entropy
