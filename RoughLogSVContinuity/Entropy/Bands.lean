import RoughLogSVContinuity.Entropy.LagEnergy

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

def band (k : ℝ → ℝ) (n : ℕ) := E k (rad n) - E k (rad (n+1))
def wgt (k : ℝ → ℝ) (n : ℕ) := price n * Real.sqrt (band k n)
def height (k : ℝ → ℝ) (n : ℕ) := price n / Real.sqrt (band k n)
def arm (k : ℝ → ℝ) (n : ℕ) (t : ℝ≥0) :=
  (Ioc (t-rad n) (t-rad (n+1))).indicator (lagAt k t)
def shift (k : ℝ → ℝ) (n : ℕ) (t s : ℝ≥0) := height k n * arm k n t s
lemma wpos (k : ℝ → ℝ) (n : ℕ) : 0 ≤ wgt k n :=
  mul_nonneg (pp n).le (Real.sqrt_nonneg _)

lemma arm_ok (hc : CM k) (hk : LocSq k) (ht : t ≤ 1) (n : ℕ) :
    Adm (arm k n t) :=
  ⟨(lag_meas hc t).indicator measurableSet_Ioc,(lag_ok hc hk ht).sq.indicator measurableSet_Ioc.nullMeasurableSet⟩
lemma shift_ok (hc : CM k) (hk : LocSq k) (ht : t ≤ 1) (n : ℕ) : Adm (shift k n t) :=
  ⟨measurable_const.mul (arm_ok hc hk ht n).meas,(arm_ok hc hk ht n).sq.const_mul _⟩
lemma outside (k : ℝ → ℝ) (h : s ∉ Ioc (t-rad n) (t-rad (n+1))) :
    shift k n t s = 0 := by rw [shift,arm,indicator_of_notMem h,mul_zero]

lemma arm_energy (hc : CM k) (hk : LocSq k) (ht : t ≤ 1) (hl : rad n ≤ t) :
    en (arm k n t) = band k n := by
  have h1 := ranti (Nat.le_succ n)
  have hg (u : ℝ≥0) (hu : u ≤ t) :
      (∫ s, piece k t (t-u) s ∂timeMeasureT 1) = E k u := by
    rw [piece_eq hk ht tsub_le_self,tsub_tsub_cancel_of_le hu]
  rw [energy_sq,band,← hg _ hl,← hg _ (h1.trans hl),← integral_sub (piece_int hc hk ht _)
    (piece_int hc hk ht _)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hm := tsub_le_tsub_left h1 t
  simp only [arm,piece,indicator,mem_Ioc,mem_Ioi]
  by_cases h : t-rad n < s
  · by_cases he : t-rad (n+1) < s <;> simp [h,he,le_of_not_gt]
  have h' := not_lt.mpr ((le_of_not_gt h).trans hm)
  simp [h,h']

lemma shift_cost (hc : CM k) (hk : LocSq k) (ht : t ≤ 1) (hl : rad n ≤ t) :
    en (shift k n t) ≤ (L n:ℝ) := by
  rw [energy_sq]
  simp only [shift,mul_pow,integral_const_mul,← energy_sq,arm_energy hc hk ht hl]
  have hb : 0 ≤ band k n := by
    rw [← arm_energy hc hk ht hl,energy_sq]
    exact integral_nonneg fun _ => sq_nonneg _
  rcases hb.eq_or_lt with h|h
  · rw [← h,mul_zero];positivity
  rw [height,div_pow,Real.sq_sqrt hb,div_mul_cancel₀ _ h.ne',psq]

lemma shift_pos (hc : CM k) (hn : Nonzero k) (n : ℕ) (t s : ℝ≥0) : 0 ≤ shift k n t s := by
  have h : 0 ≤ height k n := div_nonneg (pp n).le (Real.sqrt_nonneg _)
  apply mul_nonneg h
  refine indicator_nonneg (fun u hu => ?_) s
  have hh := (cm_order hc hn).1
  rcases le_or_gt t u with h|h
  · rw [off_lag _ h]
  rw [lagAt,onAxis_pos _ (tsub_pos_of_lt h)]
  exact (hh _ (NNReal.coe_pos.mpr (tsub_pos_of_lt h))).le

end Entropy
