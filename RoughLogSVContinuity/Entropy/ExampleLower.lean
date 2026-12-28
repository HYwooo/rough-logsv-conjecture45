import RoughLogSVContinuity.Entropy.ExampleCM
import RoughLogSVContinuity.Entropy.LowerSeries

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

namespace Example
variable {n i : ℕ}

lemma shrink (n : ℕ) : 2 * rad (n+1) ≤ rad n := by
  refine le_trans (mul_le_mul_left ?_ _) (fit n)
  norm_cast
  exact le_self_pow₀ (by decide) (by have := lp (n+1);omega : 16 * L (n+1) ≠ 0)

lemma rco (n : ℕ) : (rad n:ℝ) = (speed n)⁻¹ := by simp [rad,speed]

lemma shell (n : ℕ) : (b n)^2 ≤ band rough n := by
  have hs := speed_pos n
  have hb := bpos n
  have h := ranti (Nat.le_succ n)
  have hI := ((ksq admissible.1).mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Ioc_right (rle n)))).integrable_sq
  have hJ := hI.mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Ioc (show 0 ≤ rad (n+1) from zero_le) le_rfl))
  have hsum := setIntegral_union (μ := timeMeasure) (Ioc_disjoint_Ioc_of_le (le_refl (rad (n+1))))
    measurableSet_Ioc (hI.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right h))) hJ
  rw [Ioc_union_Ioc_eq_Ioc zero_le h] at hsum
  rw [band,E,E,timeMeasureT,hsum,timeMeasureT,add_sub_cancel_left]
  have : IsFiniteMeasure (timeMeasure.restrict (Ioc (rad (n+1)) (rad n))) := by
    constructor;rw [Measure.restrict_apply_univ,timeMeasure_Ioc];finiteness
  refine le_trans (b := ∫ _ in Ioc (rad (n+1)) (rad n), (2*b n*Real.sqrt (speed n))^2 ∂timeMeasure)
    ?_ (integral_mono_ae (integrable_const _) hJ ?_)
  · rw [setIntegral_const,measureReal_def,timeMeasure_Ioc,ENNReal.toReal_ofReal
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),smul_eq_mul,mul_pow,Real.sq_sqrt hs.le]
    have hr : (2:ℝ) * rad (n+1) ≤ rad n := by exact_mod_cast shrink n
    have h' : (rad n:ℝ) * speed n = 1 := by rw [rco,inv_mul_cancel₀ hs.ne']
    have hj := mul_le_mul_of_nonneg_right hr hs.le
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ 4*((rad n:ℝ) - rad (n+1))*speed n by linarith) (sq_nonneg (b n))]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
  refine pow_le_pow_left₀ (by positivity) (lower n
    (NNReal.coe_pos.mpr ((rp _).trans hs'.1)) ?_) 2
  rw [mul_comm,← le_div_iff₀ hs,one_div,← rco]
  exact NNReal.coe_le_coe.mpr hs'.2

theorem divergent : ¬ BandsFinite rough := by
  intro h
  have hf : Summable (fun i : ℕ => 1/((i:ℝ)+1)) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) h
    rw [wgt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (shell i)) (pp i).le)
    rw [price,b,one_div (2:ℝ),inv_pow,← mul_div_assoc,mul_inv_cancel₀ (by positivity)]
  have ht := tendsto_sum_nat_add (f := fun i : ℕ => 1/((i:ℝ)+1))
  obtain ⟨n,hn,h'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))).exists
  refine (not_le.mpr h') ?_
  refine le_trans (b := ∑ _i ∈ Finset.range n, 1/(2*(n:ℝ))) ?_ (le_trans ?_
    (((summable_nat_add_iff n).mpr hf).sum_le_tsum (Finset.range n) (fun i _ => by positivity)))
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];exact le_of_eq (by field_simp)
  refine Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) ?_
  have := Finset.mem_range.mp hi
  push_cast;linarith [(show (i:ℝ)+1 ≤ n by exact_mod_cast this)]

theorem impossible (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ¬ HasVol p admissible.1 hB :=
  fun he => divergent (bands_necessary admissible.2.1 admissible.2.2 hw h0 he)

end Example

end Entropy
