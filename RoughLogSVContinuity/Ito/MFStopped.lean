/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from MathFinLib/Probability/Brownian/SDE/VolterraExistence.lean,
d8ce8e5fcb7e7a22e44f333b457789a32c0b8bd0. Changes: allow two different
coefficient pairs, requiring the Lipschitz estimates only before a stop.
-/
module
public import MathFinLib.Probability.Brownian.SDE.VolterraExistence
import all MathFinLib.Probability.Brownian.SDE.VolterraExistence

public section
noncomputable section
namespace MathFinLib.FilteredIto
open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg stronglyAdapted_of_ae_eq)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal
variable {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {K : ℝ≥0 → ℝ} {b b' : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ σ' : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {T : ℝ≥0}

theorem IsVolterraSolution.eq_before {g X Y : ℝ≥0 → Ω → ι → ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hKm : Measurable K)
    (hK : ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T) (n : ℕ)
    (hτb : ∀ ω s, 0 < s → s ≤ τ ω → ‖X s ω - Y s ω‖ ≤ n)
    (L : ℝ≥0) (hL : ∀ s ω, 0 < s → s ≤ τ ω →
      ‖b s (X s ω) - b' s (Y s ω)‖ₑ ≤ L * ‖X s ω - Y s ω‖ₑ ∧
      ‖σ s (X s ω) - σ' s (Y s ω)‖ₑ ≤ L * ‖X s ω - Y s ω‖ₑ)
    (hX : IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T g X)
    (hY : IsVolterraSolution hB (convCoeff K b') (convCoeff K σ') T g Y) :
    ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂μ, t ≤ τ ω → X t ω - Y t ω = 0 := by
  obtain ⟨C, hCt, hC⟩ := exists_lintegral_volterra_rpow_le (ι := ι) hB hBc (p := 2) le_rfl T
  set D : ℝ≥0 → Ω → ι → ℝ := fun t ω ↦ X t ω - Y t ω with hD
  have hDj : Measurable (Function.uncurry D) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hX.continuous ω).sub (hY.continuous ω)) fun t ↦ (((hX.adapted t).sub (hY.adapted t)).mono (ℱ.le t)).measurable
  change ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂μ, t ≤ τ ω → D t ω = 0
  set E : ℝ≥0 → Ω → ι → ℝ := fun s ω ↦ stopFactor (τ) (s, ω) • D s ω with hE
  have hEj : Measurable (Function.uncurry E) :=
    ((measurable_stopFactor (hτ)).mono ℱ.predictable_le_prod le_rfl).smul hDj
  set u : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, ‖E s ω‖ₑ ^ (2 : ℝ) ∂μ with hu
  have hEle (s : ℝ≥0) (ω : Ω) (hs : 0 < s) : ‖E s ω‖ ≤ n := by
    simp only [hE, stopFactor_apply]
    split_ifs with h
    · rw [one_smul]
      exact hτb ω s hs h
    · rw [zero_smul, norm_zero]
      exact Nat.cast_nonneg n
  have huM (s : ℝ≥0) (hs : 0 < s) (_ : s ≤ T) : u s ≤ (n : ℝ≥0∞) ^ (2 : ℝ) := by
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ two_pos.le).trans_eq (by
      rw [lintegral_const, measure_univ, mul_one])
    rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hEle s ω hs)
  have hstep (t : ℝ≥0) (ht : t ≤ T) : u t ≤ C * (L : ℝ≥0∞) ^ (2 : ℝ)
      * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * u s ∂timeMeasure := by
    set β : ℝ≥0 → Ω → ι → ℝ := fun s ω ↦
      stopFactor (τ) (s, ω) • (b s (X s ω) - b' s (Y s ω)) with hβdef
    set γ : ℝ≥0 → Ω → ι → J → ℝ := fun s ω ↦
      stopFactor (τ) (s, ω) • (σ s (X s ω) - σ' s (Y s ω)) with hγdef
    set a : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ if s = 0 then ⊤ else L * ‖E s ω‖ₑ with hadef
    have hle (s : ℝ≥0) (ω : Ω) (hs : s ≤ τ ω) :
        stopFactor (τ) (s, ω) = 1 ∧ s ≤ T :=
      ⟨by rw [stopFactor_apply, ite_eq_left hs], hs.trans (hτT ω)⟩
    have h0 (s : ℝ≥0) (ω : Ω) (hs : ¬s ≤ τ ω) : stopFactor (τ) (s, ω) = 0 := by
      rw [stopFactor_apply, ite_eq_right hs]
    have hβa (s : ℝ≥0) (ω : Ω) : ‖β s ω‖ₑ ≤ a s ω := by
      by_cases hs : s ≤ τ ω
      · obtain ⟨h1, h2⟩ := hle s ω hs
        simp only [hβdef, hadef, hE, h1, one_smul]
        by_cases hz : s = 0
        · simp [hz]
        rw [ite_eq_right hz]
        exact (hL s ω (pos_of_ne_zero hz) hs).1
      · simp only [hβdef, h0 s ω hs, zero_smul, eNorm_zero]
        exact zero_le
    have hγa (s : ℝ≥0) (ω : Ω) : ‖γ s ω‖ₑ ≤ a s ω := by
      by_cases hs : s ≤ τ ω
      · obtain ⟨h1, h2⟩ := hle s ω hs
        simp only [hγdef, hadef, hE, h1, one_smul]
        by_cases hz : s = 0
        · simp [hz]
        rw [ite_eq_right hz]
        exact (hL s ω (pos_of_ne_zero hz) hs).2
      · simp only [hγdef, h0 s ω hs, zero_smul, eNorm_zero]
        exact zero_le
    have hsub (i : ι) (j : J) : PathwiseSquareIntegrable ℱ t fun s ω ↦
        convCoeff K σ t s (X s ω) i j - convCoeff K σ' t s (Y s ω) i j :=
      (hX.diffusion t ht i j).sub (hY.diffusion t ht i j)
    have hγ (i : ι) (j : J) :
        PathwiseSquareIntegrable ℱ t fun s ω ↦ K (t - s) * γ s ω i j := by
      have e : (fun s ω ↦ K (t - s) * γ s ω i j) = fun s ω ↦ stopFactor (τ) (s, ω)
          * (convCoeff K σ t s (X s ω) i j - convCoeff K σ' t s (Y s ω) i j) := by
        funext s ω
        simp only [hγdef, convCoeff, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [e]
      exact (hsub i j).stopFactor_mul (hτ)
    have ha : Measurable (Function.uncurry a) := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const (hEj.eNorm.const_mul _)
    have h1 := hC t ht (fun s ↦ K (t - s)) β γ a
      (hKm.comp (measurable_const.sub measurable_id)) ha hβa hγa hγ
    rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, ENNReal.rpow_zero, mul_one] at h1
    have h2 : ∀ᵐ ω ∂μ, t ≤ τ ω → (fun i ↦ ∫ s in Ioc 0 t, K (t - s) * β s ω i ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω) = D t ω := by
      have h3 (i : ι) (j : J) := localItoMod_sub (hB.filtered j) (hBc j)
        (hX.diffusion t ht i j) (hY.diffusion t ht i j) (hsub i j)
      have h4 (i : ι) (j : J) := localItoMod_eq_until (hB.filtered j) (hBc j) (hsub i j)
        (hγ i j) (hτ) (ae_of_all _ fun ω s _ hs ↦ by
          simp only [hγdef, (hle s ω hs).1, convCoeff, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, mul_sub, one_mul])
      filter_upwards [hX.equation t ht, hY.equation t ht,
        ae_all_iff.2 fun i ↦ ae_all_iff.2 (h3 i),
        ae_all_iff.2 fun i ↦ ae_all_iff.2 (h4 i)] with ω eX eY e3 e4 htτ
      funext i
      have hdrift : ∫ s in Ioc 0 t, K (t - s) * β s ω i ∂timeMeasure
          = (∫ s in Ioc 0 t, convCoeff K b t s (X s ω) i ∂timeMeasure)
            - ∫ s in Ioc 0 t, convCoeff K b' t s (Y s ω) i ∂timeMeasure := by
        rw [← integral_sub (hX.drift t ht i ω) (hY.drift t ht i ω)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [hβdef, (hle s ω (hs.2.trans htτ)).1, convCoeff, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul, mul_sub, one_mul]
      have hnoise : ∑ j, localItoMod (hB.filtered j) (hγ i j) t ω
          = (∑ j, localItoMod (hB.filtered j) (hX.diffusion t ht i j) t ω)
            - ∑ j, localItoMod (hB.filtered j) (hY.diffusion t ht i j) t ω := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← e4 i j t le_rfl htτ, e3 i j t le_rfl]
      simp only [hD, Pi.sub_apply]
      rw [eX i, eY i, hdrift, hnoise]
      ring
    have h5 : u t ≤ C * ∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2
        * ∫⁻ ω, a s ω ^ (2 : ℝ) ∂μ ∂timeMeasure := by
      refine le_trans (lintegral_mono_ae ?_) h1
      filter_upwards [h2] with ω h
      refine ENNReal.rpow_le_rpow ?_ two_pos.le
      by_cases htτ : t ≤ τ ω
      · rw [h htτ]
        simp only [hE, (hle t ω htτ).1, one_smul, le_refl]
      · simp only [hE, h0 t ω htτ, zero_smul, eNorm_zero]
        exact zero_le
    refine h5.trans_eq ?_
    have h6 (s : ℝ≥0) (hs : 0 < s) : ∫⁻ ω, a s ω ^ (2 : ℝ) ∂μ = (L : ℝ≥0∞) ^ (2 : ℝ) * u s := by
      simp only [hadef, ite_eq_right hs.ne', ENNReal.mul_rpow_of_nonneg _ _ two_pos.le]
      exact lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg two_pos.le ENNReal.coe_ne_top)
    have heq : (∫⁻ s in Ioc 0 t, ‖K (t - s)‖ₑ ^ 2 * ∫⁻ ω, a s ω ^ (2 : ℝ) ∂μ ∂timeMeasure) =
        ∫⁻ s in Ioc 0 t, (L : ℝ≥0∞) ^ (2 : ℝ) * (‖K (t - s)‖ₑ ^ 2 * u s) ∂timeMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [h6 s hs.1, mul_left_comm]
    rw [heq]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg two_pos.le ENNReal.coe_ne_top),
      mul_assoc]
  have hz := eq_zero_of_le_convolution (w := fun r ↦ ‖K r‖ₑ ^ 2) (u := u)
    (hKm.eNorm.pow_const 2) (fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top) hK
    (ENNReal.mul_ne_top hCt (ENNReal.rpow_ne_top_of_nonneg two_pos.le ENNReal.coe_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg two_pos.le (ENNReal.natCast_ne_top n)) huM hstep
  intro t ht0 ht
  have hm : Measurable fun ω ↦ ‖E t ω‖ₑ ^ (2 : ℝ) :=
    (hEj.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _
  filter_upwards [(lintegral_eq_zero_iff hm).1 (hz t ht0 ht)] with ω h htτ
  have h1 : ‖E t ω‖ₑ = 0 := (ENNReal.rpow_eq_zero_iff_of_pos two_pos).1 h
  rw [eNorm_eq_zero] at h1
  simpa only [hE, stopFactor_apply, ite_eq_left htτ, one_smul] using h1

end MathFinLib.FilteredIto
