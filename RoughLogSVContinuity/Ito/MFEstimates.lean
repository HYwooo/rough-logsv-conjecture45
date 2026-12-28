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

theorem pi_eBound {F : Type*} [NormedAddCommGroup F] {x : ι → F} {a : ℝ≥0∞}
    (h : ∀ i, ‖x i‖ₑ ≤ a) : ‖x‖ₑ ≤ a := by
  by_cases ha : a = ∞
  · exact ha ▸ le_top
  rw [← ENNReal.toReal_le_toReal (by finiteness) ha, toReal_eNorm]
  exact (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr fun i => by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono ha (h i)

/-- Public second moment estimates specialized from the library's
Volterra existence proof. -/
theorem scalar_estimate (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (T : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ≤ T, ∀ (d : ℝ≥0 → Ω → ℝ) (f : J → ℝ≥0 → Ω → ℝ)
      (A : ℝ≥0 → Ω → ℝ≥0∞), Measurable (Function.uncurry A) →
      (∀ s ω, ‖d s ω‖ₑ ≤ A s ω) → (∀ j s ω, ‖f j s ω‖ₑ ≤ A s ω) →
      ∀ hf : ∀ j, PathwiseSquareIntegrable ℱ t (f j),
      (∫⁻ ω, ‖(∫ s in Ioc 0 t, d s ω ∂timeMeasure)
          + ∑ j, localItoMod (hB.filtered j) (hf j) t ω‖ₑ ^ 2 ∂μ)
        ≤ C * ∫⁻ s in Ioc 0 t, ∫⁻ ω, A s ω ^ 2 ∂μ ∂timeMeasure := by
  obtain ⟨C,hC,h⟩ := exists_lintegral_volterra_rpow_le (ι := Unit) hB hw (p := 2) le_rfl T
  refine ⟨C,hC,fun t ht d f A hm hd hz hf => ?_⟩
  have hi : ∀ (_ : Unit) (j : J), PathwiseSquareIntegrable ℱ t (fun s ω => 1 * f j s ω) :=
    fun _ j => by simpa only [one_mul] using hf j
  have he := h t ht (fun _ => 1) (fun s ω _ => d s ω) (fun s ω _ j => f j s ω)
    A measurable_const hm (fun s ω => ?_) (fun s ω => ?_) hi
  · simp only [show (2:ℝ)/2-1 = 0 by norm_num, ENNReal.rpow_zero,mul_one,
      one_mul,eNorm_one,one_pow,ENNReal.rpow_two] at he
    refine le_trans ?_ he
    refine lintegral_mono fun ω => ?_
    exact pow_le_pow_left' (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (fun _ : Unit => (∫ s in Ioc 0 t, d s ω ∂timeMeasure) + ∑ j, localItoMod (hB.filtered j) (hf j) t ω) ())) 2
  · exact pi_eBound fun _ => hd s ω
  · exact pi_eBound fun _ => pi_eBound fun j => hz j s ω

theorem solution_regularity (hw : ∀ j ω, Continuous fun t => B j t ω)
    {γ : ℝ} (hK : IsVolterraKernel K γ) (hL : IsLipschitzCoeff b σ)
    {x : ι → ℝ} {X : ℝ≥0 → Ω → ι → ℝ}
    (hx : IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T (fun _ _ => x) X)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hb : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ (2:ℝ) ∂μ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (∀ t ≤ T,
        ∫⁻ ω, (‖b t (X t ω)‖ₑ + ‖σ t (X t ω)‖ₑ) ^ 2 ∂μ ≤ C) ∧
      ∀ s t, s ≤ t → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ 2 ∂μ ≤ C * ((t - s : ℝ≥0) : ℝ≥0∞) ^ γ := by
  have hc (t : ℝ≥0) : PathIntegrableCoeff (convCoeff K b t) (convCoeff K σ t) t := by
    obtain ⟨L, hLc⟩ := hL t
    refine PathIntegrableCoeff.convCoeff hK.measurable (hK.integrableOn_sq t)
      hLc.measurable_drift hLc.measurable_diffusion (fun R => ⟨L * R + L, fun s hs y hy => ?_⟩)
      le_rfl
    have h : (L : ℝ) * (‖y‖ + 1) ≤ L * R + L := by
      rw [mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hy L.2) le_rfl
    exact ⟨(hLc.norm_drift_le hs y).trans h, (hLc.norm_diffusion_le hs y).trans h⟩
  obtain ⟨U,hu⟩ := exists_lintegral_volterraPart_increment_le (hc := hc)
    (hB := hB) hw hK hL (p := 2) le_rfl T hM
  obtain ⟨D,hD,hd⟩ := exists_lintegral_coeff_rpow_le (μ := μ) hL (p := 2) one_le_two T
  refine ⟨D * (M+1) + U, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hD
    (ENNReal.add_ne_top.mpr ⟨hM,ENNReal.one_ne_top⟩),ENNReal.coe_ne_top⟩, ?_,?_⟩
  · intro t ht
    have h := (hd X t ht ((hx.adapted t).measurable.mono (ℱ.le _) le_rfl)).trans
      (mul_le_mul' le_rfl (add_le_add (hb _ ht) le_rfl))
    rw [show (fun ω => (‖b t (X t ω)‖ₑ + ‖σ t (X t ω)‖ₑ)^2) =
      (fun ω => (‖b t (X t ω)‖ₑ + ‖σ t (X t ω)‖ₑ)^(2:ℝ)) by simp]
    exact h.trans le_self_add
  · intro s t hst ht
    have h := hu X hx.adapted hx.continuous hb s t hst ht
    rw [div_self (two_ne_zero' ℝ),mul_one] at h
    refine le_trans ?_ (h.trans (mul_le_mul' le_add_self le_rfl))
    refine lintegral_mono_ae ?_
    filter_upwards [hx.equation s (hst.trans ht),hx.equation t ht] with ω hs ht'
    have he : X t ω - X s ω = volterraPart hB hc hx.adapted hx.continuous t ω -
        volterraPart hB hc hx.adapted hx.continuous s ω := by
      funext i
      rw [Pi.sub_apply,Pi.sub_apply,ht',hs,add_assoc,add_assoc,add_sub_add_left_eq_sub]
      rfl
    simp only [he,ENNReal.rpow_two,le_refl]
end MathFinLib.FilteredIto
