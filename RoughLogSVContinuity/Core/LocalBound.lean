import RoughLogSVContinuity.Core.TruncSV

open MeasureTheory Filter Set RoughLogSVConjecture45 Function
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

private lemma scalar_bound (w y v H J U δ : ℝ) (hd : 0 < δ) (hw : w^2 ≤ H)
    (hy : y^2 ≤ U) (hv : v^2 ≤ J) :
    |w+v-y| ≤ δ*(1+2*(H+U)) + (1+δ⁻¹)*min 1 |w-y| + δ⁻¹*J := by
  have aux (x a : ℝ) (ha : 0 < a) : |x| ≤ a*x^2+a⁻¹ := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add, mul_inv_cancel₀ ha.ne']
    have hh : (a*|x|)^2 = (a*x)^2 := by rw [mul_pow, sq_abs, mul_pow]
    nlinarith [sq_nonneg (a*|x|-1), sq_nonneg (a*x)]
  have h1 : |v| ≤ δ + δ⁻¹*J := by
    have h := aux v δ⁻¹ (by positivity)
    rw [inv_inv] at h
    linarith [mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hd.le)]
  have h2 : |w-y| ≤ δ*(2*(H+U)) + (1+δ⁻¹)*min 1 |w-y| := by
    rcases le_total 1 |w-y| with h|h
    · rw [min_eq_left h]
      have ht : (w-y)^2 ≤ 2*(H+U) := by nlinarith [sq_nonneg (w+y)]
      linarith [aux (w-y) δ hd, mul_le_mul_of_nonneg_left ht hd.le]
    rw [min_eq_right h]
    have h' : 0 ≤ H + U := add_nonneg ((sq_nonneg _).trans hw) ((sq_nonneg _).trans hy)
    linarith [mul_nonneg hd.le h', mul_nonneg (inv_nonneg.mpr hd.le) (abs_nonneg (w-y))]
  rw [show w+v-y = w-y+v by ring]
  linarith only [abs_add_le (w-y) v, h1, h2]

def D (C T : ℝ) := 8 * Real.exp (C*(T+1))
def budget (C T U e : ℝ) := (1 + 2 * (D C T * (e + 1) + U)) + D C T

lemma split_cell (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
    (g : Grid p.T) (t : ℝ) (ω : Ω) :
    approxVol p B σ g ω t = completed p B σ g t ω + weighted p B σ g (restZ p g t) ω := by
  unfold approxVol completed weighted
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold doneZ restZ
  split <;> simp

theorem local_estimate [IsProbabilityMeasure Q] (hk : Measurable p.K) (B : Drivers Q)
    {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ) (hj : Joint σ)
    {A : Set Ω} (hA : MeasurableSet A) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hb : ∀ ω ∈ A, ∀ t ∈ Icc 0 p.T, boundFn p (σ ω t) ≤ C)
    (hy : ∀ ω ∈ A, ∀ t ∈ Icc 0 p.T, (σ ω t - p.σ₀)^2 ≤ U)
    (g : Grid p.T) {t : ℝ} (ht : t ∈ Icc 0 p.T) {δ : ℝ} (hd : 0 < δ) :
    Integrable (residual p B σ g t) (Q.restrict A) ∧
      (∫ ω in A, residual p B σ g t ω ∂Q) ≤
        δ * budget C p.T U (energy g (doneZ p g t)) +
        (1+δ⁻¹) * (∫ ω, obs p B σ g t ω ∂Q) +
        (δ⁻¹ * D C p.T) * energy g (restZ p g t) := by
  obtain ⟨H,hH,hHn,eH,bH⟩ := sq_majorant B hσ hC hb g (doneZ p g t) zero_lt_one
  obtain ⟨J,hJ,hJn,eJ,bJ⟩ := sq_majorant B hσ hC hb g (restZ p g t) (sq_pos_of_pos hd)
  have hm := field_meas hk B hσ hj g
  have ho : Integrable (obs p B σ g t) Q :=
    Integrable.mono' (integrable_const (1:ℝ)) (section_meas hm.2 t).aestronglyMeasurable
      (Eventually.of_forall (obs_bound B σ g t))
  let f := fun ω => δ*(1+2*(H ω+U)) + (1+δ⁻¹)*obs p B σ g t ω + δ⁻¹*J ω
  have hL : Integrable (fun ω => δ*(1+2*(H ω+U))) Q :=
    ((integrable_const _).add ((hH.add (integrable_const _)).const_mul _)).const_mul _
  have hR := ho.const_mul (1+δ⁻¹)
  have hf : Integrable f Q := (hL.add hR).add (hJ.const_mul _)
  have hnn (ω : Ω) : 0 ≤ f ω := by
    have := hHn ω
    have := hJn ω
    have hx : 0 ≤ obs p B σ g t ω := le_min zero_le_one (abs_nonneg _)
    unfold f
    positivity
  have hle : ∀ᵐ ω ∂Q.restrict A, residual p B σ g t ω ≤ f ω := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    unfold residual
    rw [split_cell]
    exact scalar_bound _ _ _ _ _ _ _ hd (bH ω hω) (hy ω hω t ht) (bJ ω hω)
  have hi : Integrable (residual p B σ g t) (Q.restrict A) := by
    apply hf.integrableOn.mono' (section_meas hm.1 t).aestronglyMeasurable
    filter_upwards [hle] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ residual p B σ g t ω from abs_nonneg _)]
  refine ⟨hi, (integral_mono_ae hi hf.integrableOn hle).trans
    ((setIntegral_le_integral hf (Eventually.of_forall hnn)).trans ?_)⟩
  have eq : (∫ ω, δ*(1+2*(H ω+U)) ∂Q) = δ*(1+2*((∫ ω, H ω ∂Q)+U)) := by
    have hp : Integrable (fun ω => 2 * (H ω + U)) Q :=
      (hH.add (integrable_const _)).const_mul _
    rw [integral_const_mul, integral_add (integrable_const _) hp,
      integral_const_mul, integral_add hH (integrable_const _)]
    simp
  unfold f
  have hLR : Integrable (fun ω => δ*(1+2*(H ω+U)) + (1+δ⁻¹)*obs p B σ g t ω) Q := hL.add hR
  rw [integral_add hLR (hJ.const_mul _), integral_add hL hR, eq,
    integral_const_mul, integral_const_mul, eH, eJ]
  unfold budget D
  apply le_of_eq
  have hiδ : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hd.ne'
  linear_combination (8*Real.exp (C*(p.T+1))*δ) * hiδ

end DirectSV
