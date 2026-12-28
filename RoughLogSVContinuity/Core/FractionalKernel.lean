import RoughLogSVContinuity.Core.ResolventBridge
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
/-!
The fractional kernel (2), including its classical endpoint. The value
at 0 for α < 1 is the real-power convention of Lean, used only on null
sets. The first-kind resolvent identity is asserted for positive t.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace RoughLogSVAudit
open RoughLogSVConjecture45

def K (p : ModelParams) (t : ℝ) : ℝ :=
  t ^ (p.α - 1) / Real.Gamma p.α

/-- Square integrability at the singular endpoint follows from H > 0. -/
theorem K_square_integrable (p : ModelParams) :
    IntegrableOn (fun t => (K p t)^2) (Icc 0 p.T) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ ((p.α - 1) * 2)) (Icc 0 p.T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le p.hT_pos.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith [p.α_gt_half])
  apply (hi.integrable.div_const ((Real.Gamma p.α)^2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [K]
  rw [div_pow, Real.rpow_mul ht.1, Real.rpow_two]

private theorem beta_pair {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (∫ x in (0 : ℝ)..1, x^(-a) * (1-x)^(a-1)) =
      Real.Gamma (1-a) * Real.Gamma a := by
  apply Complex.ofReal_injective
  have h : Complex.betaIntegral (↑(1-a) : ℂ) (↑a : ℂ) =
      ↑(Real.Gamma (1-a) * Real.Gamma a) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using sub_pos.mpr hb)
        (by simpa using ha), ← Complex.ofReal_add, sub_add_cancel, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one, Complex.ofReal_one,
        div_one, Complex.ofReal_mul]
  rw [← h, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
  push_cast
  ring_nf

/-- The claimed K * L = 1 in (9) for every positive time. -/
theorem resolvent_identity (p : ModelParams) {t : ℝ} (ht : 0 < t) :
    (∫ r in Icc 0 t, K p (t-r) ∂RL p) = 1 := by
  by_cases ha : p.α < 1
  · rw [RL_integral p ha ht.le]
    let F := fun r => K p (t-r) * r^(-p.α) / Real.Gamma (1-p.α)
    have hsub := intervalIntegral.smul_integral_comp_mul_left F t (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at hsub
    change (∫ r in (0:ℝ)..t, F r) = 1
    rw [← hsub]
    have hpow : t * t^(p.α-1) * t^(-p.α) = 1 := by
      calc
        _ = t ^ (1:ℝ) * t^(p.α-1) * t^(-p.α) := by rw [Real.rpow_one]
        _ = 1 := by rw [← Real.rpow_add ht, ← Real.rpow_add ht, show (1:ℝ)+(p.α-1)+ -p.α = 0 by ring, Real.rpow_zero]
    have hΓ := (Real.Gamma_pos_of_pos p.α_pos).ne'
    have hΓ' := (Real.Gamma_pos_of_pos (sub_pos.mpr ha)).ne'
    calc
      _ = ∫ x in (0:ℝ)..1, x^(-p.α) * (1-x)^(p.α-1) /
            (Real.Gamma (1-p.α) * Real.Gamma p.α) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
        dsimp only [F, K]
        rw [show t-t*x = t*(1-x) by ring,
          Real.mul_rpow ht.le (sub_nonneg.mpr hx.2), Real.mul_rpow ht.le hx.1]
        calc
          _ = (t * t^(p.α-1) * t^(-p.α)) *
              (x^(-p.α) * (1-x)^(p.α-1) / (Real.Gamma (1-p.α) * Real.Gamma p.α)) := by ring
          _ = _ := by rw [hpow, one_mul]
      _ = 1 := by
        rw [intervalIntegral.integral_div, beta_pair p.α_pos ha, div_self (mul_ne_zero hΓ' hΓ)]
  · have hα : p.α = 1 := le_antisymm p.α_le_one (le_of_not_gt ha)
    rw [RL, ite_eq_right ha, setIntegral_dirac,
        ite_eq_left (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.le⟩)]
    simp [K, hα]

end RoughLogSVAudit
