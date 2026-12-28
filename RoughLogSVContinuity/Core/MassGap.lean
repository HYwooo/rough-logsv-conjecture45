import RoughLogSVContinuity.Core.GaussianSteps
import RoughLogSVContinuity.Core.ProbabilityBridge

/-! A finite-density comparison. No uniform integrability assumption. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

private theorem envelope {a b c E x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : c^2 * E = 4*a*b) (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : y^2 = E*x*z) :
    c*y ≤ a*x + b*z := by
  have hs : (c*y)^2 = 4*(a*x)*(b*z) := by
    rw [mul_pow, hy]
    linear_combination x*z*he
  have hnn := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hz)
  apply le_of_sq_le_sq _ hnn
  nlinarith [sq_nonneg (a*x - b*z)]

/-- X is the price density, Y and Z correspond to one and two shifts, D
    is the tested density. Eventually D ≥ cY with c > 1 forces loss of mass. -/
theorem gap {X Y Z D : ℕ → Ω → ℝ} {R : Ω → ℝ} {c E : ℝ}
    (hX : ∀ n, UnitMean Q (X n)) (hY : ∀ n, UnitMean Q (Y n))
    (hZ : ∀ n, UnitMean Q (Z n)) (hD : ∀ n, UnitMean Q (D n))
    (hc : 1 < c) (hE : 0 < E)
    (hsq : ∀ n ω, (Y n ω)^2 = E * X n ω * Z n ω)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => X n ω) atTop (𝓝 (R ω)))
    (hgood : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, c * Y n ω ≤ D n ω) :
    Integrable R Q ∧ (∫ ω, R ω ∂Q) < 1 := by
  let b := (c-1)/2
  let a := c^2*E / (4*b)
  have hb : 0 < b := by unfold b; linarith
  have hc0 : 0 < c := by linarith
  have ha : 0 < a := by unfold a; positivity
  have he : c^2*E = 4*a*b := by unfold a; field_simp
  let V := fun n ω => (D n ω + a * X n ω + b * Z n ω - c * Y n ω) / a
  have hV (n : ℕ) (ω : Ω) : 0 ≤ V n ω := by
    apply div_nonneg _ ha.le
    linarith [envelope ha hb he ((hX n).nonneg ω) ((hZ n).nonneg ω) (hsq n ω),
      (hD n).nonneg ω]
  have hI (n : ℕ) : Integrable (V n) Q :=
    ((((hD n).int.add ((hX n).int.const_mul a)).add
        ((hZ n).int.const_mul b)).sub ((hY n).int.const_mul c)).div_const a
  let B := (1 + a + b - c) / a
  have hB (n : ℕ) : (∫ ω, V n ω ∂Q) = B := by
    unfold V
    have ix := (hX n).int.const_mul a
    have iz := (hZ n).int.const_mul b
    have iy := (hY n).int.const_mul c
    have idr : Integrable (fun ω => D n ω + a*X n ω) Q := (hD n).int.add ix
    have idrz : Integrable (fun ω => D n ω + a*X n ω + b*Z n ω) Q := idr.add iz
    rw [integral_div, integral_sub idrz iy,
      integral_add idr iz, integral_add (hD n).int ix,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (hD n).one, (hX n).one, (hZ n).one, (hY n).one]
    simp [B]
  have hB0 : 0 ≤ B := by rw [← hB 0]; exact integral_nonneg (hV 0)
  have hB1 : B < 1 := by
    apply (div_lt_iff₀ ha).mpr
    unfold b
    linarith
  have hs : RoughLogSVAudit.Stopped Q R B := by
    refine ⟨fun n ω => min (X n ω) (V n ω), ?_, ?_⟩
    · intro n
      have hint : Integrable (fun ω => min (X n ω) (V n ω)) Q := (hX n).int.inf (hI n)
      exact ⟨hint, Eventually.of_forall (fun ω => le_min ((hX n).nonneg ω) (hV n ω)),
        (integral_mono hint (hI n) (fun ω => min_le_right _ _)).trans_eq (hB n)⟩
    · filter_upwards [hlim, hgood] with ω hl hg
      apply hl.congr'
      filter_upwards [hg] with n hn
      symm
      apply min_eq_left
      apply (le_div_iff₀ ha).mpr
      linarith [mul_nonneg hb.le ((hZ n).nonneg ω)]
  exact ⟨(hs.bound hB0).1, (hs.bound hB0).2.trans_lt hB1⟩

end DirectSV
