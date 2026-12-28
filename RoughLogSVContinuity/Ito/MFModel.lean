import MathFinLib.Probability.Brownian.SDE.VolterraExistence
import MathFinLib.Probability.Brownian.SDE.LinearEquation
import RoughLogSVContinuity.Core.UniformSV

/-! Equation (1), in MathFinLib's continuous-time local Itô calculus.
Move the constant 1/Γ(α) into both coefficients. The state has one coordinate
and the noise has two coordinates with their original Brownian family. -/
open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Parameters for existence and uniqueness. No comparison of β and κ₂
is imposed, and the time horizon is selected separately. -/
structure Coeff where
  H : ℝ
  σ₀ : ℝ
  κ₁ : ℝ
  κ₂ : ℝ
  θ : ℝ
  β : ℝ
  ε : ℝ
  hH_pos : 0 < H
  hH_le : H ≤ 1/2
  hσ₀_pos : 0 < σ₀
  hκ₁_nonneg : 0 ≤ κ₁
  hκ₂_nonneg : 0 ≤ κ₂
  hθ_nonneg : 0 ≤ θ

def Coeff.α (p : Coeff) := p.H + 1/2
lemma Coeff.α_pos (p : Coeff) : 0 < p.α := by unfold Coeff.α; linarith [p.hH_pos]

def dataOf (p : ModelParams) : Coeff :=
  ⟨p.H,p.σ₀,p.κ₁,p.κ₂,p.θ,p.β,p.ε,p.hH_pos,p.hH_le,p.hσ₀_pos,
    p.hκ₁_nonneg,p.hκ₂_nonneg,p.hθ_nonneg⟩

instance : Coe ModelParams Coeff := ⟨dataOf⟩

abbrev State := Unit → ℝ
abbrev Vol (Ω : Type*) := ℝ≥0 → Ω → State
abbrev Proc (Ω : Type*) := ℝ≥0 → Ω → ℝ
def coord (X : Vol Ω) : Proc Ω := fun t ω => X t ω ()
def kernel (p : Coeff) (r : ℝ≥0) := (r:ℝ) ^ (p.H - 1/2)
def normC (p : Coeff) := (Real.Gamma p.α)⁻¹
def drift (p : Coeff) (x : ℝ) := (p.κ₁ + p.κ₂*x)*(p.θ-x)
def amp (p : Coeff) (j : Fin 2) := if j = 0 then p.β else p.ε
def b (p : Coeff) (_ : ℝ≥0) (x : State) : State := fun _ => normC p * drift p (x ())
def a (p : Coeff) (_ : ℝ≥0) (x : State) : Unit → Fin 2 → ℝ :=
  fun _ j => normC p * (x () * amp p j)
def forcing (p : Coeff) : ℝ≥0 → Ω → State := fun _ _ _ => p.σ₀

abbrev VEq (p : Coeff) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff (kernel p) (b p)) (convCoeff (kernel p) (a p)) T (forcing p) X

def priceNoise (v : Proc Ω) (j : Fin 2) (t : ℝ≥0) (ω : Ω) := if j = 0 then v t ω else 0

def PEq (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (S₀ : ℝ) (v S : Proc Ω) : Prop :=
  (∀ᵐ ω ∂μ, S 0 ω = S₀) ∧ HasItoDifferential hB T S (fun _ _ => 0)
    (fun j t ω => priceNoise v j t ω * S t ω)

theorem kernel_ok (p : Coeff) : IsVolterraKernel (kernel p) (2*p.H) :=
  isVolterraKernel_rpow p.hH_pos p.hH_le

theorem kernel_normalized (p : ModelParams) (s : ℝ≥0) :
    kernel p s * normC p = RoughLogSVAudit.K p s := by
  unfold kernel normC RoughLogSVAudit.K Coeff.α ModelParams.α
  change (s:ℝ) ^ (p.H - 1/2) * (Real.Gamma (p.H + 1/2))⁻¹ = _
  rw [show p.H + 1/2 - 1 = p.H - 1/2 by ring]
  exact (div_eq_mul_inv _ _).symm

def clip (R : ℝ≥0) (x : ℝ) := max (-(R:ℝ)) (min (R:ℝ) x)
def bc (p : Coeff) (R : ℝ≥0) (_ : ℝ≥0) (x : State) : State :=
  fun _ => normC p * drift p (clip R (x ()))

abbrev CutEq (p : Coeff) (R : ℝ≥0) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff (kernel p) (bc p R)) (convCoeff (kernel p) (a p)) T (forcing p) X

lemma clip_le (R : ℝ≥0) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_nonpos.mpr R.coe_nonneg |>.trans R.coe_nonneg)
    (min_le_left _ _)⟩

lemma clip_eq (R : ℝ≥0) {x : ℝ} (hx : |x| ≤ R) : clip R x = x := by
  rw [clip, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

lemma clip_lip (R : ℝ≥0) (x y : ℝ) : |clip R x - clip R y| ≤ |x-y| := by
  have h : LipschitzWith 1 (clip R) :=
    (LipschitzWith.id.const_min (R:ℝ)).const_max (-(R:ℝ))
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    (lipschitzWith_iff_norm_sub_le.mp h x y)

lemma cut_agrees (p : Coeff) (R : ℝ≥0) (s : ℝ≥0) (x : State) (hx : ‖x‖ ≤ R) :
    bc p R s x = b p s x := by
  have h : |x ()| ≤ R := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x ()).trans hx
  funext i
  unfold b bc
  rw [clip_eq R h]

def bound (p : Coeff) (R : ℝ≥0) :=
  |p.κ₂*p.θ - p.κ₁| + |p.κ₂| * ((R:ℝ) + R)

lemma drift_diff (p : Coeff) (R : ℝ≥0) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |drift p x - drift p y| ≤ bound p R * |x-y| := by
  rw [show drift p x - drift p y =
    ((p.κ₂*p.θ-p.κ₁)-p.κ₂*(x+y))*(x-y) by unfold drift; ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hx hy)) (abs_nonneg _))

lemma clipped_lipschitz (p : Coeff) (R : ℝ≥0) : IsLipschitzCoeff (bc p R) (a p) := by
  let C := |normC p| * (bound p R + (|p.β| + |p.ε|))
  have hc : 0 ≤ C := by unfold C bound; positivity
  let L : ℝ≥0 := ⟨C + ‖bc p R 0 0‖ + ‖a p 0 0‖, by positivity⟩
  have hl : C ≤ (L:ℝ) := le_trans (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))
  intro T
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.measurable
    unfold Function.uncurry bc clip drift
    fun_prop
  · apply Continuous.measurable
    unfold Function.uncurry a
    fun_prop
  · intro t _
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖normC p * drift p (clip R (x ())) - normC p * drift p (clip R (y ()))‖ ≤ _
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have h1 : |x () - y ()| ≤ ‖x-y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x-y) ()
    have h2 : 0 ≤ bound p R := by unfold bound; positivity
    calc
      _ ≤ |normC p| * (bound p R * |clip R (x ()) - clip R (y ())|) :=
        mul_le_mul_of_nonneg_left (drift_diff p R (clip_le R _) (clip_le R _)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (add_nonneg (abs_nonneg p.β) (abs_nonneg p.ε))) (abs_nonneg _)).trans hl)
          ((clip_lip R _ _).trans h1) (abs_nonneg _) L.coe_nonneg
  · intro t _
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖normC p * (x () * amp p j) - normC p * (y () * amp p j)‖ ≤ _
    rw [Real.norm_eq_abs, ← mul_sub, ← sub_mul, mul_comm (x ()-y ()), ← mul_assoc,
      abs_mul, abs_mul]
    have h1 : |x () - y ()| ≤ ‖x-y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x-y) ()
    have h2 : 0 ≤ bound p R := by unfold bound; positivity
    have h3 : |amp p j| ≤ bound p R + (|p.β| + |p.ε|) := by
      unfold amp
      split <;> linarith [abs_nonneg p.β, abs_nonneg p.ε]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans hl) h1
      (abs_nonneg _) L.coe_nonneg
  · intro _ _
    exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro _ _
    exact le_add_of_nonneg_left (add_nonneg hc (norm_nonneg _))

theorem cut_exists (p : Coeff) (R : ℝ≥0) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ X : Vol Ω, (∀ T, CutEq p R hB T X) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ q ∂μ ≤ M :=
  exists_isVolterraSolution_of_isLipschitzCoeff hB hw h0 (kernel_ok p)
    (clipped_lipschitz p R) (g := fun _ _ => p.σ₀) continuous_const

theorem cut_unique (p : Coeff) (R : ℝ≥0) {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {X Y : Vol Ω}
    (hx : CutEq p R hB T X) (hy : CutEq p R hB T Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω :=
  IsVolterraSolution.ae_forall_eq_of_lipschitzWith hw (kernel_ok p).measurable
    ((kernel_ok p).lintegral_sq_ne_top T)
    ((clipped_lipschitz p R).exists_lipschitzWith T) hx hy

end ClassicalSV
