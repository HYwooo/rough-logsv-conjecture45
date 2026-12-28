import RoughLogSVContinuity.Core.DirectTheorem

/-! Local second moment estimates for arbitrary deterministic kernel weights.
Only values on A need to be bounded. The predictable exponentials themselves
have mean one on the whole probability space, without stopping assumptions. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

def energy {T : ℝ} (g : Grid T) (z : ℕ → ℝ) :=
  ∑ i ∈ Finset.range g.N, (z i)^2 * g.dt i

lemma dt_nn {T : ℝ} (g : Grid T) (i : ℕ) : 0 ≤ g.dt i :=
  sub_nonneg.mpr (g.mono (Nat.le_succ i))

lemma energy_nn {T : ℝ} (g : Grid T) (z : ℕ → ℝ) : 0 ≤ energy g z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (dt_nn g i))

def weighted (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T)
    (z : ℕ → ℝ) (ω : Ω) := ∑ i ∈ Finset.range g.N, z i * noise p B σ g ω i

def boundFn (p : Params) (x : ℝ) :=
  |(p.κ₁ + p.κ₂*x)*(p.θ-x)| + (x^2 * (p.β^2+p.ε^2))/2

theorem bound_const (p : Params) {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ R → boundFn p x ≤ C := by
  have hc : Continuous (boundFn p) := by unfold boundFn; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hc.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 0 ⟨neg_nonpos.mpr hr, hr⟩),
    fun x hx => (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hC x (abs_le.mp hx)))⟩

private lemma step_upper (p : Params) (d x u C : ℝ) (w : ℝ × ℝ)
    (hd : 0 ≤ d) (hc : boundFn p x ≤ C) :
    u * volStep p d x w ≤
      logStep d (u*x*p.β) (u*x*p.ε) w.1 w.2 + C*(1+u^2)*d := by
  let b := (p.κ₁ + p.κ₂*x)*(p.θ-x)
  have h₁ : u*b ≤ (1+u^2)*|b| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by nlinarith [sq_nonneg (u+1)], by nlinarith [sq_nonneg (u-1)]⟩)
      (abs_nonneg _)
  have h₂ : 0 ≤ x^2*(p.β^2+p.ε^2)/2 := by positivity
  have he : u*b + u^2 * (x^2*(p.β^2+p.ε^2)/2) ≤ C*(1+u^2) := by
    have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+u^2 by positivity)
    change (|b| + _) * _ ≤ _ at hm
    linarith only [hm, h₁, h₂]
  unfold volStep logStep
  unfold b at he
  linear_combination d * he

def scoreZ (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T)
    (z : ℕ → ℝ) (a : ℝ) :=
  logSum B g.t (fun i ω => a*z i*σ ω (g.t i)*p.β) (fun i ω => a*z i*σ ω (g.t i)*p.ε) g.N

lemma zmean [IsProbabilityMeasure Q] (B : Drivers Q) {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ)
    (g : Grid p.T) (z : ℕ → ℝ) (a : ℝ) :
    UnitMean Q (fun ω => Real.exp (scoreZ p B σ g z a ω)) :=
  grid_mean B g.t g.mono g.start _ _
    (fun _ => (measurable_const.mul (hσ.1 _)).mul measurable_const)
    (fun _ => (measurable_const.mul (hσ.1 _)).mul measurable_const) _

theorem weighted_upper (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T)
    (z : ℕ → ℝ) (a C : ℝ) (ω : Ω) (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 p.T, boundFn p (σ ω s) ≤ C) (ha : a^2 * energy g z ≤ 1) :
    a * weighted p B σ g z ω ≤ scoreZ p B σ g z a ω + C * (p.T+1) := by
  have ht : ∑ i ∈ Finset.range g.N, C*(1+(a*z i)^2)*g.dt i =
      C*(p.T+a^2*energy g z) := by
    unfold energy
    trans C * ((∑ i ∈ Finset.range g.N, g.dt i) + a^2 * ∑ i ∈ Finset.range g.N, (z i)^2 * g.dt i)
    swap
    · rw [g.total]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) hC))
  rw [← ht]
  unfold weighted scoreZ logSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact step_upper p (g.dt i) _ _ _ _ (dt_nn g i) (hb _ (g.mem (Finset.mem_range.mp hi).le))

private lemma exp_sq_bound (x : ℝ) : x^2 ≤ 4 * (Real.exp x + Real.exp (-x)) := by
  have aux {y : ℝ} (hy : 0 ≤ y) : y^2 ≤ 4 * Real.exp y := by
    have h : y/2 ≤ Real.exp (y/2) := by linarith [Real.add_one_le_exp (y/2)]
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h'
    linarith
  rcases le_total 0 x with h|h
  · linarith [aux h, Real.exp_pos (-x)]
  · linarith [aux (neg_nonneg.mpr h), Real.exp_pos x]

/-- An integrable majorant with explicit expectation, also on non-stopping events. -/
theorem sq_majorant [IsProbabilityMeasure Q] (B : Drivers Q) {σ : Ω → ℝ → ℝ}
    (hσ : Regular p B σ) {A : Set Ω} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ω ∈ A, ∀ s ∈ Icc 0 p.T, boundFn p (σ ω s) ≤ C)
    (g : Grid p.T) (z : ℕ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ H : Ω → ℝ, Integrable H Q ∧ (∀ ω, 0 ≤ H ω) ∧
    (∫ ω, H ω ∂Q) = 8 * Real.exp (C*(p.T+1)) * (energy g z + η) ∧
    ∀ ω ∈ A, (weighted p B σ g z ω)^2 ≤ H ω := by
  let r := energy g z + η
  have hr : 0 < r := add_pos_of_nonneg_of_pos (energy_nn _ _) hη
  let a := (Real.sqrt r)⁻¹
  have he : a^2 * r = 1 := by unfold a; rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  have ha : a^2 * energy g z ≤ 1 := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη.le) (sq_nonneg _)
  let F := fun b ω => Real.exp (scoreZ p B σ g z b ω)
  have hu (b : ℝ) : UnitMean Q (F b) := zmean B hσ g z b
  let d := Real.exp (C*(p.T+1))
  refine ⟨fun ω => (4*d*r)*(F a ω + F (-a) ω),
    ((hu a).int.add (hu (-a)).int).const_mul _, ?_, ?_, ?_⟩
  · intro ω
    exact mul_nonneg (by unfold d; positivity) (add_nonneg ((hu _).nonneg _) ((hu _).nonneg _))
  · rw [integral_const_mul, integral_add (hu a).int (hu (-a)).int, (hu a).one, (hu (-a)).one]
    unfold r d
    ring
  intro ω hω
  let x := weighted p B σ g z ω
  have h1 : Real.exp (a*x) ≤ F a ω * d := by
    unfold F d
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (weighted_upper B σ g z a C ω hC (hb ω hω) ha)
  have h2 : Real.exp (-(a*x)) ≤ F (-a) ω * d := by
    unfold F d
    rw [← Real.exp_add, ← neg_mul]
    exact Real.exp_le_exp.mpr (weighted_upper B σ g z (-a) C ω hC (hb ω hω) (by rwa [neg_sq]))
  have hh := (exp_sq_bound (a*x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
  change x^2 ≤ _
  calc
    x^2 = (a*x)^2*r := by rw [mul_pow]; linear_combination -x^2 * he
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right hh hr.le using 1; ring

end DirectSV
