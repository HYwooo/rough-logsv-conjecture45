import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Gaussian increments alone imply that the expectation of each finite
predictable exponential is one. No exponential-martingale hypothesis.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def logStep (d a b x y : ℝ) : ℝ := a*x + b*y - d*(a^2+b^2)/2

private def unitExp (v : ℝ≥0) (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a*x - v*a^2/2))

private theorem unitExp_one (v : ℝ≥0) (a : ℝ) :
    (∫⁻ x, unitExp v a x ∂gaussianReal 0 v) = 1 := by
  have hi : Integrable (fun x : ℝ => Real.exp (a*x - v*a^2/2)) (gaussianReal 0 v) := by
    simp_rw [Real.exp_sub]
    exact (integrable_exp_mul_gaussianReal a).div_const _
  have hm : (∫ x : ℝ, Real.exp (a*x) ∂gaussianReal 0 v) = Real.exp (v*a^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) a
  unfold unitExp
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  simp_rw [Real.exp_sub]
  rw [integral_div, hm, div_self (Real.exp_pos _).ne', ENNReal.ofReal_one]

abbrev pairLaw (v : ℝ≥0) := (gaussianReal 0 v).prod (gaussianReal 0 v)

private theorem pair_one (v : ℝ≥0) (a b : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (logStep v a b z.1 z.2)) ∂pairLaw v) = 1 := by
  have eq : (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (logStep v a b z.1 z.2))) =
      fun z => unitExp v a z.1 * unitExp v b z.2 := by
    funext z
    unfold logStep unitExp
    rw [show a*z.1+b*z.2-v*(a^2+b^2)/2 =
      (a*z.1-v*a^2/2) + (b*z.2-v*b^2/2) by ring, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hu (a : ℝ) : Measurable (unitExp v a) := by unfold unitExp; fun_prop
  unfold pairLaw
  rw [eq, lintegral_prod_mul (hu a).aemeasurable (hu b).aemeasurable,
    unitExp_one, unitExp_one, mul_one]

private theorem step_integral [IsProbabilityMeasure P] (v : ℝ≥0)
    {U : Ω → ℝ × ℝ × ℝ} {Y : Ω → ℝ × ℝ} (hu : Measurable U)
    (hy : Measurable Y) (hl : P.map Y = pairLaw v) (hi : IndepFun U Y P) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((U ω).1 +
      logStep v (U ω).2.1 (U ω).2.2 (Y ω).1 (Y ω).2)) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω).1) ∂P := by
  let F := fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal
    (Real.exp (z.1.1 + logStep v z.1.2.1 z.1.2.2 z.2.1 z.2.2))
  have hf : Measurable F := by unfold F logStep; fun_prop
  change (∫⁻ ω, F (U ω, Y ω) ∂P) = _
  rw [← lintegral_map hf (hu.prodMk hy), hi.map_prod_eq_prod_map_map
      hu.aemeasurable hy.aemeasurable, hl, lintegral_prod F hf.aemeasurable]
  let G := fun z : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp z.1)
  have hg : Measurable G := by unfold G; fun_prop
  change _ = ∫⁻ ω, G (U ω) ∂P
  rw [← lintegral_map hg hu]
  refine lintegral_congr fun z => ?_
  dsimp only [F,G]
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (by unfold logStep; fun_prop), pair_one, mul_one]

/-- A pair of Brownian drivers relative to the filtration.
    Only increments at deterministic nonnegative times are used. -/
structure Drivers (P : Measure Ω) where
  F : Filtration ℝ ‹MeasurableSpace Ω›
  W : ℝ → Ω → ℝ × ℝ
  adapted : ∀ t, Measurable[F t] (W t)
  gaussian : ∀ s t, 0 ≤ s → s ≤ t →
    P.map (fun ω => W t ω - W s ω) = pairLaw (t-s).toNNReal
  independent : ∀ s t, 0 ≤ s → s ≤ t →
    Indep (F s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P

def logSum (B : Drivers P) (t : ℕ → ℝ) (a b : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, logStep (t (i+1) - t i) (a i ω) (b i ω)
    (B.W (t (i+1)) ω - B.W (t i) ω).1 (B.W (t (i+1)) ω - B.W (t i) ω).2

structure UnitMean (P : Measure Ω) (X : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ X ω
  int : Integrable X P
  one : (∫ ω, X ω ∂P) = 1

theorem grid_mean [IsProbabilityMeasure P] (B : Drivers P)
    (t : ℕ → ℝ) (ht : Monotone t) (h0 : t 0 = 0)
    (a b : ℕ → Ω → ℝ) (ha : ∀ i, Measurable[B.F (t i)] (a i))
    (hb : ∀ i, Measurable[B.F (t i)] (b i)) (n : ℕ) :
    UnitMean P (fun ω => Real.exp (logSum B t a b n ω)) := by
  have hm (k : ℕ) : Measurable[B.F (t k)] (logSum B t a b k) := by
    apply Finset.measurable_fun_sum
    intro i hi
    have hi' : i + 1 ≤ k := Finset.mem_range.mp hi
    have hle := B.F.mono (ht (Nat.le_of_succ_le hi'))
    have hm₁ := (ha i).mono hle le_rfl
    have hm₂ := (hb i).mono hle le_rfl
    have hiw := ((B.adapted _).mono (B.F.mono (ht hi')) le_rfl).sub
      ((B.adapted _).mono hle le_rfl)
    exact ((hm₁.mul hiw.fst).add (hm₂.mul hiw.snd)).sub
      ((measurable_const.mul ((hm₁.pow_const 2).add (hm₂.pow_const 2))).div_const _)
  have hone (k : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (logSum B t a b k ω)) ∂P) = 1 := by
    induction k with
    | zero => simp [logSum]
    | succ k ih =>
      have hs : 0 ≤ t k := h0 ▸ ht (Nat.zero_le k)
      have hd := ht (Nat.le_succ k)
      let U := fun ω => (logSum B t a b k ω, a k ω, b k ω)
      let Y := fun ω => B.W (t (k+1)) ω - B.W (t k) ω
      have hu : Measurable[B.F (t k)] U := (hm k).prodMk ((ha k).prodMk (hb k))
      have hy : Measurable Y := ((B.adapted _).mono (B.F.le _) le_rfl).sub
        ((B.adapted _).mono (B.F.le _) le_rfl)
      have hind : IndepFun U Y P :=
        indep_of_indep_of_le_left (B.independent _ _ hs hd) (measurable_iff_comap_le.mp hu)
      have hr := step_integral (t (k+1) - t k).toNNReal (hu.mono (B.F.le _) le_rfl)
        hy (B.gaussian _ _ hs hd) hind
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hd)] at hr
      simp only [logSum, Finset.sum_range_succ]
      exact hr.trans ih
  have hp : 0 ≤ᵐ[P] fun ω => Real.exp (logSum B t a b n ω) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hme := ((hm n).mono (B.F.le _) le_rfl).exp.aestronglyMeasurable (μ := P)
  refine ⟨fun ω => (Real.exp_pos _).le, ⟨hme, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩, ?_⟩
  · rw [hone]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hp hme, hone, ENNReal.toReal_one]

end DirectSV
