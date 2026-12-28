import RoughLogSVContinuity.Core.BrownianQV

open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {T : ℝ} {p : Params}

def qvError (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid T) :=
  bracket B g (fun i ω => (σ ω (g.t i))^2) g.N

lemma dt_squares (ht : 0 < T) {g : ℕ → Grid T} (hg : Grid.Refines g) :
    Tendsto (fun n => ∑ i ∈ Finset.range (g n).N, ((g n).dt i)^2) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  intro b hb
  filter_upwards [hg (b/(2*T)) (by positivity)] with n hn
  calc
    _ ≤ ∑ i ∈ Finset.range (g n).N, b/(2*T) * (g n).dt i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hn i (Finset.mem_range.mp hi)).le (dt_nn _ _)
    _ = b/2 := by rw [← Finset.mul_sum, Grid.total]; field_simp
    _ < b := half_lt_self hb

lemma qv_local [IsProbabilityMeasure Q] {B : Drivers Q} {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ)
    {A : Set Ω} (hA : MeasurableSet A) {R : ℝ} (_hr : 0 ≤ R)
    (hb : ∀ ω ∈ A, ∀ t ∈ Icc 0 p.T, |σ ω t| ≤ R) (g : Grid p.T) :
    Integrable (fun ω => (qvError B σ g ω)^2) (Q.restrict A) ∧
    (∫ ω in A, (qvError B σ g ω)^2 ∂Q) ≤
      (R^2)^2 * ((∑ i ∈ Finset.range g.N, (g.dt i)^2) * fourth) := by
  let a := fun i ω => min ((σ ω (g.t i))^2) (R^2)
  have hm (i : ℕ) : Measurable[B.F (g.t i)] (a i) :=
    ((hσ.1 _).pow_const 2).min measurable_const
  have ha (i : ℕ) (ω : Ω) : (a i ω)^2 ≤ (R^2)^2 :=
    pow_le_pow_left₀ (le_min (sq_nonneg _) (sq_nonneg _)) (min_le_right _ _) _
  obtain ⟨hi,he⟩ := bracket_bound B g a hm ha g.N
  have heq : (fun ω => (qvError B σ g ω)^2) =ᵐ[Q.restrict A]
      (fun ω => (bracket B g a g.N ω)^2) := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    unfold qvError bracket
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hsig := hb ω hω _ (g.mem (Finset.mem_range.mp hi).le)
    have heq := pow_le_pow_left₀ (abs_nonneg _) hsig 2
    rw [sq_abs] at heq
    simp only [a, min_eq_left heq]
  refine ⟨hi.integrableOn.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, Finset.sum_mul, Finset.mul_sum]
  exact (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans he

theorem qv_subseq [IsProbabilityMeasure Q] {B : Drivers Q} {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ)
    {g : ℕ → Grid p.T} (hg : Grid.Refines g) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n => qvError B σ (g (k n)) ω) atTop (𝓝 0) := by
  obtain ⟨A,hA,hb,ha⟩ := localization_sets hσ
  have hl (m : ℕ) := qv_local hσ (hA m) (Nat.cast_nonneg m) (hb m)
  have hlim (m : ℕ) : Tendsto (fun n => ∫ ω in A m, (qvError B σ (g n) ω)^2 ∂Q) atTop
      (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hl m (g n)).2)
    simpa only [zero_mul, mul_zero] using
      ((dt_squares p.hT_pos hg).mul_const fourth).const_mul (((m:ℝ)^2)^2)
  obtain ⟨k,hk,ht⟩ := diagonal hA ha (f := fun n ω => (qvError B σ (g n) ω)^2)
    (fun _ _ => sq_nonneg _) (fun m => ⟨fun n => (hl m (g n)).1, hlim m⟩)
  refine ⟨k,hk,?_⟩
  filter_upwards [ht] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hω.sqrt

end DirectSV
