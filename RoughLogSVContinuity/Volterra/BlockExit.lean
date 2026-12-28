import RoughLogSVContinuity.Volterra.BlockCost
import RoughLogSVContinuity.Volterra.SparseCM

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Barrier
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

/-- Choose a sign using only past information. For either sign the same
exponential budget is available. -/
lemma sign_choice (M : Ω → ℝ) (hM : Measurable[ℱ s] M) {A : Set Ω}
    (ha : MeasurableSet[ℱ s] A) (hp : 1/2 ≤ μ.real A) (L : ℝ) (hl : 0 < L) :
    ∃ c : ℝ, ∃ D : Set Ω, MeasurableSet[ℱ s] D ∧ D ⊆ A ∧
      1/4 ≤ μ.real D ∧ c^2 = L^2 ∧
      ∀ ω ∈ D, ∀ x : ℝ, |x| ≤ 1 → -(c * (x - M ω)) ≤ L := by
  let E := {ω | M ω ≤ 0}
  have hE : MeasurableSet[ℱ s] E := measurableSet_le hM measurable_const
  have hs : A ⊆ (A ∩ E) ∪ (A ∩ Eᶜ) := by
    intro ω hw
    by_cases hw' : ω ∈ E
    · exact Or.inl ⟨hw,hw'⟩
    exact Or.inr ⟨hw,hw'⟩
  have hh := hp.trans ((measureReal_mono hs).trans (measureReal_union_le (A ∩ E) (A ∩ Eᶜ)))
  by_cases h : 1/4 ≤ μ.real (A ∩ E)
  · refine ⟨L, A ∩ E,ha.inter hE,inter_subset_left,h,rfl,?_⟩
    intro ω hω x hx
    have hw : M ω ≤ 0 := hω.2
    nlinarith [(abs_le.mp hx).1]
  refine ⟨-L,A ∩ Eᶜ, ha.inter hE.compl,inter_subset_left,by linarith,neg_sq _,?_⟩
  intro ω hω x hx
  have hw : 0 < M ω := lt_of_not_ge hω.2
  nlinarith [(abs_le.mp hx).2]

lemma tilt_pos (n : ℕ) : 0 < tiltSize n := by unfold tiltSize; positivity
lemma tilt_small (n : ℕ) {q y : ℝ} (hy : y ≤ tiltSize n) (hq : (b n)^2 ≤ q) :
    Real.exp (y - (2:ℝ)⁻¹ * ((tiltSize n)^2 * q)) ≤ 1/8 := by
  have hh : 4 ≤ tiltSize n * q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (tilt_pos n).le)
    unfold tiltSize
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ (bpos n).ne')]
    nlinarith [sq_nonneg (b n)]
  have hl : 8 ≤ tiltSize n := le_add_of_nonneg_right (by positivity)
  refine le_trans (b := Real.exp (-8)) (Real.exp_le_exp.mpr ?_) ?_
  · linarith [mul_le_mul_of_nonneg_left hh (tilt_pos n).le]
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 8])

/-- A block with deterministic lower energy on the surviving paths
forces a definite loss of survival probability. -/
lemma block_forces_exit (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun u => W u ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hs : s ≤ T) (hf : PathwiseSquareIntegrable ℱ T f)
    {A F : Set Ω} (ha : MeasurableSet[ℱ s] A) (hF : MeasurableSet F) (hFA : F ⊆ A)
    (hp : 1/2 ≤ μ.real A) (n : ℕ) (hb : ∀ ω, qv f T ω ≤ n)
    (hq : ∀ ω ∈ F, b n ^ 2 ≤ qv f T ω)
    (hstart : ∀ ω, qv f s ω = 0) (hzero : ∀ᵐ ω ∂μ, localItoMod hW hf s ω = 0)
    {M : Ω → ℝ} (hM : Measurable[ℱ s] M)
    (hend : ∀ᵐ ω ∂μ, ω ∈ F → |localItoMod hW hf T ω + M ω| ≤ 1) :
    1 ≤ 64 * penalty n * (μ.real A - μ.real F) := by
  obtain ⟨c,D,hD,hsub,hD',hc,he⟩ := sign_choice M hM ha hp (tiltSize n) (tilt_pos n)
  have hg := hf.const_mul c
  have hq' (ω : Ω) : qv (fun t ω => c * f t ω) T ω ≤ (tiltSize n)^2 * n := by
    rw [scale_qv,hc];exact mul_le_mul_of_nonneg_left (hb ω) (sq_nonneg _)
  have hmul := localItoMod_const_mul hW hw c hf hg
  have hz : ∀ᵐ ω ∂μ, expo hW hg s ω = 1 := by
    filter_upwards [hmul,hzero] with ω h h'
    rw [expo,exponent,h _ hs,h',scale_qv,hstart];simp
  obtain ⟨hi,hm,hi',hu⟩ := density_moments hW hw h₀ hg hq' hs hz hD
  rw [← measureReal_sdiff hFA hF]
  refine cost (Real.exp_pos _) (ℱ.le _ _ hD) ((ℱ.le _ _ ha).diff hF)
    hi hi' (hD'.trans_eq hm.symm) hu ?_
  filter_upwards [hend,hmul] with ω hh h hω hw'
  have hwF : ω ∈ F := by by_contra he';exact hw' ⟨hsub hω,he'⟩
  unfold expo exponent
  rw [h T le_rfl,scale_qv,hc]
  refine tilt_small n ?_ (hq ω hwF)
  simpa using he ω hω _ (hh hwF)

end Barrier
