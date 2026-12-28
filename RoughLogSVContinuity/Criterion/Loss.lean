import RoughLogSVContinuity.Criterion.CostLimit

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

lemma tilt {A y : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hy : y ≤ 4/a) (hq : a ≤ A) :
    Real.exp (y - (2:ℝ)⁻¹ * ((4/a)^2 * A)) ≤ 1/8 := by
  refine le_trans (b := Real.exp (-4)) (Real.exp_le_exp.mpr ?_) ?_
  · have h : (4/a)^2 * a = 4 * (4/a) := by field_simp
    have hh := mul_le_mul_of_nonneg_left hq (sq_nonneg (4/a))
    have h4 : 4 ≤ 4/a := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (4:ℝ)=2+2 by norm_num,Real.exp_add]
  nlinarith [Real.add_one_le_exp 2]
lemma loss_block (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun u => W u ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hs : s ≤ T) (hf : PathwiseSquareIntegrable ℱ T f)
    {A F : Set Ω} (ha : MeasurableSet[ℱ s] A) (hF : MeasurableSet F) (hFA : F ⊆ A)
    (hp : 1/2 ≤ μ.real A) (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : ∀ ω, qv f T ω ≤ 9*a)
    (hq : ∀ ω ∈ F, a ≤ qv f T ω)
    (hstart : ∀ ω, qv f s ω = 0) (hzero : ∀ᵐ ω ∂μ, localItoMod hW hf s ω = 0)
    {M : Ω → ℝ} (hM : Measurable[ℱ s] M)
    (hend : ∀ᵐ ω ∂μ, ω ∈ F → |localItoMod hW hf T ω + M ω| ≤ 1) :
    1 ≤ 64 * Real.exp (144/a) * (μ.real A - μ.real F) := by
  obtain ⟨c,D,hD,hsub,hD',hc,he⟩ := sign_choice M hM ha hp (4/a) (by positivity)
  have hg := hf.const_mul c
  have hq' (ω : Ω) : qv (fun t ω => c * f t ω) T ω ≤ (4/a)^2 * (9*a) := by
    rw [scale_qv,hc];exact mul_le_mul_of_nonneg_left (hb ω) (sq_nonneg _)
  have hmul := localItoMod_const_mul hW hw c hf hg
  have hz : ∀ᵐ ω ∂μ, expo hW hg s ω = 1 := by
    filter_upwards [hmul,hzero] with ω h h'
    rw [expo,exponent,h _ hs,h',scale_qv,hstart];simp
  obtain ⟨hi,hm,hi',hu⟩ := density_moments hW hw h₀ hg hq' hs hz hD
  rw [show (144/a) = (4/a)^2 * (9*a) by field_simp;ring]
  rw [← measureReal_sdiff hFA hF]
  refine cost (Real.exp_pos _) (ℱ.le _ _ hD) ((ℱ.le _ _ ha).diff hF)
    hi hi' (hD'.trans_eq hm.symm) hu ?_
  filter_upwards [hend,hmul] with ω hh h hω hw'
  have hwF : ω ∈ F := by by_contra he';exact hw' ⟨hsub hω,he'⟩
  unfold expo exponent
  rw [h T le_rfl,scale_qv,hc]
  refine tilt ha0 ha1 ?_ (hq ω hwF)
  simpa using he ω hω _ (hh hwF)
theorem loss_step (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun u => W u ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hτ : IsStop ℱ τ)
    (hs : s ≤ T) (hf : PathwiseSquareIntegrable ℱ T f)
    (hp : 1/2 ≤ μ.real (live τ s)) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb : ∀ ω, qv (block τ s f) T ω ≤ 9*a)
    (hq : ∀ ω ∈ live τ T, a ≤ qv (block τ s f) T ω)
    (he : ∀ᵐ ω ∂μ, ω ∈ live τ T → |localItoMod hW hf T ω| ≤ 1) :
    1 ≤ 64 * Real.exp (144/a) * (μ.real (live τ s) - μ.real (live τ T)) := by
  have ha := ((localItoMod_isStronglyPredictable hW hw hf).stronglyAdapted s).measurable
  have hi := block_inc hW hw hf hτ s
  refine loss_block hW hw h₀ hs (block_sq hf hτ s)
    (live_meas hτ s) (ℱ.le _ _ (live_meas hτ T))
    (fun _ h => hs.trans_lt h) hp ha0 ha1 hb hq (block_start _ _ _) ?_ ha ?_
  · filter_upwards [hi] with ω h
    rw [h s hs,min_self,sub_self]
  filter_upwards [hi,he] with ω h h' hω
  have ht : T < τ ω := hω
  rw [h T le_rfl,min_eq_left ht.le,min_eq_right hs,min_eq_left (hs.trans ht.le),sub_add_cancel]
  exact h' hω

end Criterion
