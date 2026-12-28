import RoughLogSVContinuity.Regular.RGExistence

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open DirectSV
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ}
  {X Y : Vol Ω} {S S' : Proc Ω} {S₀ : ℝ}

def EqOne (p : Coeff) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (S₀ : ℝ)
    (X : Vol Ω) (S : Proc Ω) : Prop :=
  VEq p hB T X ∧ PEq hB T S₀ (coord X) S

theorem EqOne.unique (hx : EqOne p hB T S₀ X S) (hy : EqOne p hB T S₀ Y S')
    (hw : ∀ j ω, Continuous fun t => B j t ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω ∧ S t ω = S' t ω :=
  joint_unique p hw hx.1 hy.1 hx.2 hy.2

theorem EqOne.restrict (hx : EqOne p hB T S₀ X S) (hw : ∀ j ω, Continuous fun t => B j t ω)
    {t : ℝ≥0} (ht : t ≤ T) : EqOne p hB t S₀ X S :=
  ⟨hx.1.mono_horizon ht,hx.2.1,hx.2.2.mono_horizon hw ht⟩

theorem EqOne.positive (hx : EqOne p hB T S₀ X S) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h : 0 < S₀) : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < S t ω := by
  filter_upwards [price_representation hw (nice_vol hx.1) hx.2] with ω he t ht
  rw [he t ht,price]
  exact mul_pos h (Real.exp_pos _)

/-- A finite-horizon version with continuous adapted paths for both components. -/
theorem solve (p : Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (T : ℝ≥0) (S₀ : ℝ) :
    ∃ X S, EqOne p hB T S₀ X S ∧ Nice ℱ S ∧ IsLocalMartingale S ℱ μ := by
  obtain ⟨X,hx,_⟩ := vol_exists p hB hw h0 T
  have hs := price_solves hB hw h0 T S₀ (nice_vol hx)
  obtain ⟨M,hm,ha,hc,hz,_,he⟩ := hs.2.exists_isLocalMartingale h0 hw
  let U : Proc Ω := fun t ω => S₀ + M t ω
  have hu : ∀ᵐ ω ∂μ, ∀ t ≤ T, price hB T S₀ (nice_vol hx) t ω = U t ω := by
    filter_upwards [he,hs.1] with ω h h' t ht
    simpa only [min_eq_left ht,h',AdaptedDrift.driftPath,integral_zero,add_zero,U] using h t
  refine ⟨X,U,⟨hx,ae_of_all _ (fun ω => by simp only [U,hz,add_zero]),
    hs.2.congr hu (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩,
    ⟨fun t => stronglyMeasurable_const.add (ha t),fun ω => continuous_const.add (hc ω)⟩,
    isLocalMartingale_add (isLocalMartingale_const (ξ := fun _ => S₀) stronglyMeasurable_const) hm⟩
  intro j
  filter_upwards [hu] with ω h
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
  rw [h s h'.2]

end RegularSV
