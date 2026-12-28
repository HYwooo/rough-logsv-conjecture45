import RoughLogSVContinuity.Ito.MFUniqueness
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar

/-! Construct the price using the classical local Itô integral. The
linear differential in PEq determines this price up to indistinguishability. -/
open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.AdaptedDrift (driftPath)
structure Nice (ℱ : Filtration ℝ≥0 mΩ) (v : Proc Ω) : Prop where
  ad : StronglyAdapted ℱ v
  cont : ∀ ω, Continuous fun t => v t ω

theorem nice_vol {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {X : Vol Ω}
    (hx : VEq p hB T X) : Nice ℱ (coord X) :=
  ⟨fun t => (continuous_apply ()).comp_stronglyMeasurable (hx.adapted t),
    fun ω => (continuous_apply ()).comp (hx.continuous ω)⟩

variable {v : Proc Ω}

theorem Nice.square (hv : Nice ℱ v) (T : ℝ≥0) : PathwiseSquareIntegrable ℱ T v :=
  .ofContinuous hv.ad hv.cont

theorem Nice.noise (hv : Nice ℱ v) (T : ℝ≥0) (j : Fin 2) :
    PathwiseSquareIntegrable ℱ T (priceNoise v j) := by
  by_cases h : j = 0
  · subst j
    exact hv.square T
  · rw [show priceNoise v j = fun _ _ => 0 by funext t ω; simp [priceNoise,h]]
    exact .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)

def compDrift (v : Proc Ω) (t : ℝ≥0) (ω : Ω) := 0 - 1/2 * ∑ j, (priceNoise v j t ω)^2

omit mΩ in
lemma comp_eq (v : Proc Ω) (s : ℝ≥0) (ω : Ω) : compDrift v s ω = -(1/2) * (v s ω)^2 := by
  simp [compDrift, priceNoise]

def logPrice (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (hv : Nice ℱ v) : Proc Ω :=
  fun t ω => driftPath (compDrift v) t ω +
    ∑ j, localItoMod (hB.filtered j) (hv.noise T j) t ω

lemma log_differential (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (hv : Nice ℱ v) :
    HasItoDifferential hB T (logPrice hB T hv) (compDrift v) (priceNoise v) := by
  have h : Nice ℱ (compDrift v) := by
    rw [show compDrift v = fun s ω => -(1/2)*(v s ω)^2 from funext fun s => funext (comp_eq v s)]
    exact ⟨fun s => stronglyMeasurable_const.mul ((hv.ad s).pow 2),
      fun ω => continuous_const.mul ((hv.cont ω).pow 2)⟩
  refine ⟨fun _ => 0, compDrift v, priceNoise v, hv.noise T, measurable_const,
    (h.square T).predictable, ?_, ae_of_all _ fun _ => ae_of_all _ fun _ => rfl,
    (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl), ?_⟩
  · exact fun ω => ((h.cont ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · exact ae_of_all _ fun _ _ _ => by rw [zero_add]; rfl

lemma log_formula (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (T : ℝ≥0) (hv : Nice ℱ v) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, logPrice hB T hv t ω =
      localItoMod (hB.filtered 0) (hv.square T) t ω -
        (∫ s in Ioc 0 t, (v s ω)^2 ∂timeMeasure)/2 := by
  have h0 : PathwiseSquareIntegrable ℱ T (fun _ _ => (0:ℝ)) :=
    .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
  have hz := localItoMod_eq_zero (hB.filtered 1) (hw 1) h0
  have h1 := localItoMod_congr (hB.filtered 1) (hw 1) (hv.noise T 1) h0
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [priceNoise])
  have h2 := localItoMod_congr (hB.filtered 0) (hw 0) (hv.noise T 0) (hv.square T)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [priceNoise])
  filter_upwards [hz,h1,h2] with ω he h1' h2' t ht
  unfold logPrice driftPath
  rw [Fin.sum_univ_two, ← h1' t ht, he t ht, ← h2' t ht]
  simp_rw [comp_eq, integral_const_mul]
  ring

lemma log_zero (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (T : ℝ≥0) (hv : Nice ℱ v) : ∀ᵐ ω ∂μ, logPrice hB T hv 0 ω = 0 := by
  filter_upwards [log_formula hB hw T hv,localItoMod_zero_ae (hB.filtered 0) (hw 0) (hv.square T)]
    with ω h1 h2
  rw [h1 0 zero_le, h2]
  simp

def price (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (S₀ : ℝ) (hv : Nice ℱ v) : Proc Ω :=
  fun t ω => S₀ * Real.exp (logPrice hB T hv t ω)

theorem price_solves (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0) (S₀ : ℝ) (hv : Nice ℱ v) :
    PEq hB T S₀ v (price hB T S₀ hv) := by
  constructor
  · filter_upwards [log_zero hB hw T hv] with ω h
    rw [price,h,Real.exp_zero,mul_one]
  · have he := HasItoDifferential.mul_exp (a := fun _ _ => 0) (σ := priceNoise v)
      hw h0 (measurable_const (a := S₀)) (log_differential hB T hv)
    simp only [zero_mul] at he
    exact he

theorem price_representation {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {S₀ : ℝ} {S : Proc Ω}
    (hv : Nice ℱ v) (hs : PEq hB T S₀ v S) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, S t ω = price hB T S₀ hv t ω := by
  have hh : HasItoDifferential hB T S (fun s ω => (0:ℝ) * S s ω)
      (fun j s ω => priceNoise v j s ω * S s ω) := by simpa only [zero_mul] using hs.2
  have he := HasItoDifferential.ae_forall_eq_mul_exp (a := fun _ _ => 0) (σ := priceNoise v)
    hw hh (log_differential hB T hv)
  filter_upwards [he,hs.1,log_zero hB hw T hv] with ω h1 h2 h3 t ht
  rw [h1 t ht,h2,h3,sub_zero]
  rfl

theorem price_unique {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {S₀ : ℝ} {S S' : Proc Ω}
    (hv : Nice ℱ v) (hs : PEq hB T S₀ v S) (hs' : PEq hB T S₀ v S') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, S t ω = S' t ω := by
  filter_upwards [price_representation hw hv hs, price_representation hw hv hs'] with ω h h' t ht
  exact (h t ht).trans (h' t ht).symm

theorem joint_unique (p : Coeff) {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {X Y : Vol Ω} {S₀ : ℝ} {S S' : Proc Ω}
    (hx : VEq p hB T X) (hy : VEq p hB T Y)
    (hs : PEq hB T S₀ (coord X) S) (hs' : PEq hB T S₀ (coord Y) S') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω ∧ S t ω = S' t ω := by
  have hxy := vol_unique p hw hx hy
  have hsx : PEq hB T S₀ (coord X) S' := by
    refine ⟨hs'.1, hs'.2.congr (ae_of_all _ fun _ _ _ => rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩
    intro j
    filter_upwards [hxy] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [priceNoise,coord,hω s hs.2]
  filter_upwards [hxy, price_unique hw (nice_vol hx) hs hsx] with ω h h' t ht
  exact ⟨h t ht,h' t ht⟩

end ClassicalSV
