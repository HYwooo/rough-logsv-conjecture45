import RoughLogSVContinuity.Ito.MFExistence

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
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

/-- A model at another horizon, with the same coefficients. -/
def atHorizon (p : ModelParams) {r : ℝ} (hr : 0 < r) : ModelParams :=
  {p with T := r, hT_pos := hr}

theorem conjecture45_from_equation {p : ModelParams} (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : EqOne p hB (endT p) S₀ X S) :
    Integrable (S (endT p)) μ ∧ (∫ ω, S (endT p) ω ∂μ) < S₀ :=
  classical_conjecture45 p hw hx.1 (vol_nonnegative hw h0 hx.1) h hx.2

/-- The two equations are equivalent to the fixed-time limits on uniform meshes.
The price is tested at every maturity including the initial condition at 0. -/
theorem sums_iff (p : ModelParams) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (h : 0 < S₀) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => S t ω) (Icc 0 (endT p))) :
    EqOne p hB (endT p) S₀ X S ↔
      Nice ℱ (coord X) ∧
      (∀ r ∈ Icc 0 p.T, TendstoInMeasure μ (fun n =>
        atTime (fractional p) (drivers hB) (realProc (coord X)) (regularGrid p.T p.hT_pos n) r)
          atTop (fun ω => realProc (coord X) ω r - p.σ₀)) ∧
      (∀ᵐ ω ∂μ, S 0 ω = S₀) ∧
      (∀ r : ℝ, ∀ hr : 0 < r, r ≤ p.T → ProductPrice (drivers hB) (realProc (coord X))
        (regularGrid r hr) S₀ (S r.toNNReal)) := by
  constructor
  · intro hx
    obtain ⟨ha,he⟩ := (volterra_iff p hB hw X).mp hx.1
    refine ⟨ha,he,hx.2.1,fun r hr ht => ?_⟩
    have hu := hx.restrict hw (Real.toNNReal_mono ht)
    have hv : VEq (atHorizon p hr) hB (endT (atHorizon p hr)) X := hu.1
    exact (product_iff hw (vol_regular hw hv (vol_nonnegative hw h0 hv)) ha h).mpr
      ((price_representation hw ha hu.2).mono fun _ h' => h' _ le_rfl)
  · rintro ⟨ha,he,hs,hp⟩
    have hx := (volterra_iff p hB hw X).mpr ⟨ha,he⟩
    have hu := price_solves hB hw h0 (endT p) S₀ ha
    have hprice (t : ℝ≥0) (ht : t ≤ endT p) :
        price hB (endT p) S₀ ha t =ᵐ[μ] S t := by
      rcases (zero_le (a := t)).eq_or_lt with rfl|ht'
      · filter_upwards [hu.1,hs] with ω h1 h2
        exact h1.trans h2.symm
      have hr := NNReal.coe_pos.mpr ht'
      have hl : (t:ℝ) ≤ p.T := by
        simpa only [endT, Real.coe_toNNReal _ p.hT_pos.le] using NNReal.coe_le_coe.mpr ht
      have hv : VEq (atHorizon p hr) hB (endT (atHorizon p hr)) X :=
        hx.mono_horizon (Real.toNNReal_mono hl)
      have h1 := (product_iff hw (vol_regular hw hv (vol_nonnegative hw h0 hv)) ha h).mp
        (hp _ hr hl)
      have h2 := price_representation hw ha
        (show PEq hB (t:ℝ).toNNReal S₀ (coord X) (price hB (endT p) S₀ ha) from
        ⟨hu.1,hu.2.mono_horizon hw (Real.toNNReal_mono hl)⟩)
      rw [← Real.toNNReal_coe (r := t)]
      filter_upwards [h1,h2] with ω hh hh'
      exact (hh' _ le_rfl).trans hh.symm
    have hS := ae_forall_eq_of_continuousOn _ (hu.2.ae_continuousOn hw) hc hprice
    refine ⟨hx,hs,hu.2.congr hS (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩
    intro j
    filter_upwards [hS] with ω hh
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hh'
    rw [hh s hh'.2]
end ClassicalSV
