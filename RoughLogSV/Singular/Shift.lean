import RoughLogSV.Classical
import RoughLogSV.ItoShift
import RoughLogSV.Model

/-!
# Singular-kernel local Itô drift shifts

This file extends the local Itô drift-shift identities of `RoughLogSVItoShift` to singular
Volterra integrands `s ↦ k (S - s) * g_s`, where `k` may be singular at `0` and `g` is continuous
adapted.  The integrand is first stopped in `g` at exit times from large balls and cut off away
from the horizon; the cut-off integrands are locally bounded and their Itô integrals are compared
by a dominated-convergence subsequence argument.  This removes the local-boundedness hypothesis at
the singular endpoint and yields the `shareIto` and `constIto` fields of `RoughVolterraBridge`
for the singular fractional kernel `H < 1 / 2`.
-/

noncomputable section

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularShift

open RoughLogSVConjecture45 RoughLogSVStochastic RoughLogSVAssembly RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVItoShift
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

/-! ### Helper lemmas -/

/-- A deterministic time function times a constant is square-integrable for the predictable
time–probability product measure on a horizon, whenever its square is integrable in time. -/
private lemma memLp_trimMeasureT_time_const_abs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0} {k : ℝ≥0 → ℝ} {c : ℝ}
    (hk_meas : Measurable k)
    (hk_sq : IntegrableOn (fun s : ℝ≥0 => k (S - s) ^ 2) (Ioc 0 S) timeMeasure) :
    MemLp (Function.uncurry fun s (_ : Ω) => c * |k (S - s)|) 2
      (trimMeasureT (μ := P) S ℱ) := by
  have hpred : IsStronglyPredictable ℱ (fun s (_ : Ω) => c * |k (S - s)|) := by
    refine isStronglyPredictable_of_time ℱ ?_
    exact (((hk_meas.comp (measurable_const.sub measurable_id)).abs).const_mul c).stronglyMeasurable
  have hf_meas : Measurable fun s : ℝ≥0 => c * |k (S - s)| :=
    ((hk_meas.comp (measurable_const.sub measurable_id)).abs).const_mul c
  have hf_int : Integrable (fun s : ℝ≥0 => (c * |k (S - s)|) ^ 2) (timeMeasureT S) := by
    simpa only [timeMeasureT, mul_pow, sq_abs] using hk_sq.integrable.const_mul (c ^ 2)
  have hf_mem : MemLp (fun s : ℝ≥0 => c * |k (S - s)|) 2 (timeMeasureT S) :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_int
  have hprod : MemLp (Function.uncurry fun s (_ : Ω) => c * |k (S - s)|) 2
      ((timeMeasureT S).prod P) := by
    have hfun : Function.uncurry (fun s (_ : Ω) => c * |k (S - s)|) =
        fun x : ℝ≥0 × Ω => c * |k (S - x.1)| := by
      funext x
      rfl
    rw [hfun]
    exact hf_mem.comp_fst P
  refine memLp_iff.mpr ?_
  rw [trimMeasureT, eLpNorm_trim ℱ.predictable_le_prod hpred]
  exact memLp_iff.mp hprod

/-- A time-only real process is predictable and pathwise bounded by a constant factor of
`|k(S - ·)|`. -/
private lemma pathwiseSquareIntegrable_kernelMul
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {S : ℝ≥0} {k : ℝ≥0 → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hgad : StronglyAdapted ℱ g) (hgc : ∀ ω, Continuous fun s => g s ω)
    (hk_meas : Measurable k)
    (hk_sq : IntegrableOn (fun s : ℝ≥0 => k (S - s) ^ 2) (Ioc 0 S) timeMeasure) :
    PathwiseSquareIntegrable ℱ S (fun s ω => k (S - s) * g s ω) := by
  have hgpred : IsStronglyPredictable ℱ g :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hgad fun ω _ =>
      (hgc ω).continuousWithinAt
  have hkpred : IsStronglyPredictable ℱ (fun s (_ : Ω) => k (S - s)) := by
    refine isStronglyPredictable_of_time ℱ ?_
    exact (hk_meas.comp (measurable_const.sub measurable_id)).stronglyMeasurable
  refine ⟨hkpred.mul hgpred, fun ω => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
    (hgc ω).continuousOn
  set C' : ℝ := max C 0 with hC'
  have hC'nonneg : 0 ≤ C' := le_max_right _ _
  have hbdd : ∀ s ∈ Ioc (0 : ℝ≥0) S, |g s ω| ≤ C' := fun s hs =>
    (hC s ⟨zero_le, hs.2⟩).trans (le_max_left _ _)
  have hdom : Integrable (fun s : ℝ≥0 => C' ^ 2 * ‖k (S - s) ^ 2‖)
      (timeMeasureT S) := by
    have h := (by simpa only [timeMeasureT] using hk_sq : IntegrableOn
      (fun s : ℝ≥0 => k (S - s) ^ 2) (Ioc 0 S) timeMeasure)
    exact h.norm.const_mul (C' ^ 2)
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ≥0 => (k (S - s) * g s ω) ^ 2) (timeMeasureT S) := by
    have hm : Measurable fun s : ℝ≥0 => (k (S - s) * g s ω) ^ 2 :=
      ((hk_meas.comp (measurable_const.sub measurable_id)).mul (hgc ω).measurable).pow_const 2
    exact hm.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc (0 : ℝ≥0) S) measurableSet_Ioc]
    with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hg : |g s ω| ≤ C' := hbdd s hs
  calc
    (k (S - s) * g s ω) ^ 2 = |k (S - s)| ^ 2 * |g s ω| ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
    _ ≤ |k (S - s)| ^ 2 * C' ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg 2) (sq_nonneg _)
    _ = C' ^ 2 * |k (S - s) ^ 2| := by
      rw [show |k (S - s) ^ 2| = k (S - s) ^ 2 from
        abs_of_nonneg (sq_nonneg (k (S - s))), sq_abs]
      ring

/-- Cut-off at a stopping time preserves `PathwiseSquareIntegrable`. -/
private lemma pathwiseSquareIntegrable_cutIoc
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0}
    {σ : ℝ≥0 → Ω → ℝ} (hσ : PathwiseSquareIntegrable ℱ S σ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    PathwiseSquareIntegrable ℱ S
      (fun s ω => cutIoc τ (Function.uncurry σ) (s, ω)) := by
  refine hσ.of_abs_le (hσ.predictable.indicator (measurableSet_stochIoc_zero hτ)) ?_
  intro s ω
  simpa only [Function.uncurry_apply_pair] using abs_cutIoc_le τ (Function.uncurry σ) (s, ω)

/-- Reindexing a uniformly convergent sequence by a strictly increasing map. -/
private lemma tendstoUniformlyOn_comp_strictMono
    {α : Type*} {F : ℕ → α → ℝ} {f : α → ℝ} {s : Set α} {m : ℕ → ℕ}
    (h : TendstoUniformlyOn F f atTop s) (hm : StrictMono m) :
    TendstoUniformlyOn (fun n => F (m n)) f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact hm.tendsto_atTop.eventually (h ε hε)

/-- **Singular-kernel local Itô shift by a drift path.** Let `W` be a Brownian motion under `μ`,
`Q` an equivalent probability measure, and let `B = W - a ∫ b ds` (stopped at `Tdrift`) be a
Brownian motion under `Q`. For a kernel `k` which is square integrable in `L²` and locally bounded
away from `0`, and a continuous adapted process `g`, the local Itô integral of
`s ↦ k (S - s) * g_s` transforms as

`localItoMod B σ S = localItoMod W σ S - a * ∫₀^S (k(S-s) g_s) b_s ds`

`Q`-almost surely, where `σ = k(S - ·) g`. -/
theorem localItoMod_sub_driftPath_of_kernel
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsComplete Q]
    {W : ℝ≥0 → Ω → ℝ} {a : ℝ} {b : ℝ≥0 → Ω → ℝ} {Tdrift S : ℝ≥0}
    {g : ℝ≥0 → Ω → ℝ} {k : ℝ≥0 → ℝ} {σ : ℝ≥0 → Ω → ℝ}
    (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (hWμ : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t => W t ω)
    (hbpred : IsStronglyPredictable ℱ b)
    (hbint : ∀ ω, IntegrableOn (fun s => b s ω) (Ioc 0 Tdrift) timeMeasure)
    (hbQ : IsLocallyBounded ℱ Q (Function.uncurry b))
    (hBQ : IsFilteredPreBrownian
      (fun t ω => W t ω - a * driftPath b (min t Tdrift) ω) ℱ Q)
    (hST : S ≤ Tdrift) (hSpos : 0 < S)
    (hgad : StronglyAdapted ℱ g) (hgc : ∀ ω, Continuous fun s => g s ω)
    (hk_meas : Measurable k)
    (hk_bdd : ∀ ε > 0, ∃ C, ∀ r ∈ Icc ε S, |k r| ≤ C)
    (hk_sq : IntegrableOn (fun s : ℝ≥0 => k (S - s) ^ 2) (Ioc 0 S) timeMeasure)
    (hσ : PathwiseSquareIntegrable ℱ S σ)
    (hσ_eq : ∀ s ω, σ s ω = k (S - s) * g s ω) :
    ∀ᵐ ω ∂Q,
      localItoMod hBQ hσ S ω =
        localItoMod hWμ hσ S ω
          - a * ∫ s in Ioc 0 S, (k (S - s) * g s ω) * b s ω ∂timeMeasure := by
  let σc : ℝ≥0 → Ω → ℝ := fun s ω => k (S - s) * g s ω
  have hσc : PathwiseSquareIntegrable ℱ S σc :=
    pathwiseSquareIntegrable_kernelMul hgad hgc hk_meas hk_sq
  let B : ℝ≥0 → Ω → ℝ := fun t ω => W t ω - a * driftPath b (min t Tdrift) ω
  have hBQ' : IsFilteredPreBrownian B ℱ Q := hBQ
  have hFV : IsFiniteVariationProcess ℱ (fun t ω => driftPath b (min t Tdrift) ω) :=
    isFiniteVariationProcess_driftPath_min (T := Tdrift) hbpred hbint
  have hBc : ∀ ω, Continuous fun t => B t ω := fun ω =>
    (hWc ω).sub (continuous_const.mul (hFV.continuous ω))
  -- stopping times bounding `g` by `N + 1`
  let ρ : ℕ → Ω → ℝ≥0 := fun N ω =>
    exitCap S g (Metric.ball 0 ((N : ℝ) + 1)) ω
  have hρ_stop (N : ℕ) : IsStop ℱ (ρ N) :=
    isStop_iff_isStoppingTime.mpr (isStoppingTime_exitCap Metric.isOpen_ball
      (fun t => (hgad t).measurable) hgc S)
  have hρ_le (N : ℕ) (ω : Ω) : ρ N ω ≤ S := exitCap_le g _ ω
  have hρ_bound (N : ℕ) (ω : Ω) {s : ℝ≥0} (hs : 0 < s) (hle : s ≤ ρ N ω) :
      |g s ω| ≤ (N : ℝ) + 1 := by
    have hmem := mem_of_pos_of_le_exitCap (hgc ω) Metric.isClosed_closedBall
      (Metric.ball_subset_closedBall) hs hle
    have hdist : dist (g s ω) 0 ≤ (N : ℝ) + 1 := Metric.mem_closedBall.mp hmem
    simpa [Real.dist_eq, abs_sub_comm] using hdist
  have hρ_eventual (ω : Ω) : ∃ N0 : ℕ, ∀ N ≥ N0, ρ N ω = S := by
    obtain ⟨C, hC⟩ := exists_forall_le_exitCap_ball (X := g) (hgc ω) S
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max C 0)
    refine ⟨N0, fun N hN => ?_⟩
    have hNr : (N : ℝ) ≥ (N0 : ℝ) := by exact_mod_cast hN
    have hgt : C < (N : ℝ) + 1 := by
      have hmax : max C 0 < (N0 : ℝ) := hN0
      have hle : max C 0 ≤ (N : ℝ) := le_trans (le_of_lt hmax) hNr
      have hC0 : C ≤ max C 0 := le_max_left _ _
      linarith
    exact le_antisymm (exitCap_le g _ ω) (hC _ hgt S le_rfl)
  -- stopped kernel integrands
  let σN : ℕ → ℝ≥0 → Ω → ℝ := fun N s ω =>
    cutIoc (fun ω => (ρ N ω : WithTop ℝ≥0)) (Function.uncurry σc) (s, ω)
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun N s _ => ((N : ℝ) + 1) * |k (S - s)|
  have hσN_pred (N : ℕ) : IsStronglyPredictable ℱ (σN N) := by
    have h := hσc.predictable.indicator
      (measurableSet_stochIoc_zero (hρ_stop N).isStoppingTime)
    have hfun : Function.uncurry (σN N) =
        (stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0))).indicator (Function.uncurry σc) := by
      funext p
      rfl
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry (σN N))
    rw [hfun]
    exact h
  have hσN (N : ℕ) : PathwiseSquareIntegrable ℱ S (σN N) :=
    pathwiseSquareIntegrable_cutIoc hσc (hρ_stop N).isStoppingTime
  have hσN_mem (N : ℕ) (s : ℝ≥0) (ω : Ω)
      (hmem : (s, ω) ∈ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0))) :
      σN N s ω = σc s ω := by
    have h := cutIoc_of_mem hmem (Function.uncurry σc)
    simpa [σN, Function.uncurry] using h
  have hσN_notMem (N : ℕ) (s : ℝ≥0) (ω : Ω)
      (hnot : (s, ω) ∉ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0))) :
      σN N s ω = 0 := by
    have h := cutIoc_of_notMem hnot (Function.uncurry σc)
    simpa [σN, cutIoc] using h
  have hσN_le_σc (N : ℕ) (s : ℝ≥0) (ω : Ω) : |σN N s ω| ≤ |σc s ω| := by
    simpa [σN, Function.uncurry_apply_pair] using
      abs_cutIoc_le (fun ω => (ρ N ω : WithTop ℝ≥0)) (Function.uncurry σc) (s, ω)
  have hσN_G (N : ℕ) : ∀ s ω, |σN N s ω| ≤ G N s ω := by
    intro s ω
    by_cases hs : 0 < s
    · by_cases hsρ : s ≤ ρ N ω
      · have hmem : (s, ω) ∈ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) :=
          mem_stochIoc_zero.2 ⟨hs, WithTop.coe_le_coe.2 hsρ⟩
        have hval : σN N s ω = k (S - s) * g s ω := by
          rw [hσN_mem N s ω hmem]
        rw [hval]
        have hgb := hρ_bound N ω hs hsρ
        have hk0 : 0 ≤ |k (S - s)| := abs_nonneg _
        simp only [G]
        rw [abs_mul]
        calc |k (S - s)| * |g s ω| ≤ |k (S - s)| * ((N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hgb hk0
          _ = ((N : ℝ) + 1) * |k (S - s)| := by ring
      · have hnot : (s, ω) ∉ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) := by
          intro h
          exact hsρ (WithTop.coe_le_coe.mp (mem_stochIoc_zero.mp h).2)
        have hzero : σN N s ω = 0 := hσN_notMem N s ω hnot
        simp only [hzero, abs_zero, G]
        exact mul_nonneg (by positivity) (abs_nonneg _)
    · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) (zero_le : (0 : ℝ≥0) ≤ s)
      subst s
      have hnot : ((0 : ℝ≥0), ω) ∉ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) := by
        intro h
        exact lt_irrefl (0 : ℝ≥0) (mem_stochIoc_zero.mp h).1
      have hzero : σN N 0 ω = 0 := hσN_notMem N 0 ω hnot
      simp only [hzero, abs_zero, G]
      exact mul_nonneg (by positivity) (abs_nonneg _)
  -- cutoffs approximating `σN` away from the singular endpoint `S`
  let ε : ℕ → ℝ≥0 := fun n => S * (1 / ((n : ℝ≥0) + 1))
  let cutT : ℕ → ℝ≥0 := fun n => S - ε n
  have hε_le_S (n : ℕ) : ε n ≤ S := by
    have hden : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    have hd : (1 : ℝ≥0) ≤ (n : ℝ≥0) + 1 :=
      le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0))
    have hfrac : (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 := by
      rw [div_le_one hden]
      exact hd
    calc ε n = S * (1 / ((n : ℝ≥0) + 1)) := rfl
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left hfrac (zero_le : (0 : ℝ≥0) ≤ S)
      _ = S := mul_one S
  have hcut_add (n : ℕ) : cutT n + ε n = S := by
    simpa [cutT] using tsub_add_cancel_of_le (hε_le_S n)
  have hε_pos (n : ℕ) : 0 < ε n := by
    refine mul_pos hSpos ?_
    positivity
  have hcut_tendsto : Tendsto cutT atTop (𝓝 S) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => S * ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h0
    have h2 : Tendsto (fun n : ℕ => S - S * ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)))
        atTop (𝓝 S) := by
      simpa using tendsto_const_nhds.sub h1
    simpa [cutT, ε] using h2
  let cutoff : ℕ → ℝ≥0 → ℝ := fun n s => if s ≤ cutT n then 1 else 0
  have hcutoff_meas (n : ℕ) : Measurable (cutoff n) := by
    have hset : MeasurableSet {s : ℝ≥0 | s ≤ cutT n} :=
      measurableSet_le measurable_id measurable_const
    exact Measurable.ite hset measurable_const measurable_const
  have hcutoff_abs (n : ℕ) (s : ℝ≥0) : |cutoff n s| ≤ 1 := by
    by_cases hs : s ≤ cutT n <;> simp [cutoff, hs]
  let σn : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun N n s ω => cutoff n s * σN N s ω
  have hσn_pred (N n : ℕ) : IsStronglyPredictable ℱ (σn N n) :=
    (isStronglyPredictable_of_time ℱ (hcutoff_meas n).stronglyMeasurable).mul (hσN_pred N)
  have hσn (N n : ℕ) : PathwiseSquareIntegrable ℱ S (σn N n) := by
    refine (hσN N).of_abs_le (hσn_pred N n) fun s ω => ?_
    dsimp only [σn]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hcutoff_abs n s)
  have hσn_le_σN (N n : ℕ) (s : ℝ≥0) (ω : Ω) : |σn N n s ω| ≤ |σN N s ω| := by
    dsimp only [σn]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hcutoff_abs n s)
  have hσn_le_σc (N n : ℕ) (s : ℝ≥0) (ω : Ω) : |σn N n s ω| ≤ |σc s ω| :=
    (hσn_le_σN N n s ω).trans (hσN_le_σc N s ω)
  have hσn_G (N n : ℕ) : ∀ s ω, |σn N n s ω| ≤ G N s ω := fun s ω =>
    (hσn_le_σN N n s ω).trans (hσN_G N s ω)
  have hσn_bounded (N n : ℕ) : ∃ C : ℝ, ∀ z : ℝ≥0 × Ω,
      |Function.uncurry (σn N n) z| ≤ C := by
    obtain ⟨Ck, hCk⟩ := hk_bdd (ε n) (hε_pos n)
    set Ck' : ℝ := max Ck 0 with hCk'
    have hCk_nonneg : 0 ≤ Ck' := le_max_right _ _
    refine ⟨((N : ℝ) + 1) * Ck', fun z => ?_⟩
    rcases z with ⟨s, ω⟩
    by_cases hs0 : s = 0
    · subst s
      have hnot : ((0 : ℝ≥0), ω) ∉ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) := by
        intro h
        exact lt_irrefl (0 : ℝ≥0) (mem_stochIoc_zero.mp h).1
      have hzeroN : σN N 0 ω = 0 := hσN_notMem N 0 ω hnot
      have hzeron : σn N n 0 ω = 0 := by simp [σn, hzeroN]
      simpa [Function.uncurry, hzeron] using
        mul_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1)) hCk_nonneg
    · have hs0pos : 0 < s := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ s) (Ne.symm hs0)
      by_cases hle : s ≤ cutT n
      · have hcut1 : cutoff n s = 1 := by simp [cutoff, hle]
        have hvaln : σn N n s ω = σN N s ω := by simp [σn, hcut1]
        rw [Function.uncurry_apply_pair, hvaln]
        by_cases hρs : s ≤ ρ N ω
        · have hmem : (s, ω) ∈ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) :=
            mem_stochIoc_zero.2 ⟨hs0pos, WithTop.coe_le_coe.2 hρs⟩
          have hvalN : σN N s ω = k (S - s) * g s ω := by
            rw [hσN_mem N s ω hmem]
          rw [hvalN, abs_mul]
          have hr_low : ε n ≤ S - s := by
            have hsum : s + ε n ≤ S := by
              calc s + ε n = ε n + s := add_comm _ _
                _ ≤ ε n + cutT n := add_le_add_right hle (ε n)
                _ = cutT n + ε n := add_comm _ _
                _ = S := hcut_add n
            exact le_tsub_of_add_le_left hsum
          have hrIcc : S - s ∈ Icc (ε n) S := ⟨hr_low, tsub_le_self⟩
          have hk_le : |k (S - s)| ≤ Ck' := (hCk (S - s) hrIcc).trans (le_max_left _ _)
          have hg_le : |g s ω| ≤ (N : ℝ) + 1 := hρ_bound N ω hs0pos hρs
          calc |k (S - s)| * |g s ω| ≤ Ck' * ((N : ℝ) + 1) :=
                mul_le_mul hk_le hg_le (abs_nonneg _) hCk_nonneg
            _ = ((N : ℝ) + 1) * Ck' := by ring
        · have hnot : (s, ω) ∉ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) := by
            intro h
            exact hρs (WithTop.coe_le_coe.mp (mem_stochIoc_zero.mp h).2)
          have hvalN : σN N s ω = 0 := hσN_notMem N s ω hnot
          simpa [hvalN] using
            mul_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1)) hCk_nonneg
      · have hcut0 : cutoff n s = 0 := by simp [cutoff, hle]
        have hzeron : σn N n s ω = 0 := by simp [σn, hcut0]
        simpa [Function.uncurry, hzeron] using
          mul_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1)) hCk_nonneg
  have hσn_lim (N : ℕ) (ω : Ω) : ∀ᵐ s ∂timeMeasureT S,
      Tendsto (fun n => σn N n s ω) atTop (𝓝 (σN N s ω)) := by
    filter_upwards [ae_lt_timeMeasureT S] with s hslt
    have hle : ∀ᶠ n in atTop, s ≤ cutT n :=
      hcut_tendsto.eventually (Ici_mem_nhds hslt)
    have hEqevent : ∀ᶠ n in atTop, σn N n s ω = σN N s ω := by
      filter_upwards [hle] with n hn
      simp [σn, cutoff, hn]
    exact (tendsto_const_nhds (x := σN N s ω)).congr'
      (hEqevent.mono fun n hn => hn.symm)
  -- convergence of the locally bounded cut-off integrals and identification of the limits
  have hEqN_all : ∀ N : ℕ, ∀ᵐ ω ∂Q,
      localItoMod hBQ' (hσN N) S ω =
        localItoMod hWμ (hσN N) S ω
          - a * ∫ s in Ioc 0 S, σN N s ω * b s ω ∂timeMeasure := by
    intro N
    have hGμ : MemLp (Function.uncurry (G N)) 2 (trimMeasureT (μ := μ) S ℱ) :=
      memLp_trimMeasureT_time_const_abs (P := μ) hk_meas hk_sq
    have hGQ : MemLp (Function.uncurry (G N)) 2 (trimMeasureT (μ := Q) S ℱ) :=
      memLp_trimMeasureT_time_const_abs (P := Q) hk_meas hk_sq
    obtain ⟨ns, hns, hWconv⟩ := exists_subseq_tendstoUniformlyOn_localItoMod
      (μ := μ) (ℱ := ℱ) (T := S) (κ := Unit)
      (W := fun _ : Unit => W) (hW := fun _ => hWμ)
      (hWc := fun _ ω => hWc ω)
      (σ := fun (_ : Unit) (n : ℕ) => σn N n)
      (σ₀ := fun (_ : Unit) => σN N)
      (G := G N)
      (hσ := fun _ n => hσn N n)
      (hσ₀ := fun _ => hσN N)
      (hG := hGμ)
      (hσG := fun _ n t ω => hσn_G N n t ω)
      (hlim := fun _ => ae_of_all μ (hσn_lim N))
    have hlim_sub : ∀ᵐ ω ∂Q, ∀ᵐ s ∂timeMeasureT S,
        Tendsto (fun n => σn N (ns n) s ω) atTop (𝓝 (σN N s ω)) := by
      refine ae_of_all Q fun ω => ?_
      filter_upwards [hσn_lim N ω] with s hs
      exact hs.comp hns.tendsto_atTop
    obtain ⟨ms, hms, hBconv⟩ := exists_subseq_tendstoUniformlyOn_localItoMod
      (μ := Q) (ℱ := ℱ) (T := S) (κ := Unit)
      (W := fun _ : Unit => B) (hW := fun _ => hBQ')
      (hWc := fun _ ω => hBc ω)
      (σ := fun (_ : Unit) (n : ℕ) => σn N (ns n))
      (σ₀ := fun (_ : Unit) => σN N)
      (G := G N)
      (hσ := fun _ n => hσn N (ns n))
      (hσ₀ := fun _ => hσN N)
      (hG := hGQ)
      (hσG := fun _ n t ω => hσn_G N (ns n) t ω)
      (hlim := fun _ => hlim_sub)
    let ks : ℕ → ℕ := fun n => ns (ms n)
    have hks : StrictMono ks := hns.comp hms
    have hLoc : ∀ (P : Measure Ω) (n : ℕ),
        IsLocallyBounded ℱ P (Function.uncurry (σn N n)) := fun P n => by
      obtain ⟨C, hC⟩ := hσn_bounded N n
      exact isLocallyBounded_of_bounded (c := C) hC
    have hshift (n : ℕ) : ∀ᵐ ω ∂Q,
        localItoMod hBQ' (hσn N (ks n)) S ω =
          localItoMod hWμ (hσn N (ks n)) S ω
            - a * ∫ s in Ioc 0 S, σn N (ks n) s ω * b s ω ∂timeMeasure := by
      have hmain := localItoMod_sub_driftPath
        (μ := μ) (Q := Q) (ℱ := ℱ)
        (W := W) (a := a) (b := b) (T := Tdrift) (S := S)
        hQμ hμQ hWμ hWc hbpred hbint hbQ hBQ' hST
        (σ := σn N (ks n)) (hσ := hσn N (ks n))
        (hLoc μ (ks n)) (hLoc Q (ks n))
      filter_upwards [hmain] with ω hω
      exact hω S le_rfl
    have hB_at : ∀ᵐ ω ∂Q,
        Tendsto (fun n => localItoMod hBQ' (hσn N (ks n)) S ω) atTop
          (𝓝 (localItoMod hBQ' (hσN N) S ω)) := by
      filter_upwards [hBconv] with ω hω
      have h := (hω ()).tendsto_at (show S ∈ Icc (0 : ℝ≥0) S from ⟨(zero_le : (0 : ℝ≥0) ≤ S), le_rfl⟩)
      simpa [ks] using h
    have hW_unif_sub : ∀ᵐ ω ∂μ,
        TendstoUniformlyOn (fun n t => localItoMod hWμ (hσn N (ks n)) t ω)
          (fun t => localItoMod hWμ (hσN N) t ω) atTop (Icc 0 S) := by
      filter_upwards [hWconv] with ω hω
      have h := tendstoUniformlyOn_comp_strictMono (hω ()) hms
      simpa [ks] using h
    have hW_at : ∀ᵐ ω ∂Q,
        Tendsto (fun n => localItoMod hWμ (hσn N (ks n)) S ω) atTop
          (𝓝 (localItoMod hWμ (hσN N) S ω)) := by
      filter_upwards [hQμ.ae_le hW_unif_sub] with ω hω
      exact hω.tendsto_at (show S ∈ Icc (0 : ℝ≥0) S from ⟨(zero_le : (0 : ℝ≥0) ≤ S), le_rfl⟩)
    have hI_conv : ∀ᵐ ω ∂Q,
        Tendsto (fun n => ∫ s in Ioc 0 S, σn N (ks n) s ω * b s ω ∂timeMeasure)
          atTop (𝓝 (∫ s in Ioc 0 S, σN N s ω * b s ω ∂timeMeasure)) := by
      filter_upwards [hbQ.ae_isPathBounded] with ω hbω
      obtain ⟨C, hC⟩ := hbω S
      set C' : ℝ := max C 0 with hC'
      have hC'_nonneg : 0 ≤ C' := le_max_right _ _
      have hbC : ∀ s ∈ Ioc (0 : ℝ≥0) S, |b s ω| ≤ C' := fun s hs =>
        (hC s hs).trans (le_max_left _ _)
      have hσc_path_meas : Measurable fun s : ℝ≥0 => σc s ω :=
        IsStronglyPredictable.measurable_path hσc.predictable ω
      have hσc_L2 : MemLp (fun s : ℝ≥0 => σc s ω) 2 (timeMeasureT S) :=
        (memLp_two_iff_integrable_sq hσc_path_meas.aestronglyMeasurable).2
          (hσc.integrable_sq ω)
      have hσc_L1 : Integrable (fun s : ℝ≥0 => |σc s ω|) (timeMeasureT S) := by
        simpa only [Real.norm_eq_abs] using (hσc_L2.integrable one_le_two).norm
      have hdom : Integrable (fun s : ℝ≥0 => C' * |σc s ω|) (timeMeasureT S) :=
        hσc_L1.const_mul C'
      have hb_path_meas : Measurable fun s : ℝ≥0 => b s ω := IsStronglyPredictable.measurable_path hbpred ω
      have hF_meas (n : ℕ) : AEStronglyMeasurable
          (fun s : ℝ≥0 => σn N (ks n) s ω * b s ω) (timeMeasureT S) := by
        have hm : Measurable fun s : ℝ≥0 => σn N (ks n) s ω :=
          IsStronglyPredictable.measurable_path (hσn N (ks n)).predictable ω
        exact (hm.mul hb_path_meas).aestronglyMeasurable
      have hf_meas : AEStronglyMeasurable
          (fun s : ℝ≥0 => σN N s ω * b s ω) (timeMeasureT S) := by
        have hm : Measurable fun s : ℝ≥0 => σN N s ω :=
          IsStronglyPredictable.measurable_path (hσN N).predictable ω
        exact (hm.mul hb_path_meas).aestronglyMeasurable
      have hbound : ∀ n, ∀ᵐ s ∂timeMeasureT S,
          ‖σn N (ks n) s ω * b s ω‖ ≤ C' * |σc s ω| := by
        intro n
        filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc (0 : ℝ≥0) S)
          measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |σn N (ks n) s ω| ≤ |σc s ω| := hσn_le_σc N (ks n) s ω
        have h2 : |b s ω| ≤ C' := hbC s hs
        calc |σn N (ks n) s ω| * |b s ω| ≤ |σc s ω| * C' :=
              mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
          _ = C' * |σc s ω| := by ring
      have hlim_ae : ∀ᵐ s ∂timeMeasureT S,
          Tendsto (fun n => σn N (ks n) s ω * b s ω) atTop
            (𝓝 (σN N s ω * b s ω)) := by
        filter_upwards [hσn_lim N ω] with s hs
        exact (hs.comp hks.tendsto_atTop).mul_const (b s ω)
      have hDCT := tendsto_integral_of_dominated_convergence (μ := timeMeasureT S)
        (F := fun n s => σn N (ks n) s ω * b s ω)
        (f := fun s => σN N s ω * b s ω)
        (fun s => C' * |σc s ω|) hF_meas hdom hbound hlim_ae
      simpa only [timeMeasureT] using hDCT
    filter_upwards [ae_all_iff.mpr hshift, hB_at, hW_at, hI_conv] with ω hShift hBω hWω hIω
    have hRight : Tendsto (fun n => localItoMod hWμ (hσn N (ks n)) S ω
        - a * ∫ s in Ioc 0 S, σn N (ks n) s ω * b s ω ∂timeMeasure) atTop
        (𝓝 (localItoMod hWμ (hσN N) S ω
          - a * ∫ s in Ioc 0 S, σN N s ω * b s ω ∂timeMeasure)) :=
      hWω.sub (hIω.const_mul a)
    have hRight' : Tendsto (fun n => localItoMod hBQ' (hσn N (ks n)) S ω) atTop
        (𝓝 (localItoMod hWμ (hσN N) S ω
          - a * ∫ s in Ioc 0 S, σN N s ω * b s ω ∂timeMeasure)) :=
      hRight.congr' (Eventually.of_forall fun n => (hShift n).symm)
    exact tendsto_nhds_unique hBω hRight'
  -- compare the stopped integrands `σN` with the full kernel integrand `σc`
  have hσc_eq_σN_pt (N : ℕ) :
      ∀ ω t, t ∈ Ioc (0 : ℝ≥0) S → t ≤ ρ N ω → σc t ω = σN N t ω := by
    intro ω t ht hle
    have hmem : (t, ω) ∈ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) :=
      mem_stochIoc_zero.2 ⟨ht.1, WithTop.coe_le_coe.2 hle⟩
    have hval : σN N t ω = σc t ω := hσN_mem N t ω hmem
    exact hval.symm
  have hB_congr (N : ℕ) : ∀ᵐ ω ∂Q, ∀ t ≤ S, t ≤ ρ N ω →
      localItoMod hBQ' hσc t ω = localItoMod hBQ' (hσN N) t ω :=
    localItoMod_eq_until hBQ' hBc hσc (hσN N) (hρ_stop N)
      (ae_of_all Q (fun ω t ht hle => hσc_eq_σN_pt N ω t ht hle))
  have hW_congr (N : ℕ) : ∀ᵐ ω ∂Q, ∀ t ≤ S, t ≤ ρ N ω →
      localItoMod hWμ hσc t ω = localItoMod hWμ (hσN N) t ω :=
    hQμ.ae_le (localItoMod_eq_until hWμ hWc hσc (hσN N) (hρ_stop N)
      (ae_of_all μ (fun ω t ht hle => hσc_eq_σN_pt N ω t ht hle)))
  have hKernelEq : ∀ᵐ ω ∂Q,
      localItoMod hBQ' hσc S ω =
        localItoMod hWμ hσc S ω
          - a * ∫ s in Ioc 0 S, σc s ω * b s ω ∂timeMeasure := by
    have hρ_event : ∀ᵐ ω ∂Q, ∃ N : ℕ, S ≤ ρ N ω := by
      refine ae_of_all Q fun ω => ?_
      obtain ⟨N0, hN0⟩ := hρ_eventual ω
      exact ⟨N0, by rw [hN0 N0 le_rfl]⟩
    filter_upwards [ae_all_iff.mpr hEqN_all, ae_all_iff.mpr hB_congr,
      ae_all_iff.mpr hW_congr, hρ_event] with ω hEqNω hBcω hWcω hρev
    obtain ⟨N, hN⟩ := hρev
    have hEq := hEqNω N
    have hB := hBcω N S le_rfl hN
    have hW := hWcω N S le_rfl hN
    have hInt : (∫ s in Ioc 0 S, σN N s ω * b s ω ∂timeMeasure) =
        ∫ s in Ioc 0 S, σc s ω * b s ω ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc (0 : ℝ≥0) S)
        measurableSet_Ioc] with s hs
      have hmem : (s, ω) ∈ stochIoc 0 (fun ω => (ρ N ω : WithTop ℝ≥0)) :=
        mem_stochIoc_zero.2 ⟨hs.1, WithTop.coe_le_coe.2 (hs.2.trans hN)⟩
      have hval : σN N s ω = σc s ω := hσN_mem N s ω hmem
      rw [hval]
    rw [hB, hW, hEq, hInt]
  -- transfer from `σc` to the given integrand `σ`
  have hcongrB : ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hBQ' hσ t ω = localItoMod hBQ' hσc t ω :=
    localItoMod_congr hBQ' hBc hσc hσ
      (ae_of_all Q (fun ω => ae_of_all (timeMeasureT S) (fun s => hσ_eq s ω)))
  have hcongrW : ∀ᵐ ω ∂Q, ∀ t ≤ S,
      localItoMod hWμ hσ t ω = localItoMod hWμ hσc t ω :=
    hQμ.ae_le (localItoMod_congr hWμ hWc hσc hσ
      (ae_of_all μ (fun ω => ae_of_all (timeMeasureT S) (fun s => hσ_eq s ω))))
  filter_upwards [hKernelEq, hcongrB, hcongrW] with ω hK hB hW
  rw [hB S le_rfl, hW S le_rfl, hK]


/-! ### Kernel bounds and integrability -/

/-- On an interval `[ε, S]` with `ε > 0`, the fractional kernel is bounded. -/
lemma exists_bound_kernel_Icc (p : ModelParams) {ε S : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r ∈ Icc ε S, |kernel p r| ≤ C := by
  have hcont : ContinuousOn (kernel p) (Icc ε S) := by
    intro r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hεr : (ε : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      linarith
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    have hpow : ContinuousWithinAt (fun x : ℝ≥0 => (x : ℝ) ^ (p.H - 1 / 2))
        (Icc ε S) r :=
      (Real.continuousAt_rpow_const (r : ℝ) (p.H - 1 / 2) (Or.inl hrne)).comp_continuousWithinAt
        NNReal.continuous_coe.continuousWithinAt
    have hdiv : ContinuousWithinAt
        (fun x : ℝ≥0 => (x : ℝ) ^ (p.H - 1 / 2) / Real.Gamma (p.H + 1 / 2))
        (Icc ε S) r :=
      hpow.div_const (Real.Gamma (p.H + 1 / 2))
    change ContinuousWithinAt (kernel p) (Icc ε S) r
    exact hdiv
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := ε) (b := S)).exists_bound_of_continuousOn hcont
  refine ⟨C, fun r hr => ?_⟩
  have h := hC r hr
  simpa [Real.norm_eq_abs] using h

/-- The shifted squared fractional kernel is integrable on `(0, t]`. -/
lemma kernel_sub_integrable_sq (p : ModelParams) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 => kernel p (t - s) ^ 2) (Ioc 0 t) timeMeasure := by
  have h := (MathFinLib.ItoIntegralL2.measurePreserving_sub_left_timeMeasure t)
    |>.integrable_comp_of_integrable (g := fun r : ℝ≥0 => kernel p r ^ 2)
      (kernel_integrable_sq p t)
  change Integrable (fun s : ℝ≥0 => kernel p (t - s) ^ 2)
    (timeMeasure.restrict (Ioc 0 t)) at h
  exact h

/-! ### Singular-kernel share and constant tilts -/

/-- **Share-tilt singular-kernel local Itô comparison.** Under the share measure, the local Itô
integral of the Volterra diffusion integrand against the tilted driver differs from the original
integral by `shareDelta`, without any local-boundedness hypothesis. -/
theorem singular_shareIto
    {p : ModelParams} (M : RoughVolterraModel p) (_hH : p.H < 1 / 2) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    ∀ (hQprob : IsProbabilityMeasure M.shareMeasure)
      (hBhat : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
        M.ℱ M.shareMeasure)
      (t : ℝ≥0) (ht : t ≤ horizon p) (i j : Unit),
      letI : IsProbabilityMeasure M.shareMeasure := hQprob
      ∀ᵐ ω ∂M.shareMeasure,
        localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω =
          localItoMod ((weightedFamily (p := p) M.hB).filtered j)
            (M.hSol.diffusion t ht i j) t ω + shareDelta p M.σ t i j ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  intro hQprob hBhat t ht i j
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  have hQμ : M.shareMeasure ≪ M.μ := withDensity_absolutelyContinuous M.μ _
  have hμQ : M.μ ≪ M.shareMeasure :=
    RoughLogSVClassical.mu_absolutelyContinuous_shareMeasure M
  have hcompleteQ : M.ℱ.IsComplete M.shareMeasure :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQ
  letI : M.ℱ.IsComplete M.shareMeasure := hcompleteQ
  cases i
  cases j
  by_cases ht0 : t = 0
  · subst t
    have hshare_cont : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 =>
        shareBrownian p M.B M.σ s ω :=
      fun ω => RoughLogSVClassical.continuous_shareBrownian M ω
    have hweighted_cont : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 =>
        weightedDriver p M.B s ω :=
      fun ω => RoughLogSVClassical.continuous_weightedDriver M ω
    have hB0 := localItoMod_zero_ae (hBhat.filtered ()) hshare_cont
      (M.hSol.diffusion 0 ht () ())
    have hW0 : localItoMod ((weightedFamily (p := p) M.hB).filtered ())
        (M.hSol.diffusion 0 ht () ()) 0 =ᵐ[M.μ] 0 :=
      localItoMod_zero_ae ((weightedFamily (p := p) M.hB).filtered ())
        hweighted_cont (M.hSol.diffusion 0 ht () ())
    filter_upwards [hB0, hQμ.ae_le hW0] with ω hBz hWz
    rw [hBz, hWz]
    simp [shareDelta]
  · have hSpos : 0 < t := pos_iff_ne_zero.mpr ht0
    let k : ℝ≥0 → ℝ := kernel p
    let g : ℝ≥0 → M.Ω → ℝ := fun s ω => p.ϑ * M.σ s ω
    have hk_meas : Measurable k := kernel_measurable p
    have hk_bdd : ∀ ε > 0, ∃ C, ∀ r ∈ Icc ε t, |k r| ≤ C := by
      intro ε hε
      obtain ⟨C, hC⟩ := exists_bound_kernel_Icc p hε
      exact ⟨C, fun r hr => hC r (⟨hr.1, hr.2.trans ht⟩ : r ∈ Icc ε _)⟩
    have hk_sq : IntegrableOn (fun s : ℝ≥0 => k (t - s) ^ 2) (Ioc 0 t) timeMeasure :=
      kernel_sub_integrable_sq p t
    have hgad : StronglyAdapted M.ℱ g := by
      intro s
      exact (M.hσad s).const_mul p.ϑ
    have hgc : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 => g s ω := by
      intro ω
      exact continuous_const.mul (M.hσc ω)
    have hσ_eq : ∀ s (ω : M.Ω),
        convCoeff (kernel p) (scalarVolVec p) t s (sigmaProcess M.σ s ω) () ()
          = k (t - s) * g s ω := by
      intro s ω
      simp only [k, g, convCoeff, scalarVolVec, sigmaProcess, Pi.smul_apply, smul_eq_mul]
    have hWμ : IsFilteredPreBrownian (weightedDriver p M.B) M.ℱ M.μ :=
      (weightedFamily (p := p) M.hB).filtered ()
    have hWc : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 => weightedDriver p M.B s ω :=
      fun ω => RoughLogSVClassical.continuous_weightedDriver M ω
    have hbpred : IsStronglyPredictable M.ℱ M.σ := M.pathwiseSquareIntegrable.predictable
    have hbint : ∀ ω : M.Ω, IntegrableOn (fun s : ℝ≥0 => M.σ s ω)
        (Ioc 0 (horizon p)) timeMeasure :=
      fun ω => RoughLogSVClassical.integrableOn_sigma_model M ω
    have hbQ : IsLocallyBounded M.ℱ M.shareMeasure (Function.uncurry M.σ) :=
      isLocallyBounded_of_continuous M.hσad M.hσc
    have hBeq : (fun s (ω : M.Ω) => weightedDriver p M.B s ω
          - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω)
        = shareBrownian p M.B M.σ := by
      funext s ω
      simp [shareBrownian, driftPath]
    have hBQ : IsFilteredPreBrownian
        (fun s (ω : M.Ω) => weightedDriver p M.B s ω
          - (p.β / p.ϑ) * driftPath M.σ (min s (horizon p)) ω)
        M.ℱ M.shareMeasure := by
      rw [hBeq]
      exact hBhat.filtered ()
    have hmain := localItoMod_sub_driftPath_of_kernel
      (μ := M.μ) (Q := M.shareMeasure) (ℱ := M.ℱ)
      (W := weightedDriver p M.B) (a := p.β / p.ϑ) (b := M.σ)
      (Tdrift := horizon p) (S := t) (g := g) (k := k)
      (σ := fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) () ())
      (hQμ := hQμ) (hμQ := hμQ) (hWμ := hWμ) (hWc := hWc)
      (hbpred := hbpred) (hbint := hbint) (hbQ := hbQ) (hBQ := hBQ)
      (hST := ht) (hSpos := hSpos) (hgad := hgad) (hgc := hgc)
      (hk_meas := hk_meas) (hk_bdd := hk_bdd) (hk_sq := hk_sq)
      (hσ := M.hSol.diffusion t ht () ()) (hσ_eq := hσ_eq)
    have hleft : ∀ ω : M.Ω,
        localItoMod hBQ (M.hSol.diffusion t ht () ()) t ω =
          localItoMod (hBhat.filtered ()) (M.hSol.diffusion t ht () ()) t ω := by
      intro ω
      simp only [localItoMod]
      rw [hBeq]
    have hdelta : ∀ ω : M.Ω,
        -((p.β / p.ϑ) * ∫ s in Ioc 0 t,
            kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure)
          = shareDelta p M.σ t () () ω := by
      intro ω
      calc
        -((p.β / p.ϑ) * ∫ s in Ioc 0 t,
            kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure)
            = (-(p.β / p.ϑ)) * ∫ s in Ioc 0 t,
                kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure := by
                rw [neg_mul]
        _ = ∫ s in Ioc 0 t, (-(p.β / p.ϑ)) *
              (kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω) ∂timeMeasure := by
                rw [integral_const_mul]
        _ = ∫ s in Ioc 0 t,
              -(kernel p (t - s) * p.β * (M.σ s ω) ^ 2) ∂timeMeasure := by
                apply integral_congr_ae
                filter_upwards with s
                have hϑ : p.ϑ ≠ 0 := ne_of_gt p.ϑ_pos
                field_simp [hϑ]
        _ = -∫ s in Ioc 0 t,
              kernel p (t - s) * p.β * (M.σ s ω) ^ 2 ∂timeMeasure := by
                rw [integral_neg]
        _ = shareDelta p M.σ t () () ω := rfl
    filter_upwards [hmain] with ω hω
    have hω' : localItoMod (hBhat.filtered ()) (M.hSol.diffusion t ht () ()) t ω =
        localItoMod ((weightedFamily (p := p) M.hB).filtered ())
          (M.hSol.diffusion t ht () ()) t ω
          - (p.β / p.ϑ) * ∫ s in Ioc 0 t,
              kernel p (t - s) * (p.ϑ * M.σ s ω) * M.σ s ω ∂timeMeasure := by
      rw [← hleft ω]
      simpa [k, g] using hω
    rw [hω', sub_eq_add_neg, hdelta ω]


/-- **Constant-drift tilt singular-kernel local Itô comparison.** Under the constant-drift tilt,
the local Itô integral of the Volterra diffusion integrand against the tilted driver differs from
the share-tilted integral by `constDelta`, without local boundedness. -/
theorem singular_constIto
    {p : ModelParams} (M : RoughVolterraModel p) (_hH : p.H < 1 / 2) :
    letI : MeasurableSpace M.Ω := M.mΩ
    letI : IsProbabilityMeasure M.μ := M.hprob
    ∀ (Mconst : ℝ) (_hAM : 0 < p.A_M Mconst)
      (hQprob : IsProbabilityMeasure M.shareMeasure)
      (hQMprob : IsProbabilityMeasure (constTiltMeasure p M Mconst))
      (hBhat : IsBrownianFamily (fun _ : Unit => shareBrownian p M.B M.σ)
        M.ℱ M.shareMeasure)
      (hBM : IsBrownianFamily (fun _ : Unit => constBrownian p M.B M.σ Mconst)
        M.ℱ (constTiltMeasure p M Mconst))
      (t : ℝ≥0) (ht : t ≤ horizon p) (i j : Unit),
      letI : IsProbabilityMeasure M.shareMeasure := hQprob
      letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
      ∀ᵐ ω ∂(constTiltMeasure p M Mconst),
        localItoMod (hBM.filtered j) (M.hSol.diffusion t ht i j) t ω =
          localItoMod (hBhat.filtered j) (M.hSol.diffusion t ht i j) t ω
            + constDelta p M.σ Mconst t i j ω := by
  letI : MeasurableSpace M.Ω := M.mΩ
  letI : IsProbabilityMeasure M.μ := M.hprob
  intro Mconst hAM hQprob hQMprob hBhat hBM t ht i j
  letI : IsProbabilityMeasure M.shareMeasure := hQprob
  letI : IsProbabilityMeasure (constTiltMeasure p M Mconst) := hQMprob
  letI : M.ℱ.IsComplete M.μ := M.hcomplete
  have hμQhat : M.μ ≪ M.shareMeasure :=
    RoughLogSVClassical.mu_absolutelyContinuous_shareMeasure M
  have hQhatQM : M.shareMeasure ≪ constTiltMeasure p M Mconst :=
    RoughLogSVClassical.shareMeasure_absolutelyContinuous_constTiltMeasure M Mconst
  have hμQM : M.μ ≪ constTiltMeasure p M Mconst := hμQhat.trans hQhatQM
  have hQμ : constTiltMeasure p M Mconst ≪ M.shareMeasure :=
    withDensity_absolutelyContinuous M.shareMeasure _
  have hcompleteShare : M.ℱ.IsComplete M.shareMeasure :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQhat
  letI : M.ℱ.IsComplete M.shareMeasure := hcompleteShare
  have hcompleteQM : M.ℱ.IsComplete (constTiltMeasure p M Mconst) :=
    Filtration.IsComplete.of_absolutelyContinuous (𝓕 := M.ℱ) hμQM
  letI : M.ℱ.IsComplete (constTiltMeasure p M Mconst) := hcompleteQM
  cases i
  cases j
  by_cases ht0 : t = 0
  · subst t
    have hshare_cont : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 =>
        shareBrownian p M.B M.σ s ω :=
      fun ω => RoughLogSVClassical.continuous_shareBrownian M ω
    have hconst_cont : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 =>
        constBrownian p M.B M.σ Mconst s ω :=
      fun ω => RoughLogSVClassical.continuous_constBrownian M Mconst ω
    have hB0 : localItoMod (hBM.filtered ())
        (M.hSol.diffusion 0 ht () ()) 0 =ᵐ[constTiltMeasure p M Mconst] 0 :=
      localItoMod_zero_ae (hBM.filtered ()) hconst_cont
        (M.hSol.diffusion 0 ht () ())
    have hW0 : localItoMod (hBhat.filtered ())
        (M.hSol.diffusion 0 ht () ()) 0 =ᵐ[M.shareMeasure] 0 :=
      localItoMod_zero_ae (hBhat.filtered ()) hshare_cont
        (M.hSol.diffusion 0 ht () ())
    filter_upwards [hB0, hQμ.ae_le hW0] with ω hBz hWz
    rw [hBz, hWz]
    simp [constDelta]
  · have hSpos : 0 < t := pos_iff_ne_zero.mpr ht0
    let k : ℝ≥0 → ℝ := kernel p
    let g : ℝ≥0 → M.Ω → ℝ := fun s ω => p.ϑ * M.σ s ω
    have hk_meas : Measurable k := kernel_measurable p
    have hk_bdd : ∀ ε > 0, ∃ C, ∀ r ∈ Icc ε t, |k r| ≤ C := by
      intro ε hε
      obtain ⟨C, hC⟩ := exists_bound_kernel_Icc p hε
      exact ⟨C, fun r hr => hC r (⟨hr.1, hr.2.trans ht⟩ : r ∈ Icc ε _)⟩
    have hk_sq : IntegrableOn (fun s : ℝ≥0 => k (t - s) ^ 2) (Ioc 0 t) timeMeasure :=
      kernel_sub_integrable_sq p t
    have hgad : StronglyAdapted M.ℱ g := by
      intro s
      exact (M.hσad s).const_mul p.ϑ
    have hgc : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 => g s ω := by
      intro ω
      exact continuous_const.mul (M.hσc ω)
    have hσ_eq : ∀ s (ω : M.Ω),
        convCoeff (kernel p) (scalarVolVec p) t s (sigmaProcess M.σ s ω) () ()
          = k (t - s) * g s ω := by
      intro s ω
      simp only [k, g, convCoeff, scalarVolVec, sigmaProcess, Pi.smul_apply, smul_eq_mul]
    have hWμ : IsFilteredPreBrownian (shareBrownian p M.B M.σ) M.ℱ M.shareMeasure :=
      hBhat.filtered ()
    have hWc : ∀ ω : M.Ω, Continuous fun s : ℝ≥0 => shareBrownian p M.B M.σ s ω :=
      fun ω => RoughLogSVClassical.continuous_shareBrownian M ω
    -- the constant drift rate `1`
    let b1 : ℝ≥0 → M.Ω → ℝ := fun _ _ => (1 : ℝ)
    have hbpred : IsStronglyPredictable M.ℱ b1 :=
      isStronglyPredictable_const (ℱ := M.ℱ) (c := 1)
    have hbint : ∀ ω : M.Ω, IntegrableOn (fun s : ℝ≥0 => b1 s ω)
        (Ioc 0 (horizon p)) timeMeasure := by
      intro ω
      have hne : timeMeasure (Ioc (0 : ℝ≥0) (horizon p)) ≠ ∞ := by
        rw [timeMeasure_Ioc]
        exact ENNReal.ofReal_ne_top
      simpa [b1] using (integrableOn_const (μ := timeMeasure)
        (s := Ioc (0 : ℝ≥0) (horizon p)) (C := (1 : ℝ)) hne)
    have hbQ : IsLocallyBounded M.ℱ (constTiltMeasure p M Mconst)
        (Function.uncurry b1) := by
      refine isLocallyBounded_of_bounded (c := 1) fun z => ?_
      simp [Function.uncurry, b1]
    have hμQ : M.shareMeasure ≪ constTiltMeasure p M Mconst := hQhatQM
    have hBQ : IsFilteredPreBrownian
        (fun s (ω : M.Ω) => shareBrownian p M.B M.σ s ω
          - Mconst * driftPath b1 (min s (horizon p)) ω)
        M.ℱ (constTiltMeasure p M Mconst) := by
      have hfun : (fun s (ω : M.Ω) => shareBrownian p M.B M.σ s ω
            - Mconst * driftPath b1 (min s (horizon p)) ω)
          = constBrownian p M.B M.σ Mconst := by
        funext s ω
        simp [b1, constBrownian, driftPath_one]
      rw [hfun]
      exact hBM.filtered ()
    have hmain := localItoMod_sub_driftPath_of_kernel
      (μ := M.shareMeasure) (Q := constTiltMeasure p M Mconst) (ℱ := M.ℱ)
      (W := shareBrownian p M.B M.σ) (a := Mconst) (b := b1)
      (Tdrift := horizon p) (S := t) (g := g) (k := k)
      (σ := fun s ω => convCoeff (kernel p) (scalarVolVec p) t s
        (sigmaProcess M.σ s ω) () ())
      (hQμ := hQμ) (hμQ := hμQ) (hWμ := hWμ) (hWc := hWc)
      (hbpred := hbpred) (hbint := hbint) (hbQ := hbQ) (hBQ := hBQ)
      (hST := ht) (hSpos := hSpos) (hgad := hgad) (hgc := hgc)
      (hk_meas := hk_meas) (hk_bdd := hk_bdd) (hk_sq := hk_sq)
      (hσ := M.hSol.diffusion t ht () ()) (hσ_eq := hσ_eq)
    have hBeq : (fun s (ω : M.Ω) => shareBrownian p M.B M.σ s ω
          - Mconst * driftPath b1 (min s (horizon p)) ω)
        = constBrownian p M.B M.σ Mconst := by
      funext s ω
      simp [b1, constBrownian, driftPath_one]
    have hleft : ∀ ω : M.Ω,
        localItoMod hBQ (M.hSol.diffusion t ht () ()) t ω =
          localItoMod (hBM.filtered ()) (M.hSol.diffusion t ht () ()) t ω := by
      intro ω
      simp only [localItoMod]
      rw [hBeq]
    have hdelta : ∀ ω : M.Ω,
        -(Mconst * ∫ s in Ioc 0 t,
            kernel p (t - s) * (p.ϑ * M.σ s ω) * b1 s ω ∂timeMeasure)
          = constDelta p M.σ Mconst t () () ω := by
      intro ω
      simp [b1, constDelta]
    filter_upwards [hmain] with ω hω
    have hω' : localItoMod (hBM.filtered ())
          (M.hSol.diffusion t ht () ()) t ω =
        localItoMod (hBhat.filtered ()) (M.hSol.diffusion t ht () ()) t ω
          - Mconst * ∫ s in Ioc 0 t,
              kernel p (t - s) * (p.ϑ * M.σ s ω) * b1 s ω ∂timeMeasure := by
      rw [← hleft ω]
      simpa [k, g] using hω
    rw [hω', sub_eq_add_neg, hdelta ω]


end RoughLogSVSingularShift
