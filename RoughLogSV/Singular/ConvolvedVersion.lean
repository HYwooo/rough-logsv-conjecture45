import RoughLogSV.Singular.ConvolvedMeasurable
import MathFinLib.Probability.Brownian.Ito.Filtered.StoppedIntegral
import MathFinLib.Probability.Brownian.ExitTime

/-!
# A global jointly measurable version of the singular convolved martingale

For an arbitrary continuous `IsVolterraSolution` (with no uniform bound on the state process),
we construct a jointly measurable process `V` which agrees at each time `t ≤ T` almost surely
with `convolvedMartingale hSol t`.

The construction localizes the state process at the exit times from the balls of radius `n`
(`exists_isStop_norm_le`).  On each stopped interval the diffusion coefficient is bounded, so
`RoughLogSVSingularConvolvedMeasurable.exists_jointlyMeasurable_shifted_localIto` supplies a
jointly measurable version of each scalar convolved integral.  The stopped versions are patched
by the first level `n` at which the path has not yet left the ball of radius `n`; the patch is
measurable because the stopping times are measurable and `Measurable.find` applies.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVConvolvedVersion

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVSingularFubini
  RoughLogSVSingularConvolvedMeasurable
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

/-- **Global jointly measurable version of `convolvedMartingale`.** For an arbitrary continuous
`IsVolterraSolution` on `[0,T]`, there is a jointly measurable process `V : ℝ≥0 → Ω → ℝ` which
agrees with `convolvedMartingale hSol t` almost surely at every fixed time `t ≤ T`. -/
theorem exists_jointlyMeasurable_convolvedMartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry V) ∧
      ∀ t ≤ T, V t =ᵐ[μ] convolvedMartingale hSol t := by
  -- The scalar state process and its stopping times at the balls of radius `n`.
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => X t ω ()
  have hYad : StronglyAdapted ℱ Y := fun t =>
    (continuous_apply ()).comp_stronglyMeasurable (hSol.adapted t)
  have hYc : ∀ ω, Continuous fun t : ℝ≥0 => Y t ω := fun ω =>
    (continuous_apply ()).comp (hSol.continuous ω)
  obtain ⟨τ, hτ_stop, hτ_le, hτ_bound, hτ_event⟩ :=
    exists_isStop_norm_le (ℱ := ℱ) hYad hYc T
  have hτ_meas (n : ℕ) : Measurable (τ n) :=
    measurable_of_Iic fun r => (ℱ.le r) _ (hτ_stop n r)
  -- The scalar diffusion components `σc(s, X_s) () j`.
  let σj : J → ℝ≥0 → Ω → ℝ := fun j s ω => σc s (X s ω) () j
  have hσj_ad (j : J) : StronglyAdapted ℱ (σj j) := by
    intro s
    have hcont : Continuous fun x : Unit → ℝ => σc s x () j :=
      (hσ_cont j).comp (continuous_const.prodMk continuous_id)
    exact hcont.comp_stronglyMeasurable (hSol.adapted s)
  have hσj_cont (j : J) : ∀ ω, Continuous fun s : ℝ≥0 => σj j s ω := by
    intro ω
    exact (hσ_cont j).comp (continuous_id.prodMk (hSol.continuous ω))
  have hσj_pred (j : J) : IsStronglyPredictable ℱ (σj j) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (hσj_ad j)
      fun ω _ => (hσj_cont j ω).continuousWithinAt
  -- Cut each component at the stopping time `τ n`.
  let σn : ℕ → J → ℝ≥0 → Ω → ℝ := fun n j s ω =>
    cutIoc (fun ω => (τ n ω : WithTop ℝ≥0)) (Function.uncurry (σj j)) (s, ω)
  have hσn_pred (n : ℕ) (j : J) : IsStronglyPredictable ℱ (σn n j) := by
    have h := stronglyMeasurable_cutIoc (hτ_stop n).isStoppingTime (hσj_pred j)
    have hfun : Function.uncurry (σn n j) =
        cutIoc (fun ω => (τ n ω : WithTop ℝ≥0)) (Function.uncurry (σj j)) := by
      funext p
      rfl
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry (σn n j))
    rw [hfun]
    exact h
  have hσn_bd (n : ℕ) (j : J) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ω, |σn n j s ω| ≤ C := by
    obtain ⟨C, hC0, hC⟩ :=
      exists_bound_sigma_coord (σc := σc) hσ_cont T (by positivity : (0 : ℝ) ≤ (n : ℝ)) j
    refine ⟨C, hC0, fun s ω => ?_⟩
    have hbound : ∀ ω (t : ℝ≥0), 0 < t →
        (t : WithTop ℝ≥0) ≤ (τ n ω : WithTop ℝ≥0) →
        |Function.uncurry (σj j) (t, ω)| ≤ C := by
      intro ω t ht0 htτ
      have htT : t ≤ T := (WithTop.coe_le_coe.mp htτ).trans (hτ_le n ω)
      have hXt : |X t ω ()| ≤ (n : ℝ) := by
        have hb := hτ_bound n ω t ht0 (WithTop.coe_le_coe.mp htτ)
        simpa [Y, Real.norm_eq_abs] using hb
      have hmem : t ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, htT⟩
      have hle := hC t hmem (X t ω ()) hXt
      have hval : Function.uncurry (σj j) (t, ω) =
          σc t (fun _ : Unit => X t ω ()) () j := by
        simp only [Function.uncurry_apply_pair, σj]
      rw [hval]
      exact hle
    have hcut := abs_cutIoc_le_max (τ := fun ω => (τ n ω : WithTop ℝ≥0))
      (H := Function.uncurry (σj j)) (c := C) hbound (s, ω)
    rw [max_eq_left hC0] at hcut
    exact hcut
  choose Cn hCn0 hCnbd using hσn_bd
  -- Bounded shifted-kernel integrands and their jointly measurable local integrals.
  have hV_exists : ∀ n j, ∃ W : ℝ≥0 → Ω → ℝ,
      Measurable (Function.uncurry W) ∧
      ∀ u ≤ T, W u =ᵐ[μ] localItoMod (hB.filtered j)
        (pathwiseSquareIntegrable_shiftMul (μ := μ) (ℱ := ℱ) (σ := σn n j)
          (hσn_pred n j) hαhalf hα1 (hCn0 n j) (hCnbd n j)
          (T := u) (u := u) le_rfl) u := by
    intro n j
    exact exists_jointlyMeasurable_shifted_localIto (μ := μ) (ℱ := ℱ)
      (B := fun t ω => B j t ω) (hB.filtered j) (hBc j) hαhalf hα1
      (hσn_pred n j) (hCn0 n j) (hCnbd n j) T
  choose V hVmeas hVeq using hV_exists
  let Vn : ℕ → ℝ≥0 → Ω → ℝ := fun n u ω => ∑ j, V n j u ω
  have hVn_meas (n : ℕ) : Measurable (Function.uncurry (Vn n)) := by
    have hsum : Function.uncurry (Vn n) =
        fun p : ℝ≥0 × Ω => ∑ j, (Function.uncurry (V n j)) p := by
      funext p
      rfl
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun j _ => hVmeas n j
  -- On the stopped interval `{u ≤ τ n}`, the stopped version equals the original convolution.
  have hVn_eq : ∀ n, ∀ u ≤ T, ∀ᵐ ω ∂μ, u ≤ τ n ω →
      Vn n u ω = convolvedMartingale hSol u ω := by
    intro n u hu
    have hterm (j : J) : ∀ᵐ ω ∂μ, u ≤ τ n ω →
        V n j u ω = localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω := by
      have hEq : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Ioc 0 u, t ≤ τ n ω →
          (fun s ω => convCoeff (fractionalKernel α) σc u s (X s ω) () j) t ω =
            (fun s ω => fractionalKernel α (u - s) * σn n j s ω) t ω := by
        refine Filter.Eventually.of_forall fun ω t ht hτ => ?_
        have ht0 : 0 < t := ht.1
        have hcut : σn n j t ω = σj j t ω := by
          dsimp only [σn]
          rw [cutIoc_of_le (H := Function.uncurry (σj j)) ht0 (WithTop.coe_le_coe.2 hτ)]
          rfl
        simp only [convCoeff, Pi.smul_apply, smul_eq_mul, hcut, σj]
      have hUntil := localItoMod_eq_until (hB.filtered j) (hBc j)
        (hSol.diffusion u hu () j)
        (pathwiseSquareIntegrable_shiftMul (μ := μ) (ℱ := ℱ) (σ := σn n j)
          (hσn_pred n j) hαhalf hα1 (hCn0 n j) (hCnbd n j)
          (T := u) (u := u) le_rfl)
        (hτ_stop n) hEq
      filter_upwards [hVeq n j u hu, hUntil] with ω hV hU hτ
      rw [hV]
      exact (hU u le_rfl hτ).symm
    have hsum : ∀ᵐ ω ∂μ, u ≤ τ n ω →
        Vn n u ω = ∑ j, localItoMod (hB.filtered j) (hSol.diffusion u hu () j) u ω := by
      filter_upwards [ae_all_iff.2 fun j => hterm j] with ω hω hτ
      simp only [Vn]
      exact Finset.sum_congr rfl fun j _ => hω j hτ
    filter_upwards [hsum] with ω hω
    intro hτ
    rw [hω hτ]
    simp only [convolvedMartingale, dif_pos hu]
  -- Patch the stopped versions by the first level at which `t ≤ τ n`.
  have hExists : ∀ p : ℝ≥0 × Ω, ∃ n : ℕ, p.1 ≤ T → p.1 ≤ τ n p.2 := by
    intro p
    by_cases hp : p.1 ≤ T
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hτ_event p.2)
      exact ⟨N, fun _ => by rw [hN N le_rfl]; exact hp⟩
    · exact ⟨0, fun h => absurd h hp⟩
  let Vfun : ℝ≥0 × Ω → ℝ := fun p =>
    if p.1 ≤ T then Vn (Nat.find (hExists p)) p.1 p.2 else 0
  let V : ℝ≥0 → Ω → ℝ := fun t ω => Vfun (t, ω)
  refine ⟨V, ?_, ?_⟩
  · have hEq : Function.uncurry V = Vfun := rfl
    rw [hEq]
    have hfind : Measurable fun p : ℝ≥0 × Ω =>
        Vn (Nat.find (hExists p)) p.1 p.2 := by
      refine Measurable.find (f := fun (n : ℕ) (p : ℝ≥0 × Ω) => Vn n p.1 p.2) ?_ ?_ hExists
      · intro n
        exact hVn_meas n
      · intro n
        have hset : {p : ℝ≥0 × Ω | p.1 ≤ T → p.1 ≤ τ n p.2} =
            {p : ℝ≥0 × Ω | T < p.1} ∪ {p : ℝ≥0 × Ω | p.1 ≤ τ n p.2} := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_union]
          constructor
          · intro h
            by_cases hT : p.1 ≤ T
            · exact Or.inr (h hT)
            · exact Or.inl (lt_of_not_ge hT)
          · intro h hT
            rcases h with h | h
            · exact absurd hT (not_le.mpr h)
            · exact h
        rw [hset]
        exact (measurableSet_lt measurable_const measurable_fst).union
          (measurableSet_le measurable_fst ((hτ_meas n).comp measurable_snd))
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hfind measurable_const
  · intro t ht
    have hAll : ∀ᵐ ω ∂μ, ∀ n : ℕ,
        t ≤ τ n ω → Vn n t ω = convolvedMartingale hSol t ω :=
      ae_all_iff.2 fun n => hVn_eq n t ht
    filter_upwards [hAll] with ω hω
    have hVval : V t ω = Vn (Nat.find (hExists (t, ω))) t ω := by
      dsimp only [V, Vfun]
      rw [if_pos ht]
    have hle : t ≤ τ (Nat.find (hExists (t, ω))) ω :=
      (Nat.find_spec (hExists (t, ω))) ht
    rw [hVval]
    exact hω (Nat.find (hExists (t, ω))) hle

end RoughLogSVConvolvedVersion
