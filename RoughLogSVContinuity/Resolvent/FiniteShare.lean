import RoughLogSVContinuity.Fractional.Section3

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {S₀ : ℝ}

/-- Extend only the price stopped at T. No volatility equation beyond T is used. -/
lemma finite_diff (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hv : Nice ℱ v) (hs : PEq hB T S₀ v S) (U : ℝ≥0) :
    HasItoDifferential hB U (hold T S) (fun _ _ => 0)
      (fun j t ω => stopFactor (fun _ => T) (t,ω) * (priceNoise v j t ω * S t ω)) := by
  have hx := price_solves hB hw h₀ (max U T) S₀ hv
  have he := price_unique hw hv
    (show PEq hB T S₀ v (price hB (max U T) S₀ hv) from
      ⟨hx.1,hx.2.mono_horizon hw (le_max_right _ _)⟩) hs
  have hz := (hx.2.stop hw (isStop_const T)).mono_horizon hw (le_max_left U T)
  refine hz.congr (he.mono fun ω h t _ => h _ (min_le_right _ _))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => mul_zero _) (fun j => ?_)
  filter_upwards [he] with ω h
  filter_upwards with t
  by_cases ht : t ≤ T
  · rw [h t ht]
  simp [stopFactor_apply,ht]

theorem share_finite (p : ModelParams) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hv : Nice ℱ v) (hcS : Nice ℱ (hold T S)) (hs : PEq hB T S₀ v S) :
    IsLocalMartingale (hold T S) ℱ μ ∧
    Integrable (S T) μ ∧ (∫ ω, S T ω ∂μ) ≤ S₀ ∧
    ((∫ ω, S T ω ∂μ) = S₀ →
      let Z := ratio S S₀ T
      let P := density μ (Z T)
      IsProbabilityMeasure P ∧ P ≪ μ ∧ μ ≪ P ∧ Martingale Z ℱ μ ∧
        IsDensityProcess ℱ μ P Z ∧
        IsFilteredPreBrownian (project B (direction p) v T) ℱ P) := by
  have hp : ∀ᵐ ω ∂μ, ∀ t, 0 < hold T S t ω := by
    filter_upwards [price_representation hw hv hs] with ω he t
    rw [hold,he _ (min_le_right _ _),price]
    exact mul_pos h (Real.exp_pos _)
  have hi : hold T S 0 =ᵐ[μ] fun _ => S₀ := by simpa [hold, Filter.EventuallyEq] using hs.1
  have hdiff := finite_diff hw h₀ hv hs
  have hlocS : IsLocalMartingale (hold T S) ℱ μ :=
    HasItoDifferential.isLocalMartingale h₀ hw hcS.ad (fun ω => (hcS.cont ω).isCadlag)
      (fun U => ⟨_,hdiff U⟩)
  have hsup := supermartingale_of_isLocalMartingale_of_integrable_le hlocS hcS.ad
    ((integrable_const _).congr hi.symm)
    (fun _ => ⟨fun _ => 0,integrable_const _,hp.mono fun _ hω t _ => (hω t).le⟩)
  have hend : hold T S T = S T := by simp [hold]
  refine ⟨hlocS,hend ▸ hsup.integrable T,?_,fun he => ?_⟩
  · rw [← hend]
    exact (super_le hsup (show 0 ≤ T from zero_le)).trans_eq (by rw [integral_congr_ae hi];simp)
  let Z := ratio S S₀ T
  let f := fun s ω => stopFactor (fun _ => T) (s,ω) * v s ω
  have hc : Nice ℱ Z := ⟨fun t => stronglyMeasurable_const.mul (hcS.ad t),
    fun ω => continuous_const.mul (hcS.cont ω)⟩
  have hpZ : ∀ᵐ ω ∂μ, ∀ t, 0 < Z t ω :=
    hp.mono fun _ hω t => mul_pos (inv_pos.mpr h) (hω t)
  have hZ0 : Z 0 =ᵐ[μ] fun _ => 1 := hs.1.mono fun ω hω => by
    simp [Z,ratio,hω,h.ne']
  have hZ : ∀ U, HasItoDifferential hB U Z (fun _ _ => 0)
      (fun j t ω => if j = 0 then Z t ω * f t ω else 0) := by
    intro U
    have hh := ((hdiff U).const_mul hw S₀⁻¹)
    refine hh.congr (ae_of_all _ fun _ _ _ => rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => by ring) (fun j =>
        ae_of_all _ fun ω => ae_of_all _ fun t => ?_)
    by_cases ht : t ≤ T
    · by_cases hj : j = 0 <;> simp [Z,ratio,f,priceNoise,hj,stopFactor_apply,ht]
      ring
    · simp [Z,ratio,f,stopFactor_apply,ht]
  have hloc := HasItoDifferential.isLocalMartingale (hB := hB) h₀ hw hc.ad
    (fun ω => (hc.cont ω).isCadlag) (fun U => ⟨_,hZ U⟩)
  have hsm := supermartingale_of_isLocalMartingale_of_integrable_le hloc hc.ad
    ((integrable_const _).congr hZ0.symm)
    (fun _ => ⟨fun _ => 0,integrable_const _,hpZ.mono fun _ hω t _ => (hω t).le⟩)
  have heZ : (∫ ω, Z T ω ∂μ) = 1 := by
    simp only [Z,ratio,min_self,integral_const_mul,he,inv_mul_cancel₀ h.ne']
  obtain ⟨hP,hd⟩ := share hsm hc hpZ hZ0 heZ (by intro t;funext; simp [Z,ratio])
  obtain ⟨ha,hb⟩ := equivalent (hsm.integrable T).1 (hpZ.mono fun _ hω => hω T)
  exact ⟨hP,ha,hb,hd.martingale,hd,projection_girsanov hB hw h₀ ha hd hc
    (nice_project hB hw _ hv T) (fun ω => by simp [project,hz,driftPath])
    f _ (direction_unit p) hZ (diff_project hB hw _ hv T)⟩

end General
