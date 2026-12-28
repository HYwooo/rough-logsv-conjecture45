import RoughLogSVContinuity.Fractional.Share
import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

def direction (p : ModelParams) (j : Fin 2) := amp p j / p.ϑ

lemma direction_unit (p : ModelParams) :
    direction p 0 ^ 2 + direction p 1 ^ 2 = 1 := by
  have he : p.ϑ^2 = p.β^2+p.ε^2 := Real.sq_sqrt (by positivity)
  simp only [direction,amp,dataOf,ite_true,one_ne_zero,ite_false,div_pow,← add_div,← he]
  exact div_self (pow_ne_zero _ p.ϑ_pos.ne')

def ratio (S : Proc Ω) (S₀ : ℝ) (T : ℝ≥0) : Proc Ω :=
  fun t ω => S₀⁻¹ * S (min t T) ω

variable {S₀ : ℝ} {X : Vol Ω}
lemma first (p : ModelParams) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Global p hB S₀ X S) (T : ℝ≥0) :
    Integrable (S T) μ ∧ (∫ ω, S T ω ∂μ) ≤ S₀ ∧
    ((∫ ω, S T ω ∂μ) = S₀ →
      let Z := ratio S S₀ T
      let P := density μ (Z T)
      IsProbabilityMeasure P ∧ P ≪ μ ∧ μ ≪ P ∧ Martingale Z ℱ μ ∧
        IsDensityProcess ℱ μ P Z ∧
        IsFilteredPreBrownian (project B (direction p) (coord X) T) ℱ P) := by
  have hp : ∀ᵐ ω ∂μ, ∀ t, 0 < S t ω := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ => (hx.2 n).positive hw h] with ω hω t
    exact hω ⌈t⌉₊ t (Nat.le_ceil t)
  have hi : S 0 =ᵐ[μ] fun _ => S₀ := (hx.2 T).2.1
  have hsup := supermartingale_of_isLocalMartingale_of_integrable_le
    (hx.local_martingale hw h₀) hx.1.ad ((integrable_const _).congr hi.symm)
    (fun _ => ⟨fun _ => 0,integrable_const _,hp.mono fun _ hω t _ => (hω t).le⟩)
  refine ⟨hsup.integrable T, (super_le hsup (show 0 ≤ T from zero_le)).trans_eq
    (by rw [integral_congr_ae hi];simp),fun he => ?_⟩
  let Z := ratio S S₀ T
  let f := fun s ω => stopFactor (fun _ => T) (s,ω) * coord X s ω
  have hc : Nice ℱ Z := ⟨fun t => stronglyMeasurable_const.mul ((hold_nice T hx.1).ad t),
    fun ω => continuous_const.mul ((hold_nice T hx.1).cont ω)⟩
  have hpZ : ∀ᵐ ω ∂μ, ∀ t, 0 < Z t ω :=
    hp.mono fun _ hω t => mul_pos (inv_pos.mpr h) (hω _)
  have hZ0 : Z 0 =ᵐ[μ] fun _ => 1 := hi.mono fun ω hω => by
    simp [Z,ratio,hω,h.ne']
  have hZ : ∀ U, HasItoDifferential hB U Z (fun _ _ => 0)
      (fun j t ω => if j = 0 then Z t ω * f t ω else 0) := by
    intro U
    have hh := (((hx.2 U).2.2.stop hw (isStop_const T)).const_mul hw S₀⁻¹)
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
  have hv := nice_vol (hx.2 T).1
  exact ⟨hP,ha,hb,hd.martingale,hd,projection_girsanov hB hw h₀ ha hd hc
    (nice_project hB hw _ hv T) (fun ω => by simp [project,hz,driftPath])
    f _ (direction_unit p) hZ (diff_project hB hw _ hv T)⟩

def tiltPath (W : Proc Ω) (M : ℝ) (T : ℝ≥0) : Proc Ω :=
  fun t ω => W t ω - M * (min t T : ℝ≥0)

def tiltLaw (μ : Measure Ω) (W : Proc Ω) (M : ℝ) (T : ℝ≥0) :=
  density μ (fun ω => Real.exp (M * W T ω - M ^ 2 * (T : ℝ) / 2))

theorem second (hW : IsFilteredPreBrownian W ℱ μ) (M : ℝ) (T : ℝ≥0) :
    IsProbabilityMeasure (tiltLaw μ W M T) ∧ tiltLaw μ W M T ≪ μ ∧ μ ≪ tiltLaw μ W M T ∧
    IsFilteredPreBrownian (tiltPath W M T) ℱ (tiltLaw μ W M T) := by
  have hZ := ZTpred_const_ae_eq hW (-M) T
  simp only [neg_neg,neg_sq] at hZ
  have h := Btheta_isFilteredPreBrownian_predictable_of_bdd hW
    (isStronglyPredictable_const (-M)) (fun _ _ => le_rfl) T
  have hE := withDensity_congr_ae (hZ.mono fun _ he => congrArg ENNReal.ofReal he)
  rw [hE] at h
  have hY : BthetaPred W (fun _ _ => -M) T = tiltPath W M T := by
    funext t ω
    rw [BthetaPred,driftPath_const,tiltPath]
    ring
  rw [hY] at h
  have hm := ((hW.stronglyAdapted T).mono (ℱ.le T)).measurable
  obtain ⟨h₁,h₂⟩ := equivalent (μ := μ)
    (z := fun ω => Real.exp (M * W T ω - M ^ 2 * (T : ℝ) / 2))
    (by fun_prop) (ae_of_all _ fun _ => Real.exp_pos _)
  exact ⟨h.isGaussianProcess.isProbabilityMeasure,h₁,h₂,h⟩
end Paper
