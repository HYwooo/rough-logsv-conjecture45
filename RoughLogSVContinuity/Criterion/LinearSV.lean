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

open General
open ChangeSign (d)
variable {K J : ℝ≥0 → ℝ} {α γ p : ℝ}

def noise (K : ℝ≥0 → ℝ) (v : Proc Ω) (t : ℝ≥0) : Proc Ω := fun s ω => K (t-s) * v s ω
lemma noise_sq (hk : IsVolterraKernel K γ) (hv : Nice ℱ v) (t : ℝ≥0) : PathwiseSquareIntegrable ℱ t (noise K v t) := by
  have hh := ((memLp_two_iff_integrable_sq hk.measurable.aestronglyMeasurable).mpr
    (hk.integrableOn_sq t)).comp_measurePreserving (measurePreserving_sub_left_timeMeasure t)
  exact sq_times (hk.measurable.comp (measurable_const.sub measurable_id)) hh hv

def conv (hB : IsBrownianFamily B ℱ μ) (hk : IsVolterraKernel K γ) (hv : Nice ℱ v) : Proc Ω :=
  fun t => localItoMod (hB.filtered 0) (noise_sq hk hv t) t

def mp (μ : Measure Ω) (p : ℝ) (v : Proc Ω) (t : ℝ≥0) := ∫⁻ ω, ‖v t ω‖ₑ ^ p ∂μ

def AllMom (μ : Measure Ω) (v : Proc Ω) :=
  ∀ p : ℝ, 2 ≤ p → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, mp μ p v t ≤ M

structure Sol (hB : IsBrownianFamily B ℱ μ) (hk : IsVolterraKernel K γ) where
  x : Proc Ω
  nice : Nice ℱ x
  eq : ∀ t, ∀ᵐ ω ∂μ, x t ω - 1 = conv hB hk nice t ω
  mom : AllMom μ x

lemma lin_lip : IsLipschitzCoeff (Barrier.bG d) (Barrier.aG d) := by
    have he : Barrier.bG d = bc (Barrier.coeff d) 1 := by
      funext s x i
      rw [bc,Barrier.norm_one]
      simp [Barrier.bG,drift,Barrier.coeff,dataOf,General.par,d]
    rw [he,Barrier.aG_eq]
    exact clipped_lipschitz _ _

lemma linear (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hk : IsVolterraKernel K γ) : Nonempty (Sol hB hk) := by
  obtain ⟨X,hx,hm⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hw h0 hk lin_lip
    (g := fun _ (_ : Unit) => (1:ℝ)) continuous_const
  have hv : Nice ℱ (coord X) := ⟨fun t => (continuous_apply ()).comp_stronglyMeasurable
    ((hx 2).adapted t),fun ω => (continuous_apply ()).comp ((hx 2).continuous ω)⟩
  refine ⟨coord X,hv,?_,?_⟩
  · intro t
    have ht : t ≤ t := le_rfl
    have hz : PathwiseSquareIntegrable ℱ t (fun _ _ => (0:ℝ)) :=
      .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
    have hβ := localItoMod_congr (hB.filtered 0) (hw 0) (noise_sq hk hv t)
      ((hx t).diffusion t ht () 0) (ae_of_all _ fun ω => ae_of_all _ fun s =>
        by simp [convCoeff,Barrier.aG,d,noise,coord])
    have hε := localItoMod_congr (hB.filtered 1) (hw 1) hz
      ((hx t).diffusion t ht () 1) (ae_of_all _ fun ω => ae_of_all _ fun s =>
        by simp [convCoeff,Barrier.aG,d])
    filter_upwards [(hx t).equation t ht,hβ,hε,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz]
      with ω he h1 h2 h3
    specialize he ()
    rw [Fin.sum_univ_two,h1 _ le_rfl,h2 _ le_rfl,h3 _ le_rfl] at he
    have hd : (∫ s in Ioc 0 t, convCoeff K (Barrier.bG d) t s (X s ω) () ∂timeMeasure) = 0 := by
      simp [convCoeff,Barrier.bG,d]
    rw [hd,add_zero,add_zero] at he
    exact sub_eq_iff_eq_add'.mpr he
  · intro p hp T
    obtain ⟨M,hM,hm'⟩ := hm p (zero_le_two.trans hp) T
    refine ⟨M,hM,fun t ht => le_trans ?_ (hm' t ht)⟩
    exact lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (eNorm_le_iff_norm_le.mpr (norm_le_pi_norm _ ())) (zero_le_two.trans hp)

end Criterion
