import RoughLogSVContinuity.Criterion.CriterionMF
import RoughLogSVContinuity.Criterion.LinearSV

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
lemma path (hk : IsVolterraKernel K γ) (t : ℝ≥0) :
    PathIntegrableCoeff (convCoeff K (Barrier.bG d) t) (convCoeff K (Barrier.aG d) t) t := by
    obtain ⟨L, hLc⟩ := lin_lip t
    refine PathIntegrableCoeff.convCoeff hk.measurable (hk.integrableOn_sq t)
      hLc.measurable_drift hLc.measurable_diffusion (fun R => ⟨L * R + L, fun s hs y hy => ?_⟩)
      le_rfl
    have h : (L : ℝ) * (‖y‖ + 1) ≤ L * R + L := by
      rw [mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hy L.2) le_rfl
    exact ⟨(hLc.norm_drift_le hs y).trans h, (hLc.norm_diffusion_le hs y).trans h⟩

lemma coord_ae (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hv : Nice ℱ v)
    (ha : StronglyAdapted ℱ (Barrier.liftV v)) (hc : ∀ ω, Continuous fun t => Barrier.liftV v t ω)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, criterionPart hB (path hk) ha hc t ω () = conv hB hk hv t ω := by
  have hz : PathwiseSquareIntegrable ℱ t (fun _ _ => (0:ℝ)) :=
    .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
  have hβ := localItoMod_congr (hB.filtered 0) (hw 0) (noise_sq hk hv t)
    ((path hk t).pathwiseSquareIntegrable ha hc () 0) (ae_of_all _ fun ω => ae_of_all _ fun s =>
      by simp [convCoeff,Barrier.aG,d,noise,Barrier.liftV])
  have hε := localItoMod_congr (hB.filtered 1) (hw 1) hz
    ((path hk t).pathwiseSquareIntegrable ha hc () 1) (ae_of_all _ fun ω => ae_of_all _ fun s =>
      by simp [convCoeff,Barrier.aG,d])
  filter_upwards [hβ,hε,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz]
    with ω h1 h2 h3
  rw [criterionPart,Fin.sum_univ_two,h1 _ le_rfl,h2 _ le_rfl,h3 _ le_rfl]
  simp [Barrier.bG,d,conv]

lemma increment (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hp : 2 ≤ p) (T : ℝ≥0) {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ L : ℝ≥0, ∀ {v : Proc Ω} (hv : Nice ℱ v), (∀ t ≤ T, mp μ p v t ≤ M) →
    ∀ s t, s ≤ t → t ≤ T →
    ∫⁻ ω, ‖conv hB hk hv t ω - conv hB hk hv s ω‖ₑ ^ p ∂μ ≤
      L * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (γ * (p / 2)) := by
  obtain ⟨L,hl⟩ := criterion_increment (hB := hB) (hc := path hk) hw hk lin_lip hp T hM
  refine ⟨L,fun {v} hv hm s t hst ht => ?_⟩
  have ha : StronglyAdapted ℱ (Barrier.liftV v) :=
    fun t => (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ =>
      continuous_id).comp_stronglyMeasurable (hv.ad t)
  have hc : ∀ ω, Continuous fun t => Barrier.liftV v t ω :=
    fun ω => continuous_pi fun _ => hv.cont ω
  have hb (u : ℝ≥0) (hu : u ≤ T) : ∫⁻ ω, ‖Barrier.liftV v u ω‖ₑ ^ p ∂μ ≤ M :=
    le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (pi_eBound fun _ => le_rfl)
      (zero_le_two.trans hp)) (hm u hu)
  refine le_trans (lintegral_mono_ae ?_) (hl _ ha hc hb s t hst ht)
  filter_upwards [coord_ae (hB := hB) hw hk hv ha hc t,coord_ae (hB := hB) hw hk hv ha hc s]
    with ω h1 h2
  rw [← h1,← h2]
  exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2
    (norm_le_pi_norm (criterionPart hB (path hk) ha hc t ω - criterionPart hB (path hk) ha hc s ω) ()))
    (zero_le_two.trans hp)

end Criterion
