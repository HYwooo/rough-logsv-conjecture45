import RoughLogSVContinuity.Positivity.FlipKernel

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace ChangeSign
open Paper General
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

def noise (v : Proc Ω) (t : ℝ≥0) : Proc Ω := fun s ω => κ (t-s) * v s ω
lemma noise_sq (hv : Nice ℱ v) (t : ℝ≥0) : PathwiseSquareIntegrable ℱ t (noise v t) := by
  have hh := ((memLp_two_iff_integrable_sq κ_meas.aestronglyMeasurable).mpr
    (kernel_ok.integrableOn_sq t)).comp_measurePreserving (measurePreserving_sub_left_timeMeasure t)
  exact sq_times (κ_meas.comp (measurable_const.sub measurable_id)) hh hv

def RawNoise (hB : IsBrownianFamily B ℱ μ) (hv : Nice ℱ v) :=
  ∀ t ≤ (2:ℝ≥0), ∀ᵐ ω ∂μ, v t ω - 1 = localItoMod (hB.filtered 0) (noise_sq hv t) t ω

def Moments (μ : Measure Ω) (v : Proc Ω) :=
  ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ (2:ℝ≥0), ∫⁻ ω, ‖v t ω‖ₑ ^ 2 ∂μ ≤ M

lemma exists_signed (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ (v : Proc Ω) (hv : Nice ℱ v), RawNoise hB hv ∧ Moments μ v := by
  have hl : IsLipschitzCoeff (Barrier.bG d) (Barrier.aG d) := by
    have he : Barrier.bG d = bc (Barrier.coeff d) 1 := by
      funext s x i
      rw [bc,Barrier.norm_one]
      simp [Barrier.bG,drift,Barrier.coeff,dataOf,General.par,d]
    rw [he,Barrier.aG_eq]
    exact clipped_lipschitz _ _
  obtain ⟨X,hx,hm⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hw h0 kernel_ok hl
    (g := fun _ (_ : Unit) => (1:ℝ)) continuous_const
  have hv : Nice ℱ (coord X) := ⟨fun t => (continuous_apply ()).comp_stronglyMeasurable
    ((hx 2).adapted t),fun ω => (continuous_apply ()).comp ((hx 2).continuous ω)⟩
  refine ⟨coord X,hv,?_,?_⟩
  · intro t ht
    have hz : PathwiseSquareIntegrable ℱ t (fun _ _ => (0:ℝ)) :=
      .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
    have hβ := localItoMod_congr (hB.filtered 0) (hw 0) (noise_sq hv t)
      ((hx 2).diffusion t ht () 0) (ae_of_all _ fun ω => ae_of_all _ fun s =>
        by simp [convCoeff,Barrier.aG,d,noise,coord])
    have hε := localItoMod_congr (hB.filtered 1) (hw 1) hz
      ((hx 2).diffusion t ht () 1) (ae_of_all _ fun ω => ae_of_all _ fun s =>
        by simp [convCoeff,Barrier.aG,d])
    filter_upwards [(hx 2).equation t ht,hβ,hε,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz]
      with ω he h1 h2 h3
    specialize he ()
    rw [Fin.sum_univ_two,h1 _ le_rfl,h2 _ le_rfl,h3 _ le_rfl] at he
    have hd : (∫ s in Ioc 0 t, convCoeff κ (Barrier.bG d) t s (X s ω) () ∂timeMeasure) = 0 := by
      simp [convCoeff,Barrier.bG,d]
    rw [hd,add_zero,add_zero] at he
    exact sub_eq_iff_eq_add'.mpr he
  · obtain ⟨M,hM,hm'⟩ := hm 2 zero_le_two 2
    refine ⟨M,hM,fun t ht => le_trans ?_ (hm' t ht)⟩
    simp only [ENNReal.rpow_two]
    exact lintegral_mono fun ω => pow_le_pow_left'
      (eNorm_le_iff_norm_le.mpr (norm_le_pi_norm _ ())) _

lemma solves (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) : volatilityEq d hB hv := by
  intro t ht
  have hz : PathwiseSquareIntegrable ℱ t (fun _ _ => (0:ℝ)) :=
    .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
  have ha := localItoMod_congr (hB.filtered 0) (hw 0) (noise_sq hv t)
    (sq_times (lag_meas d t) (lag_sq d ht) (nc d.β hv)) (ae_of_all _ fun ω => by
      filter_upwards [lag_rep d ht,ae_open t] with s hs hs'
      rw [times,hs,noise,κ,NNReal.coe_sub hs'.2.le]
      change step _ * (1 * v s ω) = _
      rw [one_mul])
  have hc := localItoMod_congr (hB.filtered 1) (hw 1) hz
    (sq_times (lag_meas d t) (lag_sq d ht) (nc d.ε hv))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [times,d])
  filter_upwards [hx t (ht.trans_eq horizon_two),ha,hc,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz]
    with ω he h1 h2 h3
  rw [h1 _ le_rfl,h2 _ le_rfl,h3 _ le_rfl]
  have hd (s : ℝ≥0) : origDrift d v s ω = 0 := by simp [origDrift,d]
  simp only [hd,mul_zero,integral_zero,add_zero,zero_add]
  exact he

end ChangeSign
