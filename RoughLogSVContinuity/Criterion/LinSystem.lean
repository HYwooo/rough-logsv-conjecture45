import RoughLogSVContinuity.Criterion.LinBound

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

variable {hk : IsVolterraKernel K γ} {hj : IsVolterraKernel J α} {a : ℝ}
  {hl : IsVolterraKernel (fun r => K r + a * J r) p}

def delta (a : ℝ) (v Z : Proc Ω) : Proc Ω := fun t ω => a⁻¹ * (Z t ω - v t ω)

lemma dn (a : ℝ) (hv : Nice ℱ v) (hz : Nice ℱ Z) : Nice ℱ (delta a v Z) :=
  ⟨fun t => stronglyMeasurable_const.mul ((hz.ad t).sub (hv.ad t)),
    fun ω => continuous_const.mul ((hz.cont ω).sub (hv.cont ω))⟩

omit [IsProbabilityMeasure μ] in
lemma dm (a : ℝ) (_hv : Nice ℱ v) (hz : Nice ℱ Z) (hm : AllMom μ v) (hm' : AllMom μ Z) :
    AllMom μ (delta a v Z) := by
  intro q hq T
  obtain ⟨M,hM,hm⟩ := hm q hq T
  obtain ⟨N,hN,hm'⟩ := hm' q hq T
  have hq0 := zero_le_two.trans hq
  have hc := ENNReal.rpow_ne_top_of_nonneg hq0 (show ‖a⁻¹‖ₑ ≠ ∞ from by finiteness)
  have hd := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_le_two.trans hq))
    (show (2:ℝ≥0∞) ≠ ∞ from by finiteness)
  refine ⟨‖a⁻¹‖ₑ ^ q * (2 ^ (q-1) * (N+M)),ENNReal.mul_ne_top hc
    (ENNReal.mul_ne_top hd (ENNReal.add_ne_top.mpr ⟨hN,hM⟩)),fun t ht => ?_⟩
  refine le_trans (b := ∫⁻ ω, ‖a⁻¹‖ₑ ^ q * (2 ^ (q-1) * (‖Z t ω‖ₑ^q + ‖v t ω‖ₑ^q)) ∂μ)
    (lintegral_mono fun ω => ?_) ?_
  · rw [delta,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hq0]
    exact mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow eNorm_sub_le hq0).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_two.trans hq)))
  rw [lintegral_const_mul' _ _ hc,lintegral_const_mul' _ _ hd,
    lintegral_add_left ((((hz.ad t).mono (ℱ.le _)).measurable.eNorm).pow_const q)]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (hm' _ ht) (hm _ ht)))

lemma system_eq (hw : ∀ j ω, Continuous fun t => B j t ω)
    (ha : 0 < a) (hj : IsVolterraKernel J α) (X : Sol hB hk) (Y : Sol hB hl) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Y.x t ω = 1 + (conv hB hk Y.nice t ω + a * conv hB hj Y.nice t ω) ∧
      delta a X.x Y.x t ω = conv hB hk (dn a X.nice Y.nice) t ω + conv hB hj Y.nice t ω := by
  have hy := localItoMod_linearCombination (hB.filtered 0) (hw 0)
    (noise_sq hk Y.nice t) (noise_sq hj Y.nice t) (noise_sq hl Y.nice t) 1 a
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by unfold noise; ring)
  have hd := localItoMod_linearCombination (hB.filtered 0) (hw 0)
    (noise_sq hk Y.nice t) (noise_sq hk X.nice t) (noise_sq hk (dn a X.nice Y.nice) t) a⁻¹ (-a⁻¹)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by unfold noise delta;ring)
  filter_upwards [hy,hd,Y.eq t,X.eq t] with ω h1 h2 h3 h4
  specialize h1 t le_rfl
  specialize h2 t le_rfl
  unfold conv at *
  rw [h1,one_mul] at h3
  constructor
  · linarith
  · rw [delta,h2,← h4,sub_eq_iff_eq_add.mp h3]
    field_simp
    ring

end Criterion
