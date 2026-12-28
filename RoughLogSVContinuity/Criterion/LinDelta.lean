import RoughLogSVContinuity.Criterion.LinUniform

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

lemma pk_meas {r : ℝ} (hm : ∀ t, Measurable (v t)) : Measurable (peak r T v) :=
  Measurable.iSup fun _ => (hm _).eNorm.pow_const _

lemma uniform_delta (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hj : IsVolterraKernel J α) (T : ℝ≥0) :
    ∃ (p : ℝ) (M : ℝ≥0∞), 2 ≤ p ∧ M ≠ ∞ ∧
    ∀ {q a : ℝ} {hl : IsVolterraKernel (fun r => K r + a * J r) q},
    0 < a → a ≤ 1 → ∀ (X : Sol hB hk) (Y : Sol hB hl),
    ∫⁻ ω, peak p T (delta a X.x Y.x) ω ∂μ ≤ M := by
  let p := max 2 (max (2/γ) (2/α)) + 1
  have hp : 2 ≤ p := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h1 : 1 < γ * (p/2) := by
    have h := (div_lt_iff₀ hk.pos).mp (show 2/γ < p from
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _))
    nlinarith
  have h2 : 1 < α * (p/2) := by
    have h := (div_lt_iff₀ hj.pos).mp (show 2/α < p from
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _))
    nlinarith
  obtain ⟨M,hM,hm⟩ := uniform_mp hB hw hk hj hp T
  obtain ⟨C,hC,hc⟩ := conv_peak hB hw hk hp h1 T hM
  obtain ⟨D,hD,hd⟩ := conv_peak hB hw hj hp h2 T hM
  refine ⟨p,c2 p * (C+D),hp,ENNReal.mul_ne_top (cfin hp) (by finiteness),?_⟩
  intro q a hl ha hb X Y
  specialize hm ha hb X Y
  let f := conv hB hk (dn a X.nice Y.nice)
  let g := conv hB hj Y.nice
  refine le_trans (b := ∫⁻ ω, c2 p * (peak p T f ω + peak p T g ω) ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_all_iff.mpr fun i => system_eq hw ha hj X Y (sample T i)] with ω he
    refine iSup_le fun i => ?_
    rw [(he i).2]
    exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) (zero_le_two.trans hp)).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_two.trans hp)).trans
        (mul_le_mul' le_rfl (add_le_add (le_iSup (fun j => ‖f (sample T j) ω‖ₑ ^ p) i)
          (le_iSup (fun j => ‖g (sample T j) ω‖ₑ ^ p) i))))
  have hf : Measurable (peak p T f) := pk_meas fun t => conv_meas hw hk _ _
  rw [lintegral_const_mul' _ _ (cfin hp),lintegral_add_left hf]
  exact mul_le_mul' le_rfl (add_le_add (hc _ (fun t ht => le_add_self.trans (hm t ht)))
    (hd _ (fun t ht => le_self_add.trans (hm t ht))))

end Criterion
