import RoughLogSVContinuity.Entropy.NoiseMoment

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

variable {C : RegularSV.Coeff} {X Y : Vol Ω} {j : Fin 2} {ω : Ω}

namespace Sol
variable (z : Sol C k hB m X)
include z
lemma st_small (T : ℝ≥0) (R : ℝ) (ht : 0 < t) :
    moment μ (stopped X T R) t ≤ (ENNReal.ofReal R)^2 := by
  refine le_trans (b := ∫⁻ _ : Ω, (ENNReal.ofReal R)^2 ∂μ) (lintegral_mono fun ω => ?_) (by simp)
  refine pow_le_pow_left' ?_ _
  rw [stopped,stopFactor_apply]
  split_ifs with h
  · rw [one_mul,Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (z.small ht h)
  simp

lemma st_upper (hw : ∀ j ω, Continuous fun t => B j t ω) (R : ℝ) (ht : t ≤ T) :
    moment μ (stopped X T R) t ≤ 4 * ‖topDrift C k T‖ₑ^2 + 4 * moment μ (z.out T R) t := by
  refine le_trans (b := ∫⁻ ω, 4 * ‖topDrift C k T‖ₑ^2 + 4 * ‖z.out T R t ω‖ₑ^2 ∂μ)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [z.upper_path hw ht R] with ω h
    simp only [stopped,stopFactor_apply]
    split_ifs with hh
    · have h1 : ‖coord X t ω‖ₑ ≤ ‖topDrift C k T‖ₑ + ‖z.out T R t ω‖ₑ := by
        apply le_trans _ (eNorm_add_le _ _)
        rw [eNorm_le_iff_norm_le,Real.norm_eq_abs,Real.norm_eq_abs]
        exact (h hh).trans (le_abs_self _)
      rw [one_mul,← mul_add]
      exact (pow_le_pow_left' h1 2).trans (RegularSV.Euler.square _ _)
    simp
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ (by finiteness)]
  exact le_rfl
end Sol

theorem uniform_second (a : Kernel k) (C : RegularSV.Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (T : ℝ≥0) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {m X} (z : Sol C k hB m X) (R : ℝ) (t : ℝ≥0), t ≤ T →
      moment μ (z.out T R) t ≤ M := by
  obtain ⟨D,hD,hEst⟩ := scalar_estimate hB hw T
  let U := D * ‖gain C‖ₑ^2
  have hU : U ≠ ∞ := by unfold U;finiteness
  have hw' : Measurable (ws k) := (axis_meas a.cm).eNorm.pow_const 2
  have hfin := ws_fin a.sq T
  obtain ⟨A,hA,ha⟩ := convolution_estimate hw' (fun r => by unfold ws;finiteness) hfin
    (c := 4*U) (by finiteness)
  let J := A * (4 * ‖topDrift C k T‖ₑ^2)
  refine ⟨U * ((∫⁻ r in Ioc 0 T, ws k r ∂timeMeasure)*J),by unfold J; finiteness,?_⟩
  intro m X z R t ht
  have he : ∀ t, 0 < t → t ≤ T → moment μ (stopped X T R) t ≤ J := by
    refine ha (M := (ENNReal.ofReal R)^2) (by finiteness) (fun _ hs _ => z.st_small T R hs) ?_
    intro s hs
    rw [mul_assoc 4 U]
    exact (z.st_upper hw R hs).trans (add_le_add le_rfl
      (mul_le_mul' le_rfl (z.noise_moment hw hEst R hs)))
  refine (z.noise_moment hw hEst R ht).trans (mul_le_mul' le_rfl ?_)
  refine le_trans (b := ∫⁻ s in Ioc 0 t, ws k (t-s) * J ∂timeMeasure)
    (setLIntegral_mono' measurableSet_Ioc (fun s hs =>
      mul_le_mul' le_rfl (he s hs.1 (hs.2.trans ht)))) ?_
  rw [lintegral_mul_const' _ _ (by unfold J;finiteness),RegularSV.Euler.flipped t hw']
  exact mul_le_mul' (lintegral_mono_set (Ioc_subset_Ioc_right ht)) le_rfl

end Entropy
