import RoughLogSVContinuity.Entropy.DriftNear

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

def stopped (X : Vol Ω) (T : ℝ≥0) (R : ℝ) : Proc Ω :=
  fun s ω => stopFactor (stop T R X) (s,ω) * coord X s ω
def moment (μ : Measure Ω) (Y : Proc Ω) (t : ℝ≥0) := ∫⁻ ω, ‖Y t ω‖ₑ ^ 2 ∂μ
def ws (k : ℝ → ℝ) (s : ℝ≥0) := ‖onAxis k s‖ₑ ^ 2
lemma ws_fin (hk : LocSq k) (T : ℝ≥0) :
    (∫⁻ s in Ioc 0 T, ws k s ∂timeMeasure) ≠ ∞ := by
  have hh := (axis_lp hk T).integrable_sq.hasFiniteIntegral.lt_top.ne
  simp only [eNorm_pow] at hh
  exact hh

namespace Sol
variable (z : Sol C k hB m X)
include z
lemma out_meas (hw : ∀ j ω, Continuous fun t => B j t ω) (T : ℝ≥0) (R : ℝ) (t : ℝ≥0) :
    Measurable (z.out T R t) := by
  apply Finset.measurable_fun_sum
  exact fun j _ => (((localItoMod_isStronglyPredictable (hB.filtered j) (hw j)
    (z.ino T R t j)).stronglyAdapted T).mono (ℱ.le _)).measurable

lemma stopped_meas (T : ℝ≥0) (R : ℝ) : Measurable (Function.uncurry (stopped X T R)) :=
  ((measurable_stopFactor (z.st T R)).mono ℱ.predictable_le_prod le_rfl).mul
    (measurable_uncurry_of_continuous_of_measurable z.nice.cont
      (fun s => ((z.nice.ad s).mono (ℱ.le s)).measurable))

lemma noise_moment (hw : ∀ j ω, Continuous fun t => B j t ω)
    {D : ℝ≥0∞} (he : Estimate hB T D) (R : ℝ) (ht : t ≤ T) :
    moment μ (z.out T R) t ≤ (D * ‖gain C‖ₑ^2) * ∫⁻ s in Ioc 0 t,
      ws k (t-s) * moment μ (stopped X T R) s ∂timeMeasure := by
  let A := fun s ω => ‖gain C‖ₑ * ‖onAxis k (t-s)‖ₑ * ‖stopped X T R s ω‖ₑ
  have hm : Measurable (Function.uncurry A) :=
    (measurable_const.mul (((axis_meas z.ok.cm).comp
      (measurable_const.sub measurable_fst)).eNorm)).mul (z.stopped_meas T R).eNorm
  have h (j : Fin 2) := back (hW := hB.filtered j) (hw j) (z.ino T R t j) ht
    (fun s hs ω => by simp [noiseIn,lagM',min_eq_left ht,off_lag _ hs.le])
  have hh (j : Fin 2) (s : ℝ≥0) (ω : Ω) : ‖noiseIn C k m X T R j t s ω‖ₑ ≤ A s ω := by
    have he : noiseIn C k m X T R j t s ω =
        RegularSV.amp C j * lagM' k m t s * stopped X T R s ω := by
      unfold noiseIn input stopped;rw [min_eq_left ht];ring
    have ha : ‖RegularSV.amp C j‖ₑ ≤ ‖gain C‖ₑ := by
      rw [eNorm_le_iff_norm_le,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (gp C)];exact amp_le _ _
    rw [he,eNorm_mul,eNorm_mul]
    exact mul_le_mul' (mul_le_mul' ha (axis_le z.ok.cm z.ok.ne _ _)) le_rfl
  refine le_trans ?_ ((he t ht (fun _ _ => 0) _ A hm (by simp) hh
    (fun j => (z.ino T R t j).mono_horizon ht)).trans ?_)
  · refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_all_iff.mpr h] with ω hh'
    simp only [out,hh',integral_zero,zero_add]
  rw [mul_assoc D,← lintegral_const_mul' (‖gain C‖ₑ^2) _ (by finiteness)]
  refine mul_le_mul' le_rfl (lintegral_mono fun s => le_of_eq ?_)
  simp only [A,mul_pow,ws,moment]
  rw [lintegral_const_mul' _ _ (by finiteness),mul_assoc]
end Sol

end Entropy
