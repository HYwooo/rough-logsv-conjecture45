import RoughLogSVContinuity.Criterion.LinSystem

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

def c2 (p : ℝ) : ℝ≥0∞ := 2 ^ (p-1)
lemma cfin (hp : 2 ≤ p) : c2 p ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)

omit [IsProbabilityMeasure μ] in
lemma msum {f g h : Ω → ℝ} (hp : 2 ≤ p) (hm : Measurable f)
    (he : ∀ᵐ ω ∂μ, ‖h ω‖ₑ ≤ ‖f ω‖ₑ + ‖g ω‖ₑ) :
    ∫⁻ ω, ‖h ω‖ₑ ^ p ∂μ ≤ c2 p * ((∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) + ∫⁻ ω, ‖g ω‖ₑ ^ p ∂μ) := by
  rw [← lintegral_add_left (hm.eNorm.pow_const p),← lintegral_const_mul' _ _ (cfin hp)]
  exact lintegral_mono_ae (he.mono fun ω hh =>
    (ENNReal.rpow_le_rpow hh (zero_le_two.trans hp)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_two.trans hp)))

lemma sys_bound {a : ℝ} {q : ℝ} {hk : IsVolterraKernel K γ} {hj : IsVolterraKernel J α}
    {hl : IsVolterraKernel (fun r => K r + a * J r) q}
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hp : 2 ≤ p) (ha : 0 < a) (hb : a ≤ 1)
    (X : Sol hB hk) (Y : Sol hB hl) (t : ℝ≥0) {E F : ℝ≥0∞}
    (h1 : mp μ p (conv hB hk Y.nice) t ≤ E)
    (h2 : mp μ p (conv hB hk (dn a X.nice Y.nice)) t ≤ E)
    (h3 : mp μ p (conv hB hj Y.nice) t ≤ F) :
    mp μ p Y.x t + mp μ p (delta a X.x Y.x) t ≤
      c2 p * (1 + c2 p * (E+F)) + c2 p * (E+F) := by
  have he := system_eq hw ha hj X Y t
  have hm := conv_meas (hB := hB) hw hk Y.nice t
  have hn := conv_meas (hB := hB) hw hk (dn a X.nice Y.nice) t
  refine add_le_add ?_ ((msum hp hn (g := conv hB hj Y.nice t)
    (h := delta a X.x Y.x t) (he.mono fun ω h => by rw [h.2];exact eNorm_add_le _ _)).trans
    (mul_le_mul' le_rfl (add_le_add h2 h3)))
  let z := fun ω => conv hB hk Y.nice t ω + a * conv hB hj Y.nice t ω
  refine le_trans (msum hp (f := fun _ => 1) (g := z) (h := Y.x t) measurable_const
    (he.mono fun ω h => by rw [h.1];exact eNorm_add_le _ _)) (mul_le_mul' le_rfl (add_le_add (by simp) ?_))
  refine le_trans (msum hp hm (g := conv hB hj Y.nice t) ?_) (mul_le_mul' le_rfl (add_le_add h1 h3))
  refine ae_of_all _ fun ω => (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [eNorm_mul]
  have hh : ‖a‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ),eNorm_le_iff_norm_le,Real.norm_of_nonneg ha.le,norm_one]
    exact hb
  exact mul_le_of_le_one_left' hh

end Criterion
