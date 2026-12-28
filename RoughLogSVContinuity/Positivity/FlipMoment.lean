import RoughLogSVContinuity.Positivity.FlipConditional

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

def second (μ : Measure Ω) (v : Proc Ω) (t : ℝ≥0) := ∫ ω, (v t ω)^2 ∂μ

lemma second_eq (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) (hm : Moments μ v) (ht : t ≤ 1) :
    second μ v t = 1 + ∫ s in Ioc 0 t, ∫ ω, (2*v s ω)^2 ∂μ ∂timeMeasure := by
  let γ := fun (j : Fin 2) s ω => if j = 0 then 2*v s ω else 0
  have hγ (j : Fin 2) : PathwiseSquareIntegrable ℱ 1 (γ j) := by
    fin_cases j
    · exact (nc 2 hv).square _
    · exact PathwiseSquareIntegrable.ofContinuous (fun _ => stronglyMeasurable_const)
        (fun _ => continuous_const)
  have hE (j : Fin 2) : energy μ 1 (γ j) < ∞ := by
    fin_cases j
    · exact finite hm ((nc 2 hv).square 1) one_le_two (fun s ω => by
        change |2*v s ω| = _
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)])
    · simp [energy,γ]
  have he (u : ℝ≥0) (hu : u ≤ 1) : ∀ᵐ ω ∂μ,
      v u ω = 1 + (∫ _ in Ioc 0 u, (0:ℝ) ∂timeMeasure)
        + ∑ j, localItoMod (hB.filtered j) (hγ j) u ω := by
    have hz : PathwiseSquareIntegrable ℱ 1 (fun _ _ => (0:ℝ)) := hγ 1
    filter_upwards [early hw hv hx hu,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz] with ω ha hb
    rw [Fin.sum_univ_two,integral_zero,add_zero]
    exact ha.trans (congrArg ((1:ℝ) + ·) (by
      have hh : localItoMod (hB.filtered 1) (hγ 1) u ω = 0 := hb u hu
      rw [hh,add_zero]))
  have h := integral_sq_itoProcess (α := fun _ _ => (0:ℝ)) (c := 1) (w := v)
    hB hw hγ hE measurable_const (fun s => measurable_const) (by simp) he ht
  simpa [second,Fin.sum_univ_two,γ] using h

theorem second_lower (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) (hm : Moments μ v) :
    5 ≤ second μ v 1 := by
  have h2 (s : ℝ≥0) (hs : s ≤ 1) : 1 ≤ second μ v s := by
    rw [second_eq hw hv hx hm hs]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have h3 (s : ℝ≥0) (hs : s ≤ 1) : (4:ℝ) ≤ ∫ ω, (2*v s ω)^2 ∂μ := by
    simp only [mul_pow,integral_const_mul]
    unfold second at h2
    linarith [h2 s hs]
  have hf := finite hm ((nc 2 hv).square 1) one_le_two (fun s ω => by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)])
  have hL := memLp_prod_of_energy_lt_top
    ((((nc 2 hv).square 1).predictable.mono ℱ.predictable_le_prod)) hf
  have hi : Integrable (fun s => ∫ ω, (2*v s ω)^2 ∂μ) (timeMeasureT 1) :=
    hL.integrable_sq.integral_prod_left
  have hq := integral_mono_ae (integrable_const (μ := timeMeasureT 1) (4:ℝ)) hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => h3 s hs.2)
  have hc : (∫ _ in Ioc (0:ℝ≥0) 1, (4:ℝ) ∂timeMeasure) = 4 := by
    rw [setIntegral_const,measureReal_def,timeMeasure_Ioc]
    norm_num
  rw [second_eq hw hv hx hm le_rfl]
  exact (show (5:ℝ) = 1+4 by norm_num).le.trans (add_le_add le_rfl (hc.symm.le.trans hq))

theorem negative (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) (hm : Moments μ v) :
    ¬ (∀ᵐ ω ∂μ, 0 ≤ v 1 ω ∧ 0 ≤ v 2 ω) := by
  intro hn
  have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] v 2 := hn.mono fun _ h => h.2
  have hu : (fun ω => (v 1 ω)^2) ≤ᵐ[μ] fun _ => (4:ℝ) := by
    filter_upwards [hn,backwards hw hv hx hm,condExp_nonneg (m := ℱ 1) h0] with ω h he h'
    change 0 ≤ μ[v 2 | ℱ 1] ω at h'
    rw [he] at h'
    nlinarith [h.1]
  have hh := second_lower hw hv hx hm
  unfold second at hh
  have hi : Integrable (fun ω => v 1 ω ^ 2) μ :=
    Integrable.of_integral_ne_zero (by linarith)
  have ha := integral_mono_ae hi (integrable_const (4:ℝ)) hu
  rw [integral_const,probReal_univ,one_smul] at ha
  linarith

end ChangeSign
