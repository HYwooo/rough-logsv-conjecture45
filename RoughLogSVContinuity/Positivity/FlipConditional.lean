import RoughLogSVContinuity.Positivity.FlipExists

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

def energy (μ : Measure Ω) (T : ℝ≥0) (f : Proc Ω) :=
  ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (f s ω ^ 2) ∂timeMeasure ∂μ

lemma finite (h : Moments μ v) (hf : PathwiseSquareIntegrable ℱ T f) (ht : T ≤ 2)
    (ha : ∀ s ω, |f s ω| = 2 * |v s ω|) : energy μ T f < ∞ := by
  obtain ⟨M,hM,hm⟩ := h
  have hj : Measurable (Function.uncurry f) := (hf.predictable.mono ℱ.predictable_le_prod).measurable
  change (∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (Function.uncurry f (s,ω) ^ 2) ∂timeMeasure ∂μ) < ∞
  rw [← lintegral_prod_symm' _ (hj.pow_const 2).ennreal_ofReal,
    lintegral_prod _ (hj.pow_const 2).ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioc 0 T, 4*M ∂timeMeasure) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    have he (ω : Ω) : ENNReal.ofReal (f s ω ^ 2) = 4 * ‖v s ω‖ₑ^2 := by
      rw [← sq_abs,ha,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (abs_nonneg _),Real.eNorm_eq_ofReal_abs]
      norm_num
    simp only [Function.uncurry,he]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact mul_le_mul' le_rfl (hm s (hs.2.trans ht))
  · rw [lintegral_const,Measure.restrict_apply_univ,timeMeasure_Ioc]
    finiteness

def twice (v : Proc Ω) := fun s ω => (2:ℝ)*v s ω

lemma early (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) (ht : t ≤ 1) :
    ∀ᵐ ω ∂μ, v t ω = 1 + localItoMod (hB.filtered 0) ((nc 2 hv).square 1) t ω := by
  have h1 := localItoMod_congr (hB.filtered 0) (hw 0) ((nc 2 hv).square t)
    (noise_sq hv t) (ae_of_all _ fun ω => ae_of_all _ fun s => by
      have hs := NNReal.coe_le_coe.mpr (show t-s ≤ 1 from tsub_le_self.trans ht)
      simp only [NNReal.coe_one] at hs
      simp only [noise,κ,step,ite_eq_left hs])
  have h2 := localItoMod_eq_of_le_horizon (hB.filtered 0) (hw 0) ((nc 2 hv).square t)
    ((nc 2 hv).square 1) ht
  filter_upwards [hx _ (ht.trans one_le_two),h1,h2] with ω he h h'
  rw [h _ le_rfl,h' _ le_rfl] at he
  exact sub_eq_iff_eq_add'.mp he

lemma reverse_first (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) :
    ∀ᵐ ω ∂μ, localItoMod (hB.filtered 0) (noise_sq hv 2) 1 ω = 1 - v 1 ω := by
  have h1 := localItoMod_linearCombination (hB.filtered 0) (hw 0)
    ((nc 2 hv).square 1) ((nc 2 hv).square 1) ((noise_sq hv 2).mono_horizon one_le_two) (-1) 0
    (ae_of_all _ fun ω => by
      filter_upwards [ae_open 1] with s hs
      have hh : ¬ ((2-s:ℝ≥0):ℝ) ≤ 1 := by
        rw [NNReal.coe_sub (hs.2.le.trans one_le_two),NNReal.coe_ofNat]
        have hl := NNReal.coe_lt_coe.mpr hs.2
        rw [NNReal.coe_one] at hl
        linarith
      simp only [noise,κ,step,ite_eq_right hh]
      ring)
  have h2 := localItoMod_eq_of_le_horizon (hB.filtered 0) (hw 0)
    ((noise_sq hv 2).mono_horizon one_le_two) (noise_sq hv 2) one_le_two
  filter_upwards [early hw hv hx (le_refl 1),h1,h2] with ω he h h'
  rw [← h' _ le_rfl,h _ le_rfl,he]
  ring

lemma backwards (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hx : RawNoise hB hv) (hm : Moments μ v) :
    ∀ᵐ ω ∂μ, μ[v 2 | ℱ 1] ω = 2 - v 1 ω := by
  have hf := finite hm (noise_sq hv 2) le_rfl (fun s ω => by rw [noise,κ,abs_mul,abs_step])
  have hL := memLp_trimMeasureT_of_energy_lt_top (noise_sq hv 2).predictable hf
  let φ := hL.toLp _
  let M := itoIntegralCLM (hB.filtered 0) 2 φ
  have h1 := localItoMod_ae_eq_itoProcessCLM (hB.filtered 0) (hw 0) (noise_sq hv 2) hL one_le_two
  have h2 := localItoMod_ae_eq_itoProcessCLM (hB.filtered 0) (hw 0) (noise_sq hv 2) hL le_rfl
  rw [itoProcessCLM_eq_terminal_of_ge _ le_rfl] at h2
  have he : v 2 =ᵐ[μ] (fun _ => 1) + (M : Ω → ℝ) := by
    filter_upwards [hx 2 le_rfl,h2] with ω hv' he'
    exact sub_eq_iff_eq_add'.mp (hv'.trans he')
  have ha := condExp_add (integrable_const (1:ℝ)) ((Lp.memLp M).integrable one_le_two) (ℱ 1)
  rw [condExp_const (ℱ.le 1)] at ha
  have hc := itoProcessCLM_ae_eq_condExp (hB.filtered 0) 2 1 φ
  filter_upwards [condExp_congr_ae (m := ℱ 1) he,ha,h1.trans hc,reverse_first hw hv hx]
    with ω hq hq' hi hr
  rw [hq,hq',Pi.add_apply,← hi,hr]
  ring

end ChangeSign
