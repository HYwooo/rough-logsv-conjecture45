import RoughLogSVContinuity.Volterra.VolterraTest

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

def step (x : ℝ) : ℝ := if x ≤ 1 then 2 else -2
def κ (r : ℝ≥0) := step r
def resolver : Measure ℝ := (2:ℝ≥0∞)⁻¹ • Measure.dirac 0 + Measure.dirac 1
instance : IsFiniteMeasure resolver := by
  constructor
  simp [resolver]

lemma meas : Measurable step :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const
lemma κ_meas : Measurable κ := meas.comp NNReal.continuous_coe.measurable
lemma abs_step (x : ℝ) : |step x| = 2 := by unfold step;split <;> norm_num

lemma square_step : MemLp step 2 (volume.restrict (Icc 0 2)) := by
  refine (memLp_const (2:ℝ)).mono' meas.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_step]

lemma resolves :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 2), ∫ r in Icc 0 t, step (t-r) ∂resolver = 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 from by simp [ae_iff])] with t ht he
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.1.le⟩
  unfold resolver
  rw [Measure.restrict_add,Measure.restrict_smul,integral_add_measure]
  · rw [integral_smul_measure,setIntegral_dirac,ite_eq_left h0,setIntegral_dirac]
    rcases lt_or_gt_of_ne he with hh|hh
    · rw [ite_eq_right (by simp [hh.not_ge] : (1:ℝ) ∉ Icc 0 t)]
      norm_num [step,hh.le]
    · rw [ite_eq_left (show (1:ℝ) ∈ Icc 0 t from ⟨zero_le_one,hh.le⟩)]
      norm_num [step,hh.not_ge,show t-1 ≤ 1 by linarith [ht.2]]
  · exact (integrable_dirac (by simp)).restrict.smul_measure (by simp)
  · exact (integrable_dirac (by simp)).restrict

def d : G := ⟨1,0,0,1,1,0,2,resolver,step,one_pos,le_rfl,le_rfl,zero_le_one,
  one_pos,by norm_num,measure_ne_top _ _,square_step,resolves⟩
lemma horizon_two : horizon d = 2 := by
  rw [← NNReal.coe_inj, horizon_eq]
  exact (NNReal.coe_ofNat 2).symm

lemma e_step (r : ℝ≥0) : ‖κ r‖ₑ = 2 := by
  rw [κ, Real.eNorm_eq_ofReal_abs,abs_step];norm_num

theorem kernel_ok : IsVolterraKernel κ 1 := by
  refine ⟨κ_meas,one_pos,fun T => ⟨16,fun h _ => ?_⟩⟩
  simp only [ENNReal.rpow_one,ENNReal.coe_ofNat]
  constructor
  · simp only [e_step,lintegral_const,Measure.restrict_apply_univ,timeMeasure_Ioc,NNReal.coe_zero,sub_zero,ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul' (by norm_num) le_rfl
  · let D := Ioc ((1:ℝ≥0)-h) 1
    calc
      _ ≤ ∫⁻ r, D.indicator (fun _ => (16:ℝ≥0∞)) r ∂timeMeasure := by
        refine le_trans ?_ (setLIntegral_le_lintegral (Ioc 0 T) _)
        refine setLIntegral_mono' measurableSet_Ioc fun r hrt => ?_
        by_cases hr : r ∈ D
        · rw [indicator_of_mem hr]
          exact (pow_le_pow_left' (eNorm_sub_le) 2).trans (by rw [e_step,e_step];norm_num)
        rw [indicator_of_notMem hr]
        have hh : κ (r+h) = κ r := by
          simp only [D,mem_Ioc,not_and] at hr
          simp only [κ,step,NNReal.coe_add,← NNReal.coe_one]
          by_cases h1 : r ≤ 1
          · have h2 : r ≤ 1-h := le_of_not_gt (fun ht => hr ht h1)
            by_cases h3 : h ≤ 1
            · have hh : r+h ≤ 1 := (add_le_add_left h2 _).trans_eq (tsub_add_cancel_of_le h3)
              simp [← NNReal.coe_add,hh,h1]
            · have h4 : r = 0 := le_antisymm (h2.trans (tsub_eq_zero_of_le (le_of_not_ge h3)).le) zero_le
              exact (hrt.1.ne' h4).elim
          · simp [← NNReal.coe_add,h1,show ¬r+h ≤ 1 from fun h => h1 (le_self_add.trans h)]
        simp [hh]
      _ = 16 * ((1 - (1-h) : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_indicator measurableSet_Ioc,lintegral_const,Measure.restrict_apply_univ,
          timeMeasure_Ioc,← NNReal.coe_sub tsub_le_self,ENNReal.ofReal_coe_nnreal]
      _ ≤ 16 * (h : ℝ≥0∞) := mul_le_mul' le_rfl (ENNReal.coe_le_coe.mpr tsub_tsub_le)

end ChangeSign
