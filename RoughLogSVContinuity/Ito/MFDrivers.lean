import RoughLogSVContinuity.Ito.MFPrice

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open DirectSV
variable {v : Proc Ω}

def drivers (hB : IsBrownianFamily B ℱ μ) : Drivers μ where
  F := ⟨fun t => ℱ t.toNNReal, fun _ _ h => ℱ.mono (Real.toNNReal_mono h), fun _ => ℱ.le _⟩
  W := fun t ω => (B 0 t.toNNReal ω,B 1 t.toNNReal ω)
  adapted t := (hB.adapted 0 _).measurable.prodMk (hB.adapted 1 _).measurable
  gaussian := by
    intro s t hs hst
    have h (j : Fin 2) := (hB.law j).hasLaw_sub t.toNNReal s.toNNReal
    have hv : nndist (t.toNNReal:ℝ) (s.toNNReal:ℝ) = (t-s).toNNReal := by
      apply NNReal.coe_injective
      rw [coe_nndist,Real.dist_eq,Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs,
        abs_of_nonneg (sub_nonneg.mpr hst), Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
    have hm : Measurable (fun x : ℝ≥0 → ℝ => x t.toNNReal - x s.toNNReal) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hi : IndepFun (B 0 t.toNNReal - B 0 s.toNNReal)
        (B 1 t.toNNReal - B 1 s.toNNReal) μ :=
      (hB.indepFun_paths (show (0:Fin 2) ≠ 1 by decide)).comp hm hm
    exact (hi.map_prod_eq_prod_map_map (h 0).aemeasurable (h 1).aemeasurable).trans
      (by rw [(h 0).map_eq,(h 1).map_eq,← hv]; rfl)
  independent := by
    intro s t _ hst
    refine indep_of_indep_of_le_right (hB.future_independent s.toNNReal) ?_
    let f := fun (x : Fin 2 → ℝ≥0 → ℝ) =>
      (x 0 (t.toNNReal-s.toNNReal),x 1 (t.toNNReal-s.toNNReal))
    have hm : Measurable f := by unfold f; fun_prop
    have hh := MeasurableSpace.comap_mono (g := fun ω j u => B j (s.toNNReal + u) ω -
      B j s.toNNReal ω) hm.comap_le
    rw [MeasurableSpace.comap_comp] at hh
    unfold Function.comp f at hh
    simp only [add_tsub_cancel_of_le (Real.toNNReal_mono hst)] at hh
    exact hh

def realProc (v : Proc Ω) (ω : Ω) (t : ℝ) := v t.toNNReal ω

lemma unif_real {r : ℝ} (hr : 0 < r) (n i : ℕ) :
    ((regularGrid r hr n).t i).toNNReal = unifPart r.toNNReal (n+1) i := by
  apply NNReal.coe_injective
  change ((i:ℝ)*(r/((n:ℝ)+1))).toNNReal.toReal = _
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [unifPart, NNReal.coe_mul, NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one,
    Nat.cast_add,Nat.cast_one,Real.coe_toNNReal _ hr.le]
  ring

theorem ito_iff (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) {r : ℝ} (hr : 0 < r) (I : Ω → ℝ) :
    TendstoInMeasure μ (fun n => itoSum (drivers hB) (realProc v) (regularGrid r hr n)) atTop I ↔
    I =ᵐ[μ] localItoMod (hB.filtered 0) (hv.square r.toNNReal) r.toNNReal := by
  have ht := Real.toNNReal_pos.mpr hr
  have h := (tendstoInMeasure_riemannσ_localItoMod (hB.filtered 0) (hw 0) hv.ad hv.cont
    (hv.square _) ht le_rfl).comp (tendsto_add_atTop_nat 1)
  have h' : TendstoInMeasure μ
      (fun n => itoSum (drivers hB) (realProc v) (regularGrid r hr n)) atTop
      (localItoMod (hB.filtered 0) (hv.square r.toNNReal) r.toNNReal) := by
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl h
    simp only [Function.comp_apply, ItoIntegralRiemannBridge.riemannσ,itoSum,realProc,drivers,
      unif_real hr]
    rfl
  exact ⟨fun hI => tendstoInMeasure_ae_unique hI h',
    fun he => TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) he.symm h'⟩

lemma time_integral {r : ℝ} (hr : 0 ≤ r) (f : ℝ≥0 → ℝ) :
    (∫ s in Ioc 0 r.toNNReal, f s ∂timeMeasure) = ∫ t in Icc 0 r, f t.toNNReal := by
  simpa only [Real.toNNReal_coe,intervalIntegral.integral_of_le
    (NNReal.coe_le_coe.mpr (show (0:ℝ≥0) ≤ r.toNNReal from zero_le)),
    Real.coe_toNNReal r hr,NNReal.coe_zero, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hr] using
    ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral
      (show (0:ℝ≥0) ≤ r.toNNReal from zero_le) (fun t => f t.toNNReal)

theorem exponential_iff {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hv : Nice ℱ v) {r : ℝ} (hr : 0 < r)
    {S₀ : ℝ} {S : Ω → ℝ} :
    ExponentialPrice (drivers hB) (realProc v) (regularGrid r hr) S₀ S ↔
      S =ᵐ[μ] price hB r.toNNReal S₀ hv r.toNNReal := by
  have h := log_formula hB hw r.toNNReal hv
  constructor
  · rintro ⟨I,hi,he⟩
    filter_upwards [(ito_iff hB hw hv hr I).mp hi,he,h] with ω hI he' hω
    rw [price,he',hI,hω _ le_rfl,time_integral hr.le (fun s => (v s ω)^2)]
    rfl
  · intro he
    refine ⟨_, (ito_iff hB hw hv hr _).mpr EventuallyEq.rfl,?_⟩
    filter_upwards [he,h] with ω he' hω
    rw [he',price,hω _ le_rfl,time_integral hr.le (fun s => (v s ω)^2)]
    rfl

end ClassicalSV
