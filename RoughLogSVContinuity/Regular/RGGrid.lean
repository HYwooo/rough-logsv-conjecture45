import RoughLogSVContinuity.Regular.RGModel

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
variable {t : ℝ≥0} {f : Proc Ω}
def weight (p : Coeff) (t : ℝ≥0) (f : Proc Ω) : Proc Ω :=
  fun s ω => kernel p (t-s) * f s ω

omit mΩ in
lemma weight_limit (p : Coeff) (ht : t ≤ T) {ω : Ω}
    (hc : Continuous fun s => f s ω) {s : ℝ≥0} (hs : s ∈ Ioo 0 t) :
    Tendsto (fun n => left T n (weight p t f) s ω) atTop (𝓝 (weight p t f s ω)) := by
  refine left_limit ⟨hs.1,hs.2.le.trans ht⟩ (ContinuousAt.mul ?_ hc.continuousAt)
  exact (p.shape.cont (tsub_pos_of_lt hs.2)).comp
    ((continuous_const (y := t)).sub continuous_id).continuousAt

omit mΩ in
lemma weight_bound (p : Coeff) (ht : t ≤ T) {ω : Ω} {s : ℝ≥0}
    (hs : s ∈ Ioo 0 t) {C : ℝ} (h : ∀ u < s, |f u ω| ≤ C) (n : ℕ) :
    |left T n (weight p t f) s ω| ≤ kernel p (t-s) * C := by
  obtain ⟨i,hi,hm⟩ := cell (show s ∈ Ioc 0 T from ⟨hs.1,hs.2.le.trans ht⟩) n
  rw [left_eq hi hm,weight,abs_mul,abs_of_nonneg
    (show 0 ≤ kernel p (t - q T n i) from p.shape.nonneg _)]
  exact mul_le_mul (p.shape.anti (tsub_pos_of_lt hs.2)
    (tsub_pos_of_lt (hm.1.trans hs.2)) (tsub_le_tsub_left hm.1.le t)) (h _ hm.1)
    (abs_nonneg _) (p.shape.nonneg _)

lemma shifted_L2 (p : Coeff) (t : ℝ≥0) :
    MemLp (fun s => kernel p (t-s)) 2 (timeMeasureT t) :=
  ((memLp_two_iff_integrable_sq (kernel_ok p).measurable.aestronglyMeasurable).mpr
    ((kernel_ok p).integrableOn_sq t)).comp_measurePreserving
      (measurePreserving_sub_left_timeMeasure t)

variable {W : Proc Ω}
lemma weight_ad (p : Coeff) (t : ℝ≥0) (hf : StronglyAdapted ℱ f) :
    StronglyAdapted ℱ (weight p t f) := fun s => stronglyMeasurable_const.mul (hf s)

theorem noise_limit (p : Coeff) (ht : t ≤ T)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    (hf : Nice ℱ f) (hsq : PathwiseSquareIntegrable ℱ t (weight p t f)) :
    TendstoInMeasure μ (fun n => noiseSum T t n W (weight p t f)) atTop
      (localItoMod hW hsq t) := by
  let g := left_ok (weight_ad p t hf.ad) T t
  refine TendstoInMeasure.congr (fun n => (noise_exact hW hw (weight_ad p t hf.ad) T t n).symm)
    EventuallyEq.rfl ?_
  let Z := fun s ω => (f s ω, f 0 ω)
  have hZ : StronglyAdapted ℱ Z := fun s =>
    (hf.ad s).prodMk ((hf.ad 0).mono (ℱ.mono zero_le))
  obtain ⟨τ,hτ,_,hb,he⟩ := exists_isStop_norm_le hZ
    (fun ω => (hf.cont ω).prodMk continuous_const) t
  refine local_stop_dct hW hw g hsq hτ he (fun N => ?_)
  refine local_dct hW hw _ _ (G := fun s => kernel p (t-s) * (N:ℝ))
    (((kernel_ok p).measurable.comp (by fun_prop)).mul measurable_const)
    ((shifted_L2 p t).mul_const _) (fun n ω s hs => ?_) (fun ω s hs => ?_)
  · rw [stopFactor_apply]
    by_cases h : s ≤ τ N ω
    · rw [ite_eq_left h,one_mul]
      apply weight_bound p ht hs _ n
      intro u hu
      rcases (zero_le (a := u)).eq_or_lt with rfl|hu'
      · simpa only [Z,Prod.norm_def,max_le_iff,Real.norm_eq_abs] using
          (le_max_right ‖f s ω‖ ‖f 0 ω‖).trans (hb N ω s hs.1 h)
      · simpa only [Real.norm_eq_abs] using
          (le_max_left ‖f u ω‖ ‖f 0 ω‖).trans (hb N ω u hu' (hu.le.trans h))
    · rw [ite_eq_right h,zero_mul,abs_zero]
      exact mul_nonneg (p.shape.nonneg _) (by positivity)
  · exact tendsto_const_nhds.mul (weight_limit p ht (hf.cont ω) hs)

variable {v : Proc Ω}
def db (p : Coeff) (v : Proc Ω) : Proc Ω :=
  fun s ω => normC p * drift p (v s ω)
def da (p : Coeff) (v : Proc Ω) (j : Fin 2) : Proc Ω :=
  fun s ω => normC p * (v s ω * amp p j)

lemma nice_db (p : Coeff) (hv : Nice ℱ v) : Nice ℱ (db p v) := by
  constructor
  · intro s
    have h := hv.ad s
    unfold db drift
    fun_prop
  · intro ω
    have h := hv.cont ω
    unfold db drift
    fun_prop

lemma nice_da (p : Coeff) (hv : Nice ℱ v) (j : Fin 2) : Nice ℱ (da p v j) :=
  ⟨fun s => stronglyMeasurable_const.mul ((hv.ad s).mul stronglyMeasurable_const),
   fun ω => continuous_const.mul ((hv.cont ω).mul continuous_const)⟩

lemma nice_weight (p : Coeff) (t : ℝ≥0) (hv : Nice ℱ v) :
    PathwiseSquareIntegrable ℱ t (weight p t v) := by
  have h : IsStronglyPredictable ℱ (fun s _ => kernel p (t-s)) :=
    isStronglyPredictable_of_time ℱ ((kernel_ok p).measurable.comp (by fun_prop)).stronglyMeasurable
  refine ⟨h.mul (hv.square t).predictable, fun ω => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (hv.cont ω).continuousOn
  have hh : MemLp (fun s => weight p t v s ω) 2 (timeMeasureT t) := by
    refine (shifted_L2 p t).of_le_mul (c := C)
      (((kernel_ok p).measurable.comp (by fun_prop)).mul (hv.cont ω).measurable).aestronglyMeasurable
      ((ae_open t).mono fun s hs => ?_)
    rw [weight,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s ⟨zero_le,hs.2.le⟩) (norm_nonneg _)
  exact hh.integrable_sq

end RegularSV
