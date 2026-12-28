import RoughLogSVContinuity.Ito.MFDominated

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open DirectSV MathFinLib.ItoIntegralL2
variable {t : ℝ≥0} {v : Proc Ω}

omit [IsProbabilityMeasure μ] in
lemma prob_add {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure μ f atTop F) (hg : TendstoInMeasure μ g atTop G) :
    TendstoInMeasure μ (fun n ω => f n ω + g n ω) atTop (fun ω => F ω + G ω) := by
  rw [tendstoInMeasure_iff_norm] at *
  intro ε hε
  have hh := (hf (ε/2) (half_pos hε)).add (hg (ε/2) (half_pos hε))
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω h
  simp only [mem_union,mem_ofPred_eq] at *
  by_contra! h'
  rw [show f n ω + g n ω - (F ω + G ω) = (f n ω-F ω)+(g n ω-G ω) by ring] at h
  linarith [norm_add_le (f n ω - F ω) (g n ω - G ω)]

abbrev endT (p : ModelParams) := p.T.toNNReal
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

lemma drift_prob (p : Coeff) (ht : t ≤ T) (hv : Nice ℱ v) :
    TendstoInMeasure μ (fun n => driftSum T t n (weight p t v)) atTop
      (fun ω => ∫ s in Ioc 0 t, weight p t v s ω ∂timeMeasure) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
    (ae_of_all _ fun ω => drift_limit p ht (hv.cont ω))
  unfold driftSum
  apply Measurable.aestronglyMeasurable
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact (((weight_ad p t hv.ad) (q T n i)).measurable.mono (ℱ.le _) le_rfl).mul measurable_const

lemma kern_real (p : ModelParams) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    RoughLogSVAudit.K p (y-x) = kernel p (y.toNNReal-x.toNNReal)*normC p := by
  rw [kernel_normalized, NNReal.coe_sub (Real.toNNReal_mono hxy),
    Real.coe_toNNReal _ hx,Real.coe_toNNReal _ (hx.trans hxy)]

lemma grid_identity (p : ModelParams) (hB : IsBrownianFamily B ℱ μ) (v : Proc Ω)
    (r : ℝ) (n : ℕ) (ω : Ω) :
    atTime (fractional p) (drivers hB) (realProc v) (regularGrid p.T p.hT_pos n) r ω =
    driftSum (endT p) r.toNNReal n (weight p r.toNNReal (db p v)) ω +
      (noiseSum (endT p) r.toNNReal n (B 0) (weight p r.toNNReal (da p v 0)) ω +
       noiseSum (endT p) r.toNNReal n (B 1) (weight p r.toNNReal (da p v 1)) ω) := by
  let g := regularGrid p.T p.hT_pos n
  have hq (i : ℕ) : q (endT p) n i = (g.t i).toNNReal := (unif_real p.hT_pos n i).symm
  have hm (i : ℕ) : min r.toNNReal (q (endT p) n i) = (min r (g.t i)).toNNReal := by
    rw [hq, (show Monotone Real.toNNReal from fun _ _ h => Real.toNNReal_mono h).map_min]
  unfold atTime driftSum noiseSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 0 ≤ g.t i := g.start ▸ g.mono (Nat.zero_le i)
  have hl := g.mono (Nat.le_succ i)
  simp only [hm]
  simp only [hq,drivers,realProc,weight,db,da,drift,amp,volStep,Prod.fst_sub,Prod.snd_sub,
    fractional,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
  by_cases h : g.t i ≤ r
  · erw [ite_eq_left h,min_eq_right h,Real.coe_toNNReal _ hi,
      Real.coe_toNNReal _ (le_min (hi.trans h) (hi.trans hl)),kern_real p hi h]
    simp only [dataOf]
    ring
  · erw [ite_eq_right h,min_eq_left (le_of_not_ge h),min_eq_left ((le_of_not_ge h).trans hl)]
    ring

def convolution (p : ModelParams) (hB : IsBrownianFamily B ℱ μ) (hv : Nice ℱ v)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ s in Ioc 0 t, weight p t (db p v) s ω ∂timeMeasure) +
  ∑ j, localItoMod (hB.filtered j) (nice_weight p t (nice_da p hv j)) t ω

theorem vol_limit_iff (p : ModelParams) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hv : Nice ℱ v) {r : ℝ} (hr : r ≤ p.T)
    (U : Ω → ℝ) :
    TendstoInMeasure μ (fun n =>
      atTime (fractional p) (drivers hB) (realProc v) (regularGrid p.T p.hT_pos n) r) atTop U ↔
      U =ᵐ[μ] convolution p hB hv r.toNNReal := by
  have ht := Real.toNNReal_mono hr
  have ha (j : Fin 2) := noise_limit p ht (hB.filtered j) (hw j) (nice_da p hv j)
    (nice_weight p r.toNNReal (nice_da p hv j))
  have h := prob_add (μ := μ) (drift_prob p ht (nice_db p hv)) (prob_add (ha 0) (ha 1))
  have h' : TendstoInMeasure μ (fun n =>
      atTime (fractional p) (drivers hB) (realProc v) (regularGrid p.T p.hT_pos n) r) atTop
      (convolution p hB hv r.toNNReal) := by
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => (grid_identity p hB v r n ω).symm)
      (ae_of_all _ fun ω => ?_) h
    rw [convolution,Fin.sum_univ_two]
  exact ⟨fun hu => tendstoInMeasure_ae_unique hu h',
    fun he => TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) he.symm h'⟩

theorem volterra_iff (p : ModelParams) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (X : Vol Ω) :
    VEq p hB (endT p) X ↔ Nice ℱ (coord X) ∧
      ∀ r ∈ Icc 0 p.T, TendstoInMeasure μ (fun n =>
        atTime (fractional p) (drivers hB) (realProc (coord X)) (regularGrid p.T p.hT_pos n) r)
          atTop (fun ω => realProc (coord X) ω r - p.σ₀) := by
  constructor
  · intro hx
    refine ⟨nice_vol hx, fun r hr => (vol_limit_iff p hB hw (nice_vol hx) hr.2 _).mpr ?_⟩
    filter_upwards [hx.equation _ (Real.toNNReal_mono hr.2)] with ω h
    change coord X r.toNNReal ω - p.σ₀ = _
    have he : coord X r.toNNReal ω = p.σ₀ + convolution p hB (nice_vol hx) r.toNNReal ω := by
      unfold convolution
      rw [← add_assoc]
      exact h ()
    rw [he,add_sub_cancel_left]
  · rintro ⟨hv,h⟩
    have ha : StronglyAdapted ℱ X := fun t =>
      (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ =>
        continuous_id).comp_stronglyMeasurable (hv.ad t)
    have hc (ω : Ω) : Continuous fun t => X t ω := continuous_pi fun _ => hv.cont ω
    refine ⟨ha,hc,fun t _ _ ω => ?_,fun t _ _ j => nice_weight p t (nice_da p hv j),?_⟩
    · exact ((nice_weight p t (nice_db p hv)).memLp ω).integrable one_le_two
    intro t ht
    have ht' : (t:ℝ) ≤ p.T := by
      simpa only [endT,Real.coe_toNNReal _ p.hT_pos.le] using NNReal.coe_le_coe.mpr ht
    have he := (vol_limit_iff p hB hw hv ht' _).mp (h _ ⟨t.coe_nonneg,ht'⟩)
    filter_upwards [he] with ω he' i
    change coord X (t:ℝ).toNNReal ω - p.σ₀ = convolution p hB hv (t:ℝ).toNNReal ω at he'
    rw [Real.toNNReal_coe,sub_eq_iff_eq_add',convolution,← add_assoc] at he'
    exact he'

end ClassicalSV
