import RoughLogSVContinuity.Ito.MFSteps

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
variable {t : ℝ≥0} {f W : Proc Ω}

lemma local_dct (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    {g : ℕ → Proc Ω} {G : ℝ≥0 → ℝ}
    (hg : ∀ n, PathwiseSquareIntegrable ℱ t (g n))
    (hf : PathwiseSquareIntegrable ℱ t f)
    (hG : Measurable G) (hL : MemLp G 2 (timeMeasureT t))
    (hb : ∀ n ω, ∀ s ∈ Ioo 0 t, |g n s ω| ≤ G s)
    (he : ∀ ω, ∀ s ∈ Ioo 0 t, Tendsto (fun n => g n s ω) atTop (𝓝 (f s ω))) :
    TendstoInMeasure μ (fun n => localItoMod hW (hg n) t) atTop (localItoMod hW hf t) := by
  have hm := isStronglyPredictable_of_time ℱ hG.stronglyMeasurable
  have hM : MemLp (Function.uncurry (fun s (_ : Ω) => G s)) 2 (trimMeasureT (μ := μ) t ℱ) := by
    apply memLp_trimMeasureT_of_energy_lt_top hm
    rw [lintegral_const,measure_univ,mul_one]
    have hh : Integrable (fun s => (G s)^2) (timeMeasure.restrict (Ioc 0 t)) := hL.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hbound (n : ℕ) : ∀ᵐ x ∂trimMeasureT (μ := μ) t ℱ, |g n x.1 x.2| ≤ G x.1 := by
    refine ae_trimMeasureT_of_ae_ae (S := {x | |g n x.1 x.2| ≤ G x.1}) ?_
      (ae_of_all _ fun ω => (ae_open t).mono fun s hs => hb n ω s hs)
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_le (hg n).predictable.measurable.abs hm.measurable
  obtain ⟨h,h₀,hL'⟩ := exists_memLp_tendsto_toLp (fun n => (hg n).predictable)
    hf.predictable hM hbound (ae_of_all _ fun ω => (ae_open t).mono fun s hs => he ω s hs)
  exact TendstoInMeasure.congr
    (fun n => (localItoMod_ae_eq_itoProcessCLM hW hw (hg n) (h n) le_rfl).symm)
    (localItoMod_ae_eq_itoProcessCLM hW hw hf h₀ le_rfl).symm
    (tendstoInMeasure_of_tendsto_Lp (((itoProcessCLM hW t t).continuous.tendsto _).comp hL'))

lemma local_stop_dct (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    {g : ℕ → Proc Ω} (hg : ∀ n, PathwiseSquareIntegrable ℱ t (g n))
    (hf : PathwiseSquareIntegrable ℱ t f) {τ : ℕ → Ω → ℝ≥0} (hτ : ∀ N, IsStop ℱ (τ N))
    (he : ∀ ω, ∀ᶠ N in atTop, τ N ω = t)
    (hconv : ∀ N, TendstoInMeasure μ
      (fun n => localItoMod hW ((hg n).stopFactor_mul (hτ N)) t) atTop
      (localItoMod hW (hf.stopFactor_mul (hτ N)) t)) :
    TendstoInMeasure μ (fun n => localItoMod hW (hg n) t) atTop (localItoMod hW hf t) := by
  have hbad : Tendsto (fun N => μ {ω | τ N ω = t}ᶜ) atTop (𝓝 0) := by
    have hm (N : ℕ) : MeasurableSet {ω | τ N ω = t}ᶜ := by
      have h : Measurable (τ N) := measurable_of_Iic fun r => ℱ.le r _ (hτ N r)
      exact (h (measurableSet_singleton t)).compl
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      (A := (∅ : Set Ω)) MeasurableSet.empty hm (ae_of_all _ fun ω => by
        filter_upwards [he ω] with N hN
        simp [hN])
  refine LocalisationInMeasure.tendstoInMeasure_of_eqOn (A := fun N => {ω | τ N ω = t})
    (G := fun N n ω => localItoMod hW (hg n) (min t (τ N ω)) ω)
    (H := fun N ω => localItoMod hW hf (min t (τ N ω)) ω)
    hbad (fun N => ?_) (fun N n ω (h : τ N ω = t) => by simp only [h,min_self])
    (fun N => ae_of_all _ fun ω (h : τ N ω = t) => by simp only [h,min_self])
  have hh {u : Proc Ω} (hu : PathwiseSquareIntegrable ℱ t u) :
      localItoMod hW (hu.stopFactor_mul (hτ N)) t =ᵐ[μ]
        fun ω => localItoMod hW hu (min t (τ N ω)) ω :=
    (localItoMod_stop hW hw hu (hu.stopFactor_mul (hτ N)) (hτ N)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)).mono fun _ h => h _ le_rfl
  exact TendstoInMeasure.congr (fun n => hh (hg n)) (hh hf) (hconv N)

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
      exact mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (by positivity)
  · exact tendsto_const_nhds.mul (weight_limit p ht (hf.cont ω) hs)

end ClassicalSV
