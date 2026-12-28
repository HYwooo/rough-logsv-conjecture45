import RoughLogSVContinuity.Mixtures.RGMixture
import RoughLogSVContinuity.Positivity.FlipResults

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

variable {F : ℕ → Proc Ω}

lemma truncated_norm (hf : PathwiseSquareIntegrable ℱ T f) :
    ‖energyKernel (μ := μ) hf 0‖^2 = ∫ ω, energy T f (energyStop T f 0 ω) ω ∂μ := by
  rw [lp_two_norm_sq,integral_congr_ae (g := fun z => energyTrunc T f 0 z ^ 2)
    ((coe_energyKernel hf 0).mono fun _ h => by rw [h])]
  have hm := stronglyMeasurable_energyTrunc hf 0
  have hl := memLp_energyTrunc (μ := μ) hf 0
  have hp : MemLp (energyTrunc T f 0) 2 ((timeMeasureT T).prod μ) := by
    refine memLp_iff.mpr ?_
    rw [← eLpNorm_trim ℱ.predictable_le_prod hm]
    exact hl.eLpNorm_lt_top
  rw [trimMeasureT,← integral_trim ℱ.predictable_le_prod (f := fun z => energyTrunc T f 0 z ^ 2) (hm.pow 2),
    integral_prod_symm _ hp.integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hh : (fun s => energyTrunc T f 0 (s,ω)^2) =
      (Iic (energyStop T f 0 ω)).indicator (fun s => f s ω ^ 2) := by
    funext s
    by_cases h : s ≤ energyStop T f 0 ω <;> simp [energyTrunc_apply,h]
  change (∫ s, energyTrunc T f 0 (s,ω)^2 ∂timeMeasureT T) = _
  rw [hh,integral_indicator measurableSet_Iic]
  rfl

omit mΩ in
lemma cost_end (T : ℝ≥0) (f : Proc Ω) (ω : Ω) :
    energy T f T ω = ∫ s, f s ω ^ 2 ∂timeMeasureT T := by
  unfold energy timeMeasureT
  rw [Measure.restrict_restrict measurableSet_Iic,inter_eq_self_of_subset_right]
  exact fun _ h => h.2

lemma truncated_limit (hF : ∀ n, PathwiseSquareIntegrable ℱ T (F n))
    (he : ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ s, (F n s ω)^2 ∂timeMeasureT T) atTop (𝓝 0)) :
    Tendsto (fun n => energyKernel (μ := μ) (hF n) 0) atTop (𝓝 0) := by
  let a := fun n ω => energy T (F n) (energyStop T (F n) 0 ω) ω
  have ha (n : ℕ) : Measurable (a n) := by
    have h1 : Measurable (Function.uncurry (energy T (F n))) :=
      measurable_uncurry_of_continuous_of_measurable (energy_continuous (hF n))
        (fun s => ((energy_stronglyAdapted (hF n) s).mono (ℱ.le s)).measurable)
    have h2 : Measurable (energyStop T (F n) 0) :=
      measurable_of_Iic fun r => ℱ.le r _ (isStop_energyStop (hF n) 0 r)
    have hh := h1.comp (h2.prodMk measurable_id)
    exact hh
  have hl : Tendsto (fun n => ∫ ω, a n ω ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (ha n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ a n ω from integral_nonneg fun _ => sq_nonneg _)]
      simpa only [Nat.cast_zero,zero_add,a] using energy_energyStop_le (hF n) 0 ω
    · filter_upwards [he] with ω h
      refine h.congr' ?_
      filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
      have ht : energyStop T (F n) 0 ω = T :=
        le_antisymm (energyStop_le _ _) (le_energyStop_of_lt (hF n) 0 le_rfl
          (by simpa only [cost_end,Nat.cast_zero,zero_add] using hn))
      simp only [a,ht,cost_end]
  rw [integral_zero] at hl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := hl.sqrt
  rw [Real.sqrt_zero] at hh
  exact hh.congr fun n => by rw [← Real.sqrt_sq (norm_nonneg (energyKernel (μ := μ) (hF n) 0)),
    truncated_norm]

lemma ito_zero (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    (hF : ∀ n, PathwiseSquareIntegrable ℱ T (F n))
    (he : ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ s, (F n s ω)^2 ∂timeMeasureT T) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n => localItoMod hW (hF n) T) atTop (fun _ => 0) := by
  let Y := fun n => itoProcessCLM hW T T (energyKernel (μ := μ) (hF n) 0)
  have hl : Tendsto Y atTop (𝓝 0) := by
    simpa [Y,Function.comp_def] using ((itoProcessCLM hW T T).continuous.tendsto _).comp
      (truncated_limit hF he)
  have hh : TendstoInMeasure μ (fun n => ⇑(Y n)) atTop (fun _ => 0) :=
    (tendstoInMeasure_of_tendsto_Lp hl).congr (fun _ => .rfl) (Lp.coeFn_zero ℝ 2 μ)
  have hr : TendstoInMeasure μ (fun n ω => localItoMod hW (hF n) T ω - Y n ω)
      atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact ((((localItoMod_isStronglyPredictable hW hw (hF n)).stronglyAdapted T).mono
        (ℱ.le _)).aestronglyMeasurable).sub (Lp.aestronglyMeasurable _)
    filter_upwards [he,ae_all_iff.mpr fun n => localItoMod_eq_energyMod hW hw (hF n),
      ae_all_iff.mpr fun n => itoContinuousMod_modification hW T hw
        (energyKernel (μ := μ) (hF n) 0) le_rfl] with ω h h1 h2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
    have ht : T ≤ energyStop T (F n) 0 ω :=
      le_energyStop_of_lt (hF n) 0 le_rfl (by simpa only [cost_end,Nat.cast_zero,zero_add] using hn)
    rw [h1 n 0 T le_rfl ht,h2 n,sub_self]
  simpa only [sub_add_cancel,add_zero] using hr.add hh

lemma ito_limit (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    (hF : ∀ n, PathwiseSquareIntegrable ℱ T (F n)) (hf : PathwiseSquareIntegrable ℱ T f)
    (he : ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ s, (F n s ω - f s ω)^2 ∂timeMeasureT T) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n => localItoMod hW (hF n) T) atTop (localItoMod hW hf T) := by
  have hsub := fun n => (hF n).sub hf
  have h := ito_zero hW hw hsub he
  have hconst : TendstoInMeasure μ (fun _ : ℕ => localItoMod hW hf T) atTop (localItoMod hW hf T) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => (((localItoMod_isStronglyPredictable hW hw hf).stronglyAdapted T).mono (ℱ.le _)).aestronglyMeasurable) (ae_of_all _ fun _ => tendsto_const_nhds)
  refine (h.add hconst).congr (fun n => ?_) (ae_of_all _ fun ω => zero_add _)
  filter_upwards [localItoMod_sub hW hw (hF n) hf (hsub n)] with ω hh
  rw [hh _ le_rfl,sub_add_cancel]

end Criterion
