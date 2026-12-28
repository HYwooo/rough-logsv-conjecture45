import RoughLogSVContinuity.Fractional.Section3
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {f : Proc Ω} {k : ℝ≥0 → ℝ}

def times (k : ℝ≥0 → ℝ) (f : Proc Ω) : Proc Ω :=
  fun s ω => k s * f s ω

lemma nice_times (hc : Continuous k) (hf : Nice ℱ f) : Nice ℱ (times k f) :=
  ⟨fun s => stronglyMeasurable_const.mul (hf.ad s),fun ω => hc.mul (hf.cont ω)⟩

lemma sq_times (hm : Measurable k) (hk : MemLp k 2 (timeMeasureT T)) (hf : Nice ℱ f) :
    PathwiseSquareIntegrable ℱ T (times k f) := by
  refine ⟨(isStronglyPredictable_of_time ℱ hm.stronglyMeasurable).mul
    (hf.square T).predictable, fun ω => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hf.cont ω).continuousOn
  have hh : MemLp (fun s => k s * f s ω) 2 (timeMeasureT T) := by
    refine hk.of_le_mul (c := C) (hm.mul (hf.cont ω).measurable).aestronglyMeasurable
      ((ae_open T).mono fun s hs => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s ⟨zero_le,hs.2.le⟩) (norm_nonneg _)
  exact hh.integrable_sq

/-- Approximate a time-L² class by bounded continuous functions, with convergence
of the classes, without evaluating an arbitrary representative on a grid. -/
theorem dense_time (k : Htime T) :
    ∃ (a : ℕ → ℝ≥0 → ℝ) (u : ℕ → Htime T), (∀ n, Continuous (a n)) ∧
      (∀ n, ⇑(u n) =ᵐ[timeMeasureT T] a n) ∧ Tendsto u atTop (𝓝 k) := by
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ (timeMeasureT T) ℝ
    (p := 2) (by norm_num)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd k)
  choose a ha using hu
  refine ⟨fun n => a n,u,fun n => (a n).continuous,fun n => ?_,ht⟩
  rw [← ha n]
  exact BoundedContinuousFunction.coeFn_toLp 2 _ ℝ _

/-- Local continuity of the stochastic integral in the deterministic L² multiplier. -/
theorem ito_L2 (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (hf : Nice ℱ f) (hk : MemLp k 2 (timeMeasureT T)) (hs : PathwiseSquareIntegrable ℱ T (times k f))
    {a : ℕ → ℝ≥0 → ℝ} {u : ℕ → Htime T}
    (ha : ∀ n, Continuous (a n)) (hu : ∀ n, ⇑(u n) =ᵐ[timeMeasureT T] a n)
    (ht : Tendsto u atTop (𝓝 (hk.toLp _))) :
    TendstoInMeasure μ (fun n => localItoMod hW ((nice_times (ha n) hf).square T) T)
      atTop (localItoMod hW hs T) := by
  obtain ⟨τ,hτ,_,hb,he⟩ := exists_isStop_norm_le hf.ad hf.cont T
  refine local_stop_dct hW hw (fun n => (nice_times (ha n) hf).square T) hs hτ he (fun N => ?_)
  obtain ⟨I,hI⟩ := stopped_operator hW hw hf (hτ N) (Nat.cast_nonneg N)
    (ae_of_all _ (hb N)) T
  have h {z : ℝ≥0 → ℝ} {l : Htime T} (hz : ⇑l =ᵐ[timeMeasureT T] z)
      (hc : PathwiseSquareIntegrable ℱ T (times z f)) :
      ⇑(I l) =ᵐ[μ] localItoMod hW (hc.stopFactor_mul (hτ N)) T := by
    filter_upwards [hI l z hz hc,localItoMod_stop hW hw hc (hc.stopFactor_mul (hτ N)) (hτ N)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)] with ω h₁ h₂
    exact h₁.trans (h₂ _ le_rfl).symm
  exact TendstoInMeasure.congr (fun n => h (hu n) ((nice_times (ha n) hf).square T)) (h hk.coeFn_toLp hs)
    (tendstoInMeasure_of_tendsto_Lp ((I.continuous.tendsto _).comp ht))

theorem drift_L2 (hk : MemLp k 2 (timeMeasureT T)) {b : ℝ≥0 → ℝ} (hb : Continuous b)
    {a : ℕ → ℝ≥0 → ℝ} {u : ℕ → Htime T}
    (hu : ∀ n, ⇑(u n) =ᵐ[timeMeasureT T] a n) (ht : Tendsto u atTop (𝓝 (hk.toLp _))) :
    Tendsto (fun n => ∫ s, a n s * b s ∂timeMeasureT T)
      atTop (𝓝 (∫ s, k s * b s ∂timeMeasureT T)) := by
  have h : MemLp b 2 (timeMeasureT T) := by
    rw [memLp_two_iff_integrable_sq hb.aestronglyMeasurable]
    exact ((hb.pow 2).integrableOn_Icc (μ := timeMeasure)).mono_set Ioc_subset_Icc_self
  let L := innerSL ℝ (h.toLp _)
  have he (z : Htime T) (w : ℝ≥0 → ℝ) (hz : ⇑z =ᵐ[timeMeasureT T] w) :
      L z = ∫ s, w s * b s ∂timeMeasureT T := by
    change inner ℝ (h.toLp _) z = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp,hz] with s h₁ h₂
    rw [h₁,h₂]
    rfl
  rw [← he _ _ hk.coeFn_toLp]
  exact ((L.continuous.tendsto _).comp ht).congr (fun n => he _ _ (hu n))

end General
