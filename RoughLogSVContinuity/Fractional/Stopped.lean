import RoughLogSVContinuity.Fractional.Fubini

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

open MathFinLib.ItoIntegralL2
variable {τ : Ω → ℝ≥0} {f : Proc Ω} {u : ℝ≥0}

/-- Multiplication by a deterministic L² kernel, followed by Itô integration
against a stopped process. No separability of the probability space is required. -/
theorem stopped_operator (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (hf : Nice ℱ f) (hτ : IsStop ℱ τ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ ω ∂μ, ∀ s, 0 < s → s ≤ τ ω → ‖f s ω‖ ≤ C) (T : ℝ≥0) :
    ∃ I : Htime T →L[ℝ] Lp ℝ 2 μ,
      ∀ (k : Htime T) (a : ℝ≥0 → ℝ), (⇑k =ᵐ[timeMeasureT T] a) →
      ∀ ha : PathwiseSquareIntegrable ℱ T (fun s ω => a s * f s ω),
      ∀ᵐ ω ∂μ, I k ω = localItoMod hW ha (min T (τ ω)) ω := by
  let d := fun z : ℝ≥0 × Ω => stopFactor τ z * f z.1 z.2
  have hm : Measurable[ℱ.predictable] d :=
    (measurable_stopFactor hτ).mul (hf.square T).predictable.measurable
  have hd : ∀ᵐ x ∂trimMeasureT (μ := μ) T ℱ, ‖d x‖ ≤ C := by
    refine ae_trimMeasureT_of_ae_ae (S := {x | ‖d x‖ ≤ C}) ?_ ?_
    · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_le hm.norm measurable_const
    filter_upwards [hb] with ω hω
    filter_upwards [ae_open T] with s hs
    simp only [d,stopFactor_apply]
    split
    · rename_i hh
      rw [one_mul]
      exact hω _ hs.1 hh
    · simp [hC]
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  obtain ⟨L,hL⟩ := multiplier (fst_pres μ ℱ T) hm hd
  refine ⟨(itoProcessCLM hW T T).comp L, fun k a hk ha => ?_⟩
  have hstop := ha.stopFactor_mul hτ
  have he : ⇑(L k) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry (fun s ω => stopFactor τ (s,ω) * (a s * f s ω)) := by
    filter_upwards [hL k,(fst_pres μ ℱ T).quasiMeasurePreserving.ae hk] with x h1 h2
    rw [h1,h2]
    simp only [d,Function.uncurry]
    ring
  have h₁ := (Lp.memLp (L k)).ae_eq he
  have h₂ : h₁.toLp _ = L k := Lp.ext (h₁.coeFn_toLp.trans he.symm)
  have h₃ := localItoMod_ae_eq_itoProcessCLM hW hw hstop h₁ le_rfl
  rw [h₂] at h₃
  exact h₃.symm.trans ((localItoMod_stop hW hw ha hstop hτ
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)).mono fun _ he' => he' T le_rfl)

lemma cut_ok (p : ModelParams) (hf : Nice ℱ f) (hu : u ≤ T) :
    PathwiseSquareIntegrable ℱ T (fun s ω => cutK p u s * f s ω) := by
  have hm : Measurable (cutK p u) := (cutK_meas p).comp (measurable_const.prodMk measurable_id)
  refine ⟨(isStronglyPredictable_of_time ℱ hm.stronglyMeasurable).mul
    (hf.square T).predictable, fun ω => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hf.cont ω).continuousOn
  have hh : MemLp (fun s => cutK p u s * f s ω) 2 (timeMeasureT T) := by
    refine (cutK_spec p hu).1.of_le_mul (c := C)
      (hm.mul (hf.cont ω).measurable).aestronglyMeasurable ((ae_open T).mono fun s hs => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s ⟨zero_le,hs.2.le⟩) (norm_nonneg _)
  exact hh.integrable_sq

lemma cut_eq (p : ModelParams) (hf : Nice ℱ f) (hu : u ≤ T)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω) :
    localItoMod hW (cut_ok p hf hu) T =ᵐ[μ]
      localItoMod hW (nice_weight p u (ns p hf)) u := by
  have h := cut_ok p hf hu
  have ha := localItoMod_stop hW hw h h (isStop_const u) (by
    filter_upwards with ω
    filter_upwards [ae_open T] with s hs
    by_cases hs' : s ≤ u <;> simp [stopFactor_apply,hs',cutK,hs.1])
  have he := localItoMod_eq_of_le_horizon hW hw (h.mono_horizon hu) h hu
  have hg := localItoMod_congr hW hw (h.mono_horizon hu) (nice_weight p u (ns p hf)) (by
    filter_upwards with ω
    filter_upwards [ae_open u] with s hs
    simp only [cutK,indicator_of_mem (show s ∈ Ioc 0 u from ⟨hs.1,hs.2.le⟩),
      ClassicalSV.weight,scaled,mul_assoc])
  filter_upwards [ha,he,hg] with ω h₁ h₂ h₃
  rw [h₁ T le_rfl,min_eq_right hu,← h₂ u le_rfl, h₃ u le_rfl]

omit mΩ in
lemma drift_eq (p : ModelParams) (hu : u ≤ T) (f : Proc Ω) (ω : Ω) :
    (∫ s, cutK p u s * f s ω ∂timeMeasureT T) =
      ∫ s, weight p u (scaled p f) s ω ∂timeMeasureT u := by
  have h : (fun s => cutK p u s * f s ω) =
      (Ioc 0 u).indicator (fun s => weight p u (scaled p f) s ω) := by
    funext s
    by_cases h : s ∈ Ioc 0 u <;> simp [cutK,h,ClassicalSV.weight,scaled,mul_assoc]
  rw [h,integral_indicator measurableSet_Ioc,timeMeasureT,timeMeasureT,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hu)]

end Paper
