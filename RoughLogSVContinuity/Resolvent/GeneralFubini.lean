import RoughLogSVContinuity.Resolvent.GeneralSlices
import RoughLogSVContinuity.Resolvent.GeneralDensity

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

open StochasticFubini
lemma gen_exchange_ito (p : G) (ht : T ≤ horizon p)
    (I : Htime T →L[ℝ] Lp ℝ 2 μ) :
    ∃ X : ℝ × Ω → ℝ, Measurable X ∧
      (∀ᵐ r ∂gen_resol p T, (fun ω => X (r,ω)) =ᵐ[μ] I (gen_piece p ht r)) ∧
      ∀ᵐ ω ∂μ, Integrable (fun r => X (r,ω)) (gen_resol p T) ∧
        (∫ r, X (r,ω) ∂gen_resol p T) = I (unity T) ω := by
  let _ := gen_fin_res p ht
  obtain ⟨hi,he⟩ := gen_slices p ht
  have hh := I.integrable_comp hi
  obtain ⟨X,hm,hx⟩ := Lp.exists_jointVersion_ae hh.aestronglyMeasurable
  let ψ := fun r ω => X (r,ω)
  have hg : ∀ᵐ r ∂gen_resol p T, ⇑(I (gen_piece p ht r)) =ᵐ[μ] ψ r := hx.mono fun _ h => h.symm
  have hj := jointIntegrable_of_integrable_lp _ hh ψ hm.aestronglyMeasurable hg
  have h₁ := coeFn_integral_ae_eq _ hh ψ hj hg
  have h₂ : Integrable X ((gen_resol p T).prod μ) := hj
  change ⇑(∫ r, I (gen_piece p ht r) ∂gen_resol p T) =ᵐ[μ] _ at h₁
  rw [I.integral_comp_comm hi,he] at h₁
  exact ⟨X,hm.measurable,hx,(h₂.prod_left_ae.and h₁.symm)⟩

lemma gen_exchange_drift (p : G) (ht : T ≤ horizon p) {f : ℝ≥0 → ℝ}
    (hm : MemLp f 2 (timeMeasureT T)) :
    Integrable (fun r => ∫ s, gen_cutK p (lag T r) s * f s ∂timeMeasureT T) (gen_resol p T) ∧
    (∫ r, (∫ s, gen_cutK p (lag T r) s * f s ∂timeMeasureT T) ∂gen_resol p T)
      = ∫ s, f s ∂timeMeasureT T := by
  let L := innerSL ℝ (hm.toLp _)
  have h (g : Htime T) (k : ℝ≥0 → ℝ) (he : ⇑g =ᵐ[timeMeasureT T] k) :
      L g = ∫ s, k s * f s ∂timeMeasureT T := by
    change inner ℝ (hm.toLp _) g = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp,he] with s h1 h2
    rw [h1,h2]
    rfl
  have hh : (fun r => L (gen_piece p ht r)) =
      (fun r => ∫ s, gen_cutK p (lag T r) s * f s ∂timeMeasureT T) :=
    funext fun r => h _ _ (cutK_spec p ht (lag_le T r)).1.coeFn_toLp
  obtain ⟨hi,he⟩ := gen_slices p ht
  rw [← hh]
  refine ⟨L.integrable_comp hi, ?_⟩
  rw [L.integral_comp_comm hi,he,h (unity T) _ (memLp_const (1:ℝ)).coeFn_toLp]
  simp

def gen_D (p : G) (T : ℝ≥0) (v : Proc Ω) (r : ℝ) (ω : Ω) :=
  ∫ s, gen_cutK p (lag T r) s * v s ω ∂timeMeasureT T

lemma gen_D_meas (p : G) (T : ℝ≥0) (hv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (gen_D p T v)) := by
  have hm : Measurable fun x : (ℝ × Ω) × ℝ≥0 =>
      gen_cutK p (lag T x.1.1) x.2 * v x.2 x.1.2 :=
    ((cutK_meas p).comp ((measurable_const.sub
      (measurable_fst.fst.real_toNNReal)).prodMk measurable_snd)).mul
        (hv.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable {u : ℝ≥0} {f : Proc Ω}
lemma gen_cut_ok (p : G) (hf : Nice ℱ f) (ht : T ≤ horizon p) (hu : u ≤ T) :
    PathwiseSquareIntegrable ℱ T (fun s ω => gen_cutK p u s * f s ω) :=
  sq_times ((cutK_meas p).comp (measurable_const.prodMk measurable_id))
    (cutK_spec p ht hu).1 hf

lemma gen_cut_eq (p : G) (hf : Nice ℱ f) (ht : T ≤ horizon p) (hu : u ≤ T)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω) :
    localItoMod hW (gen_cut_ok p hf ht hu) T =ᵐ[μ]
      localItoMod hW (sq_times (lag_meas p u) (lag_sq p (hu.trans ht)) hf) u := by
  have h := gen_cut_ok p hf ht hu
  have ha := localItoMod_stop hW hw h h (isStop_const u) (by
    filter_upwards with ω
    filter_upwards [ae_open T] with s hs
    by_cases hs' : s ≤ u <;> simp [stopFactor_apply,hs',gen_cutK,hs.1])
  have he := localItoMod_eq_of_le_horizon hW hw (h.mono_horizon hu) h hu
  have hg := localItoMod_congr hW hw (h.mono_horizon hu)
    (sq_times (lag_meas p u) (lag_sq p (hu.trans ht)) hf) (by
    filter_upwards with ω
    filter_upwards [ae_open u] with s hs
    simp only [gen_cutK,indicator_of_mem (show s ∈ Ioc 0 u from ⟨hs.1,hs.2.le⟩),times,lagK])
  filter_upwards [ha,he,hg] with ω h₁ h₂ h₃
  rw [h₁ T le_rfl,min_eq_right hu,← h₂ u le_rfl, h₃ u le_rfl]

omit mΩ in
lemma gen_drift_eq (p : G) (hu : u ≤ T) (f : Proc Ω) (ω : Ω) :
    (∫ s, gen_cutK p u s * f s ω ∂timeMeasureT T) =
      ∫ s, lagK p u s * f s ω ∂timeMeasureT u := by
  have h : (fun s => gen_cutK p u s * f s ω) =
      (Ioc 0 u).indicator (fun s => lagK p u s * f s ω) := by
    funext s
    by_cases h : s ∈ Ioc 0 u <;> simp [gen_cutK,h,lagK]
  rw [h,integral_indicator measurableSet_Ioc,timeMeasureT,timeMeasureT,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hu)]

end General
