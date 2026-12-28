import RoughLogSVContinuity.Resolvent.GeneralStopped
import RoughLogSVContinuity.Resolvent.GeneralEquation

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
lemma gen_localized (p : G) {M : ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par p) μ v)
    (he : afterTilt p M hW hv) (ht : T ≤ horizon p) (n : ℕ) :
    ∀ᵐ ω ∂μ, tau (horizon p) v n ω = horizon p →
      Zproc (par p) M hW hv T ω = ∫ r, (v (lag T r) ω - p.σ₀) ∂gen_resol p T := by
  let _ := gen_fin_res p ht
  let τ := tau (horizon p) v n
  have hτ := stop hv (horizon p) n
  have hm : Measurable τ := measurable_of_Iic fun s => ℱ.le s _ (hτ s)
  obtain ⟨U,hU,hu,hi⟩ := gen_stopped_identity p M hW hw hv hs ht n
  have hrel : ∀ᵐ ω ∂μ, ∀ᵐ r ∂gen_resol p T, τ ω = horizon p →
      v (lag T r) ω - p.σ₀ = U (r,ω) := by
    have hl : Measurable (lag T) := measurable_const.sub measurable_id.real_toNNReal
    have hmeas : MeasurableSet {x : ℝ × Ω | τ x.2 = horizon p →
        v (lag T x.1) x.2 - p.σ₀ = U (x.1,x.2)} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const).compl.union
        (measurableSet_eq_fun (((joint hv).comp ((hl.comp measurable_fst).prodMk
        measurable_snd)).sub measurable_const) hU)
    apply (Measure.ae_ae_comm hmeas).mp
    filter_upwards [hu] with r hr
    have hl' := lag_le T r
    filter_upwards [hr,gen_cut_eq p (nd (par p) hv) ht hl' hW hw,he _ (hl'.trans ht)]
      with ω h₂ h₄ h₅ hgood
    change tau (horizon p) v n ω = _ at hgood
    have hb : gen_D p T (halted (rate (par p) M v) τ) r ω = gen_D p T (rate (par p) M v) r ω := by
      apply integral_congr_ae
      filter_upwards [ae_open T] with s h
      have hh : s ∈ Iic (τ ω) := mem_Iic.mpr (h.2.le.trans (ht.trans_eq hgood.symm))
      simp only [halted,indicator_of_mem hh]
    rw [h₂,hgood,min_eq_left ht,h₄,hb,gen_D,gen_drift_eq p hl']
    exact h₅
  filter_upwards [hrel,hi] with ω hr hω hx
  rw [integral_congr_ae (hr.mono fun _ h => h hx),hω.2,hx,min_eq_left ht]

set_option maxHeartbeats 800000
variable {p : G} {M : ℝ}

/-- The continuous extension is zero for r > t because v(0)-σ₀ = 0.
This includes arbitrary atoms of the resolvent. -/
lemma gen_inv_cont (p : G) (x : ℝ≥0 → ℝ) (hx : Continuous x) (hz : x 0 = p.σ₀) :
    ContinuousOn (fun t => ∫ r, (x (lag t r) - p.σ₀) ∂gen_resol p t) (Icc 0 (horizon p)) := by
  let _ := gen_fin_res p (le_refl (horizon p))
  let F := fun t r => x (lag t r) - p.σ₀
  have he (t : ℝ≥0) (ht : t ∈ Icc 0 (horizon p)) :
      (∫ r, F t r ∂gen_resol p t) = ∫ r, F t r ∂gen_resol p (horizon p) := by
    have hh : (gen_resol p (horizon p)).restrict (Icc 0 (t:ℝ)) = gen_resol p t := by
      rw [gen_resol, gen_resol, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.2))]
    rw [← hh,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := p.L) (s := Icc 0 (horizon p:ℝ)) measurableSet_Icc] with r hr
    by_cases h : r ≤ (t:ℝ)
    · exact indicator_of_mem (show r ∈ Icc 0 (t:ℝ) from ⟨hr.1,h⟩) _
    have h' : t ≤ r.toNNReal :=
      NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr.1]; exact le_of_not_ge h)
    simp [h,F,lag,tsub_eq_zero_of_le h',hz]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := horizon p)).exists_bound_of_continuousOn
    (hx.sub continuous_const (g := fun _ => p.σ₀)).continuousOn
  refine ContinuousOn.congr (f := fun t => ∫ r, F t r ∂gen_resol p (horizon p))
    (continuousOn_of_dominated (F := F) (bound := fun _ => C) (fun t _ => ?_)
      (fun t ht => ae_of_all _ fun r => hC (lag t r) ⟨zero_le,(lag_le _ _).trans ht.2⟩)
      (integrable_const _) (ae_of_all _ fun r => ?_)) he
  · exact ((hx.comp (continuous_const.sub continuous_real_toNNReal)).sub continuous_const).aestronglyMeasurable
  · exact ((hx.comp (continuous_id.sub continuous_const)).sub continuous_const).continuousOn

theorem gen_eq10 (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par p) μ v)
    (he : afterTilt p M hW hv) :
    ∀ᵐ ω ∂μ, ∀ t ≤ horizon p, Zproc (par p) M hW hv t ω =
      ∫ r, (v (lag t r) ω - p.σ₀) ∂gen_resol p t := by
  apply MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn (horizon p)
    (X := Zproc (par p) M hW hv)
    (Y := fun t ω => ∫ r, (v (lag t r) ω - p.σ₀) ∂gen_resol p t)
  · filter_upwards [localItoMod_continuousOn hW hw ((nd (par p) hv).square (horizon p))] with ω hh
    exact ((nice_int (nr (par p) M hv)).cont ω).continuousOn.add hh
  · exact hs.mono fun ω h => gen_inv_cont p (fun t => v t ω) (hv.cont ω) h.1
  intro t ht
  filter_upwards [ae_all_iff.mpr (gen_localized p hW hw hv hs he ht)] with ω h
  obtain ⟨n,hn⟩ := (exhaust (horizon p) v ω (hv.cont ω)).exists
  exact h n hn

theorem gen_eq10_real (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par p) μ v)
    (he : afterTilt p M hW hv) :
    ∀ᵐ ω ∂μ, ∀ u ∈ Icc 0 p.T,
      asReal (Zproc (par p) M hW hv) ω u =
      RoughLogSVAudit.convolution p.L (fun s => asReal v ω s - p.σ₀) u := by
  filter_upwards [gen_eq10 hW hw hv hs he] with ω h u hu
  rw [asReal,h _ (Real.toNNReal_mono hu.2),gen_resol,Real.coe_toNNReal _ hu.1,
    RoughLogSVAudit.convolution]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have hh : lag u.toNNReal r = (u-r).toNNReal := by
    apply NNReal.coe_injective
    rw [lag_real u.toNNReal r (by rwa [Real.coe_toNNReal _ hu.1]),
      Real.coe_toNNReal _ hu.1,Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
  simp [hh,asReal]

end General
