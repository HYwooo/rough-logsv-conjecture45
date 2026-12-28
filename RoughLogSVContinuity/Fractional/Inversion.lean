import RoughLogSVContinuity.Fractional.Localize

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

open RoughLogSVAudit (RL)
set_option maxHeartbeats 800000
variable {p : ModelParams} {M : ℝ}

/-- The continuous extension is zero for r > t because v(0)-σ₀ = 0.
The atom for the classical Hurst endpoint is retained. -/
lemma inv_cont (p : ModelParams) (x : ℝ≥0 → ℝ) (hx : Continuous x) (hz : x 0 = p.σ₀) :
    ContinuousOn (fun t => ∫ r, (x (lag t r) - p.σ₀) ∂resol p t) (Icc 0 (endT p)) := by
  let _ := fin_res p (le_refl (endT p))
  let F := fun t r => x (lag t r) - p.σ₀
  have he (t : ℝ≥0) (ht : t ∈ Icc 0 (endT p)) :
      (∫ r, F t r ∂resol p t) = ∫ r, F t r ∂resol p (endT p) := by
    have hh : (resol p (endT p)).restrict (Icc 0 (t:ℝ)) = resol p t := by
      rw [resol, resol, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.2))]
    rw [← hh,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := RL p) (s := Icc 0 (endT p:ℝ)) measurableSet_Icc] with r hr
    by_cases h : r ≤ (t:ℝ)
    · exact indicator_of_mem (show r ∈ Icc 0 (t:ℝ) from ⟨hr.1,h⟩) _
    have h' : t ≤ r.toNNReal :=
      NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr.1]; exact le_of_not_ge h)
    simp [h,F,lag,tsub_eq_zero_of_le h',hz]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := endT p)).exists_bound_of_continuousOn
    (hx.sub continuous_const (g := fun _ => p.σ₀)).continuousOn
  refine ContinuousOn.congr (f := fun t => ∫ r, F t r ∂resol p (endT p))
    (continuousOn_of_dominated (F := F) (bound := fun _ => C) (fun t _ => ?_)
      (fun t ht => ae_of_all _ fun r => hC (lag t r) ⟨zero_le,(lag_le _ _).trans ht.2⟩)
      (integrable_const _) (ae_of_all _ fun r => ?_)) he
  · exact ((hx.comp (continuous_const.sub continuous_real_toNNReal)).sub continuous_const).aestronglyMeasurable
  · exact ((hx.comp (continuous_id.sub continuous_const)).sub continuous_const).continuousOn

theorem eq10 (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe p μ v)
    (he : moved p M hW hv) :
    ∀ᵐ ω ∂μ, ∀ t ≤ endT p, Zproc p M hW hv t ω =
      ∫ r, (v (lag t r) ω - p.σ₀) ∂resol p t := by
  apply MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn (endT p)
    (X := Zproc p M hW hv)
    (Y := fun t ω => ∫ r, (v (lag t r) ω - p.σ₀) ∂resol p t)
  · filter_upwards [localItoMod_continuousOn hW hw ((nd p hv).square (endT p))] with ω hh
    exact ((nice_int (nr p M hv)).cont ω).continuousOn.add hh
  · exact hs.mono fun ω h => inv_cont p (fun t => v t ω) (hv.cont ω) h.1
  intro t ht
  filter_upwards [ae_all_iff.mpr (localized p hW hw hv hs he ht)] with ω h
  obtain ⟨n,hn⟩ := (exhaust (endT p) v ω (hv.cont ω)).exists
  exact h n hn

def asReal (v : Proc Ω) (ω : Ω) (s : ℝ) := v s.toNNReal ω
lemma end_coe (p : ModelParams) : (endT p : ℝ) = p.T := Real.coe_toNNReal _ p.hT_pos.le

theorem eq10_real (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe p μ v)
    (he : moved p M hW hv) :
    ∀ᵐ ω ∂μ, ∀ u ∈ Icc 0 p.T,
      asReal (Zproc p M hW hv) ω u =
      RoughLogSVAudit.convolution (RL p) (fun s => asReal v ω s - p.σ₀) u := by
  filter_upwards [eq10 hW hw hv hs he] with ω h u hu
  rw [asReal,h _ (Real.toNNReal_mono hu.2),resol,Real.coe_toNNReal _ hu.1,
    RoughLogSVAudit.convolution]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have hh : lag u.toNNReal r = (u-r).toNNReal := by
    apply NNReal.coe_injective
    rw [lag_real u.toNNReal r (by rwa [Real.coe_toNNReal _ hu.1]),
      Real.coe_toNNReal _ hu.1,Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
  simp [hh,asReal]

end Paper
