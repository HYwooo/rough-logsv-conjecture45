import RoughLogSVContinuity.Criterion.TableDom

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

open RegularSV
variable {k : ℝ → ℝ} {F : ℕ → Proc Ω} {ω : Ω} {U : ℝ} {d : ℝ → ℝ} {p : Model}

lemma drift_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hc : CM k) (hn : Nonzero k) (h : LocSq k)
    (hu : 0 < U) (ht : t ≤ U.toNNReal) (hd : Continuous d)
    (ha : ∀ n, StronglyAdapted ℱ (F n)) (hv : Nice ℱ v) (he : ∀ᵐ ω ∂μ, Tracks F v ω) :
    TendstoInMeasure μ (fun n => driftSum t t n (val k t d (F n))) atTop
      (fun ω => ∫ s, lag h hu t s * d (v s ω) ∂timeMeasureT t) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · have hm (u : ℝ≥0) : Measurable (val k t d (F n) u) :=
      ((val_ad k t hd (ha n) u).mono (ℱ.le _)).measurable
    exact (Finset.measurable_fun_sum _ fun i _ => (hm _).mul measurable_const).aestronglyMeasurable
  filter_upwards [he] with ω hh
  have hh' := track_dom hc hn h hu ht hd hv hh
  obtain ⟨g,hg,hb⟩ := hh'.dom
  simp_rw [← drift_exact]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |g s|)
    (Eventually.of_forall fun n => (left_integrable _ _ _ _ _).aestronglyMeasurable)
    ?_ (hg.integrable one_le_two).abs hh'.lim
  filter_upwards [hb] with n hn'
  filter_upwards [hn'] with s hs
  simpa only [Real.norm_eq_abs] using hs.1

lemma noise_prob (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (hc : CM k) (hn : Nonzero k) (h : LocSq k)
    (hu : 0 < U) (ht : t ≤ U.toNNReal) (b : ℝ)
    (ha : ∀ n, StronglyAdapted ℱ (F n)) (hv : Nice ℱ v) (he : ∀ᵐ ω ∂μ, Tracks F v ω) :
    TendstoInMeasure μ (fun n => noiseSum t t n W (val k t (fun x => b*x) (F n))) atTop
      (localItoMod hW (General.sq_times (lagM h hu t) (lagSq h hu ht) (nc b hv)) t) := by
  have hd : Continuous (fun x : ℝ => b*x) := continuous_const.mul continuous_id
  have hF := fun n => left_ok (val_ad k t hd (ha n)) t t n
  have hf := General.sq_times (lagM h hu t) (lagSq h hu ht) (nc b hv)
  have hl := ito_limit hW hw hF hf (he.mono fun ω hω =>
    Dominated.cost hF hf (track_dom hc hn h hu ht hd hv hω))
  exact hl.congr (fun n => (noise_exact hW hw (val_ad k t hd (ha n)) t t n).symm)
    (EventuallyEq.refl _ _)

end Criterion
