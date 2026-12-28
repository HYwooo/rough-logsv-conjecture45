import RoughLogSVContinuity.Criterion.PathLimit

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
variable {k : ℝ → ℝ} {F : ℕ → Proc Ω} {ω : Ω} {U : ℝ}

lemma lag_exact (h : LocSq k) (hu : 0 < U) (ht : t ≤ U.toNNReal) :
    ∀ᵐ s ∂timeMeasureT t, lag h hu t s = k ((t-s:ℝ≥0):ℝ) := by
  have ht' : (t:ℝ) ≤ U := (NNReal.coe_le_coe.mpr ht).trans_eq (Real.coe_toNNReal _ hu.le)
  have hh := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht'))
    (h U hu).aestronglyMeasurable.ae_eq_mk
  exact ((General.time_real t).comp (measurePreserving_sub_left_timeMeasure t)).quasiMeasurePreserving.ae
    (EventuallyEq.symm hh)

omit mΩ in
lemma Tracks.bound (h : Tracks F v ω) (hc : Continuous fun t => v t ω) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ s ≤ T, |v s ω| ≤ C) ∧ ∀ᶠ n in atTop, ∀ s ≤ T, |F n s ω| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc (a := (0:ℝ≥0)) (b := T) |>.exists_bound_of_continuousOn hc.continuousOn
  have hc' (s : ℝ≥0) (hs : s ≤ T) : |v s ω| ≤ C := by simpa using hC s ⟨zero_le,hs⟩
  refine ⟨C+1,by linarith [(abs_nonneg _).trans (hc' T le_rfl)],fun s hs => (hc' s hs).trans
    (le_add_of_nonneg_right zero_le_one),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h T) 1 one_pos] with n hn s hs
  have hh := hn s (mem_Iic.mpr hs)
  rw [Real.dist_eq,abs_lt] at hh
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hc' s hs)).1,(abs_le.mp (hc' s hs)).2])

structure Dominated (t : ℝ≥0) (F : ℕ → ℝ≥0 → ℝ) (f : ℝ≥0 → ℝ) : Prop where
  lim : ∀ᵐ s ∂timeMeasureT t, Tendsto (fun n => F n s) atTop (𝓝 (f s))
  dom : ∃ g : ℝ≥0 → ℝ, MemLp g 2 (timeMeasureT t) ∧ ∀ᶠ n in atTop, ∀ᵐ s ∂timeMeasureT t,
    |F n s| ≤ |g s| ∧ |f s| ≤ |g s|

lemma Dominated.cost (hF : ∀ n, PathwiseSquareIntegrable ℱ t (F n))
    (hf : PathwiseSquareIntegrable ℱ t f)
    (hd : Dominated t (fun n s => F n s ω) (fun s => f s ω)) :
    Tendsto (fun n => ∫ s, (F n s ω - f s ω)^2 ∂timeMeasureT t) atTop (𝓝 0) := by
  obtain ⟨g,hg,he⟩ := hd.dom
  rw [← integral_zero (μ := timeMeasureT t) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => 4 * (g s)^2)
    (Eventually.of_forall fun n => (((hF n).sub hf).integrable_sq ω).aestronglyMeasurable)
    ?_ (hg.integrable_sq.const_mul 4) ?_
  · filter_upwards [he] with n hn
    filter_upwards [hn] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := (abs_sub _ _).trans (add_le_add hs.1 hs.2)
    nlinarith [sq_abs (F n s ω - f s ω),sq_abs (g s),pow_le_pow_left₀ (abs_nonneg _) hh 2]
  filter_upwards [hd.lim] with s hs
  simpa using (hs.sub_const (f s ω)).pow 2

end Criterion
