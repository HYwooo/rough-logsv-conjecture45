import RoughLogSVContinuity.Criterion.TableV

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

omit mΩ in
lemma fits_of_coherent {ω : Ω} {A : ArrayV Ω} (h : Coherent A ω) : Fits (readV A) ω := by
  let f := fun t n => readV A n t ω
  have hc (t : ℝ≥0) : CauchySeq (f t) := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N,δ,hd,hh⟩ := h t ε hε
    exact ⟨N,fun m hm n hn => hh m hm n hn t le_rfl t le_rfl (by simpa using hd)⟩
  choose x hx using fun t => cauchySeq_tendsto_of_complete (hc t)
  refine ⟨x,continuous_iff_continuousAt.mpr (fun t => ?_),fun T => ?_⟩
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N,δ,hd,hh⟩ := h (t+1) (ε/2) (half_pos hε)
    refine ⟨min 1 δ,by positivity,fun s hs => ?_⟩
    have hs' := hs.trans_le (min_le_left _ _)
    rw [NNReal.dist_eq,abs_lt] at hs'
    have hb : s ≤ t+1 := by
      rw [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_one]
      linarith
    refine lt_of_le_of_lt (le_of_tendsto ((hx s).dist (hx t)) ?_) (half_lt_self hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hh n hn n hn s hb t le_self_add (hs.trans_le (min_le_right _ _))).le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,δ,hd,hh⟩ := h T (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  refine lt_of_le_of_lt (le_of_tendsto ((hx t).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hh m hm n hn t ht t ht (by simpa using hd)).le

lemma Tracks.moving {F : ℕ → Proc Ω} {ω : Ω} (h : Tracks F v ω)
    (hv : Nice ℱ v) {r : ℕ → ℝ≥0} (hr : ∀ n, r n ≤ t)
    (he : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun n => F n (r n) ω) atTop (𝓝 (v s ω)) := by
  have hh := ((hv.cont ω).continuousAt (x := s)).tendsto.comp he
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h t) _ (half_pos hε),
    Metric.tendsto_nhds.mp hh _ (half_pos hε)] with n hn h'
  refine lt_of_le_of_lt (dist_triangle _ (v (r n) ω) _) ?_
  rw [dist_comm (F n (r n) ω)]
  change dist (v (r n) ω) (v s ω) < ε/2 at h'
  linarith [hn _ (hr n)]

end Criterion
