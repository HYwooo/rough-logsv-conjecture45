import RoughLogSVContinuity.Criterion.CellQv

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

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

lemma short_drift (hk : LocSq k) (hr : 0 < r) (p : Model) :
    ∀ᶠ t in 𝓝 (0:ℝ≥0), ∀ (_ht : t ≤ (1:ℝ).toNNReal) (x : ℝ≥0 → ℝ),
    (∀ s < t, x s ∈ Ioo (p.σ₀-r) (p.σ₀+r)) →
    |∫ s, lag hk one_pos t s * dd p (x s) ∂timeMeasureT t| ≤ r := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := p.σ₀-r) (b := p.σ₀+r)).exists_bound_of_continuousOn
    (show Continuous (dd p) by unfold dd;fun_prop).continuousOn
  have he := (lag_zero hk).mul_const C
  rw [zero_mul] at he
  filter_upwards [he.eventually_lt_const hr] with t ht ht' x hx
  rw [← lag_l1 hk ht',← integral_mul_const] at ht
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le
    (((lagSq hk one_pos ht').integrable one_le_two).abs.mul_const C) ?_) ht.le
  filter_upwards [ae_open t] with s hs
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC (x s) (Ioo_subset_Icc_self (hx s hs.2))) (abs_nonneg _)

lemma start_eq (hk : LocSq k) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (he : RegularSV.SignedEquation p hk hB hv) :
    ∀ᵐ ω ∂μ, v 0 ω = p.σ₀ := by
  have hf := fun b => General.sq_times (lagM hk one_pos 0)
    (lagSq hk one_pos (show 0 ≤ (1:ℝ).toNNReal from zero_le)) (nc b hv)
  filter_upwards [he 1 one_pos 0 zero_le,
    localItoMod_zero_ae (hB.filtered 0) (hw 0) (hf p.β),
    localItoMod_zero_ae (hB.filtered 1) (hw 1) (hf p.ε)] with ω hh h1 h2
  rw [h1,h2] at hh
  simpa [timeMeasureT,sub_eq_zero] using hh

lemma alive (hk : LocSq k) (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hv : Nice ℱ v)
    (he : RegularSV.SignedEquation p hk hB hv) (hr : 0 < r) :
    ∃ d : ℝ≥0, 0 < d ∧ d ≤ (1:ℝ).toNNReal ∧ 1/2 ≤ μ.real (live (tau p r v) d) ∧
    ∀ t ≤ d, ∀ ht : t ≤ (1:ℝ).toNNReal, ∀ᵐ ω ∂μ, ω ∈ live (tau p r v) t →
      |localItoMod (wb p hB) (scl_sq p r hk ht hv) t ω| ≤ 1 := by
  have ht0 : ∀ᵐ ω ∂μ, 0 < tau p r v ω := by
    filter_upwards [start_eq hk hw hv he] with ω hω
    apply exitCap_pos isOpen_Ioo (hv.cont ω) one_pos
    rw [hω]; exact ⟨by linarith,by linarith⟩
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (short_drift hk hr p)
  have hh := NNReal.tendsto_coe.mpr windows
  obtain ⟨n,h1,h2,h3⟩ := ((survival (stopping _ _ hv) ht0).and
    ((windows.eventually_lt_const (by simp : 0 < (1:ℝ).toNNReal)).and
     (hh.eventually_lt_const (by simpa : ((0:ℝ≥0):ℝ) < ε)))).exists
  refine ⟨window n,by unfold window;positivity,h2.le,h1,fun t ht ht' => ?_⟩
  have hδ : dist t 0 < ε := by
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg t.coe_nonneg]
    exact (NNReal.coe_le_coe.mpr ht).trans_lt h3
  filter_upwards [rotate hk hc hn hw hv he ht',
    localItoMod_const_mul (wb p hB) (wp_cont p hw) (1/(2*r)) (raw_sq p hk ht' hv)
      (scl_sq p r hk ht' hv)] with ω hω hm hω'
  have h4 := h hδ ht' (fun s => v s ω) (fun s hs =>
    mem_of_lt_exitCap (hs.trans (show t < tau p r v ω from hω')))
  have h5 : v t ω ∈ Ioo (p.σ₀-r) (p.σ₀+r) := mem_of_lt_exitCap hω'
  erw [hm _ le_rfl]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(2*r)),one_div,
    inv_mul_le_iff₀ (by positivity : 0 < 2*r),abs_le]
  rw [abs_le] at h4
  unfold raw at *
  constructor <;> linarith only [hω,h5.1,h5.2,h4.1,h4.2]

end Criterion
