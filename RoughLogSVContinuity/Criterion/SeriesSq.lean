import RoughLogSVContinuity.Criterion.SeriesCM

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
variable {a : ℕ → ℝ} {n : ℕ} {x : ℝ}

lemma tiny (n : ℕ) {δ : ℝ} (hd : 0 < δ) : ∃ c : ℝ, 0 < c ∧ c ≤ δ ∧ c ≤ eps n ∧
    eLpNorm (fun x => c * P (n+1) x) 2 (volume.restrict (Icc 0 ((n:ℝ)+1))) ≤ ENNReal.ofReal (eps n) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 ((n:ℝ)+1))
  let L := eLpNorm (P (n+1)) 2 ν
  have hf : L ≠ ∞ := (ps (n+1) _ (by positivity)).eLpNorm_lt_top.ne
  let c := min δ (min (eps n) (eps n / (L.toReal+1)))
  have he := ep n
  have hc : 0 < c := by unfold c;positivity
  refine ⟨c,hc,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  change eLpNorm (c • P (n+1)) 2 ν ≤ _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,abs_of_pos hc]
  change ENNReal.ofReal c * L ≤ _
  conv_lhs => rhs;rw [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul hc.le]
  apply ENNReal.ofReal_le_ofReal
  have h : c ≤ eps n / (L.toReal+1) := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [(le_div_iff₀ (by positivity : 0 < L.toReal+1)).mp h]

lemma Small.total (ha : Small a) {t : ℝ} (ht : 0 < t) :
    ∑' n, eLpNorm (term a n) 2 (volume.restrict (Icc 0 t)) ≠ ∞ := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 t)
  let f := fun n => eLpNorm (term a n) 2 ν
  have hf (n : ℕ) : f n ≠ ∞ := ((ps (n+1) t ht).const_mul (a n)).eLpNorm_lt_top.ne
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have h : Summable (fun n => (f n).toReal) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg)
      (fun n => ?_) ((summable_nat_add_iff N).mpr es)
    rw [← ENNReal.le_ofReal_iff_toReal_le (hf _) (ep _).le]
    refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (Icc_subset_Icc_right ?_)))
      (ha.sq (n+N))
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh := ENNReal.ofReal_tsum_of_nonneg (f := fun n => (f n).toReal)
    (fun _ => ENNReal.toReal_nonneg) h
  simp only [ENNReal.ofReal_toReal (hf _)] at hh
  change ∑' n, f n ≠ ∞
  rw [← hh]
  exact ENNReal.ofReal_ne_top

theorem Small.loc (ha : Small a) : LocSq (mixK a) := by
  intro t ht
  let ν := (volume : Measure ℝ).restrict (Icc 0 t)
  let f := fun n => ∑ i ∈ Finset.range n, term a i
  let g := fun x => ∑' n, term a n x
  have hm (n : ℕ) : AEStronglyMeasurable (f n) ν := by
    have h : Measurable (f n) := by
      unfold f term P
      fun_prop
    exact h.aestronglyMeasurable
  have he : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae
      (compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0:ℝ)))] with x hx hn
    simp only [f,Finset.sum_apply]
    exact (ha.sum (show 0 < x from lt_of_le_of_ne hx.1 (Ne.symm hn))).hasSum.tendsto_sum_nat
  have hg := aestronglyMeasurable_of_tendsto_ae _ hm he
  have hg' : MemLp g 2 ν := by
    refine lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hg he)
      (lt_of_le_of_lt ?_ (ha.total ht).lt_top)
    refine liminf_le_of_le (h := fun b hb => ?_)
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans ((eLpNorm_sum_le one_le_two).trans (sum_le_tsum _))
  exact (memLp_const (1:ℝ)).add hg'

end Criterion
