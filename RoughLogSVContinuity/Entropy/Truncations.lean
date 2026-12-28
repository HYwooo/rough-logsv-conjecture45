import RoughLogSVContinuity.Entropy.Weighted

/-!
# Limits of kernels and finite exponential truncations

Fatou's lemma gives a boundedness criterion under dominated approximation.
Finite truncations of the separating kernel show why a uniform bound matters.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Kernels Criterion RegularSV
open MathFinLib.FilteredIto MathFinLib.ItoLocalMartingale
open scoped NNReal ENNReal

noncomputable section
namespace Entropy

private lemma depth_eq_norm {k : ℝ → ℝ} {T : ℝ}
    (h : MemLp k 2 (volume.restrict (Ioc 0 T))) :
    depth k T = ‖h.toLp k‖ := by
  rw [norm_eq_sqrt_real_inner, L2.inner_def, depth]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht, Real.inner_apply, sq]

/-- Convergence in L² on every finite interval gives convergence of
the entropy integrand for each scale. -/
theorem curve_of_L2 {k : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hk : LocSq k)
    (hf : ∀ n, LocSq (f n))
    (hl : ∀ T : ℝ, 0 < T →
      Tendsto (fun n => ∫ t in Ioc 0 T, (k t - f n t)^2) atTop (𝓝 0))
    (x : ℝ) : Tendsto (fun n => curve (f n) x) atTop (𝓝 (curve k x)) := by
  let T := Real.exp (-(x^2))
  have hT : 0 < T := Real.exp_pos _
  have h := (hk T hT).mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
  have g (n : ℕ) := (hf n T hT).mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
  have hv : Tendsto (fun n => (g n).toLp (f n)) atTop (𝓝 (h.toLp k)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := (hl T hT).sqrt
    rw [Real.sqrt_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub]
    exact depth_eq_norm (h.sub (g n))
  rw [curve, depth_eq_norm h]
  exact hv.norm.congr (fun n => (depth_eq_norm (g n)).symm)

/-- If a locally square-integrable limit fails the test, the entropy integrals
tend to infinity for every sequence that passes the test and converges in local L². -/
theorem divergence_of_L2 {k : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hk : LocSq k)
    (hbad : ¬ IntegralTest k) (hi : ∀ n, IntegralTest (f n))
    (hl : ∀ T : ℝ, 0 < T →
      Tendsto (fun n => ∫ t in Ioc 0 T, (k t - f n t)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ioi (1:ℝ), curve (f n) x) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  by_contra h
  have hf : ∃ᶠ n in atTop, (∫ x in Ioi (1:ℝ), curve (f n) x) < c := by
    simpa only [Filter.Frequently, not_lt] using h
  have he (n : ℕ) : (∫⁻ x in Ioi (1:ℝ), ‖curve (f n) x‖ₑ) =
      ENNReal.ofReal (∫ x in Ioi (1:ℝ), curve (f n) x) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n).2]
    simp_rw [show ∀ x, ‖curve (f n) x‖ = curve (f n) x from
      fun x => Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply hbad
  have hcv := curve_of_L2 hk (fun n => (hi n).1) hl
  refine ⟨hk, integrable_of_tendsto (G := fun n => curve (f n))
    (ae_of_all _ hcv) (fun n => (hi n).2.aestronglyMeasurable) ?_⟩
  refine ne_of_lt (lt_of_le_of_lt (liminf_le_of_frequently_le' ?_)
    (ENNReal.ofReal_lt_top (r := c)))
  exact hf.mono fun n hn => by rw [he]; exact ENNReal.ofReal_le_ofReal hn.le

/-- For approximants dominated by the target, bounded entropy integrals
are necessary and sufficient. No monotonicity in the index is needed. -/
theorem integral_iff_bounded_of_L2 {k : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hk : LocSq k)
    (hi : ∀ n, IntegralTest (f n))
    (hl : ∀ T : ℝ, 0 < T →
      Tendsto (fun n => ∫ t in Ioc 0 T, (k t - f n t)^2) atTop (𝓝 0))
    (hdom : ∀ n t, 0 < t → |f n t| ≤ |k t|) :
    IntegralTest k ↔ ∃ C : ℝ, ∀ n, (∫ x in Ioi (1:ℝ), curve (f n) x) ≤ C := by
  constructor
  · intro hh
    refine ⟨∫ x in Ioi (1:ℝ), curve k x, fun n =>
      setIntegral_mono_on (hi n).2 hh.2 measurableSet_Ioi ?_⟩
    intro x _
    have he := Real.exp_pos (-(x^2))
    refine Real.sqrt_le_sqrt (setIntegral_mono_on
      (((hi n).1 _ he).integrable_sq.mono_measure
        (Measure.restrict_mono_set _ Ioc_subset_Icc_self))
      ((hk _ he).integrable_sq.mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self))
      measurableSet_Ioc ?_)
    exact fun t ht => sq_le_sq.mpr (hdom n t ht.1)
  · rintro ⟨C,hC⟩
    by_contra hbad
    obtain ⟨n,hn⟩ := ((divergence_of_L2 hk hbad hi hl).eventually (eventually_gt_atTop C)).exists
    exact (hC n).not_gt hn

theorem equation_one_iff_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} {S₀ : ℝ} {k : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hc : CM k) (hn : Nonzero k) (hk : LocSq k) (hi : ∀ n, IntegralTest (f n))
    (hl : ∀ T : ℝ, 0 < T →
      Tendsto (fun n => ∫ t in Ioc 0 T, (k t - f n t)^2) atTop (𝓝 0))
    (hdom : ∀ n t, 0 < t → |f n t| ≤ |k t|)
    (p : Model) (hB : IsBrownianFamily B ℱ P)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ P ≤ ℱ 0) (hs : 0 < S₀) :
    WellPosed k p hB S₀ ↔ ∃ C : ℝ, ∀ n, (∫ x in Ioi (1:ℝ), curve (f n) x) ≤ C :=
  (equation_one_iff_integral hc hn p hB hw hz h0 hs).trans
    (integral_iff_bounded_of_L2 hk hi hl hdom)

namespace Example

/-- The first n+1 atoms of the separating kernel. -/
def truncation (n : ℕ) (t : ℝ) := ∑ i ∈ Finset.range (n+1), term i t

lemma truncation_admissible (n : ℕ) :
    CM (truncation n) ∧ Nonzero (truncation n) ∧ LocSq (truncation n) := by
  have he : truncation n =
      fun t => ∑ i : Fin (n+1), mass i * expK (speed i) t := by
    funext t
    exact (Fin.sum_univ_eq_sum_range (fun i => term i t) (n+1)).symm
  rw [he]
  exact finite_mix (Nat.succ_pos n) (fun i => mass i) (fun i => speed i)
    (fun i => mass_pos i) (fun i => (speed_pos i).le)

lemma truncation_bounded (n : ℕ) : NearZero (truncation n) (1/2) := by
  refine ⟨(∑ i ∈ Finset.range (n+1), mass i).toNNReal, fun t ht _ => ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (mass_pos i).le <|
    (expK_anti (speed_pos i).le ht.le).trans (by simp [expK])

lemma truncation_bounds (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ truncation n t ∧ truncation n t ≤ rough t := by
  have hs := term_sum ht
  exact ⟨Finset.sum_nonneg fun i _ => (term_pos i t).le,
    (hs.summable.sum_le_tsum _ (fun i _ => (term_pos i t).le)).trans_eq hs.tsum_eq⟩

lemma truncation_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => truncation n t) atTop (𝓝 (rough t)) :=
  (term_sum ht).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma error_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ rough t - truncation n t ∧ rough t - truncation n t ≤ rough t :=
  ⟨sub_nonneg.mpr (truncation_bounds n ht).2,
    sub_le_self _ (truncation_bounds n ht).1⟩

private lemma kernel_meas {T : ℝ} (hT : 0 < T) :
    AEStronglyMeasurable rough (volume.restrict (Ioc 0 T)) :=
  ((admissible.1 T hT).mono_measure (Measure.restrict_mono_set _
    Ioc_subset_Icc_self)).aestronglyMeasurable

theorem truncation_L2 {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫ t in Ioc 0 T, (rough t - truncation n t)^2) atTop (𝓝 0) := by
  have hi := (admissible.1 T hT).integrable_sq.mono_measure
    (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
  have h := kernel_meas hT
  nth_rw 2 [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc 0 T))]
  refine tendsto_integral_of_dominated_convergence (G := ℝ) (fun t => rough t ^ 2)
    (fun n => ?_) hi (fun n => ?_) ?_
  · unfold truncation term expK
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (error_nonneg n ht.1).1 (error_nonneg n ht.1).2 _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa using ((tendsto_const_nhds (x := rough t)).sub (truncation_limit ht.1)).pow 2

theorem truncation_weighted :
    Tendsto (fun n => ∫ t in Ioc (0:ℝ) 1, |rough t - truncation n t| / Real.sqrt t)
      atTop (𝓝 0) := by
  have h := kernel_meas zero_lt_one
  nth_rw 2 [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc (0:ℝ) 1))]
  refine tendsto_integral_of_dominated_convergence (G := ℝ) (fun t => rough t / Real.sqrt t)
    (fun n => ?_) weighted (fun n => ?_) ?_
  · have ht : Measurable (truncation n) := by unfold truncation term expK; fun_prop
    exact ((h.aemeasurable.sub ht.aemeasurable).abs.div
      Real.continuous_sqrt.measurable.aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by positivity),abs_of_nonneg (error_nonneg n ht.1).1]
    exact div_le_div_of_nonneg_right (error_nonneg n ht.1).2 (Real.sqrt_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa using ((tendsto_const_nhds (x := rough t)).sub
      (truncation_limit ht.1)).abs.div_const (Real.sqrt t)

theorem truncation_log_uniform {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ,
      (∫ t in Ioc 0 h, (truncation n t)^2) * Real.log (1/h) < δ := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), logarithmic.eventually (gt_mem_nhds hd)]
    with h hpos hlt hδ n
  have hh : 0 < h := hpos
  have hl : 0 ≤ Real.log (1/h) := Real.log_nonneg ((one_le_div hh).mpr hlt.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hl) hδ
  refine setIntegral_mono_on
    (((truncation_admissible n).2.2 h hh).integrable_sq.mono_measure
      (Measure.restrict_mono_set _ Ioc_subset_Icc_self))
    ((admissible.1 h hh).integrable_sq.mono_measure
      (Measure.restrict_mono_set _ Ioc_subset_Icc_self)) measurableSet_Ioc ?_
  exact fun t ht => pow_le_pow_left₀ (truncation_bounds n ht.1).1 (truncation_bounds n ht.1).2 _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {S₀ : ℝ}

theorem truncation_solution (p : Model) (hB : IsBrownianFamily B ℱ P)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ P ≤ ℱ 0) (hs : 0 < S₀) (n : ℕ) :
    WellPosed (truncation n) p hB S₀ := by
  obtain ⟨hc,hn,h⟩ := truncation_admissible n
  exact from_power p h hc hn (by norm_num : (0:ℝ) < 1/2) le_rfl
    (truncation_bounded n) hB hw hz h0 hs

theorem truncation_integralTest (n : ℕ) : IntegralTest (truncation n) := by
  obtain ⟨Ω,m,Q,hQ,F,W,hW,hw,hz,h0,_⟩ := Entropy.realized
  obtain ⟨hc,hn,_⟩ := truncation_admissible n
  exact (equation_one_iff_integral hc hn Barrier.params hW hw hz h0 one_pos).mp
    (truncation_solution Barrier.params hW hw hz h0 one_pos n)

/-- Both errors vanish and the logarithmic test holds uniformly. Each finite
mixture is well posed, but the limiting equation has no continuous volatility. -/
theorem truncation_failure (p : Model) (hB : IsBrownianFamily B ℱ P)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ P ≤ ℱ 0) (hs : 0 < S₀) :
    (∀ n, WellPosed (truncation n) p hB S₀) ∧
    (∀ T : ℝ, 0 < T →
      Tendsto (fun n => ∫ t in Ioc 0 T, (rough t - truncation n t)^2) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫ t in Ioc (0:ℝ) 1, |rough t - truncation n t| / Real.sqrt t)
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ,
      (∫ t in Ioc 0 h, (truncation n t)^2) * Real.log (1/h) < δ) ∧
    Tendsto (fun n => ∫ x in Ioi (1:ℝ), curve (truncation n) x) atTop atTop ∧
    ¬ HasVol p admissible.1 hB :=
  ⟨truncation_solution p hB hw hz h0 hs, fun _ => truncation_L2, truncation_weighted,
    fun _ => truncation_log_uniform, divergence_of_L2 admissible.1 gap.2.2.2.2
      truncation_integralTest (fun _ => truncation_L2), impossible p hB hw h0⟩

end Example
end Entropy
