import RoughLogSVContinuity.Entropy.EntropyResults

/-!
# Weighted integrability of completely monotone kernels

We compare the time and spectral formulations of the kernel condition in
Y. Hamaguchi, arXiv:2310.16030, Assumption 1. We use only that condition.
The solution concept and the coefficients here are those of Equation (1).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Kernels

noncomputable section
namespace Entropy

/-- Hamaguchi's kernel integrability condition, in the time domain. -/
def Weighted (k : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t => k t / Real.sqrt t) (Ioc (0 : ℝ) 1)

/-- The least allowed spectral weight, with value one also at zero. -/
def spectralWeight (x : ℝ) := (Real.sqrt (max 1 x))⁻¹

theorem spectralWeight_antitone : Antitone spectralWeight := by
  intro x y h
  unfold spectralWeight
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (max_le_max_left 1 h))

variable {μ : Measure ℝ} {x t : ℝ}

private def weightedExp (x t : ℝ) := (Real.sqrt t)⁻¹ * expK (1+x) t

private lemma time_integral (hx : 0 ≤ x) :
    (∫ t in Ioi 0, weightedExp x t) = halfTest x * Real.Gamma (1/2) := by
  have hp : 0 < 1+x := by linarith
  have e : (∫ t in Ioi 0, weightedExp x t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((1/2 : ℝ)-1) * Real.exp (-((1+x)*t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [weightedExp, expK, neg_mul, show (1/2 : ℝ)-1 = -(1/2:ℝ) by norm_num,
      Real.rpow_neg (le_of_lt (show 0 < t from ht)), Real.sqrt_eq_rpow]
  rw [e, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 1/2) hp,
    halfTest, one_div, Real.inv_rpow hp.le, Real.rpow_neg hp.le]

private lemma time_int (hx : 0 ≤ x) : IntegrableOn (weightedExp x) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [time_integral hx, halfTest]
  exact (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.Gamma_pos_of_pos (by norm_num))).ne'

private lemma spatial_integral (μ : Measure ℝ) (t : ℝ) :
    (∫ x, weightedExp x t ∂μ) = Real.exp (-t) * (mix μ t / Real.sqrt t) := by
  have he : (fun x => weightedExp x t) =
      fun x => Real.exp (-t) / Real.sqrt t * expK x t := by
    funext x
    rw [weightedExp, expK, expK, show -(1+x)*t = -t + -x*t by ring, Real.exp_add]
    ring
  rw [he, integral_const_mul, mix]
  ring

private lemma damped_iff (h : Rates μ) :
    IntegrableOn (fun t => Real.exp (-t) * (mix μ t / Real.sqrt t)) (Ioi 0) ↔
      Integrable halfTest μ := by
  let := h.localFinite
  have hm : Measurable (Function.uncurry weightedExp) := by
    unfold Function.uncurry weightedExp expK
    fun_prop
  have hn (x t : ℝ) : ‖weightedExp x t‖ = weightedExp x t :=
    Real.norm_of_nonneg (mul_nonneg (by positivity) (expK_pos _ _).le)
  have hs : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Integrable (fun x => weightedExp x t) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hi := (h.int t ht).const_mul (Real.exp (-t) / Real.sqrt t)
    apply hi.congr
    filter_upwards with x
    rw [weightedExp, expK, expK, show -(1+x)*t = -t + -x*t by ring, Real.exp_add]
    ring
  have ht : ∀ᵐ x ∂μ, Integrable (weightedExp x) (volume.restrict (Ioi 0)) :=
    h.supp.mono fun _ hx => time_int hx
  have he := (integrable_prod_iff' (μ := μ) (ν := volume.restrict (Ioi 0))
    hm.aestronglyMeasurable).symm.trans (integrable_prod_iff hm.aestronglyMeasurable)
  simp only [Function.uncurry, hn, spatial_integral, hs, ht, true_and] at he
  have he' : (fun x => ∫ t in Ioi 0, weightedExp x t) =ᵐ[μ]
      fun x => halfTest x * Real.Gamma (1/2) := h.supp.mono fun _ hx => time_integral hx
  refine he.trans ((integrable_congr he').trans ?_)
  constructor
  · intro hi
    have hp : 0 < Real.Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
    simpa only [mul_div_cancel_right₀ _ hp.ne'] using hi.div_const (Real.Gamma (1/2))
  · exact fun hi => hi.mul_const _

/-- Evaluate the damped time integral by exchanging the order of integration.
Damping does not affect integrability at zero. -/
theorem weighted_iff_halfTest (h : Rates μ) :
    Weighted (mix μ) ↔ Integrable halfTest μ := by
  rw [← damped_iff h]
  constructor
  · intro hw
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
    apply IntegrableOn.union
    · refine hw.integrable.bdd_mul (c := 1) (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
    have hm : AEStronglyMeasurable (mix μ) (volume.restrict (Ioi 1)) :=
      ContinuousOn.aestronglyMeasurable (fun t ht =>
        (h.cm _ (zero_lt_one.trans ht)).1.continuousAt.continuousWithinAt) measurableSet_Ioi
    have hb : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), ‖mix μ t‖ ≤ mix μ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ht
      rw [Real.norm_of_nonneg (show 0 ≤ mix μ t from integral_nonneg fun x => (expK_pos x t).le)]
      exact integral_mono_ae (h.int t (zero_lt_one.trans ht1)) (h.int 1 zero_lt_one)
        (h.supp.mono fun x hx => expK_anti hx ht1.le)
    have hi := (time_int (le_refl (0:ℝ))).mono_set (Ioi_subset_Ioi zero_le_one)
    apply (hi.integrable.bdd_mul hm hb).congr
    filter_upwards with t
    simp only [weightedExp, expK, add_zero, neg_one_mul]
    ring
  · intro hi
    have hf := (hi.mono_set (Ioc_subset_Ioi_self (a := (1:ℝ)))).integrable
    have hb : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ‖Real.exp t‖ ≤ Real.exp 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ht.2
    apply (hf.bdd_mul (f := Real.exp) (by fun_prop) hb).congr
    filter_upwards with t
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel,Real.exp_zero,one_mul]

private lemma compare_weights (hx : 0 ≤ x) :
    halfTest x ≤ spectralWeight x ∧ spectralWeight x ≤ 2 * halfTest x := by
  rw [halfTest, Real.rpow_neg (by positivity : 0 ≤ 1+x), ← Real.sqrt_eq_rpow, spectralWeight]
  have h₁ : 0 < Real.sqrt (max 1 x) := by positivity
  have h₂ : 0 < Real.sqrt (1+x) := by positivity
  constructor
  · exact inv_anti₀ h₁ (Real.sqrt_le_sqrt (max_le (by linarith) (by linarith)))
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ h₁ h₂, one_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [le_max_left (1:ℝ) x,le_max_right (1:ℝ) x]

theorem weighted_iff_spectral (h : Rates μ) :
    Weighted (mix μ) ↔ Integrable spectralWeight μ := by
  rw [weighted_iff_halfTest h]
  constructor
  · intro hi
    apply (hi.const_mul 2).mono' spectralWeight_antitone.measurable.aestronglyMeasurable
    filter_upwards [h.supp] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ spectralWeight x by unfold spectralWeight; positivity)]
    exact (compare_weights hx).2
  · intro hi
    apply hi.mono' (by apply Measurable.aestronglyMeasurable; unfold halfTest; fun_prop)
    filter_upwards [h.supp] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ halfTest x by unfold halfTest; positivity)]
    exact (compare_weights hx).1

lemma spectralWeight_zero : spectralWeight 0 = 1 := by simp [spectralWeight]

lemma spectralWeight_pos_arg (hx : 0 < x) :
    spectralWeight x = min 1 (x ^ (-(1/2 : ℝ))) := by
  rw [spectralWeight, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rcases le_total x 1 with he|he
  · rw [max_eq_left he, Real.sqrt_one, inv_one, min_eq_left]
    exact one_le_inv₀ (by positivity) |>.mpr (Real.sqrt_le_one.mpr he)
  · rw [max_eq_right he, min_eq_right]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr he)

/-- The measure condition in Hamaguchi, Assumption 1, for a measure supported
on the nonnegative axis. The weight is extended by one to negative arguments. -/
def SpectralCondition (μ : Measure ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Antitone r ∧ Measurable r ∧
    (∀ x, 0 ≤ x → spectralWeight x ≤ r x ∧ r x ≤ 1) ∧ Integrable r μ

theorem weighted_iff_condition (h : Rates μ) :
    Weighted (mix μ) ↔ SpectralCondition μ := by
  rw [weighted_iff_spectral h]
  constructor
  · exact fun hi => ⟨spectralWeight, spectralWeight_antitone,
      spectralWeight_antitone.measurable, fun x hx => ⟨le_rfl,
        (spectralWeight_antitone hx).trans_eq spectralWeight_zero⟩, hi⟩
  · rintro ⟨r, -, -, hr, hi⟩
    apply hi.mono' spectralWeight_antitone.measurable.aestronglyMeasurable
    filter_upwards [h.supp] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ spectralWeight x by unfold spectralWeight; positivity)]
    exact (hr x hx).1

theorem weighted_representation {k : ℝ → ℝ} (hc : CM k) (hn : Nonzero k) :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ IsLocallyFiniteMeasure μ ∧ Rates μ ∧
      (∀ t, 0 < t → k t = mix μ t) ∧ (Weighted k ↔ SpectralCondition μ) := by
  obtain ⟨μ,hne,hl,hr,he⟩ := eq39 hc hn
  refine ⟨μ,hne,hl,hr,he,?_⟩
  rw [← weighted_iff_condition hr]
  apply integrableOn_congr_fun _ measurableSet_Ioc
  intro t ht
  dsimp only
  rw [he _ ht.1]

theorem Example.weighted : Weighted Example.rough := by
  apply (weighted_iff_halfTest Example.rates).mpr
  apply integrable_sum_measure
  · intro i
    rw [Example.atom,integrable_smul_measure (ENNReal.ofReal_pos.mpr
      (Example.mass_pos i)).ne' ENNReal.ofReal_ne_top]
    exact integrable_dirac (by finiteness)
  simp_rw [Example.atom_half]
  refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun i => (Example.bpos i).le)
    (fun i => ?_) (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  exact div_le_self (by positivity) (by simp)

variable {a b : ℝ} {k : ℝ → ℝ}

private lemma inv_sqrt_L2 (ha : 0 < a) :
    MemLp (fun s : ℝ => (Real.sqrt s)⁻¹) 2 (volume.restrict (Ioc a b)) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi : ContinuousOn (fun s : ℝ => s⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ fun s hs => (ha.trans_le hs.1).ne'
  apply (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
  intro s hs
  dsimp only
  rw [inv_pow, Real.sq_sqrt (ha.trans hs.1).le]

private lemma away_zero (hk : LocSq k) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => k t / Real.sqrt t) (Ioc a b) := by
  have hl := (hk b hb).mono_measure (Measure.restrict_mono_set volume
    (show Ioc a b ⊆ Icc 0 b from fun s hs => ⟨(ha.trans hs.1).le,hs.2⟩))
  simpa only [IntegrableOn, div_eq_mul_inv, Pi.mul_def] using
    hl.integrable_mul (inv_sqrt_L2 ha)

private lemma weight_shell_le (hk : LocSq k) (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in Ioc a b, ‖k s / Real.sqrt s‖) ≤
      depth k b * Real.sqrt (Real.log (b/a)) := by
  have hb := ha.trans_le hab
  have hl := (hk b hb).mono_measure (Measure.restrict_mono_set volume
    (show Ioc a b ⊆ Icc 0 b from fun s hs => ⟨(ha.trans hs.1).le,hs.2⟩))
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun s => ‖k s‖) (g := fun s : ℝ => (Real.sqrt s)⁻¹)
    (μ := volume.restrict (Ioc a b))
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => by dsimp; positivity)
    (by norm_num; exact hl.norm) (by norm_num; exact inv_sqrt_L2 ha)
  have he : (∫ s in Ioc a b, ((Real.sqrt s)⁻¹)^2) = Real.log (b/a) := by
    rw [← integral_inv (a := a) (b := b) (by
      rw [uIcc_of_le hab]; exact fun hz => (not_le_of_gt ha) hz.1),
      intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    dsimp only
    rw [inv_pow,Real.sq_sqrt (ha.trans hs.1).le]
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,he] at hc
  have hh (s : ℝ) : ‖k s / Real.sqrt s‖ = |k s| * (Real.sqrt s)⁻¹ := by
    rw [norm_div,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs,div_eq_mul_inv]
  simp_rw [hh]
  unfold depth
  refine hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  apply setIntegral_mono_set
  · exact (hk b hb).integrable_sq.mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
  · exact ae_of_all _ fun s => sq_nonneg _
  · exact ae_of_all _ (fun s hs => ⟨ha.trans hs.1, hs.2⟩)

private lemma shell_log (n : ℕ) :
    Real.sqrt (Real.log ((rad n:ℝ) / (rad (n+1):ℝ))) ≤
      Real.sqrt (128 * Real.log 2) * (2:ℝ)^n := by
  have h : (rad n:ℝ)/(rad (n+1):ℝ) ≤ Example.speed (n+1) := by
    rw [Example.rco (n+1),div_inv_eq_mul]
    exact mul_le_of_le_one_left (Example.speed_pos _).le (by exact_mod_cast rle n)
  have hp : 0 < (rad n:ℝ) / (rad (n+1):ℝ) :=
    div_pos (NNReal.coe_pos.mpr (rp _)) (NNReal.coe_pos.mpr (rp _))
  refine (Real.sqrt_le_sqrt (Real.log_le_log hp h)).trans_eq ?_
  rw [Example.log_speed, Real.sqrt_mul (mul_nonneg (by norm_num)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))), Real.sqrt_sq (pp _).le]
  rfl

/-- The integral test implies weighted integrability even without complete
monotonicity. Cauchy–Schwarz converts each shell into its entropy cost. -/
theorem integral_implies_weighted (hi : IntegralTest k) : Weighted k := by
  let J (n : ℕ) := Ioc (rad (n+1):ℝ) (rad n:ℝ)
  have hj (n : ℕ) : IntegrableOn (fun t => k t / Real.sqrt t) (J n) :=
    away_zero hi.1 (NNReal.coe_pos.mpr (rp _)) (NNReal.coe_pos.mpr (rp _))
  have hs := (integral_iff.mp hi).2.mul_left (Real.sqrt (128 * Real.log 2))
  have hu : Ioc (0:ℝ) (rad 0:ℝ) ⊆ ⋃ n, J n := by
    intro t ht
    have h : ∃ n, (rad n:ℝ) < t :=
      ((NNReal.tendsto_coe.mpr rlim).eventually_lt_const ht.1).exists
    have h0 : 0 < Nat.find h := Nat.pos_of_ne_zero fun e =>
      ht.2.not_gt (by simpa only [e] using Nat.find_spec h)
    refine mem_iUnion.mpr ⟨Nat.find h-1, ?_, le_of_not_gt (Nat.find_min h (by omega))⟩
    rw [Nat.sub_add_cancel h0]
    exact Nat.find_spec h
  have hsmall : IntegrableOn (fun t => k t / Real.sqrt t) (Ioc (0:ℝ) (rad 0:ℝ)) := by
    refine (integrableOn_iUnion_of_summable_integral_norm hj
      (Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) hs)).mono_set hu
    refine (weight_shell_le hi.1 (NNReal.coe_pos.mpr (rp (n+1)))
      (show (rad (n+1):ℝ) ≤ (rad n:ℝ) by exact_mod_cast ranti (Nat.le_succ n))).trans ?_
    apply (mul_le_mul_of_nonneg_left (shell_log n) (show 0 ≤ depth k (rad n) from
      Real.sqrt_nonneg _)).trans_eq
    unfold depth
    rw [radius_real]
    ring
  have hlarge := away_zero hi.1 (NNReal.coe_pos.mpr (rp 0)) zero_lt_one
  refine (hsmall.union hlarge).mono_set ?_
  intro t ht
  rcases le_or_gt t (rad 0:ℝ) with h|h
  · exact Or.inl ⟨ht.1,h⟩
  · exact Or.inr ⟨h,ht.2⟩

/-- Weighted kernel integrability plus the logarithmic limit still does
not imply the integral test. -/
theorem weighted_gap :
    CM Example.rough ∧ Nonzero Example.rough ∧ LocSq Example.rough ∧
    Weighted Example.rough ∧ SpectralCondition Example.spectrum ∧
    Criterion.LogReal Example.rough ∧ ¬ IntegralTest Example.rough :=
  ⟨gap.1, gap.2.1, gap.2.2.1, Example.weighted,
    (weighted_iff_condition Example.rates).mp Example.weighted, gap.2.2.2⟩

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.FilteredIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open Criterion ClassicalSV

theorem weighted_counterexample {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    (p : Model) (hB : IsBrownianFamily B ℱ P)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ P ≤ ℱ 0) :
    ∃ k, CM k ∧ Nonzero k ∧ Weighted k ∧ LogReal k ∧
      ∃ hk : LocSq k, ¬ HasVol p hk hB :=
  ⟨Example.rough, gap.1, gap.2.1, Example.weighted, Example.logarithmic, gap.2.2.1,
    Example.impossible p hB hw h0⟩

/-- In the completely monotone class the weighted condition already implies
local square integrability, without any extra regularity at the origin. -/
theorem weighted_locSq {k : ℝ → ℝ} (hc : CM k) (hn : Nonzero k)
    (hw : Weighted k) : LocSq k := by
  obtain ⟨μ,_,_,hr,he,heq⟩ := weighted_representation hc hn
  have h := (weighted_iff_halfTest hr).mp ((weighted_iff_condition hr).mpr (heq.mp hw))
  have hl := hr.eq40.mpr (energy_sufficient hr.supp h)
  intro t ht
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hm := (hl t ht).mono_measure (Measure.restrict_mono_set volume Ioc_subset_Icc_self)
  exact hm.ae_eq (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (he s hs.1).symm)

end Entropy
