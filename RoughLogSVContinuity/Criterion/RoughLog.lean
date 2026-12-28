import RoughLogSVContinuity.Criterion.Necessary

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

lemma bump (n : ℕ) : 0 < node n 1 ∧ node n 1 ≤ window n := by
  constructor
  · rw [← NNReal.coe_pos,node_val,Nat.cast_one]
    exact one_div_pos.mpr (speed_pos _)
  · exact (node_mono _ (by unfold blocks;omega : 1 ≤ blocks n)).trans_eq (last_node n)

lemma bump_energy (n : ℕ) (ht : node n 1 ≤ 1) : (Barrier.b n)^2 ≤ E rough (node n 1) := by
  have hI := ((ksq admissible.1).mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Ioc_right ht))).integrable_sq
  have h := speed_pos n
  have he : (Barrier.b n)^2 = ∫ _ in Ioc 0 (node n 1), (Barrier.b n)^2 * speed n ∂timeMeasure := by
    rw [setIntegral_const,measureReal_def,timeMeasure_Ioc,NNReal.coe_zero,sub_zero,
      ENNReal.toReal_ofReal (node n 1).coe_nonneg,smul_eq_mul,node_val,Nat.cast_one]
    field_simp
  rw [he]
  refine integral_mono_ae (integrable_const (μ := timeMeasureT (node n 1)) _) hI ?_
  filter_upwards [ae_open (node n 1)] with s hs
  have hs' : speed n * (s:ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2.le) h.le).trans ?_
    rw [node_val,Nat.cast_one,mul_one_div,div_self h.ne']
  have hb := bpos n
  have hl := pow_le_pow_left₀ (by positivity) (lower n (NNReal.coe_pos.mpr hs.1) hs') 2
  rw [mul_pow,Real.sq_sqrt h.le] at hl
  nlinarith [mul_nonneg (sq_nonneg (Barrier.b n)) h.le]

lemma spike (n : ℕ) : (tiltSize n)^2 * n ≤ Real.log (speed n) := by
  have hb : 1 ≤ (blocks n:ℝ) := by exact_mod_cast (by unfold blocks;omega : 1 ≤ blocks n)
  have h : 64 * penalty n ≤ (blocks n:ℝ) := by
    unfold blocks
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil (64 * penalty n)]
  rw [Real.le_log_iff_exp_le (speed_pos n)]
  change penalty n ≤ _
  have hp : 0 < penalty n := Real.exp_pos _
  unfold speed
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem rough_log_fails : ¬ LogEnergy rough := by
  intro hl
  have ht : Tendsto (fun n => node n 1) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds windows (fun _ => zero_le) (fun n => (bump n).2),
      Eventually.of_forall fun n => (bump n).1⟩
  obtain ⟨n,hn,h1,h2⟩ := (eventually_ge_atTop 1 |>.and
    ((windows.eventually_lt_const one_pos).and ((hl.comp ht).eventually_lt_const one_pos))).exists
  change E rough (node n 1) * Real.log (1/(node n 1:ℝ)) < 1 at h2
  rw [node_val,Nat.cast_one,one_div_one_div] at h2
  have he := bump_energy n ((bump n).2.trans h1.le)
  have h3 := spike n
  have h4 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : 4 ≤ tiltSize n * (Barrier.b n)^2 := by
    rw [tiltSize,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ (bpos n).ne')]
    nlinarith [sq_nonneg (Barrier.b n)]
  have h5 : 1 ≤ tiltSize n := by unfold tiltSize; exact le_trans (by norm_num) (le_add_of_nonneg_right (by positivity))
  apply h2.not_ge
  refine le_trans ?_ (mul_le_mul he h3 (by positivity) (energy_pos _ _))
  rw [← mul_assoc,mul_comm ((Barrier.b n)^2),sq (tiltSize n),mul_assoc (tiltSize n)]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h5 (by linarith)) h4

/-- This now rules out all permitted parameter choices on every such basis. -/
theorem no_rough (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (p : Model) : ¬ HasVol p admissible.1 hB :=
  fun he => rough_log_fails (log_necessary admissible.2.1 admissible.2.2 hw h0 he)

end Criterion
