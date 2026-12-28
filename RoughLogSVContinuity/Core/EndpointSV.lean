import RoughLogSVContinuity.Core.RiemannItoSV

/-! Evaluate the pointwise Volterra integral by the usual left intervals
ending exactly at t. This includes the incomplete cell. No assumption on
the value of K(0), or convergence of the incomplete cell, is required. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 RoughLogSVAudit
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params} {T : ℝ}

/-- The last interval is cut at t. Terms starting at or after t are zero. -/
def atTime (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T)
    (t : ℝ) (ω : Ω) :=
  ∑ i ∈ Finset.range g.N,
    if g.t i ≤ t then p.K (t-g.t i) *
      volStep p (min t (g.t (i+1))-g.t i) (σ ω (g.t i))
        (B.W (min t (g.t (i+1))) ω - B.W (g.t i) ω)
    else 0

def cutGrid (g : Grid T) (t : ℝ) (ht : t ∈ Icc 0 T) : Grid T where
  N := g.N+1
  t i := if i ≤ g.N then min t (g.t i) else T
  start := by simp [g.start, min_eq_right ht.1]
  finish := by simp
  mono := by
    intro i j hij
    by_cases hj : j ≤ g.N
    · simp only [ite_eq_left hj, ite_eq_left (hij.trans hj)]
      exact min_le_min le_rfl (g.mono hij)
    simp only [ite_eq_right hj]
    split
    · exact (min_le_left _ _).trans ht.2
    · exact le_rfl

def endWeight (p : Params) (g : Grid p.T) (t : ℝ) (i : ℕ) :=
  if i < g.N then restZ p g t i else 0

lemma split_last (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T)
    (t : ℝ) (ht : t ∈ Icc 0 p.T) (ω : Ω) :
    atTime p B σ g t ω = completed p B σ g t ω +
      weighted p B σ (cutGrid g t ht) (endWeight p g t) ω := by
  unfold completed weighted
  rw [show (cutGrid g t ht).N = g.N+1 from rfl, Finset.sum_range_succ,
    show endWeight p g t g.N = 0 by simp [endWeight], zero_mul, add_zero, ← Finset.sum_add_distrib]
  unfold atTime
  apply Finset.sum_congr rfl
  intro i hi
  have ih := Finset.mem_range.mp hi
  have hle := g.mono (Nat.le_succ i)
  by_cases hs : g.t i ≤ t
  · have hc : causal p.T p.K (t-g.t i) = p.K (t-g.t i) :=
      indicator_of_mem (show t-g.t i ∈ Icc 0 p.T from
        ⟨sub_nonneg.mpr hs,(sub_le_self _ (g.mem ih.le).1).trans ht.2⟩) _
    by_cases hu : g.t (i+1) ≤ t
    · simp only [ite_eq_left hs, min_eq_right hu, doneZ, ite_eq_left hu, hc, endWeight, ite_eq_left ih, restZ,
        zero_mul, add_zero]
      rfl
    · simp only [ite_eq_left hs, doneZ, ite_eq_right hu, zero_mul, zero_add, endWeight, ite_eq_left ih, restZ, hc]
      simp only [noise, cutGrid, Grid.dt, ite_eq_left ih.le, ite_eq_left (show i+1 ≤ g.N from ih),
        min_eq_right hs]
  · have hc : causal p.T p.K (t-g.t i) = 0 :=
      indicator_of_notMem (show t-g.t i ∉ Icc 0 p.T from fun h => hs (sub_nonneg.mp h.1)) _
    simp [hs, doneZ, endWeight, restZ, hc]

lemma end_energy (p : Params) (g : Grid p.T) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    energy (cutGrid g t ht) (endWeight p g t) ≤ energy g (restZ p g t) := by
  unfold energy
  rw [show (cutGrid g t ht).N = g.N+1 from rfl, Finset.sum_range_succ,
    show endWeight p g t g.N = 0 by simp [endWeight], zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [endWeight, ite_eq_left h]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Grid.dt, cutGrid, ite_eq_left h.le, ite_eq_left (show i+1 ≤ g.N from h)]
  have hp := g.mono (Nat.le_succ i)
  by_cases hs : g.t i ≤ t
  · rw [min_eq_right hs]
    exact sub_le_sub_right (min_le_right _ _) _
  rw [min_eq_left (le_of_not_ge hs), min_eq_left ((le_of_not_ge hs).trans hp)]
  linarith

lemma weight_small_ae [IsProbabilityMeasure Q] {B : Drivers Q} {σ : Ω → ℝ → ℝ}
    (hσ : Regular p B σ) (g : ℕ → Grid p.T) (z : ℕ → ℕ → ℝ)
    (he : Tendsto (fun n => energy (g n) (z n)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n => weighted p B σ (g (k n)) (z (k n)) ω) atTop (𝓝 0) := by
  let f := fun n ω => (weighted p B σ (g n) (z n) ω)^2
  obtain ⟨A,hA,hb,ha⟩ := localization_sets hσ
  have aux (m : ℕ) : (∀ n, Integrable (f n) (Q.restrict (A m))) ∧
      Tendsto (fun n => ∫ ω in A m, f n ω ∂Q) atTop (𝓝 0) := by
    obtain ⟨C,hC,hc⟩ := bound_const p (Nat.cast_nonneg m)
    have hm (n : ℕ) : Measurable (f n) := by
      apply Measurable.pow_const
      unfold weighted
      exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (noise_meas B hσ _ i))
    have hest (n : ℕ) : Integrable (f n) (Q.restrict (A m)) ∧
        (∫ ω in A m, f n ω ∂Q) ≤ D C p.T * (energy (g n) (z n) + 1/((n:ℝ)+1)) := by
      obtain ⟨H,hH,hn,heq,hb'⟩ := sq_majorant B hσ hC
        (A := A m) (fun ω hω t ht => hc _ (hb m ω hω t ht)) (g n) (z n)
        (show 0 < 1/((n:ℝ)+1) by positivity)
      have hi : Integrable (f n) (Q.restrict (A m)) := by
        apply hH.integrableOn.mono' (hm n).aestronglyMeasurable
        filter_upwards [ae_restrict_mem (hA m)] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n ω from sq_nonneg _)]
        exact hb' ω hω
      exact ⟨hi, (integral_mono_ae hi hH.integrableOn ((ae_restrict_mem (hA m)).mono hb')).trans
        ((setIntegral_le_integral hH (Eventually.of_forall hn)).trans_eq heq)⟩
    refine ⟨fun n => (hest n).1, squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (hest n).2) ?_⟩
    simpa only [add_zero, mul_zero] using (he.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (D C p.T)
  obtain ⟨k,hk,ht⟩ := diagonal hA ha (f := f) (fun n ω => sq_nonneg _) aux
  refine ⟨k,hk,?_⟩
  filter_upwards [ht] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  simpa only [f, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hω.sqrt

lemma rest_subseq (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {g : ℕ → Grid p.T} (hg : Grid.Refines g) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      Tendsto (fun n => energy (g (k n)) (restZ p (g (k n)) t)) atTop (𝓝 0) := by
  have hm : TendstoInMeasure (volume.restrict (Icc 0 p.T))
      (fun n t => energy (g n) (restZ p (g n) t)) atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro ε hε
    simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (energy_nn _ _)]
    have hh := (rest_vanish hk hsq hg).div_const ε
    rw [zero_div] at hh
    refine squeeze_zero (fun _ => measureReal_nonneg) ?_ hh
    intro n
    rw [le_div_iff₀ hε, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun _ => energy_nn _ _)) (rest_int hk hsq _) ε
  exact hm.exists_seq_tendsto_ae

end DirectSV
