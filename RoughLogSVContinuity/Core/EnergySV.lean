import RoughLogSVContinuity.Core.LocalMoment

/-! The grid cell crossing the observation time may be discarded even for
an unbounded square-integrable kernel. The estimates use translations of
K², with no monotonicity or pointwise bound on the kernel. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology ENNReal
noncomputable section
namespace DirectSV
variable {p : Params} {T : ℝ}

def doneZ (p : Params) (g : Grid p.T) (t : ℝ) (i : ℕ) :=
  if g.t (i+1) ≤ t then causal p.T p.K (t-g.t i) else 0

def restZ (p : Params) (g : Grid p.T) (t : ℝ) (i : ℕ) :=
  if g.t (i+1) ≤ t then 0 else causal p.T p.K (t-g.t i)

def kernelEnergy (p : Params) (u : ℝ) := (causal p.T p.K u)^2

lemma kernelEnergy_int (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T)) :
    Integrable (kernelEnergy p) volume := by
  convert hsq.integrable_indicator measurableSet_Icc using 1
  funext t
  by_cases ht : t ∈ Icc 0 p.T <;> simp [kernelEnergy, causal, ht]

theorem energy_est (g : Grid T) (z : ℝ → ℕ → ℝ) (hz : ∀ i, Measurable (fun t => z t i))
    {f : ℝ → ℝ} (hf : Integrable f volume)
    (hle : ∀ i < g.N, ∀ t, (z t i)^2 ≤ f (t-g.t i)) :
    IntegrableOn (fun t => energy g (z t)) (Icc 0 T) ∧
      (∫ t in Icc 0 T, energy g (z t)) ≤ (∫ u, f u) * T := by
  have hh (i : ℕ) : Integrable (fun t => f (t-g.t i)) volume :=
    (measurePreserving_sub_right volume (g.t i)).integrable_comp_of_integrable hf
  have hi (i : ℕ) (h : i ∈ Finset.range g.N) :
      Integrable (fun t => (z t i)^2 * g.dt i) volume := by
    apply Integrable.mul_const
    apply (hh i).mono' ((hz i).pow_const 2).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle i (Finset.mem_range.mp h) t
  have ht : Integrable (fun t => energy g (z t)) volume :=
    integrable_finsetSum _ hi
  refine ⟨ht.integrableOn, (setIntegral_le_integral ht
    (Eventually.of_forall fun _ => energy_nn _ _)).trans ?_⟩
  unfold energy
  rw [integral_finsetSum _ hi]
  trans ∑ i ∈ Finset.range g.N, (∫ u, f u) * g.dt i
  · apply Finset.sum_le_sum
    intro i h
    have h1 := (hh i).mul_const (g.dt i)
    have h2 := integral_mono (hi i h) h1 (fun t =>
      mul_le_mul_of_nonneg_right (hle i (Finset.mem_range.mp h) t) (dt_nn _ _))
    rwa [integral_mul_const _ (fun t => f (t-g.t i)), integral_sub_right_eq_self] at h2
  · rw [← Finset.mul_sum, g.total]

lemma causal_meas (hk : Measurable p.K) : Measurable (causal p.T p.K) :=
  hk.indicator measurableSet_Icc

lemma doneZ_meas (hk : Measurable p.K) (g : Grid p.T) (i : ℕ) :
    Measurable (fun t => doneZ p g t i) :=
  Measurable.ite measurableSet_Ici ((causal_meas hk).comp (measurable_id.sub measurable_const))
    measurable_const

lemma restZ_meas (hk : Measurable p.K) (g : Grid p.T) (i : ℕ) :
    Measurable (fun t => restZ p g t i) :=
  Measurable.ite measurableSet_Ici measurable_const
    ((causal_meas hk).comp (measurable_id.sub measurable_const))

lemma done_bound (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    (g : Grid p.T) :
    IntegrableOn (fun t => energy g (doneZ p g t)) (Icc 0 p.T) ∧
      (∫ t in Icc 0 p.T, energy g (doneZ p g t)) ≤ (∫ u, kernelEnergy p u) * p.T := by
  apply energy_est g _ (doneZ_meas hk g) (kernelEnergy_int hsq)
  intro i _ t
  unfold doneZ kernelEnergy
  split <;> simp [sq_nonneg]

lemma rest_int (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    (g : Grid p.T) :
    IntegrableOn (fun t => energy g (restZ p g t)) (Icc 0 p.T) := by
  refine (energy_est g _ (restZ_meas hk g) (kernelEnergy_int hsq) ?_).1
  intro i _ t
  unfold restZ kernelEnergy
  split <;> simp [sq_nonneg]

theorem rest_vanish (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {g : ℕ → Grid p.T} (hg : Grid.Refines g) :
    Tendsto (fun n => ∫ t in Icc 0 p.T, energy (g n) (restZ p (g n) t)) atTop (𝓝 0) := by
  have hi := kernelEnergy_int hsq
  have h0 : Tendsto ((volume : Measure ℝ) ∘ (fun d : ℝ => Icc 0 d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
  have ht := (hi.tendsto_setIntegral_nhds_zero h0).mul_const p.T
  rw [zero_mul] at ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun _ => energy_nn _ _)
  intro b hb
  obtain ⟨d,hd,hb'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and ((tendsto_order.mp ht).2 b hb)).exists
  filter_upwards [hg d hd] with n hn
  apply lt_of_le_of_lt _ hb'
  rw [← integral_indicator (s := Icc 0 d) measurableSet_Icc]
  refine (energy_est (g n) _ (restZ_meas hk _) (hi.indicator measurableSet_Icc) ?_).2
  intro i h t
  by_cases hm : t-(g n).t i ∈ Icc 0 d
  · rw [indicator_of_mem hm]
    unfold restZ kernelEnergy
    split <;> simp [sq_nonneg]
  rw [indicator_of_notMem hm]
  unfold restZ
  split
  · simp
  next ht =>
    have hneg : t-(g n).t i < 0 := by
      by_contra! hpos
      exact hm ⟨hpos, (sub_le_sub_right (le_of_not_ge ht) _).trans (hn i h).le⟩
    rw [causal, indicator_of_notMem (show t-(g n).t i ∉ Icc 0 p.T from fun h => hneg.not_ge h.1)]
    simp

end DirectSV
