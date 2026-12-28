import RoughLogSVContinuity.Core.EnergySV

/-! Local comparison with completed time cells and an elementary truncation. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 Function
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

def completed (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (t : ℝ) :=
  weighted p B σ g (doneZ p g t)

def obs (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (t : ℝ) (ω : Ω) :=
  min 1 |completed p B σ g t ω - (σ ω t - p.σ₀)|

def residual (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (t : ℝ) (ω : Ω) :=
  |approxVol p B σ g ω t - (σ ω t - p.σ₀)|

def Joint (σ : Ω → ℝ → ℝ) := Measurable (fun u : ℝ × Ω => σ u.2 u.1)

lemma noise_meas (B : Drivers Q) {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ)
    (g : Grid p.T) (i : ℕ) : Measurable (fun ω => noise p B σ g ω i) := by
  have hw (t : ℝ) : Measurable (B.W t) := (B.adapted t).mono (B.F.le _) le_rfl
  have hx : Measurable (fun ω => σ ω (g.t i)) := (hσ.1 _).mono (B.F.le _) le_rfl
  unfold noise volStep
  fun_prop

lemma field_meas (hk : Measurable p.K) (B : Drivers Q) {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ)
    (hj : Joint σ) (g : Grid p.T) :
    Measurable (uncurry (residual p B σ g)) ∧ Measurable (uncurry (obs p B σ g)) := by
  have hy := Measurable.sub hj (measurable_const (a := p.σ₀))
  constructor
  · refine continuous_abs.measurable.comp (Measurable.sub ?_ hy)
    change Measurable (fun u : ℝ × Ω => ∑ i ∈ Finset.range g.N,
      causal p.T p.K (u.1-g.t i) * noise p B σ g u.2 i)
    apply Finset.measurable_fun_sum
    intro i _
    exact ((causal_meas hk).comp (measurable_fst.sub measurable_const)).mul
      ((noise_meas B hσ g i).comp measurable_snd)
  · refine measurable_const.min (continuous_abs.measurable.comp (Measurable.sub ?_ hy))
    change Measurable (fun u : ℝ × Ω => ∑ i ∈ Finset.range g.N,
      doneZ p g u.1 i * noise p B σ g u.2 i)
    apply Finset.measurable_fun_sum
    intro i _
    exact ((doneZ_meas hk g i).comp measurable_fst).mul
      ((noise_meas B hσ g i).comp measurable_snd)

lemma trunc_limit [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (h : TendstoInMeasure Q X atTop Y)
    (hm : ∀ n, Measurable (fun ω => min 1 |X n ω - Y ω|)) :
    Tendsto (fun n => ∫ ω, min 1 |X n ω - Y ω| ∂Q) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, _, ha⟩ := (h.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  rw [show (0:ℝ) = ∫ _ : Ω, (0:ℝ) ∂Q by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hm _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left _ _
  filter_upwards [ha] with ω hω
  simpa using (tendsto_const_nhds (x := (1:ℝ))).min (hω.sub_const (Y ω)).abs

lemma obs_bound (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (t : ℝ) (ω : Ω) :
    ‖obs p B σ g t ω‖ ≤ 1 := by
  unfold obs
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
  exact min_le_left _ _

lemma inner_int [IsProbabilityMeasure Q] {f : ℝ → Ω → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf : Measurable (uncurry f)) (hb : ∀ t ω, ‖f t ω‖ ≤ 1) :
    Integrable (fun t => ∫ ω, f t ω ∂Q) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) hf.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards with t
  simpa using norm_integral_le_of_norm_le_const (μ := Q) (f := f t) (Eventually.of_forall (hb t))

lemma bounded_avg [IsProbabilityMeasure Q] {f : ℕ → ℝ → Ω → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf : ∀ n, Measurable (uncurry (f n))) (hb : ∀ n t ω, ‖f n t ω‖ ≤ 1)
    (ha : ∀ᵐ t ∂μ, Tendsto (fun n => ∫ ω, f n t ω ∂Q) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, (∫ ω, f n t ω ∂Q) ∂μ) atTop (𝓝 0) := by
  rw [show (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => ((hf n).stronglyMeasurable.integral_prod_right (ν := Q)).aestronglyMeasurable)
    (integrable_const _) ?_ ha
  intro n
  filter_upwards with t
  simpa using norm_integral_le_of_norm_le_const (μ := Q) (f := f n t)
    (Eventually.of_forall (hb n t))

lemma section_meas {f : ℝ → Ω → ℝ} (h : Measurable (uncurry f)) (t : ℝ) :
    Measurable (f t) :=
  h.comp ((measurable_const (a := t)).prodMk (measurable_id (α := Ω)))

theorem integrated_trunc [IsProbabilityMeasure Q] (hk : Measurable p.K) (B : Drivers Q)
    {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ) (hj : Joint σ) (g : ℕ → Grid p.T)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      TendstoInMeasure Q (fun n => completed p B σ (g n) t) atTop (fun ω => σ ω t - p.σ₀)) :
    Tendsto (fun n => ∫ t in Icc 0 p.T, ∫ ω, obs p B σ (g n) t ω ∂Q) atTop (𝓝 0) := by
  have hm (n : ℕ) := (field_meas hk B hσ hj (g n)).2
  refine bounded_avg (f := fun n => obs p B σ (g n)) hm (fun n => obs_bound B σ (g n)) ?_
  filter_upwards [h] with t ht
  have hv (n : ℕ) : Measurable (obs p B σ (g n) t) :=
    section_meas (hm n) t
  unfold obs at hv ⊢
  exact trunc_limit ht hv

end DirectSV
