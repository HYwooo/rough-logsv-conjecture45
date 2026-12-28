import RoughLogSVContinuity.Resolvent.WeightBounds

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {δ s : ℝ}

lemma sq_mass_mono (g : G) (hd : δ ∈ Ioo 0 g.T) :
    MonotoneOn (fun v => mass g v ^ 2) (Icc 0 δ) := by
  intro x _ y hy hxy
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (g.L_real_mono (Icc_subset_Icc_right hxy) (Icc_subset_Icc_right (hy.2.trans hd.2.le))) 2

lemma loss_le (g : G) (hs : s ∈ Icc 0 g.T) :
    loss g s ≤ 2/g.q * mass g (g.T-s)^2 := by
  have hq := g.q_pos
  rcases hs.2.eq_or_lt with rfl|hlt
  · simp only [loss,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,div_zero]
    positivity
  have h := ratio_bound g ⟨hs.1,hlt⟩
  have hn := div_nonneg (g.W₂_nonneg s) (sub_nonneg.mpr hs.2)
  calc
    _ = (g.W₂ s/(g.T-s))^2 / (2*g.q) := by unfold loss; rw [div_pow]; have := sub_pos.mpr hlt; field_simp
    _ ≤ (2*mass g (g.T-s))^2 / (2*g.q) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hn h 2) (by positivity)
    _ = _ := by ring

theorem eq30 (g : G) (hd : δ ∈ Ioo 0 g.T) :
    0 ≤ g.tail δ ∧ g.tail δ ≤ 2/g.q * (∫ v in (0:ℝ)..δ, mass g v ^ 2) ∧
    2/g.q * (∫ v in (0:ℝ)..δ, mass g v ^ 2) ≤ 2 * mass g δ ^ 2 / g.q * δ := by
  have hm := sq_mass_mono g hd
  have hi : IntervalIntegrable (fun v => mass g v ^ 2) volume 0 δ :=
    MonotoneOn.intervalIntegrable (by rw [uIcc_of_le hd.1.le]; exact hm)
  have hj := (hi.comp_sub_left g.T).symm
  rw [sub_zero] at hj
  have hq := g.q_pos
  have hle := sub_le_self g.T hd.1.le
  refine ⟨intervalIntegral.integral_nonneg hle (fun u _ => by positivity),?_,?_⟩
  · have hr := intervalIntegral.integral_mono_on hle (g.integrable_tail hd) (hj.const_mul (2/g.q))
      (fun s hs => loss_le g ⟨(sub_nonneg.mpr hd.2.le).trans hs.1,hs.2⟩)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun v => mass g v ^ 2) g.T,
      sub_self, sub_sub_cancel] at hr
    exact hr
  · have h : (∫ v in (0:ℝ)..δ, mass g v ^ 2) ≤ ∫ _ in (0:ℝ)..δ, mass g δ ^ 2 :=
      intervalIntegral.integral_mono_on hd.1.le hi intervalIntegrable_const
        (fun _ hv => hm hv (right_mem_Icc.mpr hd.1.le) hv.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 2/g.q by positivity)).trans_eq (by ring)

theorem eq27 (g : G) :
    (∀ δ ∈ Ioo 0 g.T, 0 ≤ g.tail δ ∧ g.tail δ ≤ 2 * mass g δ ^ 2 / g.q * δ) ∧
    Tendsto (fun δ => 2 * mass g δ ^ 2 / g.q * δ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto g.tail (𝓝[>] 0) (𝓝 0) := by
  have ha : ∀ δ ∈ Ioo 0 g.T, 0 ≤ g.tail δ ∧ g.tail δ ≤ 2 * mass g δ ^ 2 / g.q * δ :=
    fun _ hd => ⟨(eq30 g hd).1, (eq30 g hd).2.1.trans (eq30 g hd).2.2⟩
  have hh : Tendsto (fun δ => 2 * mass g g.T ^ 2 / g.q * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul (2 * mass g g.T ^ 2 / g.q)
  have hb : Tendsto (fun δ => 2 * mass g δ ^ 2 / g.q * δ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [Ioo_mem_nhdsGT g.hT_pos] with δ hd using (ha δ hd).1.trans (ha δ hd).2
    · filter_upwards [Ioo_mem_nhdsGT g.hT_pos] with δ hd
      have hm := g.L_real_mono (Icc_subset_Icc_right hd.2.le) (Subset.rfl)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hm 2) (by norm_num))
        g.q_pos.le) hd.1.le
  refine ⟨ha,hb,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT g.hT_pos] with δ hd using (ha δ hd).1
  · filter_upwards [Ioo_mem_nhdsGT g.hT_pos] with δ hd using (ha δ hd).2

end General
