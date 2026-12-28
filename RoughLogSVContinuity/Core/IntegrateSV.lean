import RoughLogSVContinuity.Core.LocalBound

/-! From pointwise-in-time convergence in probability to integrated error
control on each bounded-path event. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 Function
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

lemma fubini_upper {μ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    {f : ℝ → Ω → ℝ} (hm : Measurable (uncurry f)) (hn : ∀ t ω, 0 ≤ f t ω)
    {b : ℝ → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ t ∂μ, Integrable (f t) Q ∧ (∫ ω, f t ω ∂Q) ≤ b t) :
    Integrable (fun ω => ∫ t, f t ω ∂μ) Q ∧
    (∫ ω, (∫ t, f t ω ∂μ) ∂Q) ≤ ∫ t, b t ∂μ := by
  have hi : Integrable (uncurry f) (μ.prod Q) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨h.mono fun _ hh => hh.1, ?_⟩
    have eq (t : ℝ) (ω : Ω) : ‖uncurry f (t,ω)‖ = f t ω :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (hn t ω))
    simp_rw [eq]
    apply hb.mono' (hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hn t))]
    exact ht.2
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  exact integral_mono_ae hi.integral_prod_left hb (h.mono fun _ hh => hh.2)

def allowance (C T U e m : ℝ) := 2 * D C T * e + m * budget C T U 0

lemma integrated_budget {μ : Measure ℝ} [IsFiniteMeasure μ] (C T U : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f μ) {e : ℝ} (he : (∫ t, f t ∂μ) ≤ e) :
    Integrable (fun t => budget C T U (f t)) μ ∧
      (∫ t, budget C T U (f t) ∂μ) ≤ allowance C T U e (μ.real univ) := by
  have eq (z : ℝ) : budget C T U z = 2 * D C T * z + budget C T U 0 := by unfold budget; ring
  have eq' : (fun t => budget C T U (f t)) = fun t => 2 * D C T * f t + budget C T U 0 :=
    funext (fun t => eq _)
  rw [eq']
  refine ⟨(hf.const_mul _).add (integrable_const _), ?_⟩
  rw [integral_add (hf.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by unfold D; positivity)) le_rfl

theorem local_integral [IsProbabilityMeasure Q] (hk : Measurable p.K)
    (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    (B : Drivers Q) {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ) (hj : Joint σ)
    {A : Set Ω} (hA : MeasurableSet A) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hb : ∀ ω ∈ A, ∀ t ∈ Icc 0 p.T, boundFn p (σ ω t) ≤ C)
    (hy : ∀ ω ∈ A, ∀ t ∈ Icc 0 p.T, (σ ω t - p.σ₀)^2 ≤ U)
    (g : Grid p.T) {δ : ℝ} (hd : 0 < δ) :
    Integrable (error p B σ g) (Q.restrict A) ∧
    (∫ ω in A, error p B σ g ω ∂Q) ≤
      δ * allowance C p.T U ((∫ u, kernelEnergy p u)*p.T)
        ((volume.restrict (Icc 0 p.T)).real univ) +
      (1+δ⁻¹) * (∫ t in Icc 0 p.T, ∫ ω, obs p B σ g t ω ∂Q) +
      (δ⁻¹ * D C p.T) * (∫ t in Icc 0 p.T, energy g (restZ p g t)) := by
  have hm := field_meas hk B hσ hj g
  obtain ⟨hd1,hd2⟩ := done_bound hk hsq g
  obtain ⟨hi1,hi2⟩ := integrated_budget C p.T U hd1 hd2
  have ho := inner_int (μ := volume.restrict (Icc 0 p.T)) (Q := Q) hm.2 (obs_bound B σ g)
  have hr := rest_int hk hsq g
  have ha : IntegrableOn (fun t => δ * budget C p.T U (energy g (doneZ p g t)) +
      (1+δ⁻¹) * (∫ ω, obs p B σ g t ω ∂Q)) (Icc 0 p.T) :=
    (hi1.const_mul _).add (ho.const_mul _)
  have ht := fubini_upper (Q := Q.restrict A) hm.1 (fun _ _ => abs_nonneg _)
    (ha.add (hr.const_mul (δ⁻¹ * D C p.T)))
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      local_estimate hk B hσ hj hA hC hU hb hy g ht hd)
  refine ⟨ht.1, ht.2.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ha (hr.const_mul _), integral_add (hi1.const_mul _) (ho.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 hd.le) le_rfl) le_rfl

theorem local_limit [IsProbabilityMeasure Q] (hk : Measurable p.K)
    (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    (B : Drivers Q) {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ) (hj : Joint σ)
    {g : ℕ → Grid p.T} (hg : Grid.Refines g)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      TendstoInMeasure Q (fun n => completed p B σ (g n) t) atTop (fun ω => σ ω t - p.σ₀))
    {A : Set Ω} (hA : MeasurableSet A) {R : ℝ} (hr : 0 ≤ R)
    (ha : ∀ ω ∈ A, ∀ t ∈ Icc 0 p.T, |σ ω t| ≤ R) :
    (∀ n, Integrable (error p B σ (g n)) (Q.restrict A)) ∧
    Tendsto (fun n => ∫ ω in A, error p B σ (g n) ω ∂Q) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := bound_const p hr
  let U := (R+p.σ₀)^2
  have hy (ω : Ω) (hω : ω ∈ A) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
      (σ ω t - p.σ₀)^2 ≤ U := by
    have h1 := abs_sub (σ ω t) p.σ₀
    rw [abs_of_pos p.hσ₀_pos] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (add_le_add (ha ω hω t ht) le_rfl)) _
  have hest := local_integral hk hsq B hσ hj hA hC (sq_nonneg (R+p.σ₀))
    (fun ω hω t ht => hc _ (ha ω hω t ht)) hy
  refine ⟨fun n => (hest (g n) zero_lt_one).1, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha'
    exact Eventually.of_forall (fun n => ha'.trans_le (integral_nonneg fun ω =>
      integral_nonneg fun _ => abs_nonneg _))
  intro b hb
  let V := allowance C p.T U ((∫ u, kernelEnergy p u)*p.T)
    ((volume.restrict (Icc 0 p.T)).real univ)
  have hv : Tendsto (fun d : ℝ => d*V) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const V
  obtain ⟨δ,hd,hδ⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((tendsto_order.mp hv).2 b hb)).exists
  have hl := ((tendsto_const_nhds (x := δ*V)).add
    ((integrated_trunc hk B hσ hj g h).const_mul (1+δ⁻¹))).add
    ((rest_vanish hk hsq hg).const_mul (δ⁻¹ * D C p.T))
  rw [mul_zero, mul_zero, add_zero, add_zero] at hl
  filter_upwards [(tendsto_order.mp hl).2 b hδ] with n hn
  exact lt_of_le_of_lt (hest (g n) hd).2 hn

end DirectSV
