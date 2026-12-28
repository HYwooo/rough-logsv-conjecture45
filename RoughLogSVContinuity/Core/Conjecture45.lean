import RoughLogSVContinuity.Core.EndpointSV

/-! A fixed-time Riemann–Itô statement of the necessity result. Every
last partial interval ends at the actual observation time, as in Eq. (1).
All input laws and convergence assertions use the original probability Q. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 RoughLogSVAudit
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

theorem completed_of_atTime [IsProbabilityMeasure Q]
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} (hr : Regular p B σ)
    {g : ℕ → Grid p.T} {t : ℝ} (ht : t ∈ Icc 0 p.T)
    (he : Tendsto (fun n => energy (g n) (restZ p (g n) t)) atTop (𝓝 0))
    (hv : TendstoInMeasure Q (fun n => atTime p B σ (g n) t)
      atTop (fun ω => σ ω t - p.σ₀)) :
    TendstoInMeasure Q (fun n => completed p B σ (g n) t) atTop (fun ω => σ ω t - p.σ₀) := by
  have hm (n : ℕ) : Measurable (completed p B σ (g n) t) := by
    unfold completed weighted
    exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (noise_meas B hr _ i))
  intro ε hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a,ha,hae⟩ := (hv.comp hns).exists_seq_tendsto_ae
  let j := ns ∘ a
  have hj : Tendsto j atTop atTop := hns.comp ha.tendsto_atTop
  obtain ⟨b,hb,hbe⟩ := weight_small_ae hr (fun n => cutGrid (g (j n)) t ht)
    (fun n => endWeight p (g (j n)) t)
    (squeeze_zero (fun _ => energy_nn _ _) (fun n => end_energy p (g (j n)) t ht) (he.comp hj))
  have hf : ∀ᵐ ω ∂Q, Tendsto (fun n => completed p B σ (g (j (b n))) t ω)
      atTop (𝓝 (σ ω t - p.σ₀)) := by
    filter_upwards [hae,hbe] with ω hω hω'
    have h := (hω.comp hb).sub hω'
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    exact sub_eq_of_eq_add (split_last p B σ (g (j (b n))) t ht ω)
  have hc := tendstoInMeasure_of_tendsto_ae (fun n => (hm (j (b n))).aestronglyMeasurable) hf
  exact ⟨a ∘ b, hc ε hε⟩

/-- Fixed-time left-sum equation for volatility. No weighted identity is
assumed. The null sets in probability can vary with the observation time. -/
def Mild (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : ℕ → Grid p.T) : Prop :=
  Regular p B σ ∧ Joint σ ∧ Grid.Refines g ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      TendstoInMeasure Q (fun n => atTime p B σ (g n) t) atTop (fun ω => σ ω t - p.σ₀)

lemma to_completed [IsProbabilityMeasure Q] (hk : Measurable p.K)
    (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {g : ℕ → Grid p.T} (hv : Mild p B σ g) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Volterra p B σ (fun n => g (k n)) := by
  obtain ⟨hr,hj,hg,h⟩ := hv
  obtain ⟨k,hk',ha⟩ := rest_subseq hk hsq hg
  refine ⟨k,hk',hr,hj,fun d hd => hk'.tendsto_atTop.eventually (hg d hd),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,h,ha] with t ht ht' he
  exact completed_of_atTime hr ht he (ht'.comp hk'.tendsto_atTop)

/-- Original-law terminal price and fixed-time volatility, using the
multiplicative and additive Riemann–Itô definitions respectively. -/
def EquationOne (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (S₀ : ℝ) (S : Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂Q, ContinuousOn (fun t => (B.W t ω).1) (Icc 0 p.T)) ∧
  ∃ g : ℕ → Grid p.T, Mild p B σ g ∧ ProductPrice B σ g S₀ S

theorem theorem3 [IsProbabilityMeasure Q] (hR : Resolves p.T p.K p.L)
    (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    (h : EquationOne p B σ S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨hw,g,hv,hp⟩ := h
  obtain ⟨k,hk',hv'⟩ := to_completed hk hsq hv
  exact necessity_general hR hk hsq h₀
    ⟨hw,fun n => g (k n),hv',TendstoInMeasure.comp hp hk'.tendsto_atTop⟩

/-- Conjecture 4.5, with the endpoint H = 1/2 included. -/
theorem conjecture45 [IsProbabilityMeasure Q] (p : ModelParams)
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    (h : EquationOne (fractional p) B σ S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ :=
  theorem3 (p := fractional p) (fractional_resolves p) (K_measurable p)
    (K_square_integrable p) h₀ h

/-- The same conclusion with the explicit price representation in §3.1. -/
theorem conjecture45_exp [IsProbabilityMeasure Q] (p : ModelParams)
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {g : ℕ → Grid p.T}
    (hv : Mild (fractional p) B σ g)
    {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ} (hp : ExponentialPrice B σ g S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨k,hk,h⟩ := to_completed (p := fractional p) (K_measurable p) (K_square_integrable p) hv
  obtain ⟨I,hi,he⟩ := hp
  exact pointwise_fractional p h h₀ ⟨I,hi.comp hk.tendsto_atTop,he⟩

end DirectSV
