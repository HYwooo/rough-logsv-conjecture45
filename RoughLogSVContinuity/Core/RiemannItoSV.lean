import RoughLogSVContinuity.Core.PriceTaylor

/-! Main theorem with the two equations expressed solely in original-law
left Riemann sums. No stochastic exponential, expectation, resolvent test
or change of measure appears in the definition of the solution. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 RoughLogSVAudit
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

/-- Multiplicative Itô interpretation of dS/S = σ dW. -/
def ProductPrice (B : Drivers Q) (σ : Ω → ℝ → ℝ) {T : ℝ} (g : ℕ → Grid T)
    (S₀ : ℝ) (S : Ω → ℝ) : Prop :=
  TendstoInMeasure Q (fun n ω => relProduct (g n).N (first B σ (g n) ω))
    atTop (fun ω => S ω / S₀)

/-- Existence of common deterministic meshes suffices. The two limiting
equations are at the terminal time for S and at a.e. fixed time for σ. -/
def RiemannIto (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (S₀ : ℝ) (S : Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂Q, ContinuousOn (fun t => (B.W t ω).1) (Icc 0 p.T)) ∧
  ∃ g : ℕ → Grid p.T, Volterra p B σ g ∧ ProductPrice B σ g S₀ S

lemma common_grids [IsProbabilityMeasure Q] (hk : Measurable p.K)
    (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {g : ℕ → Grid p.T} (hv : Volterra p B σ g) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      (∀ᵐ ω ∂Q, Tendsto (fun n => error p B σ (g (k n)) ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂Q, Tendsto (fun n => qvError B σ (g (k n)) ω) atTop (𝓝 0)) := by
  obtain ⟨a,ha,hv'⟩ := vol_subseq hk hsq hv
  have hg : Grid.Refines (fun n => g (a n)) := fun d hd => ha.eventually (hv.2.2.1 d hd)
  obtain ⟨b,hb,hq⟩ := qv_subseq hv.1 hg
  exact ⟨a ∘ b, ha.comp hb, hv'.mono fun _ h => h.comp hb, hq⟩

theorem necessity_general [IsProbabilityMeasure Q] (hR : Resolves p.T p.K p.L)
    (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    (h : RiemannIto p B σ S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨hw,g,hv,hp⟩ := h
  obtain ⟨k,hk',ha,hq⟩ := common_grids hk hsq hv
  obtain ⟨m,hm,hlim⟩ := (TendstoInMeasure.comp hp hk').exists_seq_tendsto_ae
  have hg : Grid.Refines (fun n => g (k (m n))) :=
    fun d hd => (hk'.comp hm.tendsto_atTop).eventually (hv.2.2.1 d hd)
  apply strict_of_paths hR B hv.1 h₀ hg
  · filter_upwards [hlim,hv.1.2,hw,hq] with ω hω hx hw' hq'
    exact premium_of_products B σ ω hg p.hT_pos hx.1 (first_small B σ ω hg hx.1 hw')
      (sq_limit B σ ω hg p.hT_pos hx.1 (hq'.comp hm.tendsto_atTop))
      (by simp) hω
  · exact ha.mono fun _ h => h.comp hm.tendsto_atTop

theorem necessity_fractional [IsProbabilityMeasure Q] (p : ModelParams)
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    (h : RiemannIto (fractional p) B σ S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ :=
  necessity_general (p := fractional p) (fractional_resolves p) (K_measurable p)
    (K_square_integrable p) h₀ h

end DirectSV
