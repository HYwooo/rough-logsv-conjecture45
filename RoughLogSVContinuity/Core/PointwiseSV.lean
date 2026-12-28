import RoughLogSVContinuity.Core.DiagonalSV
import RoughLogSVContinuity.Core.DirectFractional

/-! Pointwise, original-law formulation. At a fixed observation time, only
completed intervals are used. The coefficient always sees the left endpoint.
The price equation here is the stochastic exponential in §3.1 of the paper. -/
open MeasureTheory Filter Set RoughLogSVConjecture45 RoughLogSVAudit
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

def itoSum (B : Drivers Q) (σ : Ω → ℝ → ℝ) {T : ℝ} (g : Grid T) (ω : Ω) :=
  ∑ i ∈ Finset.range g.N, σ ω (g.t i) * ((B.W (g.t (i+1)) ω).1 - (B.W (g.t i) ω).1)

def Volterra (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : ℕ → Grid p.T) : Prop :=
  Regular p B σ ∧ Joint σ ∧ Grid.Refines g ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      TendstoInMeasure Q (fun n => completed p B σ (g n) t) atTop (fun ω => σ ω t - p.σ₀)

def ExponentialPrice (B : Drivers Q) (σ : Ω → ℝ → ℝ) {T : ℝ}
    (g : ℕ → Grid T) (S₀ : ℝ) (S : Ω → ℝ) : Prop :=
  ∃ I : Ω → ℝ, TendstoInMeasure Q (fun n => itoSum B σ (g n)) atTop I ∧
    ∀ᵐ ω ∂Q, S ω = S₀ * Real.exp (I ω - (∫ t in Icc 0 T, (σ ω t)^2)/2)

lemma premium_limit (B : Drivers Q) (σ : Ω → ℝ → ℝ) {T : ℝ}
    {g : ℕ → Grid T} (hg : Grid.Refines g) (ht : 0 < T) (ω : Ω)
    (hx : ContinuousOn (σ ω) (Icc 0 T)) {I : ℝ}
    (hl : Tendsto (fun n => itoSum B σ (g n) ω) atTop (𝓝 I)) :
    Tendsto (fun n => premium B σ (g n) ω) atTop
      (𝓝 (Real.exp (I - (∫ t in Icc 0 T, (σ ω t)^2)/2))) := by
  have eq (n : ℕ) : approxLog B σ (g n) ω =
      itoSum B σ (g n) ω - (g n).left (fun t => (σ ω t)^2) / 2 := by
    unfold approxLog itoSum Grid.left
    rw [Finset.sum_sub_distrib, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  simp_rw [premium, eq]
  exact (hl.sub ((Grid.riemann hg ht (hx.pow 2)).div_const 2)).rexp

lemma vol_subseq [IsProbabilityMeasure Q] (hk : Measurable p.K)
    (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {g : ℕ → Grid p.T} (hv : Volterra p B σ g) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n => error p B σ (g (k n)) ω) atTop (𝓝 0) := by
  obtain ⟨hr,hj,hg,h⟩ := hv
  obtain ⟨A,hA,hb,ha⟩ := localization_sets hr
  exact diagonal hA ha (f := fun n => error p B σ (g n))
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
    (fun m => local_limit hk hsq B hr hj hg h (hA m) (Nat.cast_nonneg m) (hb m))

theorem pointwise_general [IsProbabilityMeasure Q] (hR : Resolves p.T p.K p.L)
    (hk : Measurable p.K) (hsq : IntegrableOn (fun t => p.K t ^ 2) (Icc 0 p.T))
    {B : Drivers Q} {σ : Ω → ℝ → ℝ} {g : ℕ → Grid p.T} (hv : Volterra p B σ g)
    {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ} (hp : ExponentialPrice B σ g S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨k,hk',ha⟩ := vol_subseq hk hsq hv
  obtain ⟨I,hi,hprice⟩ := hp
  obtain ⟨m,hm,hlim⟩ := (hi.comp hk').exists_seq_tendsto_ae
  have hg : Grid.Refines (fun n => g (k (m n))) :=
    fun d hd => (hk'.comp hm.tendsto_atTop).eventually (hv.2.2.1 d hd)
  apply strict_of_paths hR B hv.1 h₀ hg
  · filter_upwards [hlim, hv.1.2, hprice] with ω hω hx hs
    rw [hs, mul_div_cancel_left₀ _ h₀.ne']
    exact premium_limit B σ hg p.hT_pos ω hx.1 hω
  · exact ha.mono fun _ h => h.comp hm.tendsto_atTop

theorem pointwise_fractional {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (p : ModelParams) {B : Drivers Q} {σ : Ω → ℝ → ℝ} {g : ℕ → Grid p.T}
    (hv : Volterra (fractional p) B σ g)
    {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ} (hp : ExponentialPrice B σ g S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ :=
  pointwise_general (p := fractional p) (fractional_resolves p) (K_measurable p)
    (K_square_integrable p) hv h₀ hp

end DirectSV
