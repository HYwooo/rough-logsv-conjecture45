import RoughLogSVContinuity.Core.TestedSV
import RoughLogSVContinuity.Core.MarginSV
import RoughLogSVContinuity.Core.MassGap

/-! A direct proof entirely under the original probability measure. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

def error (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid p.T) (ω : Ω) :=
  ∫ t in Icc 0 p.T, |approxVol p B σ g ω t - (σ ω t - p.σ₀)|

def premium (B : Drivers Q) (σ : Ω → ℝ → ℝ) {T : ℝ} (g : Grid T) (ω : Ω) :=
  Real.exp (approxLog B σ g ω)

def Regular (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, Measurable[B.F t] (fun ω => σ ω t)) ∧
    ∀ᵐ ω ∂Q, ContinuousOn (σ ω) (Icc 0 p.T) ∧ (∀ t ∈ Icc 0 p.T, 0 ≤ σ ω t) ∧ σ ω 0 = p.σ₀

/-- Integrated-time Riemann–Itô formulation of the original equations.
The terms being approximated are the terminal stochastic exponential and
the *whole* volatility convolution, without a test function or tilt. -/
def Solution (p : Params) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (S₀ : ℝ) (S : Ω → ℝ) : Prop :=
  Regular p B σ ∧ ∃ g : ℕ → Grid p.T, Grid.Refines g ∧
    TendstoInMeasure Q (fun n ω => (premium B σ (g n) ω, error p B σ (g n) ω))
      atTop (fun ω => (S ω / S₀, (0 : ℝ)))

theorem strict_of_paths [IsProbabilityMeasure Q] (hk : Resolves p.T p.K p.L) (B : Drivers Q)
    {σ : Ω → ℝ → ℝ} (hσ : Regular p B σ) {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    {g : ℕ → Grid p.T} (hg : Grid.Refines g)
    (hs : ∀ᵐ ω ∂Q, Tendsto (fun n => premium B σ (g n) ω) atTop (𝓝 (S ω / S₀)))
    (he : ∀ᵐ ω ∂Q, Tendsto (fun n => error p B σ (g n) ω) atTop (𝓝 0)) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨M,d,hd,hm⟩ := margin p
  let m := M / p.ϑ
  let F := fun a b n => dens p B σ (g n) a b
  have hu (a b : ℝ) (n : ℕ) : UnitMean Q (F a b n) := mean_density p B σ hσ.1 _ _ _
  have hl : ∀ᵐ ω ∂Q, Tendsto (fun n => F 0 0 n ω) atTop (𝓝 (S ω / S₀)) := by
    simpa only [F, dens, log_base, premium] using hs
  have hgood : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, Real.exp (d/2) * F m 0 n ω ≤ F m p.lam n ω := by
    filter_upwards [he, hσ.2] with ω herr hω
    have ht := (Grid.riemann hg p.hT_pos (cost_continuous p M hω.1)).sub
      ((tested_limit hk B σ g ω hω.1 herr).const_mul p.lam)
    have hlt := lt_of_lt_of_le (half_lt_self hd) (hm (σ ω) hω.1 hω.2.1)
    filter_upwards [(tendsto_order.1 ht).1 (d/2) hlt] with n hn
    unfold F dens m
    rw [← Real.exp_add, Real.exp_le_exp, ← le_sub_iff_add_le, log_difference]
    exact hn.le
  obtain ⟨hi,hstrict⟩ := gap (hu 0 0) (hu m 0) (hu (2*m) 0) (hu m p.lam)
    (Real.one_lt_exp_iff.mpr (half_pos hd)) (Real.exp_pos (p.ϑ^2*m^2*p.T))
    (fun n ω => density_square p B σ (g n) m ω) hl hgood
  have hscale : S = (fun ω => S₀ * (S ω / S₀)) := by funext ω; field_simp
  refine ⟨?_, ?_⟩
  · rw [hscale]
    exact hi.const_mul S₀
  calc
    _ = ∫ ω, S₀ * (S ω / S₀) ∂Q := congrArg (fun f => ∫ ω, f ω ∂Q) hscale
    _ = S₀ * ∫ ω, S ω / S₀ ∂Q := integral_const_mul _ _
    _ < S₀ := mul_lt_of_lt_one_right h₀ hstrict

theorem strict_general [IsProbabilityMeasure Q] (hk : Resolves p.T p.K p.L) (B : Drivers Q)
    {σ : Ω → ℝ → ℝ} {S₀ : ℝ} (h₀ : 0 < S₀) {S : Ω → ℝ}
    (h : Solution p B σ S₀ S) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨hr,g,hg,hlim⟩ := h
  obtain ⟨ns,hm,ha⟩ := hlim.exists_seq_tendsto_ae
  exact strict_of_paths hk B hr h₀ (g := fun n => g (ns n))
    (fun d hd => hm.tendsto_atTop.eventually (hg d hd))
    (ha.mono fun _ hω => hω.fst_nhds) (ha.mono fun _ hω => hω.snd_nhds)

end DirectSV
