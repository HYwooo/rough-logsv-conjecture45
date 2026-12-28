import RoughLogSVConjecture45

/-!
Additional verification for §§3–4 of Wu (2026). No axiom is added.
'Stopped' supplies the integrable stopped variables and their almost sure
convergence. 'Tilt' below still requires the stochastic change of measure,
the tested Volterra equation and the stopped exponential estimates.
Neither hypothesis is inferred from the original SDE here.
-/

noncomputable section
open RoughLogSVConjecture45 MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RoughLogSVAudit

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The output expected from localization. In the paper the stopped
    expectations equal b and convergence is eventually exact a.s. -/
def Stopped (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) : Prop :=
  ∃ Y : ℕ → Ω → ℝ,
    (∀ n, Integrable (Y n) μ ∧ 0 ≤ᵐ[μ] Y n ∧ (∫ ω, Y n ω ∂μ) ≤ b) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))

/-- Fatou for (15) and also for the unshifted price. This proves
    integrability too, so no undefined Bochner integral can yield a fake bound. -/
theorem Stopped.bound {μ : Measure Ω} {X : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : Stopped μ X b) : Integrable X μ ∧ (∫ ω, X ω ∂μ) ≤ b := by
  obtain ⟨Y, hy, hlim⟩ := h
  have hx : 0 ≤ᵐ[μ] X := by
    have hall : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Y n ω :=
      ae_all_iff.mpr (fun n => (hy n).2.1)
    filter_upwards [hlim, hall] with ω hw hω
    exact ge_of_tendsto hw (Eventually.of_forall hω)
  have hm : AEStronglyMeasurable X μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hy n).1.1) hlim
  have hf : (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y n ω)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with ω hw
        exact (ENNReal.tendsto_ofReal hw).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hy n).1.aemeasurable.ennreal_ofReal)
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        apply Eventually.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hy n).1 (hy n).2.1]
        exact ENNReal.ofReal_le_ofReal (hy n).2.2
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hx).mpr (lt_of_le_of_lt hf ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hx hm]
  simpa [ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hf

/-- The upstream interface quantifies over *all* functions to ℝ.
    Use the genuine integral for every integrable variable. A point on the
    full-measure event extends the functional only for the unused cases. -/
theorem extend_on_good {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → Prop} (hp : ∀ᵐ ω ∂μ, P ω) :
    ∃ E : (Ω → ℝ) → ℝ, (∀ X, Integrable X μ → E X = ∫ ω, X ω ∂μ) ∧
      ∀ (c : ℝ) (X : Ω → ℝ), (∀ ω ∈ {ω | P ω}, c ≤ X ω) → c ≤ E X := by
  classical
  obtain ⟨ω₀, hω₀⟩ := hp.exists
  refine ⟨fun X => if Integrable X μ then ∫ ω, X ω ∂μ else X ω₀, ?_, ?_⟩
  · intro X hX
    exact ite_eq_left hX
  · intro c X hc
    dsimp
    split_ifs with hX
    · have hle : (fun _ : Ω => c) ≤ᵐ[μ] X := hp.mono (fun ω hw => hc ω hw)
      simpa using integral_mono_ae (integrable_const c) hX hle
    · exact hc ω₀ hω₀

/-- Quadratic test after (12) and a deterministic exchange of integrals,
    before grouping the linear and quadratic terms. -/
def Tested (T s₀ c₀ A q : ℝ) (W x : ℝ → ℝ) (m : ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ (∀ u ∈ Icc 0 T, 0 ≤ x u) ∧
    (∫ u in (0 : ℝ)..T, (T-u)^2 * (c₀ + A*x u + q*(x u)^2)) + m =
      ∫ u in (0 : ℝ)..T, W u * (x u - s₀)

/-- Derive the raw-weight form of (14) from the tested equation. -/
theorem Tested.balance {T s₀ c₀ A q m : ℝ} {W x : ℝ → ℝ}
    (h : Tested T s₀ c₀ A q W x m) (hT : 0 < T) (hw : ContinuousOn W (Icc 0 T)) :
    -m = s₀ * (∫ u in (0 : ℝ)..T, W u) + c₀ * T^3 / 3 +
      ∫ u in (0 : ℝ)..T, (q*(T-u)^2*(x u)^2 + (A*(T-u)^2 - W u)*x u) := by
  obtain ⟨hx, _, hid⟩ := h
  have he : (∫ u in (0 : ℝ)..T, c₀ * (T-u)^2) = c₀ * T^3 / 3 := by
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun v : ℝ => v^2) T,
        sub_self, sub_zero, integral_pow]
    norm_num
    ring
  have hg : ContinuousOn (fun u : ℝ => (T-u)^2) (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  have hi₁ : IntervalIntegrable
      (fun u => (T-u)^2 * (c₀ + A*x u + q*(x u)^2)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact hg.mul ((continuousOn_const.add (continuousOn_const.mul hx)).add (continuousOn_const.mul (hx.pow 2)))
  have hi₂ : IntervalIntegrable (fun u => W u * (x u - s₀)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact hw.mul (hx.sub continuousOn_const)
  have hi₃ : IntervalIntegrable (fun u => s₀ * W u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact continuousOn_const.mul hw
  have hi₄ : IntervalIntegrable (fun u => c₀ * (T-u)^2) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi₅ : IntervalIntegrable
      (fun u => q*(T-u)^2*(x u)^2 + (A*(T-u)^2-W u)*x u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact ((continuousOn_const.mul hg).mul (hx.pow 2)).add
      (((continuousOn_const.mul hg).sub hw).mul hx)
  have hm : -m =
      (∫ u in (0 : ℝ)..T, (T-u)^2 * (c₀ + A*x u + q*(x u)^2)) -
        (∫ u in (0 : ℝ)..T, W u * (x u - s₀)) := by linarith
  rw [hm, ← he, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi₁ hi₂, ← intervalIntegral.integral_add hi₃ hi₄,
      ← intervalIntegral.integral_add (hi₃.add hi₄) hi₅]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  ring

/-- Terminal exponential, using the right-hand side of the bracket in (11). -/
def DD (T l v : ℝ) (σ : Ω → ℝ → ℝ) (m : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(l * m ω) - (1/2) * l^2 * v^2 *
    (∫ u in (0 : ℝ)..T, (T-u)^4 * (σ ω u)^2))

/-- The remaining stochastic inputs for a fixed shift. The path family σ
    is fixed across the measures. Equivalence is more than is needed here. -/
def Tilt (T s₀ c₀ A q l v : ℝ) (W : ℝ → ℝ) (σ : Ω → ℝ → ℝ) : Prop :=
  ∃ (ν : Measure Ω) (m : Ω → ℝ), IsProbabilityMeasure ν ∧
    (∀ᵐ ω ∂ν, Tested T s₀ c₀ A q W (σ ω) (m ω)) ∧
    Stopped ν (DD T l v σ m) 1

theorem Tilt.realise {T s₀ c₀ A q l v : ℝ} {W : ℝ → ℝ} {σ : Ω → ℝ → ℝ}
    (h : Tilt T s₀ c₀ A q l v W σ) (hT : 0 < T) (hw : ContinuousOn W (Icc 0 T)) :
    ∃ (E : (Ω → ℝ) → ℝ) (x : Ω → ℝ → ℝ) (m : Ω → ℝ) (G : Set Ω),
      (∀ ω ∈ G, ContinuousOn (x ω) (Icc 0 T) ∧ ∀ u ∈ Icc 0 T, 0 ≤ x ω u) ∧
      (∀ ω ∈ G, -m ω = s₀ * (∫ u in (0 : ℝ)..T, W u) + c₀ * T^3 / 3 +
        ∫ u in (0 : ℝ)..T, (q*(T-u)^2*(x ω u)^2 + (A*(T-u)^2-W u)*x ω u)) ∧
      E (DD T l v x m) ≤ 1 ∧
      ∀ (c : ℝ) (X : Ω → ℝ), (∀ ω ∈ G, c ≤ X ω) → c ≤ E X := by
  obtain ⟨ν, m, hν, ht, hd⟩ := h
  obtain ⟨hi, hle⟩ := hd.bound zero_le_one
  obtain ⟨E, hE, hmono⟩ := extend_on_good ht
  refine ⟨E, σ, m, {ω | Tested T s₀ c₀ A q W (σ ω) (m ω)}, ?_, ?_, ?_, hmono⟩
  · intro ω hω
    exact ⟨hω.1, hω.2.1⟩
  · intro ω hω
    exact Tested.balance hω hT hw
  · rwa [hE _ hi]

theorem weight_continuous (p : ModelParams) : ContinuousOn p.W₂ (Icc 0 p.T) := by
  have h : ContinuousOn (fun u : ℝ => p.T-u) (Icc 0 p.T) :=
    continuousOn_const.sub continuousOn_id
  have he : ContinuousOn (fun u => (2:ℝ)*(p.T-u)^(2-p.α)/Real.Gamma (3-p.α))
      (Icc 0 p.T) :=
    (continuousOn_const.mul
      (h.rpow_const (fun _ _ => Or.inr (by linarith [p.α_le_one])))).div_const _
  exact he.congr (fun _ hu => resolvent_test_weight_eq p hu.2)

/-- Conditional fractional result for an actual integral. No abstract
    supermartingale inequality or terminal DD bound appears as an input. -/
theorem fractional_expectation (p : ModelParams) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (S : Ω → ℝ) (S₀ : ℝ) (h₀ : 0 < S₀) (σ : Ω → ℝ → ℝ)
    (price : Stopped Q S S₀)
    (shift : (∫ ω, S ω ∂Q) = S₀ → ∀ M : ℝ, 0 < p.A_M M →
      Tilt p.T p.σ₀ p.c₀ (p.A_M M) p.q p.lam p.ϑ p.W₂ σ) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨hi, hle⟩ := price.bound h₀.le
  let I : VolterraMartingaleInterface p :=
    { Ω := Ω
      E_S_T := ∫ ω, S ω ∂Q
      S₀ := S₀
      hS₀_pos := h₀
      supermartingale_le := hle
      tilted_system := fun he M hM =>
        (shift he M hM).realise p.hT_pos (weight_continuous p) }
  exact ⟨hi, conjecture_4_5 p I⟩

/-- The analogous conditional result for Theorem 3. -/
theorem general_expectation (g : GeneralKernelParams) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (S : Ω → ℝ) (S₀ : ℝ) (h₀ : 0 < S₀) (σ : Ω → ℝ → ℝ)
    (price : Stopped Q S S₀)
    (shift : (∫ ω, S ω ∂Q) = S₀ → ∀ M : ℝ, 0 < g.A_M M →
      Tilt g.T g.σ₀ g.c₀ (g.A_M M) g.q g.lam g.ϑ g.W₂ σ) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  obtain ⟨hi, hle⟩ := price.bound h₀.le
  let I : GeneralVolterraMartingaleInterface g :=
    { Ω := Ω
      E_S_T := ∫ ω, S ω ∂Q
      S₀ := S₀
      hS₀_pos := h₀
      supermartingale_le := hle
      tilted_system := fun he M hM =>
        (shift he M hM).realise g.hT_pos g.W₂_continuousOn }
  exact ⟨hi, general_kernel_theorem_3 g I⟩

end RoughLogSVAudit
