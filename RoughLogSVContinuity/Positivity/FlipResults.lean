import RoughLogSVContinuity.Positivity.FlipMoment

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace ChangeSign
open Paper General
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

lemma stock (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0) (S₀ : ℝ) (hv : Nice ℱ v) :
    ∃ S, PEq hB T S₀ v S ∧ Nice ℱ S := by
  have hs := price_solves hB hw h0 T S₀ hv
  obtain ⟨M,_,ha,hc,hz,_,he⟩ := hs.2.exists_isLocalMartingale h0 hw
  let U : Proc Ω := fun t ω => S₀ + M t ω
  have hu : ∀ᵐ ω ∂μ, ∀ t ≤ T, price hB T S₀ hv t ω = U t ω := by
    filter_upwards [he,hs.1] with ω h h' t ht
    simpa only [min_eq_left ht,h',AdaptedDrift.driftPath,integral_zero,add_zero,U] using h t
  refine ⟨U,⟨ae_of_all _ (fun ω => by simp only [U,hz,add_zero]),
    hs.2.congr hu (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩,
    ⟨fun t => stronglyMeasurable_const.add (ha t),fun ω => continuous_const.add (hc ω)⟩⟩
  intro j
  filter_upwards [hu] with ω h
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
  rw [h s h'.2]

/-- This time a continuous pair exists. It is impossible to make
the volatility nonnegative, even just at both dates 1 and 2. -/
theorem sign_failure (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    (∃ (v S : Proc Ω) (hv : Nice ℱ v), Nice ℱ S ∧ volatilityEq d hB hv ∧
      PEq hB (horizon d) 1 v S ∧ (∀ᵐ ω ∂μ, ∀ t ≤ horizon d, 0 < S t ω) ∧
      (∀ᵐ ω ∂μ, μ[v 2 | ℱ 1] ω = 2 - v 1 ω) ∧
      5 ≤ second μ v 1 ∧ 0 < μ {ω | v 1 ω < 0 ∨ v 2 ω < 0} ∧
      (∀ v' (hv' : Nice ℱ v') S', volatilityEq d hB hv' → PEq hB (horizon d) 1 v' S' →
        ∀ᵐ ω ∂μ, ∀ t ≤ horizon d, v t ω = v' t ω ∧ S t ω = S' t ω)) ∧
    (∀ v' (hv' : Nice ℱ v'), volatilityEq d hB hv' → ¬ Nonnegative μ (horizon d) v') ∧
    (∀ v' S', ¬ General.Solution d hB 1 v' S') := by
  obtain ⟨v,hv,hx,hm⟩ := exists_signed hB hw h0
  have he := solves hw hv hx
  obtain ⟨S,hs,hn⟩ := stock hB hw h0 (horizon d) 1 hv
  have ha := negative hw hv hx hm
  have hbad : ∀ v' (hv' : Nice ℱ v'), volatilityEq d hB hv' → ¬ Nonnegative μ (horizon d) v' := by
    intro v' hv' he' hh
    apply ha
    filter_upwards [Barrier.vol_unique_general hw hv hv' he he',hh] with ω h h'
    have h1 := one_le_two.trans_eq horizon_two.symm
    have h2 := horizon_two.ge
    rw [h _ h1,h _ h2]
    exact ⟨h' 1 h1,h' 2 h2⟩
  refine ⟨⟨v,S,hv,hn,he,hs,?_,backwards hw hv hx hm,second_lower hw hv hx hm,?_,
    fun _ hv' _ he' hs' => Barrier.pair_unique hw hv hv' he he' hs hs'⟩,hbad,
    fun _ _ hh => hbad _ hh.vol hh.eqn hh.nonneg⟩
  · filter_upwards [price_representation hw hv hs] with ω h t ht
    rw [h t ht,price]
    exact mul_pos zero_lt_one (Real.exp_pos _)
  · by_contra! h
    apply ha
    rw [ae_iff]
    simpa only [not_and_or,not_le] using nonpos_iff_eq_zero.mp h

theorem constructed :
    IsFiniteMeasure d.L ∧ d.K = step ∧ horizon d = 2 ∧ d.σ₀ = 1 ∧ d.θ = 1 ∧
    d.κ₁ = 0 ∧ d.κ₂ = 0 ∧ d.β = 1 ∧ d.ε = 0 ∧
    ∃ (Ω' : Type) (m : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (F : Filtration ℝ≥0 m) (W : Fin 2 → Proc Ω') (hW : IsBrownianFamily W F Q),
      (∀ j ω, Continuous fun t => W j t ω) ∧ (∀ j ω, W j 0 ω = 0) ∧
      nullsAlg m Q ≤ F 0 ∧
      (∃ (v S : Proc Ω') (hv : Nice F v), Nice F S ∧ volatilityEq d hW hv ∧
        PEq hW (horizon d) 1 v S ∧ 0 < Q {ω | v 1 ω < 0 ∨ v 2 ω < 0}) ∧
      (∀ v S, ¬ General.Solution d hW 1 v S) := by
  obtain ⟨Ω',m,Q,hQ,F,W,hW,hw,hz⟩ := RoughLogSVStochastic.exists_two_brownian_family
  have h0 : nullsAlg m Q ≤ (ItoLocalMartingale.nullAugmentation F Q) 0 := le_sup_right
  obtain ⟨⟨v,S,hv,hs,he,hp,_,_,_,hf,_⟩,_,hh⟩ := sign_failure hW.nullAugmentation hw h0
  exact ⟨(inferInstance : IsFiniteMeasure resolver),rfl,horizon_two,rfl,rfl,rfl,rfl,rfl,rfl,
    Ω',m,Q,hQ,_,W,hW.nullAugmentation,hw,hz,h0,⟨v,S,hv,hs,he,hp,hf⟩,hh⟩

end ChangeSign
