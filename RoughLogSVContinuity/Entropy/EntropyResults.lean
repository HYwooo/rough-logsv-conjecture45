import RoughLogSVContinuity.Entropy.TailEquivalence

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

theorem integral_stronger (h : IntegralTest k) : LogReal k := by
  apply log_iff.mpr
  have hh : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hl := (tendsto_integral_Ioi_zero (f := curve k) (μ := volume) hh).const_mul 2
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact (eventually_ge_atTop (0:ℝ)).mono fun x hx => mul_nonneg hx (Real.sqrt_nonneg _)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx1 : 1 ≤ x/2 := by linarith
  have hx2 : x/2 ≤ x := by linarith
  have hi := h.2.mono_set (Ioi_subset_Ioi hx1)
  have hb : (∫ _ in Ioc (x/2) x, curve k x) ≤ ∫ u in Ioi (x/2), curve k u :=
    le_trans (setIntegral_mono_on (integrable_const _) (hi.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc (fun u hu => curve_anti h.1 (hx1.trans hu.1.le) (hx1.trans hx2) hu.2))
      (setIntegral_mono_set hi (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ h => h.1))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hx2,smul_eq_mul] at hb
  linarith only [hb]

/-- An explicit separation of the integral and logarithmic tests. -/
theorem gap :
    CM Example.rough ∧ Nonzero Example.rough ∧ LocSq Example.rough ∧
    LogReal Example.rough ∧ ¬ IntegralTest Example.rough :=
  ⟨Example.admissible.2.1,Example.admissible.2.2,Example.admissible.1,Example.logarithmic,
    fun h => Example.divergent ((test_iff h.1).mp ((test_real h.1).mpr (integral_iff.mp h)))⟩

theorem continuous_iff_integral (hc : CM k) (hn : Nonzero k)
    (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    (∃ hk : LocSq k, HasVol p hk hB) ↔ IntegralTest k :=
  (exact_volatility hc hn p hB hw h0).trans integral_iff.symm

theorem equation_one_iff_integral (hc : CM k) (hn : Nonzero k)
    (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hp : 0 < S₀) :
    WellPosed k p hB S₀ ↔ IntegralTest k :=
  (exact_equation_one hc hn p hB hw hz h0 hp).trans integral_iff.symm

theorem realized :
    ∃ (Ω' : Type) (m : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (F : Filtration ℝ≥0 m) (W : Fin 2 → Proc Ω') (hW : IsBrownianFamily W F Q),
      (∀ j ω, Continuous fun t => W j t ω) ∧ (∀ j ω, W j 0 ω = 0) ∧
      nullsAlg m Q ≤ F 0 ∧
      (∃ k, OutsidePowers k ∧ IntegralTest k ∧ ∀ p, WellPosed k p hW 1) ∧
      (∀ p, ¬ HasVol p Example.admissible.1 hW) := by
  obtain ⟨Ω',m,Q,hQ,F,W,hW,hw,hz,h0,⟨g,hg,hx⟩,_⟩ := Criterion.witness
  have hh (p : Model) := equation_one_iff_integral hg.1 hg.2.1 p hW hw hz h0 one_pos
  have h := (hh _).mp hx
  exact ⟨Ω',m,Q,hQ,F,W,hW,hw,hz,h0,⟨g,hg,h,fun p => (hh p).mpr h⟩,
    fun p => Example.impossible p hW hw h0⟩

end Entropy
