import RoughLogSVContinuity.Entropy.ExampleEnergy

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

namespace Example
variable {n i : ℕ}

lemma bracket {h : ℝ≥0} (hp : 0 < h) (hh : h ≤ rad n) :
    ∃ m ≥ n, rad (m+1) ≤ h ∧ h ≤ rad m := by
  have h' : ∃ j, rad j < h := (rlim.eventually_lt_const hp).exists
  have h0 := Nat.find_spec h'
  have h1 : n < Nat.find h' := lt_of_not_ge fun hg => h0.not_ge (hh.trans (ranti hg))
  refine ⟨Nat.find h' - 1,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact h0.le
  exact le_of_not_gt (Nat.find_min h' (by omega))

theorem logarithmic : LogReal rough := by
  apply (log_real_iff admissible.1).mpr
  have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := (((hs.const_mul (4*cost)).pow 2).const_mul (128 * Real.log 2))
  simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually_lt_const hε)
  filter_upwards [show ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (rp N))] with h hp hh
  obtain ⟨j,hj,hl,hu⟩ := bracket hp (le_of_lt hh)
  have h1 : (h:ℝ) ≤ 1 := by exact_mod_cast hu.trans (rle _)
  have h2 : 1/(h:ℝ) ≤ speed (j+1) := by
    have hh' := NNReal.coe_le_coe.mpr hl
    rw [rco] at hh'
    rw [one_div,inv_le_comm₀ (NNReal.coe_pos.mpr hp) (speed_pos _)]
    exact hh'
  have hl' := Real.log_nonneg ((one_le_div (NNReal.coe_pos.mpr hp)).mpr h1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (energy_pos rough h) hl')]
  exact lt_of_le_of_lt ((mul_le_mul (E_le admissible.1 hu (rle _))
    (Real.log_le_log (by positivity) h2) hl' (energy_pos _ _)).trans (tail_bound j)) (hN j hj)

theorem counterexample (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ k, CM k ∧ Nonzero k ∧ LogReal k ∧ ∃ hk : LocSq k, ¬ HasVol p hk hB :=
  ⟨rough,admissible.2.1,admissible.2.2,logarithmic,admissible.1,impossible p hB hw h0⟩

end Example

end Entropy
