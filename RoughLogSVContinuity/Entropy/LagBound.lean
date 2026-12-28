import RoughLogSVContinuity.Entropy.Translated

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

lemma at_pos (hc : CM k) (hn : Nonzero k) (t u : ℝ≥0) : 0 ≤ lagAt k t u := by
  rcases lt_or_ge u t with h|h
  · rw [lagAt,onAxis_pos _ (tsub_pos_of_lt h)]
    exact ((cm_order hc hn).1 _ (NNReal.coe_pos.mpr (tsub_pos_of_lt h))).le
  rw [off_lag k h]

lemma lag_mod (hk : LocSq k) (hc : CM k) (hn : Nonzero k) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ u, (lagAt k t u - lagAt k s u)^2 ∂timeMeasureT T) ≤ 2 * E k (t-s) := by
  have ha := lag_lp hk ht
  have hb := lag_lp hk (hst.trans ht)
  have hi : Integrable (piece k t s) (timeMeasureT T) := ha.integrable_sq.indicator measurableSet_Ioi
  have hu : ∀ᵐ u ∂timeMeasure, u ≠ s := by rw [ae_iff];simp
  refine le_trans (b := ∫ u, (lagAt k s u)^2 - (lagAt k t u)^2 +
    2 * piece k t s u ∂timeMeasureT T) ?_ ?_
  · refine integral_mono_ae (ha.sub hb).integrable_sq
      ((hb.integrable_sq.sub ha.integrable_sq).add (hi.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae hu] with u h
    rcases h.lt_or_gt with hs|hs
    · have hh : lagAt k t u ≤ lagAt k s u := by
        rw [lagAt,lagAt,onAxis_pos _ (tsub_pos_of_lt (hs.trans_le hst)),onAxis_pos _ (tsub_pos_of_lt hs)]
        exact (cm_order hc hn).2 (NNReal.coe_pos.mpr (tsub_pos_of_lt hs))
          (NNReal.coe_pos.mpr (tsub_pos_of_lt (hs.trans_le hst))) (NNReal.coe_le_coe.mpr (tsub_le_tsub_right hst _))
      rw [piece,indicator_of_notMem (show u ∉ Ioi s from not_lt.mpr hs.le)]
      nlinarith [mul_le_mul_of_nonneg_left hh (at_pos hc hn t u)]
    rw [piece,indicator_of_mem (show u ∈ Ioi s from hs),off_lag k hs.le]
    exact le_of_eq (by ring)
  rw [integral_add (f := fun u => lagAt k s u ^ 2 - lagAt k t u ^ 2) (hb.integrable_sq.sub ha.integrable_sq) (hi.const_mul 2),
    integral_sub hb.integrable_sq ha.integrable_sq,integral_const_mul,
    lag_e hk (hst.trans ht),lag_e hk ht,part_e hk hst ht]
  linarith [e_mono hk hst]

lemma sm_cm (hc : CM k) (m : ℕ) : CM (smooth k m) := by
  intro t ht
  have hh := hc _ (add_pos ht (off_pos m))
  refine ⟨hh.1.comp t (contDiffAt_id.add contDiffAt_const),fun j => ?_⟩
  unfold smooth
  rw [iteratedDeriv_comp_add_const]
  exact hh.2 j

lemma sm_ne (hc : CM k) (hn : Nonzero k) (m : ℕ) : Nonzero (smooth k m) :=
  ⟨1,one_pos,((cm_order hc hn).1 _ (add_pos one_pos (off_pos m))).ne'⟩

lemma sm_low (hc : CM k) (hn : Nonzero k) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    |smooth k m x| ≤ |k x| := by
  have h := cm_order hc hn
  rw [smooth,abs_of_pos (h.1 _ (add_pos hx (off_pos m))),abs_of_pos (h.1 _ hx)]
  exact h.2 hx (add_pos hx (off_pos m)) (le_add_of_nonneg_right (off_pos m).le)

lemma sm_sq (hk : LocSq k) (hc : CM k) (hn : Nonzero k) (m : ℕ) : LocSq (smooth k m) := by
  intro t ht
  have h : ContinuousOn (smooth k m) (Icc 0 t) := by
    intro x hx
    have h' : ContinuousAt (fun x : ℝ => x + off m) x := by fun_prop
    exact ((hc _ (add_pos_of_nonneg_of_pos hx.1 (off_pos m))).1.continuousAt.comp (f := fun x : ℝ => x + off m) h').continuousWithinAt
  refine (hk t ht).mono (h.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 0 by rw [ae_iff];simp)] with x hx hne
  exact sm_low hc hn m (lt_of_le_of_ne hx.1 hne.symm)

lemma sm_e (hk : LocSq k) (hc : CM k) (hn : Nonzero k) (m : ℕ) (t : ℝ≥0) :
    E (smooth k m) t ≤ E k t := by
  refine integral_mono_ae (squ (sm_sq hk hc hn m) t).integrable_sq (squ hk t).integrable_sq ?_
  filter_upwards [ae_open t] with s hs
  exact sq_le_sq.mpr (sm_low hc hn _ (NNReal.coe_pos.mpr hs.1))

end Entropy
