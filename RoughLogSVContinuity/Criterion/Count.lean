import RoughLogSVContinuity.Criterion.Loss

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

lemma count_bound {d : ℝ≥0} (hd : 0 < d) (hh : 0 < h) (ha : 0 < a)
    {F : ℝ≥0 → ℝ} (h0 : F 0 ≤ 1) (hp : ∀ t, 0 ≤ F t)
    (hs : ∀ s t, s ≤ t → t ≤ d → t-s = h →
      1 ≤ 64 * Real.exp (144/a) * (F s - F t)) :
    a * Real.log (1/(h:ℝ)) ≤ 144 + a * Real.log (65/(d:ℝ)) := by
  let N := ⌊(d:ℝ)/(h:ℝ)⌋₊
  let f := fun n : ℕ => (n:ℝ≥0)*h
  let C := 64 * Real.exp (144/a)
  have hC : 0 < C := by unfold C; positivity
  have hh' := NNReal.coe_pos.mpr hh
  have hd' := NNReal.coe_pos.mpr hd
  have he : f N ≤ d := by
    rw [← NNReal.coe_le_coe,show f N = (N:ℝ≥0)*h from rfl,NNReal.coe_mul,NNReal.coe_natCast,
      ← le_div_iff₀ hh']
    exact Nat.floor_le (by positivity)
  have hm : Monotone f := fun i j h => mul_le_mul' (Nat.cast_le.mpr h) le_rfl
  have step (i : ℕ) (hi : i ≤ N) : (i:ℝ) ≤ C * (F 0 - F (f i)) := by
    induction i with
    | zero => simp [f]
    | succ i ih =>
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 : 1 ≤ C * (F (f i)-F (f (i+1))) :=
        hs _ _ (hm (Nat.le_succ _)) ((hm hi).trans he) (by simp [f,add_mul])
      rw [Nat.cast_succ]
      linarith
  have hN : (N:ℝ) ≤ C := (step N le_rfl).trans
    (mul_le_of_le_one_right hC.le ((sub_le_self _ (hp _)).trans h0))
  have h3 : (d:ℝ)/h ≤ 65 * Real.exp (144/a) := by
    have hb : (d:ℝ)/h < (N:ℝ)+1 := Nat.lt_floor_add_one _
    unfold C at hN
    linarith [Real.one_le_exp (show 0 ≤ 144/a by positivity)]
  have h4 : Real.log (1/(h:ℝ)) ≤ 144/a + Real.log (65/(d:ℝ)) := by
    rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add,Real.exp_log (by positivity)]
    field_simp at h3 ⊢
    linarith
  exact (mul_le_mul_of_nonneg_left h4 ha.le).trans_eq (by field_simp)

end Criterion
