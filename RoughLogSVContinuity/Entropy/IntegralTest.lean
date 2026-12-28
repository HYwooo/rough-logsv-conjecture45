import RoughLogSVContinuity.Entropy.DyadicIntegral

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

/-- An integral test on the real line, without any choice of mesh. -/
def depth (k : ℝ → ℝ) (h : ℝ) := Real.sqrt (∫ s in Ioc 0 h, k s ^ 2)
def curve (k : ℝ → ℝ) (x : ℝ) := depth k (Real.exp (-(x^2)))
def IntegralTest (k : ℝ → ℝ) := LocSq k ∧ IntegrableOn (curve k) (Ioi 1)

lemma depth_mono (hk : LocSq k) {u v : ℝ} (hv : 0 < v) (hu : u ≤ v) :
    depth k u ≤ depth k v :=
  Real.sqrt_le_sqrt (setIntegral_mono_set ((hk v hv).integrable_sq.mono_measure
    (Measure.restrict_mono_set _ Ioc_subset_Icc_self)) (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hx => Ioc_subset_Ioc_right hu hx))

lemma curve_anti (hk : LocSq k) : AntitoneOn (curve k) (Ici 1) := by
  intro x hx y _ h
  have hx' : 1 ≤ x := hx
  exact depth_mono hk (Real.exp_pos _) (Real.exp_le_exp.mpr
    (neg_le_neg (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ x) h 2)))

lemma radius_sandwich (n : ℕ) :
    Real.exp (-(price (n+3)^2)) ≤ (rad n:ℝ) ∧
    (rad n:ℝ) ≤ Real.exp (-(price n^2)) := by
  have h : Real.log (rad n:ℝ) = -(32 * Real.log 2 * price n^2) := by
    rw [psq,radius_real,Real.log_inv,Real.log_pow,L]
    push_cast;ring
  have h0 := NNReal.coe_pos.mpr (rp n)
  rw [← Real.le_log_iff_exp_le h0,← Real.log_le_iff_le_exp h0,h,
    show price (n+3) = price n * 8 by unfold price;rw [pow_add];norm_num]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 2 by linarith [Real.log_two_lt_d9])
      (sq_nonneg (price n))]
  · nlinarith only [mul_le_mul_of_nonneg_right (show 1/32 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (sq_nonneg (price n))]

theorem integral_iff : IntegralTest k ↔ Analytic k := by
  have hs (hk : LocSq k) := dyadic (curve_anti hk) (fun x => Real.sqrt_nonneg _)
  constructor
  · rintro ⟨hk,hi⟩
    refine ⟨hk,Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((hs hk).mp hi)⟩
    rw [← radius_real]
    exact mul_le_mul_of_nonneg_left (depth_mono hk (Real.exp_pos _) (radius_sandwich i).2) (pp _).le
  rintro ⟨hk,hw⟩
  refine ⟨hk,(hs hk).mpr ?_⟩
  apply (summable_nat_add_iff 3).mp
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pp _).le (Real.sqrt_nonneg _))
    (fun i => ?_) (hw.mul_left 8)
  have hp : price (i+3) = 8*price i := by unfold price;rw [pow_add];ring
  rw [← radius_real,← mul_assoc,← show price (i+3) = 8*(2:ℝ)^i from hp]
  exact mul_le_mul_of_nonneg_left (depth_mono hk (NNReal.coe_pos.mpr (rp i))
    (radius_sandwich i).1) (pp _).le

end Entropy
