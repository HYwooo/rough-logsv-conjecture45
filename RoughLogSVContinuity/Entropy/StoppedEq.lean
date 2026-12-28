import RoughLogSVContinuity.Entropy.RegularPaths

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

variable {C : RegularSV.Coeff} {X Y : Vol Ω} {j : Fin 2} {ω : Ω}
namespace Sol
variable (z : Sol C k hB m X)
include z

lemma eqn (hw : ∀ j ω, Continuous fun s => B j s ω) (ht : t ≤ T) (R : ℝ) :
    ∀ᵐ ω ∂μ, t ≤ stop T R X ω →
      coord X t ω = C.σ₀ + trend C k m X T t ω + z.out T R t ω := by
  have h (j : Fin 2) := back (hW := hB.filtered j) (hw j) (z.ino T R t j) ht
    (fun s hs ω => by simp [noiseIn,lagM',min_eq_left ht,off_lag _ hs.le])
  have h' (j : Fin 2) := localItoMod_eq_until (hB.filtered j) (hw j)
    ((z.eq T).diffusion t ht () j) ((z.ino T R t j).mono_horizon ht) (z.st T R)
    (ae_of_all _ fun ω s _ hs => by
      simp only [noiseIn,min_eq_left ht,stopFactor_apply,ite_eq_left hs,one_mul];rfl)
  filter_upwards [(z.eq T).equation t ht,ae_all_iff.mpr h,ae_all_iff.mpr h'] with ω he hb he' hh
  have hd : trend C k m X T t ω = ∫ s in Ioc 0 t,
      convCoeff (onAxis (smooth k m)) (RegularSV.b C) t s (X s ω) () ∂timeMeasure :=
    narrow (f := fun s => lagM' k m t s * driftIn C X s ω) ht
      (fun s hs => by simp [lagM',off_lag _ hs.le])
  rw [coord,he (),hd,out]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (he' j _ le_rfl hh).trans (hb j).symm)

lemma qdiff (hs : s ≤ t) (ht : t ≤ T) (hd : t-s ≤ rad n) (_hR : 0 < R)
    (j : Fin 2) (ω : Ω) :
    qv (fun u ω => noiseIn C k m X T R j t u ω - noiseIn C k m X T R j s u ω) T ω ≤
        (gain C * R)^2 * (2*E k (rad n)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (z.lmod hs ht hd) (sq_nonneg (gain C*R)))
  rw [← integral_const_mul]
  have hh := (z.ino T R t j).sub (z.ino T R s j)
  refine integral_mono_ae (hh.integrable_sq ω)
    (((z.ls ht).sub (z.ls (hs.trans ht))).integrable_sq.const_mul _) ?_
  filter_upwards [ae_open T] with u hu
  simp only [noiseIn,min_eq_left ht,min_eq_left (hs.trans ht),← mul_sub,← sub_mul,
    stopFactor_apply]
  split_ifs with h
  · rw [one_mul,mul_pow,mul_comm]
    have ha : |input C X j u ω| ≤ gain C * R := by
      rw [input,one_mul,abs_mul,mul_comm]
      exact mul_le_mul (amp_le _ _) (z.small hu.1 h) (abs_nonneg _) (gp _).le
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (ha.trans (le_abs_self _))) (sq_nonneg _)
  simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  positivity

end Sol

end Entropy
