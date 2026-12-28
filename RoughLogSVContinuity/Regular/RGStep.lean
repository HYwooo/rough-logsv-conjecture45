/-
Partly adapted from MathFinLib/Probability/Brownian/SDE/VolterraExistence.lean.
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes include inhomogeneous forcing and a bound for different kernels.
-/
import RoughLogSVContinuity.Regular.RGResidual

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
open Paper Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {X Y : Vol Ω} {p : Coeff} {n : ℕ} {L A C : ℝ≥0∞} {k g w : ℝ≥0 → ℝ}

abbrev Full (p : Coeff) (k : ℝ≥0 → ℝ) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff k (b p)) (convCoeff k (a p)) T (forcing p) X
abbrev Truncated (p : Coeff) (n : ℕ) (g : ℝ≥0 → ℝ) (hB : IsBrownianFamily B ℱ μ)
    (T : ℝ≥0) (Y : Vol Ω) :=
  IsVolterraSolution hB (convCoeff g (bc p n)) (convCoeff g (a p)) T (forcing p) Y

def Estimate (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (C : ℝ≥0∞) :=
  ∀ t ≤ T, ∀ (d : ℝ≥0 → Ω → ℝ) (f : Fin 2 → ℝ≥0 → Ω → ℝ)
      (A : ℝ≥0 → Ω → ℝ≥0∞), Measurable (Function.uncurry A) →
      (∀ s ω, ‖d s ω‖ₑ ≤ A s ω) → (∀ j s ω, ‖f j s ω‖ₑ ≤ A s ω) →
      ∀ hf : ∀ j, PathwiseSquareIntegrable ℱ t (f j),
      (∫⁻ ω, ‖(∫ s in Ioc 0 t, d s ω ∂timeMeasure)
          + ∑ j, localItoMod (hB.filtered j) (hf j) t ω‖ₑ ^ 2 ∂μ)
        ≤ C * ∫⁻ s in Ioc 0 t, ∫⁻ ω, A s ω ^ 2 ∂μ ∂timeMeasure

lemma state_norm (x : State) : ‖x‖ₑ = ‖x ()‖ₑ := by
  refine le_antisymm (pi_eBound fun i => ?_) (eNorm_le_iff_norm_le.mpr (norm_le_pi_norm _ _))
  cases i; exact le_rfl

set_option maxHeartbeats 500000 in
lemma stopped_step (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hEst : Estimate hB T C) (hb : ClipBound p n T A L)
    (hk : Measurable k) (hg : Measurable g) (hw' : Measurable w)
    (hle : ∀ r, ‖g r‖ₑ ≤ ‖w r‖ₑ) (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T)
    (hτb : ∀ ω s, 0 < s → s ≤ τ ω → ‖X s ω‖ ≤ n)
    (hx : Full p k hB T X) (hy : Truncated p n g hB T Y) (t : ℝ≥0) (ht : t ≤ T) :
    loss μ τ X Y t ≤ C * ∫⁻ s in Ioc 0 t,
      ∫⁻ ω, envelope t k g w A L τ X Y s ω ^ 2 ∂μ ∂timeMeasure := by
  let d := fun s ω => stopFactor τ (s,ω) *
    (convCoeff k (b p) t s (X s ω) () - convCoeff g (bc p n) t s (Y s ω) ())
  let f := fun j s ω => stopFactor τ (s,ω) *
    (convCoeff k (a p) t s (X s ω) () j - convCoeff g (a p) t s (Y s ω) () j)
  have hsub (j : Fin 2) := (hx.diffusion t ht () j).sub (hy.diffusion t ht () j)
  have hf (j : Fin 2) : PathwiseSquareIntegrable ℱ t (f j) := (hsub j).stopFactor_mul hτ
  have hd : Measurable (Function.uncurry (diff τ X Y)) := by
    have hm : Measurable (Function.uncurry fun s ω => X s ω - Y s ω) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω => (hx.continuous ω).sub (hy.continuous ω))
        (fun s => (((hx.adapted s).sub (hy.adapted s)).mono (ℱ.le s)).measurable)
    exact ((measurable_stopFactor hτ).mono ℱ.predictable_le_prod le_rfl).smul hm
  have he : Measurable (Function.uncurry (envelope t k g w A L τ X Y)) := by
    have hv : Measurable (fun z : ℝ≥0 × Ω => t - z.1) := by fun_prop
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
      (((((hk.sub hg).comp hv).eNorm).mul_const A).add
        ((((hw'.comp hv).eNorm).mul_const L).mul hd.eNorm))
  refine le_trans ?_ (hEst t ht d f _ he ?_ ?_ hf)
  · have h3 (j : Fin 2) := localItoMod_sub (hB.filtered j) (hw j)
      (hx.diffusion t ht () j) (hy.diffusion t ht () j) (hsub j)
    have h4 (j : Fin 2) := localItoMod_eq_until (hB.filtered j) (hw j) (hsub j) (hf j) hτ
      (ae_of_all _ fun ω s _ hs => by simp only [f,stopFactor_apply,ite_eq_left hs,one_mul])
    apply lintegral_mono_ae
    filter_upwards [hx.equation t ht,hy.equation t ht,ae_all_iff.mpr h3,ae_all_iff.mpr h4]
      with ω h1 h2 h3' h4'
    by_cases hh : t ≤ τ ω
    · have hdrift : (∫ s in Ioc 0 t, d s ω ∂timeMeasure) =
          (∫ s in Ioc 0 t, convCoeff k (b p) t s (X s ω) () ∂timeMeasure) -
          (∫ s in Ioc 0 t, convCoeff g (bc p n) t s (Y s ω) () ∂timeMeasure) := by
        rw [← integral_sub (hx.drift t ht () ω) (hy.drift t ht () ω)]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
          simp only [d,stopFactor_apply,ite_eq_left (hs.2.trans hh),one_mul]
      have hnoise : ∑ j, localItoMod (hB.filtered j) (hf j) t ω =
          (∑ j, localItoMod (hB.filtered j) (hx.diffusion t ht () j) t ω) -
          ∑ j, localItoMod (hB.filtered j) (hy.diffusion t ht () j) t ω := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← h4' j t le_rfl hh,h3' j t le_rfl]
      rw [diff,stopFactor_apply,ite_eq_left hh,one_smul,state_norm,Pi.sub_apply,
        h1 (),h2 (),hdrift,hnoise,add_assoc,add_assoc,add_sub_add_left_eq_sub,
        add_sub_add_comm]
    · simp [diff,stopFactor_apply,hh]
  · intro s ω
    simp only [d,envelope,stopFactor_apply,diff]
    by_cases hz : s = 0
    · simp [hz]
    rw [ite_eq_right hz]
    split_ifs with hs
    · rw [one_mul,one_smul]
      obtain ⟨ha,_,hd,_⟩ := hb s (hs.trans (hτT ω)) (X s ω) (Y s ω) (hτb _ _ (pos_of_ne_zero hz) hs)
      rw [mul_assoc ‖w (t-s)‖ₑ]
      simp only [convCoeff,Pi.smul_apply,smul_eq_mul]
      exact Euler.one_channel (hle _) (by rw [state_norm] at ha; exact ha)
        (by rw [state_norm] at hd; exact hd)
    · simp
  · intro j s ω
    simp only [f,envelope,stopFactor_apply,diff]
    by_cases hz : s = 0
    · simp [hz]
    rw [ite_eq_right hz]
    split_ifs with hs
    · rw [one_mul,one_smul]
      obtain ⟨_,ha,_,hd⟩ := hb s (hs.trans (hτT ω)) (X s ω) (Y s ω) (hτb _ _ (pos_of_ne_zero hz) hs)
      have hpi (z : Unit → Fin 2 → ℝ) : ‖z () j‖ₑ ≤ ‖z‖ₑ :=
        eNorm_le_iff_norm_le.2 ((norm_le_pi_norm (z ()) j).trans (norm_le_pi_norm z ()))
      rw [mul_assoc ‖w (t-s)‖ₑ]
      simp only [convCoeff,Pi.smul_apply,smul_eq_mul]
      exact Euler.one_channel (hle _) ((hpi _).trans ha) ((hpi _).trans hd)
    · simp

end RegularSV
