import RoughLogSVContinuity.Entropy.TwoStopped
import RoughLogSVContinuity.Entropy.SmoothLoss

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

def earlier (T : ℝ≥0) (N : ℕ) (X Y : Vol Ω) (ω : Ω) :=
  min (stop T N X ω) (stop T N Y ω)

lemma joint (z : Sol C k hB m X) (w : Sol C k hB i Y) (T : ℝ≥0) (N : ℕ) :
    IsStop ℱ (earlier T N X Y) := (z.st _ _).min_of_isStop (w.st _ _)

lemma stability2 (a : Kernel k) (C : RegularSV.Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (T : ℝ≥0) (n : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {m i X Y}, Sol C k hB m X → Sol C k hB i Y →
      ∀ t, 0 < t → t ≤ T → loss μ (earlier T n X Y) X Y t ≤ D * sep k T m i := by
  obtain ⟨P,hP,hEst⟩ := scalar_estimate hB hw T
  obtain ⟨A,L,hA,hL,hb⟩ := clip_bound C n T
  have hw' := axis_meas a.cm
  obtain ⟨R,hR,hr⟩ := convolution_estimate (hw'.eNorm.pow_const 2)
    (fun _ => by finiteness) (ws_fin a.sq T) (c := P*(4*L^2)) (by finiteness)
  refine ⟨R * (P*(4*A^2)),by finiteness,?_⟩
  intro m i X Y z w t ht ht'
  have hx (ω s) (hs : 0 < s) (h : s ≤ earlier T n X Y ω) : ‖X s ω‖ ≤ n :=
    z.size hs (le_min_iff.mp h).1
  have hy (ω s) (hs : 0 < s) (h : s ≤ earlier T n X Y ω) : ‖Y s ω‖ ≤ n :=
    w.size hs (le_min_iff.mp h).2
  have hm (s : ℝ≥0) (hs : 0 < s) (_ : s ≤ T) :
      loss μ (earlier T n X Y) X Y s ≤ (ENNReal.ofReal (↑n+↑n))^2 := by
    refine le_trans (lintegral_mono fun ω => ?_)
      (le_of_eq (show (∫⁻ _ : Ω, (ENNReal.ofReal ((n:ℝ)+n))^2 ∂μ) = _ by simp))
    simp only [RegularSV.diff,stopFactor_apply]
    split_ifs with h
    · rw [one_smul,← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
        (add_le_add (hx ω s hs h) (hy ω s hs h)))) _
    simp
  rw [mul_assoc R]
  apply hr (M := (ENNReal.ofReal ((n:ℝ)+n))^2) (by finiteness) hm _ t ht ht'
  intro r hrt
  have h1 := axis_meas (sm_cm a.cm m)
  have h2 := axis_meas (sm_cm a.cm i)
  refine (both_step hw hEst hb h1 h2 hw' (axis_le a.cm a.ne i) (joint z w T n)
    (fun ω => (min_le_left _ _).trans (stop_le _ _ _ _)) hx (z.eq T) hy (w.eq T) r hrt).trans ?_
  unfold sep
  exact (mul_le_mul' le_rfl (mean_envelope _ hrt h1 h2 hL hA)).trans_eq (by ring)

end Entropy
