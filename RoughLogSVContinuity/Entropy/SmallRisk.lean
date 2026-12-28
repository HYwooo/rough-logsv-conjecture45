import RoughLogSVContinuity.Entropy.UniformSecond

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

omit [IsProbabilityMeasure μ] in
lemma markov {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {P : Ω → Prop} {Y : Ω → ℝ≥0∞}
    (hm : Measurable Y) (hh : ∀ ω, ¬P ω → (ENNReal.ofReal r)^2 ≤ Y ω)
    (he : (∫⁻ ω, Y ω ∂μ) ≤ ENNReal.ofReal ε * (ENNReal.ofReal r)^2) :
    Safe μ P ε := by
  have h' := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne'
  have ht : ENNReal.ofReal r ^ 2 ≠ ∞ := by finiteness
  apply le_trans _ (ENNReal.toReal_ofReal hε.le).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  exact le_trans (measure_mono (fun ω h => hh ω h)) ((meas_ge_le_lintegral_div hm.aemeasurable h' ht).trans
    ((ENNReal.div_le_iff h' ht).mpr he))

lemma share {ε : ℝ} (I : Finset ℝ≥0) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (I.card:ℝ)*r ≤ ε := by
  refine ⟨ε / ((I.card:ℝ)+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma coarse (a : Kernel k) (C : RegularSV.Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (T : ℝ≥0) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ {m X} (z : Sol C k hB m X) (R : ℝ),
      Safe μ (fun ω => ∀ t ∈ mesh T n, |z.out T R t ω| ≤ D) ε := by
  obtain ⟨r,hr,hh⟩ := share (mesh T n) hε
  obtain ⟨M,hM,h⟩ := uniform_second a C hB hw T
  let D := Real.sqrt (M.toReal/r + 1)
  have hd : 0 < D := by unfold D; positivity
  have hj : M ≤ ENNReal.ofReal r * ENNReal.ofReal D ^ 2 := by
    rw [← ENNReal.ofReal_pow hd.le,← ENNReal.ofReal_mul hr.le,
      ENNReal.le_ofReal_iff_toReal_le hM (by positivity),show D^2 = M.toReal/r+1 by
        unfold D;rw [Real.sq_sqrt (by positivity)],mul_add,mul_div_cancel₀ _ hr.ne']
    linarith
  refine ⟨D,fun {m X} z R => (finite_safe (mesh T n) (r := r) ?_).relax hh⟩
  intro t ht
  refine markov hr hd ((z.out_meas hw T R t).eNorm.pow_const 2) ?_
    ((h z R t (mesh_le ht)).trans hj)
  intro ω hω
  rw [Real.eNorm_eq_ofReal_abs]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_of_not_ge hω)) _

end Entropy
