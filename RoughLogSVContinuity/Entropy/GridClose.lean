import RoughLogSVContinuity.Entropy.TwoStable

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

lemma at_mesh (a : Kernel k) (C : RegularSV.Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (T : ℝ≥0) (n l : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hr : 0 < r) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i ≥ N, ∀ {X Y}, Sol C k hB m X → Sol C k hB i Y →
    Safe μ (fun ω => ∀ t ∈ mesh T l, t ≤ earlier T n X Y ω →
      |coord X t ω - coord Y t ω| ≤ r) ε := by
  obtain ⟨D,hD,he⟩ := stability2 a C hB hw T n
  obtain ⟨δ,hδ,hδ'⟩ := share (mesh T l) hε
  obtain ⟨N,hN⟩ := sep_small a T hD (show 0 < ENNReal.ofReal δ * ENNReal.ofReal r ^ 2 by positivity)
  refine ⟨N,?_⟩
  intro m hm i hi X Y z w
  refine (finite_safe (mesh T l) (r := δ) ?_).relax hδ'
  intro t ht
  rcases (zero_le (a := t)).eq_or_lt with rfl|ht'
  · have ha : Safe μ (fun _ => True) δ := by simpa [Safe] using hδ.le
    refine ha.mono ?_
    filter_upwards [(z.eq T).zero_ae hw,(w.eq T).zero_ae hw] with ω h h' _ _
    simp [coord,h,h',hr.le]
  have hstop := ((measurable_stopFactor (joint z w T n)).mono ℱ.predictable_le_prod le_rfl).comp
    (measurable_const.prodMk measurable_id : Measurable (fun x : Ω => (t,x)))
  have hv : Measurable (RegularSV.diff (earlier T n X Y) X Y t) :=
    hstop.smul ((((z.eq T).adapted t).sub ((w.eq T).adapted t)).mono (ℱ.le t)).measurable
  refine markov hδ hr (hv.eNorm.pow_const 2) ?_
    ((he z w t ht' (mesh_le ht)).trans (hN _ hm _ hi))
  intro ω hω
  obtain ⟨h1,h2⟩ := not_imp.mp hω
  rw [RegularSV.diff,stopFactor_apply,ite_eq_left h1,one_smul,state_norm,Pi.sub_apply,
    Real.eNorm_eq_ofReal_abs]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_of_not_ge h2)) _

end Entropy
