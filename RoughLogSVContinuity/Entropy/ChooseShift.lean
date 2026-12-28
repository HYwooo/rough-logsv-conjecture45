import RoughLogSVContinuity.Entropy.ShiftD
import RoughLogSVContinuity.Entropy.Orth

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

lemma choose_shift (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) {A : Set Ω} (hA : MeasurableSet A)
    (ha : Adm a) {N : ℕ} (hN : 0 < N) {F : Fin N → ℝ≥0 → ℝ} (hf : ∀ i, Adm (F i))
    (hp : ∀ i, ip a (F i) = 0) (ho : ∀ i j, i ≠ j → ip (F i) (F j) = 0)
    {ε : ℝ} (hε : 0 < ε) (hb : ∀ i, Real.exp (en a + en (F i)) ≤ N * ε^2) :
    ∃ i, (∫ ω in A, D hW ha ω ∂μ) - ε ≤ ∫ ω in A, D hW (ha.plus (hf i)) ω ∂μ := by
  let Z := D hW ha
  let X := fun i => D hW (ha.plus (hf i))
  let G := fun i ω => Z ω - X i ω
  have hZ : Integrable Z μ := (D_int hW hw h0 ha).1
  have hX (i) : Integrable (X i) μ := (D_int hW hw h0 (ha.plus (hf i))).1
  have hh (i j) : Integrable (fun ω => G i ω * G j ω) μ ∧
      ∫ ω, G i ω * G j ω ∂μ = Real.exp (en a + ip (F i) (F j)) - Real.exp (en a) := by
    obtain ⟨h1,e1⟩ := D_prod hW hw h0 ha ha
    obtain ⟨h2,e2⟩ := D_prod hW hw h0 (ha.plus (hf i)) ha
    obtain ⟨h3,e3⟩ := D_prod hW hw h0 ha (ha.plus (hf j))
    obtain ⟨h4,e4⟩ := D_prod hW hw h0 (ha.plus (hf i)) (ha.plus (hf j))
    have eq : (fun ω => G i ω * G j ω) = fun ω =>
        (Z ω * Z ω - X i ω * Z ω) - (Z ω * X j ω - X i ω * X j ω) := by
      funext ω;unfold G;ring
    rw [eq]
    refine ⟨(h1.sub h2).sub (h3.sub h4),?_⟩
    unfold X Z
    rw [integral_sub (by exact h1.sub h2) (by exact h3.sub h4),integral_sub h1 h2,integral_sub h3 h4,
      e1,e2,e3,e4,ip_left ha (hf i) (ha.plus (hf j)),ip_right ha ha (hf j),
      ip_right (hf i) ha (hf j),ip_left ha (hf i) ha,ip_comm (F i) a,hp,hp]
    simp [en]
  obtain ⟨i,hi⟩ := good_index hN G (μ := μ) (C := N*ε^2) (fun i => hZ.sub (hX i))
    (fun i j => (hh i j).1) (fun i j hij => by rw [(hh i j).2,ho i j hij,add_zero,sub_self])
    (fun i => ((hh i i).2.trans_le (sub_le_self _ (Real.exp_pos _).le)).trans (hb i)) hε le_rfl hA
  unfold G at hi
  rw [integral_sub hZ.integrableOn (hX i).integrableOn] at hi
  exact ⟨i,sub_le_comm.mp hi⟩

end Entropy
