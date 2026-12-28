import RoughLogSVContinuity.Entropy.GridClose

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

theorem approx_cauchy (a : Kernel k) (hs : Test k) (C : RegularSV.Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ i ≥ N, ∀ {X Y}, Sol C k hB m X → Sol C k hB i Y →
      Safe μ (fun ω => ∀ t ≤ T, dist (coord X t ω) (coord Y t ω) ≤ ε) ε := by
  have h5 : 0 < ε/5 := by positivity
  obtain ⟨n,hn,hstay⟩ := no_exit a hs C hB hw h0 T h5
  have hc : Continuous (RegularSV.drift C) := by unfold RegularSV.drift;fun_prop
  obtain ⟨D,hD⟩ := isCompact_Icc (a := -(n:ℝ)) (b := (n:ℝ)) |>.exists_bound_of_continuousOn hc.continuousOn
  have hD0 := (norm_nonneg _).trans (hD 0 ⟨by linarith,hn.le⟩)
  let L := 128*gain C*n + D*((T:ℝ)+2)
  have hl := (pile_zero k).const_mul L
  rw [mul_zero] at hl
  obtain ⟨l,hf,hp⟩ := (((fee_zero T).eventually_lt_const h5).and (hl.eventually_lt_const h5)).exists
  obtain ⟨N,hN⟩ := at_mesh a C hB hw T n l h5 h5
  have hmod {m X} (z : Sol C k hB m X) : Safe μ (fun ω =>
      ∀ t ≤ T, |coord X t ω - coord X (pt l t) ω| ≤ ε/5 ∧ stop T n X ω = T) (ε/5+ε/5) := by
    refine ((hstay z).and ((z.local_mod hs hw h0 hn T l hD0
      (fun x hx => hD x (abs_le.mp hx))).relax hf.le)).imp ?_
    exact fun ω h t ht => ⟨(h.2 h.1 t ht).trans hp.le,h.1⟩
  refine ⟨N,?_⟩
  intro m hm i hi X Y z w
  refine (((hmod z).and (hmod w)).and (hN m hm i hi z w)).relax (by linarith) |>.imp ?_
  rintro ω ⟨⟨h,h'⟩,hg⟩ t ht
  obtain ⟨hx,ex⟩ := h t ht
  obtain ⟨hy,ey⟩ := h' t ht
  have ha := hg _ (p_mem ht l) (by rw [earlier,ex,ey,min_self];exact (p_le l t).trans ht)
  rw [Real.dist_eq,abs_le]
  rw [abs_le] at hx hy ha
  constructor <;> linarith

end Entropy
