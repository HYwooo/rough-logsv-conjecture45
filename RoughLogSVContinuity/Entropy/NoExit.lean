import RoughLogSVContinuity.Entropy.SmallRisk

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

theorem no_exit (a : Kernel k) (hs : Test k) (C : RegularSV.Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < (N:ℝ) ∧ ∀ {m X}, Sol C k hB m X →
      Safe μ (fun ω => stop T N X ω = T) ε := by
  have hlim := (pile_zero k).const_mul (128 * gain C)
  rw [mul_zero] at hlim
  obtain ⟨n,hf,hp⟩ := (((fee_zero T).eventually_lt_const (half_pos hε)).and
    (hlim.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))).exists
  obtain ⟨D,hD⟩ := coarse a C hB hw T n (half_pos hε)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (2 * (topDrift C k T + D)))
  have hN' := (max_lt_iff.mp hN).1
  refine ⟨N,hN',?_⟩
  intro m X z
  have hg : 0 ≤ 128*gain C*N := by have := gp C;positivity
  have hh := chained (v := z.out T N) hs hg n (fun i t ht => z.prob hw h0 hN' ht i)
  refine ((hh.and (hD z N)).relax (by linarith)).mono ?_
  filter_upwards [mesh_ae (P := fun t ω => t ≤ stop T N X ω →
    |coord X t ω| ≤ topDrift C k T + z.out T N t ω) (fun t ht => z.upper_path hw ht N)]
    with ω hω H
  let t := stop T N X ω
  have ht : t ≤ T := stop_le _ _ _ _
  have h : |coord X t ω| ≤ topDrift C k T + D + (128*gain C*N)*pile k n := by
    have hh' := H.1 t ht
    have hc := H.2 _ (p_mem ht n)
    have hcv := (((z.nice.cont ω).tendsto t).comp ((pt_lim t).comp (tendsto_add_atTop_nat n))).abs
    refine le_of_tendsto' hcv (fun i => ?_)
    change |coord X (pt (i+n) t) ω| ≤ _
    linarith only [hω t ht (i+n) (p_le _ _),(abs_le.mp (hh' i)).2,(abs_le.mp hc).2]
  have he : |coord X t ω| < N := by
    linarith only [h,(max_lt_iff.mp hN).2,mul_lt_mul_of_pos_right hp hN']
  exact (exitCap_cases (T := T) (V := Ioo (-(N:ℝ)) N) isOpen_Ioo (z.nice.cont ω)).resolve_right
    (fun h => h (abs_lt.mp he)) |>.1

end Entropy
