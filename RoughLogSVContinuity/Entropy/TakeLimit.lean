import RoughLogSVContinuity.Entropy.ShiftExist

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
theorem take_limit (a : Kernel k) (hs : Test k) (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ (φ : ℕ → ℕ) (X : ℕ → Vol Ω) (v : Proc Ω), Tendsto φ atTop atTop ∧
      (∀ n, Sol (fixed p a 0) k hB (φ n) (X n)) ∧ Nice ℱ v ∧
      ∀ᵐ ω ∂μ, Tracks (fun n => coord (X n)) v ω := by
  choose Y hy using solvable p a hB hw h0
  choose N hN using fun n : ℕ => approx_cauchy a hs (fixed p a 0) hB hw h0 (n+1) (ep n)
  let φ := fun n : ℕ => N n + N (n-1) + n
  let F := fun n => coord (Y (φ n))
  let E := fun n : ℕ => {ω | ¬ ∀ t ≤ (n:ℝ≥0)+1, dist (F n t ω) (F (n+1) t ω) ≤ eps n}
  have h1 (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (eps n) := by
    have hh := hN n (φ n) (by unfold φ;omega) (φ (n+1)) (by simp only [φ,Nat.add_sub_cancel];omega)
      (hy _) (hy _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    exact ENNReal.ofReal_le_ofReal hh
  have hE : ∑' n, μ (E n) ≠ ∞ := by
    refine (lt_of_le_of_lt (tsum_le_tsum (f := fun n => μ (E n))
      (g := fun n => ENNReal.ofReal (eps n)) h1) ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ep n).le) es]
    exact ENNReal.ofReal_lt_top
  have hf : ∀ᵐ ω ∂μ, Fits F ω := by
    filter_upwards [ae_eventually_notMem (μ := μ) (s := E) hE] with ω hω
    apply geo_fits (fun n => (hy (φ n)).nice.cont ω)
    filter_upwards [hω] with n hn
    exact not_not.mp hn
  obtain ⟨v,hv,ht⟩ := limit_nice h0 (fun n => (hy (φ n)).nice.ad) hf
  exact ⟨φ,fun n => Y (φ n),v,tendsto_atTop_mono (fun n => by simp only [φ,id_eq];omega)
    tendsto_id,fun n => hy _,hv,ht⟩

end Entropy
