import RoughLogSVContinuity.Entropy.Components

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
variable {α : Kernel k} {φ : ℕ → ℕ} {U : ℝ}

lemma drift_shift {Z : ℕ → Vol Ω} (hφ : Tendsto φ atTop atTop)
    (hu : 0 < U) (ht : t ≤ U.toNNReal)
    (hz : ∀ n, Sol (fixed p α 0) k hB (φ n) (Z n))
    (hv : Nice ℱ v) (he : Tracks (fun n => coord (Z n)) v ω) :
    Tendsto (fun n => ∫ s, lagM' k (φ n) t s * dd p (coord (Z n) s ω) ∂timeMeasureT t)
      atTop (𝓝 (∫ s, lag α.sq hu t s * dd p (v s ω) ∂timeMeasureT t)) := by
  have hd : Continuous (dd p) := by unfold dd;fun_prop
  have hh := shift_dom α hφ hu ht hd hv he
  obtain ⟨g,hg,hb⟩ := hh.dom
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |g s|) ?_
    ?_ (hg.integrable one_le_two).abs hh.lim
  · exact Eventually.of_forall fun n => by
      have h := ((hz n).tr_int (t := t) le_rfl ω).aestronglyMeasurable
      simpa only [driftIn,one_mul,fixed,RegularSV.drift,dd] using h
  filter_upwards [hb] with n hn
  filter_upwards [hn] with s hs
  exact hs.1

lemma solves {Z : ℕ → Vol Ω} (hφ : Tendsto φ atTop atTop)
    (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ n, Sol (fixed p α 0) k hB (φ n) (Z n))
    (hv : Nice ℱ v) (he : ∀ᵐ ω ∂μ, Tracks (fun n => coord (Z n)) v ω) :
    SignedEquation p α.sq hB hv := by
  intro U hu t ht
  have h (j : Fin 2) (b : ℝ) := ito_shift α hφ hu ht b (hB.filtered j) (hw j)
    hv he (fun n => (hz n).channel t b)
  obtain ⟨ψ,hψ,hconv⟩ := ((h 0 p.β).add (h 1 p.ε)).exists_seq_tendsto_ae
  filter_upwards [he,hconv,ae_all_iff.mpr (fun n => (hz n).components hw t)] with ω hx hh heq
  have h1 := ((hx.at_time t).sub_const p.σ₀).comp hψ.tendsto_atTop
  have h2 := ((drift_shift hφ hu ht hz hv hx).comp hψ.tendsto_atTop).add hh
  exact tendsto_nhds_unique (h1.congr (fun n => heq (ψ n))) h2

end Entropy
