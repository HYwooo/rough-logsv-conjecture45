import RoughLogSVContinuity.Criterion.TableProb
import RoughLogSVContinuity.Criterion.WellIff

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open RegularSV
variable {k : ℝ → ℝ} {F : ℕ → Proc Ω} {ω : Ω} {U : ℝ} {d : ℝ → ℝ} {p : Model}

def dd (p : Model) (x : ℝ) := (p.κ₁+p.κ₂*x)*(p.θ-x)

def residual (p : Model) (k : ℝ → ℝ) (B : Fin 2 → Proc Ω) (A : ArrayV Ω)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) :=
  (p.σ₀ - readV A n t ω) +
    (driftSum t t n (val k t (dd p) (readV A n)) ω +
      (noiseSum t t n (B 0) (val k t (fun x => p.β*x) (readV A n)) ω +
       noiseSum t t n (B 1) (val k t (fun x => p.ε*x) (readV A n)) ω))

def test (p : Model) (k : ℝ → ℝ) (μ : Measure Ω) (B : Fin 2 → Proc Ω)
    (A : ArrayV Ω) :=
  ∀ t, TendstoInMeasure μ (residual p k B A t) atTop (fun _ => 0)

def GridCondition (p : Model) (k : ℝ → ℝ) (_hB : IsBrownianFamily B ℱ μ) : Prop :=
  ∃ A : ArrayV Ω, (∀ n, StronglyAdapted ℱ (readV A n)) ∧
    (∀ᵐ ω ∂μ, Coherent A ω) ∧ test p k μ B A

def defect (p : Model) (h : LocSq k) (hB : IsBrownianFamily B ℱ μ)
    (hv : Nice ℱ v) (hu : 0 < U) (ht : t ≤ U.toNNReal) (ω : Ω) :=
  (p.σ₀-v t ω) +
  ((∫ s, lag h hu t s * dd p (v s ω) ∂timeMeasureT t) +
    (localItoMod (hB.filtered 0) (General.sq_times (lagM h hu t) (lagSq h hu ht)
      (nc p.β hv)) t ω +
     localItoMod (hB.filtered 1) (General.sq_times (lagM h hu t) (lagSq h hu ht)
      (nc p.ε hv)) t ω))

lemma grid_iff_eq (hc : CM k) (hn : Nonzero k) (h : LocSq k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) {A : ArrayV Ω}
    (ha : ∀ n, StronglyAdapted ℱ (readV A n)) (hv : Nice ℱ v)
    (he : ∀ᵐ ω ∂μ, Tracks (readV A) v ω) :
    test p k μ B A ↔ SignedEquation p h hB hv := by
  have hd : Continuous (dd p) := by unfold dd;fun_prop
  have hl (U : ℝ) (hu : 0 < U) (t : ℝ≥0) (ht : t ≤ U.toNNReal) :
      TendstoInMeasure μ (residual p k B A t) atTop (defect p h hB hv hu ht) := by
    have hx : TendstoInMeasure μ (fun n ω => p.σ₀ - readV A n t ω) atTop (fun ω => p.σ₀-v t ω) :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => (stronglyMeasurable_const.sub ((ha n t).mono (ℱ.le _))).aestronglyMeasurable)
        (he.mono fun ω hh => tendsto_const_nhds.sub (hh.at_time t))
    exact hx.add ((drift_prob μ hc hn h hu ht hd ha hv he).add
      ((noise_prob (hB.filtered 0) (hw 0) hc hn h hu ht p.β ha hv he).add
        (noise_prob (hB.filtered 1) (hw 1) hc hn h hu ht p.ε ha hv he)))
  constructor
  · intro hr U hu t ht
    filter_upwards [tendstoInMeasure_ae_unique (hl U hu t ht) (hr t)] with ω hω
    unfold defect dd at hω
    exact sub_eq_iff_eq_add.mpr (by linarith only [hω])
  intro hx t
  have hu : 0 < (t:ℝ)+1 := by positivity
  have ht : t ≤ ((t:ℝ)+1).toNNReal :=
    NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.le];linarith)
  refine (hl _ hu _ ht).congr (fun _ => EventuallyEq.refl _ _) ?_
  filter_upwards [hx _ hu _ ht] with ω hω
  unfold defect dd
  linarith only [hω]

end Criterion
