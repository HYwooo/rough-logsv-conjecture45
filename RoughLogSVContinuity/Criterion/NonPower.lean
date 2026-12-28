import RoughLogSVContinuity.Criterion.SeriesLimit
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
variable {a : ℕ → ℝ} {n : ℕ} {x : ℝ}

def OneEq {k : ℝ → ℝ} (h : LocSq k) (hB : IsBrownianFamily B ℱ μ) (hv : Nice ℱ v) :=
  ∀ (U : ℝ) (hu : 0 < U) (t : ℝ≥0) (ht : t ≤ U.toNNReal), ∀ᵐ ω ∂μ,
    v t ω - 1 = localItoMod (hB.filtered 0) (General.sq_times (lagM h hu t)
       (lagSq h hu ht) (nc 1 hv)) t ω

lemma one_eq {k : ℝ → ℝ} (h : LocSq k) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (he : OneEq h hB hv) : SignedEquation Barrier.params h hB hv := by
  intro U hu t ht
  have hz : PathwiseSquareIntegrable ℱ t (fun _ _ => (0:ℝ)) :=
    .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
  have hc := localItoMod_congr (hB.filtered 1) (hw 1) hz
    (General.sq_times (lagM h hu t) (lagSq h hu ht) (nc Barrier.params.ε hv))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [General.times,Barrier.params])
  filter_upwards [he U hu t ht,hc,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz] with ω h1 h2 h3
  rw [h2 _ le_rfl,h3 _ le_rfl,add_zero]
  dsimp only [Barrier.params]
  simp only [zero_mul,add_zero,mul_zero,integral_zero,zero_add]
  exact h1

lemma series_equation (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ (a : ℕ → ℝ) (ha : Small a), HasVol Barrier.params ha.loc hB := by
  obtain ⟨a,z,ha,hk,he⟩ := series hB hw h0
  obtain ⟨v,hv,htv⟩ := limit_nice h0 (F := fun n => (z n).y.x) (fun n => (z n).y.nice.ad)
    (he.mono fun ω h => geo_fits (fun n => (z n).y.nice.cont ω) h)
  refine ⟨a,ha,v,hv,one_eq ha.loc hw hv ?_⟩
  intro U hu t ht
  have hF := fun n => noise_sq (z n).good.ok (z n).y.nice t
  have hf := General.sq_times (lagM ha.loc hu t) (lagSq ha.loc hu ht) (nc 1 hv)
  have ht1 := ito_limit (hB.filtered 0) (hw 0) hF hf
    (htv.mono fun ω h => Dominated.cost hF hf (noise_dom ha hk hv h hu ht))
  have ht2 : TendstoInMeasure μ (fun n ω => (z n).y.x t ω - 1) atTop (fun ω => v t ω - 1) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((((z n).y.nice.ad t).mono (ℱ.le _)).sub stronglyMeasurable_const).aestronglyMeasurable)
      (htv.mono fun ω h => (h.at_time t).sub_const _)
  have ht3 : TendstoInMeasure μ (fun n ω => (z n).y.x t ω - 1) atTop
      (localItoMod (hB.filtered 0) hf t) := by
    refine ht1.congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
    filter_upwards [(z n).y.eq t] with ω hh
    exact hh.symm
  exact tendstoInMeasure_ae_unique ht2 ht3

/-- Failure of necessity even for a genuinely stochastic multiplicative equation.
The quantifier on the weights is inside the quantifier on the Brownian basis. -/
theorem power_not_necessary (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ a : ℕ → ℝ, Small a ∧ CM (mixK a) ∧ Nonzero (mixK a) ∧ LocSq (mixK a) ∧
    (∀ H : ℝ, 0 < H → ¬ NearZero (mixK a) H) ∧ WellPosed (mixK a) Barrier.params hB 1 := by
  obtain ⟨a,ha,he⟩ := series_equation hB hw h0
  exact ⟨a,ha,ha.cm,ha.nz,ha.loc,fun _ => ha.no_power,(well_iff ha.cm ha.nz hw hz h0 one_pos).mpr he⟩

end Criterion
