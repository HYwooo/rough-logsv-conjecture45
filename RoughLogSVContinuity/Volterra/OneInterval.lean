import RoughLogSVContinuity.Volterra.BlockExit

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Barrier
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

def cut (τ : Ω → ℝ≥0) (f : Proc Ω) : Proc Ω :=
  fun r ω => stopFactor τ (r,ω) * f r ω

/-- The integrand on (s, τ] for a fixed terminal time in its kernel. -/
def block (τ : Ω → ℝ≥0) (s : ℝ≥0) (f : Proc Ω) : Proc Ω :=
  fun r ω => cut τ f r ω - stopFactor (fun _ => s) (r,ω) * cut τ f r ω

omit mΩ in
lemma eval_block (f : Proc Ω) (τ : Ω → ℝ≥0) (s r : ℝ≥0) (ω : Ω) :
    block τ s f r ω = if s < r ∧ r ≤ τ ω then f r ω else 0 := by
  rcases le_or_gt r s with h|h
  · simp [block,stopFactor_apply,h,not_lt.mpr h]
  by_cases h' : r ≤ τ ω <;> simp [block,cut,stopFactor_apply,h,h',not_le.mpr h]

omit mΩ in
lemma block_start (f : Proc Ω) (τ : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    qv (block τ s f) s ω = 0 := by
  unfold qv driftPath
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  simp [eval_block,not_lt.mpr hu.2]

lemma block_sq (hf : PathwiseSquareIntegrable ℱ T f) (hτ : IsStop ℱ τ) (s : ℝ≥0) :
    PathwiseSquareIntegrable ℱ T (block τ s f) :=
  (hf.stopFactor_mul hτ).sub ((hf.stopFactor_mul hτ).stopFactor_mul (isStop_const s))

lemma block_inc (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun r => W r ω)
    (hf : PathwiseSquareIntegrable ℱ T f) (hτ : IsStop ℱ τ) (s : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ r ≤ T, localItoMod hW (block_sq hf hτ s) r ω =
      localItoMod hW hf (min r (τ ω)) ω - localItoMod hW hf (min (min r s) (τ ω)) ω := by
  have hg := hf.stopFactor_mul hτ
  have hh := hg.stopFactor_mul (isStop_const s)
  filter_upwards [localItoMod_stop hW hw hf hg hτ (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl),
    localItoMod_stop hW hw hg hh (isStop_const s) (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl),
    localItoMod_sub hW hw hg hh (block_sq hf hτ s)] with ω h h' h'' r hr
  exact (h'' _ hr).trans (congrArg₂ (· - ·) (h _ hr)
    ((h' _ hr).trans (h _ ((min_le_left _ _).trans hr))))

def live (τ : Ω → ℝ≥0) (s : ℝ≥0) := {ω | s < τ ω}
lemma live_meas (hτ : IsStop ℱ τ) (s : ℝ≥0) : MeasurableSet[ℱ s] (live τ s) := by
  simpa [live,Set.compl_ofPred] using (hτ s).compl

theorem one_interval (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun u => W u ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hτ : IsStop ℱ τ)
    (hs : s ≤ T) (hf : PathwiseSquareIntegrable ℱ T f)
    (hp : 1/2 ≤ μ.real (live τ s)) (n : ℕ)
    (hb : ∀ ω, qv (block τ s f) T ω ≤ n)
    (hq : ∀ ω ∈ live τ T, b n ^ 2 ≤ qv (block τ s f) T ω)
    (he : ∀ᵐ ω ∂μ, ω ∈ live τ T → |localItoMod hW hf T ω| ≤ 1) :
    1 ≤ 64 * penalty n * (μ.real (live τ s) - μ.real (live τ T)) := by
  have ha := ((localItoMod_isStronglyPredictable hW hw hf).stronglyAdapted s).measurable
  have hi := block_inc hW hw hf hτ s
  refine block_forces_exit hW hw h₀ hs (block_sq hf hτ s)
    (live_meas hτ s) (ℱ.le _ _ (live_meas hτ T))
    (fun _ h => hs.trans_lt h) hp n hb hq (block_start _ _ _) ?_ ha ?_
  · filter_upwards [hi] with ω h
    rw [h s hs,min_self,sub_self]
  filter_upwards [hi,he] with ω h h' hω
  have ht : T < τ ω := hω
  rw [h T le_rfl,min_eq_left ht.le,min_eq_right hs,min_eq_left (hs.trans ht.le),sub_add_cancel]
  exact h' hω

end Barrier
