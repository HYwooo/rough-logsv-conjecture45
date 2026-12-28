import RoughLogSVContinuity.Ito.MFGrid

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
variable {t : ℝ≥0} {f W : Proc Ω} {u r : ℝ≥0} {Z : Ω → ℝ}

abbrev jump (u : ℝ≥0) (Z : Ω → ℝ) : Proc Ω :=
  fun s ω => (Ioi u).indicator (fun _ => Z ω * 1) s

lemma jump_ok (hZ : Measurable[ℱ u] Z) :
    PathwiseSquareIntegrable ℱ t (jump u Z) :=
  (PathwiseSquareIntegrable.ofContinuous (σ := fun _ _ => (1:ℝ))
    (ℱ := ℱ) (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)).mul_indicator_Ioi hZ

omit mΩ in
lemma slab_sub (hu : u ≤ r) (Z : Ω → ℝ) :
    slab u r Z = fun s ω => jump u Z s ω - jump r Z s ω := by
  ext s ω
  by_cases h : r < s
  · simp [slab,jump,indicator,hu.trans_lt h,h,h.not_ge]
  · simp [slab,jump,indicator,h,le_of_not_gt h]

lemma slab_ok (hu : u ≤ r) (hZ : Measurable[ℱ u] Z) :
    PathwiseSquareIntegrable ℱ t (slab u r Z) := by
  rw [slab_sub hu]
  exact (jump_ok hZ).sub (jump_ok (hZ.mono (ℱ.mono hu) le_rfl))

set_option maxHeartbeats 600000 in
lemma slab_formula (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    (hu : u ≤ r) (hZ : Measurable[ℱ u] Z) :
    ∀ᵐ ω ∂μ, localItoMod hW (slab_ok (t := t) hu hZ) t ω =
      Z ω * (W (min t r) ω - W (min t u) ω) := by
  have h1 : PathwiseSquareIntegrable ℱ t (fun _ _ => (1:ℝ)) :=
    .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
  have hZ' := hZ.mono (ℱ.mono hu) le_rfl
  have hsub := (jump_ok (t := t) hZ).sub (jump_ok hZ')
  filter_upwards [localItoMod_congr hW hw hsub (slab_ok hu hZ)
    (ae_of_all _ fun ω => ae_of_all _ fun s => by rw [slab_sub hu]),
    localItoMod_sub hW hw (jump_ok hZ) (jump_ok hZ') hsub,
    localItoMod_mul_indicator_Ioi hW hw h1 hZ (jump_ok hZ),
    localItoMod_mul_indicator_Ioi hW hw h1 hZ' (jump_ok hZ'),
    localItoMod_one hW hw h1] with ω ha hb hc hd he
  rw [ha t le_rfl,hb t le_rfl,hc t le_rfl,hd t le_rfl,
    he (min t r) (min_le_left _ _),he (min t u) (min_le_left _ _)]
  ring

lemma left_ok (hf : StronglyAdapted ℱ f) (T t : ℝ≥0) (n : ℕ) :
    PathwiseSquareIntegrable ℱ t (left T n f) := by
  have h (k : ℕ) : PathwiseSquareIntegrable ℱ t (fun s ω =>
      ∑ i ∈ Finset.range k, slab (q T n i) (q T n (i+1)) (f (q T n i)) s ω) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (slab_ok (qmono T n (Nat.le_succ k)) (hf _).measurable)
  exact h (n+1)

def noiseSum (T t : ℝ≥0) (n : ℕ) (W f : Proc Ω) (ω : Ω) :=
  ∑ i ∈ Finset.range (n+1), f (q T n i) ω *
    (W (min t (q T n (i+1))) ω - W (min t (q T n i)) ω)

lemma noise_exact (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    (hf : StronglyAdapted ℱ f) (T t : ℝ≥0) (n : ℕ) :
    noiseSum T t n W f =ᵐ[μ] localItoMod hW (left_ok hf T t n) t := by
  have h (i : ℕ) := slab_ok (t := t) (qmono T n (Nat.le_succ i)) (hf (q T n i)).measurable
  filter_upwards [localItoMod_finsetSum hW hw (Finset.range (n+1)) h (left_ok hf T t n)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl),
    ae_all_iff.mpr fun i => slab_formula (t := t) hW hw (qmono T n (Nat.le_succ i))
      (hf (q T n i)).measurable] with ω ha hb
  rw [ha t le_rfl]
  exact Finset.sum_congr rfl fun i _ => (hb i).symm

end ClassicalSV
