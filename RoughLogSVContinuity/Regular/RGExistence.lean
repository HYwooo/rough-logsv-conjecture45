import RoughLogSVContinuity.Regular.RGUniq
import RoughLogSVContinuity.Regular.RGGlue

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ}
  {X Y : Vol Ω} {Z : ℕ → Vol Ω}

lemma noise_local {v v' W : Proc Ω} (p : Coeff) {t : ℝ≥0} (ht : t ≤ T)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun s => W s ω)
    (hv : Nice ℱ v) (hv' : Nice ℱ v') {A : Set Ω}
    (ha : ∀ ω ∈ A, ∀ s ≤ T, v s ω = v' s ω)
    (hs : PathwiseSquareIntegrable ℱ t (weight p t v))
    (hs' : PathwiseSquareIntegrable ℱ t (weight p t v')) :
    ∀ᵐ ω ∂μ, ω ∈ A → localItoMod hW hs t ω = localItoMod hW hs' t ω := by
  refine LocalisationInMeasure.ae_eq_of_tendstoInMeasure_of_eqOn
    (noise_limit p ht hW hw hv hs) (noise_limit p ht hW hw hv' hs') ?_
  intro n ω hω
  exact Finset.sum_congr rfl fun i hi => by
    rw [weight,weight,ha _ hω (q T n i) (unifPart_le_T (Finset.mem_range.mp hi).le)]

theorem Stable.solves (hw : ∀ j ω, Continuous fun t => B j t ω) (hst : Stable p hB T Z X) :
    VEq p hB T X := by
  obtain ⟨hz,hv,_,he⟩ := hst
  have hn (n : ℕ) : Nice ℱ (coord (Z n)) :=
    ⟨fun s => (continuous_apply ()).comp_stronglyMeasurable ((hz n).adapted s),
      fun ω => (continuous_apply ()).comp ((hz n).continuous ω)⟩
  have ha : StronglyAdapted ℱ X := fun t =>
    (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ =>
      continuous_id).comp_stronglyMeasurable (hv.ad t)
  have hc (ω : Ω) : Continuous fun t => X t ω := continuous_pi fun _ => hv.cont ω
  refine ⟨ha,hc,fun t _ _ ω => ?_,fun t _ _ j => nice_weight p t (nice_da p hv j),?_⟩
  · exact ((nice_weight p t (nice_db p hv)).memLp ω).integrable one_le_two
  intro t ht
  let A (n : ℕ) := {ω | ∀ s ≤ T, X s ω = Z n s ω ∧ ‖Z n s ω‖ ≤ n}
  have hnoise (n : ℕ) (j : Fin 2) : ∀ᵐ ω ∂μ, ω ∈ A n →
      localItoMod (hB.filtered j) (nice_weight p t (nice_da p hv j)) t ω =
        localItoMod (hB.filtered j) ((hz n).diffusion t ht () j) t ω := by
    refine noise_local p ht (hB.filtered j) (hw j) (nice_da p hv j) (nice_da p (hn n) j) ?_
      (nice_weight p t (nice_da p hv j)) ((hz n).diffusion t ht () j)
    intro ω h s hs
    rw [da,da,coord,coord,(h s hs).1]
  filter_upwards [he,ae_all_iff.mpr fun n => (hz n).equation t ht,
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hnoise n)] with ω hω heq hi i
  obtain ⟨n,hn'⟩ := hω.exists
  have hb : (∫ s in Ioc 0 t, convCoeff (kernel p) (b p) t s (X s ω) i ∂timeMeasure) =
      ∫ s in Ioc 0 t, convCoeff (kernel p) (bc p n) t s (Z n s ω) i ∂timeMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    obtain ⟨h1,h2⟩ := hn' s (hs.2.trans ht)
    dsimp only
    rw [h1,convCoeff,convCoeff,cut_agrees p n s (Z n s ω) h2]
  rw [(hn' t ht).1,heq n i,hb]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (hi n j hn').symm)

theorem vol_exists (p : Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0) :
    ∃ X, VEq p hB T X ∧ Nonnegative μ T (coord X) := by
  obtain ⟨_,X,h⟩ := stable_exists p hB hw h0 T
  exact ⟨X,h.solves hw,h.2.2.1⟩

theorem vol_nonnegative (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hx : VEq p hB T X) : Nonnegative μ T (coord X) := by
  obtain ⟨Y,hy,hn⟩ := vol_exists p hB hw h0 T
  filter_upwards [vol_unique p hw hx hy,hn] with ω h h' t ht
  rw [coord,h t ht]
  exact h' t ht

end RegularSV
