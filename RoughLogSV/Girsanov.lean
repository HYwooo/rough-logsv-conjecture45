import RoughLogSV.Stochastic
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
import MathFinLib.Probability.Brownian.LevyCharacterization
import MathFinLib.Probability.Dependence.IndepPast
import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
import MathFinLib.Probability.Martingales.Semimartingale.BrownianIntegral
import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
import MathFinLib.Probability.Martingales.FiniteVariationIntegral
import MathFinLib.Probability.Martingales.StochasticInterval
import MathFinLib.Probability.Martingales.LowerBoundedLimit
import BrownianMotion.StochasticIntegral.LocalMartingale
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# Multi-driver Girsanov share-measure tilt (paper Step 1)

This module proves the two-driver generalization of `step1_share_measure_tilt`:
tilting by the exponential of the stochastic integral against the first driver leaves
the second driver Brownian, and gives the pair a Brownian-family law under the tilted
measure.  The proof follows the finite-horizon density-process Girsanov theorem in
MathFinLib and Lévy's characterization for families.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVStochastic

open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)

set_option maxHeartbeats 1200000

/-! ### Lévy characterization for families (local copy of the forward direction)

The pinned MathFinLib build does not contain the module `MathFinLib.Probability.Brownian.LevyFamily`;
we reproduce its forward theorem here from the modules that are present. -/

private theorem isFilteredPreBrownian_sum_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
    [Fintype J] {a : J → ℝ} (ha : ∑ j, a j ^ 2 = 1) :
    IsFilteredPreBrownian (fun t ω ↦ ∑ j, a j * M j t ω) 𝓕 P := by
  classical
  refine LevyCharacterization.isFilteredPreBrownian_of_localMartingale (fun t ↦ ?_)
    (fun ω ↦ continuous_finsetSum _ fun j _ ↦ (hcont j ω).const_mul (a j))
    (fun ω ↦ by simp [hzero]) (isLocalMartingale_linearCombination _ (fun j _ ↦ hM j) a) ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hadapt j t).const_mul (a j)
  · have hX (p : J × J) : IsLocalMartingale
        (fun t ω ↦ M p.1 t ω * M p.2 t ω - if p.1 = p.2 then (t : ℝ) else 0) 𝓕 P := by
      by_cases hp : p.1 = p.2
      · simpa only [hp, ite_true, ← sq] using hsq p.2
      · simpa only [hp, ite_false, sub_zero] using hcross p.1 p.2 hp
    have h := isLocalMartingale_linearCombination Finset.univ (fun p _ ↦ hX p)
      fun p : J × J ↦ a p.1 * a p.2
    convert h using 3 with t ω
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← sq, ← Finset.sum_mul, ha, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem exists_isFilteredPreBrownian_sum_eq_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
    [Fintype J] {a : J → ℝ} (ha : a ≠ 0) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsFilteredPreBrownian B 𝓕 P ∧
      ∀ t ω, ∑ j, a j * M j t ω = √(∑ j, a j ^ 2) * B t ω := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h0 : 0 < ∑ j, a j ^ 2 := Finset.sum_pos' (fun j _ ↦ sq_nonneg (a j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hc : √(∑ j, a j ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine ⟨_, isFilteredPreBrownian_sum_local hadapt hcont hzero hM hsq hcross
    (a := fun j ↦ a j / √(∑ j, a j ^ 2)) ?_, fun t ω ↦ ?_⟩
  · simp only [div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt h0.le, div_self h0.ne']
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hc]

private theorem hasGaussianLaw_sum_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
    [Fintype J] (a : J → ℝ) (t : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ ∑ j, a j * M j t ω) P ∧
      Var[fun ω ↦ ∑ j, a j * M j t ω; P] = (∑ j, a j ^ 2) * t := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact ⟨⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]; infer_instance⟩,
      by simp [variance_eq_integral]⟩
  · obtain ⟨B, hB, he⟩ := exists_isFilteredPreBrownian_sum_eq_local hadapt hcont hzero hM hsq hcross ha
    simp only [he]
    refine ⟨(hB.isGaussianProcess.hasGaussianLaw_eval t).fun_smul _, ?_⟩
    rw [variance_const_mul, (hB.hasLaw_eval t).variance_eq, variance_id_gaussianReal,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j))]

private theorem indep_sum_increment_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
    [Fintype J] (a : J → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ ∑ j, a j * (M j t ω - M j s ω)) inferInstance)
      (𝓕 s) P := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, MeasurableSpace.comap_const]
    exact indep_bot_left _
  · obtain ⟨B, hB, he⟩ := exists_isFilteredPreBrownian_sum_eq_local hadapt hcont hzero hM hsq hcross ha
    refine indep_of_indep_of_le_left (hB.indep s t hst) ?_
    have he' : (fun ω ↦ ∑ j, a j * (M j t ω - M j s ω))
        = (fun x ↦ √(∑ j, a j ^ 2) * x) ∘ (B t - B s) := by
      funext ω
      simp only [mul_sub, Finset.sum_sub_distrib, he, Function.comp_apply, Pi.sub_apply]
    rw [he', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const_mul _).comap_le

private theorem indep_vector_increment_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
    [Finite J] {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap ((fun ω j ↦ M j t ω) - fun ω j ↦ M j s ω) inferInstance)
      (𝓕 s) P := by
  classical
  have := Fintype.ofFinite J
  have hm (j : J) (t : ℝ≥0) : Measurable (M j t) := ((hadapt j t).mono (𝓕.le t)).measurable
  refine indep_comap_of_forall_dual
    ((Measurable.of_eval fun j ↦ hm j t).sub (Measurable.of_eval fun j ↦ hm j s)) (𝓕.le s)
    fun L ↦ ?_
  convert indep_sum_increment_local hadapt hcont hzero hM hsq hcross
    (fun j ↦ L fun i ↦ if j = i then 1 else 0) hst using 2
  funext ω
  exact (L.toLinearMap.pi_apply_eq_sum_univ _).trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

private theorem isBrownianFamily_of_finite_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P)
    [Finite J] : IsBrownianFamily M 𝓕 P := by
  classical
  have := Fintype.ofFinite J
  have hm (j : J) (t : ℝ≥0) : Measurable (M j t) := ((hadapt j t).mono (𝓕.le t)).measurable
  have hB (j : J) : IsFilteredPreBrownian (M j) 𝓕 P :=
    LevyCharacterization.isFilteredPreBrownian_of_localMartingale (hadapt j) (hcont j)
      (hzero j) (hM j) (hsq j)
  let X : ℝ≥0 → Ω → J → ℝ := fun t ω j ↦ M j t ω
  have hX (t : ℝ≥0) : Measurable[𝓕 t] (X t) :=
    @Measurable.of_eval _ _ _ (𝓕 t) _ _ fun j ↦ (hadapt j t).measurable
  have hind (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P :=
    indep_vector_increment_local hadapt hcont hzero hM hsq hcross hst
  refine ⟨fun j ↦ (hB j).toIsPreBrownianReal, hadapt, ?_, fun s ↦ ?_⟩
  · have hincr : HasIndepIncrements X P := hasIndepIncrements_of_indep_past 𝓕 hX hind
    have hlaw (t : ℝ≥0) : HasGaussianLaw (X t) P := by
      have hXt : AEMeasurable (X t) P := ((hX t).mono (𝓕.le t) le_rfl).aemeasurable
      refine ⟨hXt, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hXt,
        show L ∘ X t = fun ω ↦ ∑ j, (L fun i ↦ if j = i then 1 else 0) * M j t ω from
          funext fun ω ↦ (L.toLinearMap.pi_apply_eq_sum_univ _).trans
            (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)]
      exact (hasGaussianLaw_sum_local hadapt hcont hzero hM hsq hcross _ t).1.isGaussian_map
    have hG : IsGaussianProcess X P := hincr.isGaussianProcess hlaw
      (ae_of_all _ fun ω ↦ funext fun j ↦ hzero j ω)
    have hG' : IsGaussianProcess (fun (p : (_ : J) × ℝ≥0) ω ↦ M p.1 p.2 ω) P :=
      hG.of_isGaussianProcess fun p ↦
        ⟨{p.2}, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) p.1).comp
          (.proj (R := ℝ) (φ := fun _ : ({p.2} : Finset ℝ≥0) ↦ J → ℝ) ⟨p.2, by simp⟩),
          fun ω ↦ rfl⟩
    have hL2 (j : J) (t : ℝ≥0) : MemLp (M j t) 2 P :=
      ((hB j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have hsame (i j : J) (hij : i ≠ j) (t : ℝ≥0) : cov[M i t, M j t; P] = 0 := by
      have ha : ∑ k, ((if k = i then 1 else 0) + if k = j then (1 : ℝ) else 0) ^ 2 = 2 := by
        simp [add_sq, Finset.sum_add_distrib, hij.symm, one_add_one_eq_two]
      have h := (hasGaussianLaw_sum_local hadapt hcont hzero hM hsq hcross
        (fun k ↦ (if k = i then 1 else 0) + if k = j then 1 else 0) t).2
      rw [ha] at h
      simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      rw [variance_fun_add (hL2 i t) (hL2 j t)] at h
      have hv (j : J) : Var[M j t; P] = t := by
        rw [((hB j).hasLaw_eval t).variance_eq, variance_id_gaussianReal]
      rw [hv, hv] at h
      linarith
    have hle (i j : J) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) : cov[M i s, M j t; P] = 0 := by
      have hd : IndepFun (M i s) (M j t - M j s) P := by
        rw [IndepFun_iff_Indep]
        exact (indep_of_indep_of_le_right ((hB j).indep s t hst)
          (hadapt i s).measurable.comap_le).symm
      rw [show M j t = M j s + (M j t - M j s) by abel,
        covariance_add_right (hL2 i s) (hL2 j s) ((hL2 j t).sub (hL2 j s)), hsame i j hij,
        hd.covariance_eq_zero (hL2 i s) ((hL2 j t).sub (hL2 j s)), add_zero]
    refine hG'.iIndepFun_of_covariance_eq_zero (fun j t ↦ (hm j t).aemeasurable)
      fun i j hij s t ↦ ?_
    rcases le_total s t with hst | hst
    · exact hle i j hij s t hst
    · rw [covariance_comm]
      exact hle j i hij.symm t s hst
  · have h := indep_comap_restart hX hind s
    refine (indep_of_indep_of_le_left h ?_).symm
    have : (fun ω j u ↦ M j (s + u) ω - M j s ω)
        = (fun (f : ℝ≥0 → J → ℝ) j u ↦ f u j) ∘ fun ω u ↦ X (s + u) ω - X s ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
    fun_prop

private theorem isBrownianFamily_of_localMartingale_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {J : Type*} {M : J → ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ j, StronglyAdapted 𝓕 (M j))
    (hcont : ∀ j ω, Continuous fun t ↦ M j t ω)
    (hzero : ∀ j ω, M j 0 ω = 0)
    (hM : ∀ j, IsLocalMartingale (M j) 𝓕 P)
    (hsq : ∀ j, IsLocalMartingale (fun t ω ↦ M j t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hcross : ∀ i j, i ≠ j → IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω) 𝓕 P) :
    IsBrownianFamily M 𝓕 P := by
  classical
  have hfin (S : Finset J) : IsBrownianFamily (fun j : S ↦ M j) 𝓕 P :=
    isBrownianFamily_of_finite_local (fun j ↦ hadapt j) (fun j ↦ hcont j) (fun j ↦ hzero j)
      (fun j ↦ hM j) (fun j ↦ hsq j) fun i j hij ↦ hcross i j fun h ↦ hij (Subtype.ext h)
  have hm (j : J) (t : ℝ≥0) : Measurable (M j t) := ((hadapt j t).mono (𝓕.le t)).measurable
  refine ⟨fun j ↦ ?_, hadapt, ?_, fun s ↦ ?_⟩
  · exact (LevyCharacterization.isFilteredPreBrownian_of_localMartingale (hadapt j) (hcont j)
      (hzero j) (hM j) (hsq j)).toIsPreBrownianReal
  · exact iIndepFun_iff_finset.2 fun S ↦ (hfin S).paths_independent
  · let m : J → MeasurableSpace Ω := fun j ↦
      MeasurableSpace.comap (fun ω u ↦ M j (s + u) ω - M j s ω) inferInstance
    have hsup : MeasurableSpace.comap (fun ω j u ↦ M j (s + u) ω - M j s ω) inferInstance
        = ⨆ S : Finset J, ⨆ j ∈ S, m j := by
      rw [← iSup_eq_iSup_finset, show (inferInstance : MeasurableSpace (J → ℝ≥0 → ℝ))
        = MeasurableSpace.pi from rfl, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]
      rfl
    have hmle (j : J) : m j ≤ mΩ :=
      (Measurable.of_eval fun u ↦ (hm j _).sub (hm j _)).comap_le
    have hmS (S : Finset J) : Indep (⨆ j ∈ S, m j) (𝓕 s) P :=
      indep_of_indep_of_le_left ((hfin S).future_independent s).symm (iSup₂_le fun j hj ↦
        MeasurableSpace.comap_le_comap_pi (X := fun _ : S ↦ ℝ≥0 → ℝ)
          (g := fun j ω u ↦ M j (s + u) ω - M j s ω) ⟨j, hj⟩)
    have hmono : Monotone fun S : Finset J ↦ ⨆ j ∈ S, m j := fun _ _ hST ↦
      biSup_mono fun _ hj ↦ Finset.mem_of_subset hST hj
    rw [hsup]
    exact (indep_iSup_of_monotone hmS (fun S ↦ iSup₂_le fun j _ ↦ hmle j) (𝓕.le s) hmono).symm

/-- **Paper Step 1 multi-driver share-measure tilt.**  Let `B = (B⁰, B¹)` be a continuous
two-dimensional Brownian family on a complete, right-continuous filtration.  For a continuous
adapted pathwise square-integrable `σ` whose exponential
`exp(∫₀ᵀ σ dB⁰ − ½∫₀ᵀ σ²)` has mean `1`, the measure with that density is a probability measure
and the tilted pair `(B⁰ − ∫₀^{t∧T} σ, B¹)` is a Brownian family under it. -/
theorem step1_multi_driver_share_measure_tilt
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsRightContinuous]
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
    {σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hBzero : ∀ j ω, B j 0 ω = 0)
    (hσad : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t => σ t ω)
    (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hmean : (∫ ω, Real.exp (localItoMod (hB.filtered 0) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) ∂μ) = 1) :
    let Qhat : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal
      (Real.exp (localItoMod (hB.filtered 0) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure))
    IsProbabilityMeasure Qhat ∧
      IsBrownianFamily
        ![fun t ω => B 0 t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure,
          B 1] ℱ Qhat := by
  intro Qhat
  have h0 : nullsAlg mΩ μ ≤ ℱ 0 :=
    MathFinLib.ItoLocalMartingale.nullsAlg_le_of_isComplete (μ := μ) (𝓕 := ℱ) 0
  -- integral operators for the two drivers
  obtain ⟨I0, hI0⟩ :=
    (isIntegrator_brownian (hB.filtered 0) (hBc 0)).exists_isIntegralOperator
  obtain ⟨I1, hI1⟩ :=
    (isIntegrator_brownian (hB.filtered 1) (hBc 1)).exists_isIntegralOperator
  have hB0loc : IsLocalMartingale (B 0) ℱ μ :=
    isLocalMartingale_brownian (hB.filtered 0) (hBc 0)
  have hB1loc : IsLocalMartingale (B 1) ℱ μ :=
    isLocalMartingale_brownian (hB.filtered 1) (hBc 1)
  have hprod01 : IsLocalMartingale (fun t ω => B 0 t ω * B 1 t ω) ℱ μ := by
    have hc : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
    have hS : IsFilteredPreBrownian
        (linearNoise (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (B 0) (B 1)) ℱ μ :=
      hB.pair (by norm_num : (0 : Fin 2) ≠ 1) |>.linear_brownian
        (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (by rw [hc]; norm_num)
    haveI : IsFilteredPreBrownian (B 0) ℱ μ := hB.filtered 0
    haveI : IsFilteredPreBrownian (B 1) ℱ μ := hB.filtered 1
    haveI : IsFilteredPreBrownian
        (linearNoise (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (B 0) (B 1)) ℱ μ := hS
    have hB0sq := IsFilteredPreBrownian.squareSubTime_isMartingale
      (X := B 0) (𝓕 := ℱ) (P := μ)
    have hB1sq := IsFilteredPreBrownian.squareSubTime_isMartingale
      (X := B 1) (𝓕 := ℱ) (P := μ)
    have hSsq := IsFilteredPreBrownian.squareSubTime_isMartingale
      (X := linearNoise (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (B 0) (B 1)) (𝓕 := ℱ) (P := μ)
    have hmart : Martingale (fun t ω => B 0 t ω * B 1 t ω) ℱ μ := by
      have heq : (fun t ω => B 0 t ω * B 1 t ω) =
          (fun t ω => linearNoise (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (B 0) (B 1) t ω ^ 2 -
              (t : ℝ)) -
            (2 : ℝ)⁻¹ • (fun t ω => B 0 t ω ^ 2 - (t : ℝ)) -
            (2 : ℝ)⁻¹ • (fun t ω => B 1 t ω ^ 2 - (t : ℝ)) := by
        funext t ω
        simp only [linearNoise, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hstep : (Real.sqrt 2)⁻¹ * B 0 t ω + (Real.sqrt 2)⁻¹ * B 1 t ω
            = (Real.sqrt 2)⁻¹ * (B 0 t ω + B 1 t ω) := by ring
        rw [hstep, mul_pow, hc]
        ring
      rw [heq]
      exact (hSsq.sub (hB0sq.smul (2 : ℝ)⁻¹)).sub (hB1sq.smul (2 : ℝ)⁻¹)
    exact Martingale.IsLocalMartingale hmart
      (fun ω => ((hBc 0 ω).mul (hBc 1 ω)).isCadlag)
  let hQ0 : IsFiniteVariationProcess ℱ (fun _ _ => (0 : ℝ)) := by
    simpa using (isFiniteVariationProcess_const_mul_time (𝓕 := ℱ) (Ω := Ω) (0 : ℝ))
  have hCov01 : ∀ᵐ ω ∂μ, ∀ t, covariation I0 I1 (B 0) (B 1) t ω = 0 := by
    have h := covariation_ae_eq_of_isLocalMartingale_mul_sub
      hB0loc (hB.adapted 0) (hBc 0) (hBzero 0)
      hB1loc (hB.adapted 1) (hBc 1) (hBzero 1)
      hQ0 (by simpa using hprod01) hI0 hI1
    filter_upwards [h] with ω hω
    intro t
    simpa using hω t

  -- the local Itô integral of σ against B⁰, frozen at T
  let zeroσ : ℝ≥0 → Ω → ℝ := fun _ _ => (0 : ℝ)
  have hzeroσ : PathwiseSquareIntegrable ℱ T zeroσ :=
    ⟨IsStronglyPredictable.const, fun ω => by simp [zeroσ]⟩
  let σvec : Fin 2 → ℝ≥0 → Ω → ℝ := ![σ, zeroσ]
  have hσvec : ∀ j, PathwiseSquareIntegrable ℱ T (σvec j) := by
    intro j
    fin_cases j
    · simpa [σvec] using hσ
    · simpa [σvec] using hzeroσ
  let X : ℝ≥0 → Ω → ℝ := fun t ω => localItoMod (hB.filtered 0) hσ (min t T) ω
  have hXdiff : HasItoDifferential hB T X (fun _ _ => 0) σvec := by
    refine HasItoDifferential.of_eq (x := fun _ => (0 : ℝ)) measurable_const
      (PredictableMemLp.const (0 : ℝ)) (σ' := σvec) hσvec
      (fun j => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_
    have hz1 : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod (hB.filtered 1) hzeroσ t ω = 0 :=
      localItoMod_eq_zero (hB.filtered 1) (hBc 1) hzeroσ
    filter_upwards [hz1] with ω hz1ω
    intro t ht
    simp [X, min_eq_left ht, σvec, zeroσ, Fin.sum_univ_two, hz1ω t ht, driftPath]

  -- local martingale M with bracket A = ∫₀^{t∧T} σ² ds
  let ψs : ℝ≥0 → Ω → ℝ := fun s ω => ∑ j, σvec j s ω ^ 2
  let A : ℝ≥0 → Ω → ℝ := fun t ω => driftPath ψs (min t T) ω
  obtain ⟨M, hMloc, hMa, hMc, hM0, hMd, hAraw, hMX⟩ :=
    hXdiff.exists_isLocalBracket h0 hBc hσvec
      (fun j => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  have hA : IsLocalBracket ℱ μ M A := by
    simpa [A, ψs] using hAraw
  have hψfun : ψs = fun s ω => (σ s ω) ^ 2 := by
    funext s ω
    simp [ψs, σvec, zeroσ, Fin.sum_univ_two]
  have hMT : ∀ᵐ ω ∂μ, M T ω = localItoMod (hB.filtered 0) hσ T ω := by
    filter_upwards [hMX, localItoMod_zero_ae (hB.filtered 0) (hBc 0) hσ] with ω hMXω hzero
    have h := hMXω T
    simpa [X, hzero, driftPath] using h.symm
  have hAT : ∀ ω, A T ω = ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure := by
    intro ω
    have hAeq : A T ω = driftPath (fun s ω => (σ s ω) ^ 2) T ω := by
      simp [A, min_self, hψfun]
    rw [hAeq]
    rfl
  have hMf : ∀ᵐ ω ∂μ, ∀ t, M (min t T) ω = M t ω := by
    filter_upwards [hMX] with ω hω t
    have h1 := hω t
    have h2 := hω (min t T)
    simp [X, min_assoc, AdaptedDrift.driftPath] at h1 h2
    linarith
  have hAstopped : ∀ t ω, A (min t T) ω = A t ω := by
    intro t ω
    simp [A, min_assoc]

  -- exponential local martingale N = exp(M - A/2)
  let N : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (M t ω - A t ω / 2)
  have hNa : StronglyAdapted ℱ N := fun t => by
    have h1 : StronglyMeasurable[ℱ t] (fun ω => M t ω) := hMa t
    have h2 : StronglyMeasurable[ℱ t] (fun ω => A t ω / 2) := by
      simpa [div_eq_mul_inv] using (hA.adapted t).mul_const (1 / 2)
    exact Real.continuous_exp.comp_stronglyMeasurable (h1.sub h2)
  have hNc : ∀ ω, Continuous fun t => N t ω := fun ω =>
    Real.continuous_exp.comp ((hMc ω).sub ((hA.continuous ω).div_const 2))
  have hN0 : ∀ ω, N 0 ω = 1 := fun ω => by simp [N, hM0 ω, hA.zero ω]
  have hNpos : ∀ t ω, 0 ≤ N t ω := fun t ω => (Real.exp_pos _).le
  have hNloc : IsLocalMartingale N ℱ μ :=
    hA.isLocalMartingale_exp hMloc hMa hMc hM0
  have hone : N (0 : ℝ≥0) = fun _ => (1 : ℝ) := by
    funext ω
    exact hN0 ω
  have hNsup : Supermartingale N ℱ μ :=
    supermartingale_of_isLocalMartingale_of_integrable_le hNloc hNa
      (by rw [hone]; exact integrable_const 1)
      (fun _ => ⟨0, integrable_zero _ _ _, ae_of_all _ fun ω t _ => hNpos t ω⟩)
  have hNT_eq : N T =ᵐ[μ] fun ω => Real.exp
      (localItoMod (hB.filtered 0) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) := by
    filter_upwards [hMT] with ω hω
    simp only [N, hω, hAT ω]
    congr 1
    ring
  have hNTmean : ∫ ω, N T ω ∂μ = 1 := by
    rw [integral_congr_ae hNT_eq, hmean]
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => N (min t T) ω
  have hZc : ∀ ω, IsCadlag (Z · ω) := by
    intro ω
    exact ((hNc ω).comp (continuous_id.min continuous_const)).isCadlag
  have hZnonneg : ∀ t ω, 0 ≤ Z t ω := fun t ω => hNpos (min t T) ω
  have hZmart : Martingale Z ℱ μ := by
    have hmin : Martingale (fun t => N (min t T)) ℱ μ := by
      refine hNsup.martingale_min_of_integral_le (T := T) ?_
      have hbot : ∫ ω, N (⊥ : ℝ≥0) ω ∂μ = 1 := by
        have hfun : N (⊥ : ℝ≥0) = fun _ => (1 : ℝ) := by
          funext ω
          have hb : (⊥ : ℝ≥0) = 0 := rfl
          rw [hb]
          exact hN0 ω
        rw [hfun, integral_const, probReal_univ, one_smul]
      have hle : ∫ ω, N (⊥ : ℝ≥0) ω ∂μ ≤ ∫ ω, N T ω ∂μ := by
        rw [hbot, hNTmean]
      exact hle
    simpa [Z] using hmin
  have hZTeq : Z T =ᵐ[μ] fun ω => Real.exp
      (localItoMod (hB.filtered 0) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) := by
    filter_upwards [hNT_eq] with ω hω
    simpa [Z] using hω
  have hQhat_eq_Z : Qhat = μ.withDensity fun ω => ENNReal.ofReal (Z T ω) := by
    simp only [Qhat]
    apply withDensity_congr_ae
    filter_upwards [hZTeq.symm] with ω hω
    exact congrArg ENNReal.ofReal hω
  have hZden0 := isDensityProcess_min hZmart hZc hZnonneg T
  have hZden_eq : (fun t => Z (min t T)) = Z := by
    funext t ω
    simp [Z, min_assoc]
  have hZden : IsDensityProcess ℱ μ Qhat Z := by
    rw [hZden_eq, ← hQhat_eq_Z] at hZden0
    exact hZden0
  have hZTmeas : Measurable (Z T) :=
    ((hZmart.stronglyAdapted T).mono (ℱ.le T)).measurable
  have hZTpos : ∀ ω, 0 < Z T ω := fun ω => by
    have h : Z T ω = Real.exp (M T ω - A T ω / 2) := by simp [Z, N]
    rw [h]
    exact Real.exp_pos _
  have hQ_le_P : Qhat ≪ μ := withDensity_absolutelyContinuous _ _
  have hP_le_Q : μ ≪ Qhat := by
    rw [hQhat_eq_Z]
    refine withDensity_absolutelyContinuous' hZTmeas.ennreal_ofReal.aemeasurable ?_
    filter_upwards with ω
    simp only [ENNReal.ofReal_ne_zero_iff]
    exact hZTpos ω

  -- first tilted coordinate via the scalar theorem
  have hstep1 := step1_share_measure_tilt (B := B 0) (hB := hB.filtered 0) (hBc := hBc 0)
    (hI := hI0) hσad hσc hσ hmean
  change IsProbabilityMeasure Qhat ∧
    IsFilteredPreBrownian
      (fun t ω => B 0 t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure) ℱ Qhat at hstep1
  have hProbQ : IsProbabilityMeasure Qhat := hstep1.1
  haveI : IsProbabilityMeasure Qhat := hProbQ

  -- the horizon-stopped stochastic integral L = ∫₀^{t∧T} σ dB⁰ and its operator K
  let τ : Ω → WithTop ℝ≥0 := fun _ => T
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ T
  let H : ℝ≥0 × Ω → ℝ := cutIoc τ (Function.uncurry σ)
  have hloc : IsLocallyBounded ℱ μ (Function.uncurry σ) :=
    isLocallyBounded_of_continuous hσad hσc
  have hHmeas : StronglyMeasurable[ℱ.predictable] H :=
    stronglyMeasurable_cutIoc hτ hσ.predictable
  have hHb : IsLocallyBounded ℱ μ H :=
    hloc.of_abs_le (abs_cutIoc_le τ (Function.uncurry σ))
  let L : ℝ≥0 → Ω → ℝ := I0 H
  have hLa : StronglyAdapted ℱ L := hI0.adapted H hHmeas hHb
  have hLc : ∀ ω, IsCadlag (L · ω) := hI0.cadlag H hHmeas hHb
  let K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun G => I0 (G * H)
  have hK : IsIntegralOperator ℱ μ L K := hI0.assoc hHmeas hHb
  have hLstopped : ∀ᵐ ω ∂μ, ∀ t, L t ω = I0 (Function.uncurry σ) (min t T) ω := by
    have hsp : stoppedProcess (I0 (Function.uncurry σ)) τ =
        fun t ω => I0 (Function.uncurry σ) (min t T) ω := by
      simpa [τ] using (stoppedProcess_coe_const (I0 (Function.uncurry σ)) T)
    filter_upwards [hI0.stoppedProcess_ae_eq hτ hσ.predictable hloc] with ω hω t
    rw [hsp] at hω
    simpa [L, H] using hω t
  have hLlocal : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      localItoMod (hB.filtered 0) hσ t ω = I0 (Function.uncurry σ) t ω :=
    hI0.localItoMod_ae_eq (hB.filtered 0) (hBc 0) hloc hσ
  have hMXM : ∀ᵐ ω ∂μ, ∀ t, M t ω = localItoMod (hB.filtered 0) hσ (min t T) ω := by
    filter_upwards [hMX, localItoMod_zero_ae (hB.filtered 0) (hBc 0) hσ] with ω hω hzero t
    have h1 := hω t
    simp [X, hzero, driftPath] at h1
    exact h1.symm
  have hL_eq_M : ∀ᵐ ω ∂μ, ∀ t, L t ω = M t ω := by
    filter_upwards [hLstopped, hLlocal, hMXM] with ω hLstω hLlocω hMXMω t
    calc
      L t ω = I0 (Function.uncurry σ) (min t T) ω := hLstω t
      _ = localItoMod (hB.filtered 0) hσ (min t T) ω :=
        (hLlocω (min t T) (min_le_right t T)).symm
      _ = M t ω := (hMXMω t).symm
  obtain ⟨KM, hKM⟩ :=
    (isIntegrator_of_isLocalMartingale hMloc hMa (fun ω => (hMc ω).isCadlag)).exists_isIntegralOperator
  have hExpL : ∀ᵐ ω ∂μ, ∀ t, stochasticExp K L t ω = stochasticExp KM M t ω := by
    refine stochasticExp_ae_eq_of_sub_zero hK hLa hLc hKM hMa
      (fun ω => (hMc ω).isCadlag) ?_
    filter_upwards [hL_eq_M] with ω hω t
    rw [hω t, hω 0]
  have hMexp : ∀ᵐ ω ∂μ, ∀ t,
      stochasticExp KM M t ω = Real.exp (M t ω - A t ω / 2) :=
    hA.stochasticExp_ae_eq hMloc hMa hMc hM0 hKM
  have hZeq : ∀ᵐ ω ∂μ, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω := by
    filter_upwards [hExpL, hMexp, hMf] with ω hExpLω hMexpω hMfω
    intro t
    have hZt : Z t ω = Real.exp (M t ω - A t ω / 2) := by
      calc
        Z t ω = Real.exp (M (min t T) ω - A (min t T) ω / 2) := rfl
        _ = Real.exp (M t ω - A t ω / 2) := by rw [hMfω t, hAstopped t ω]
    have hZ0 : Z 0 ω = 1 := by
      simp [Z, N, hM0, hA.zero]
    rw [hZt, hZ0, one_mul, hExpLω t, hMexpω t]

  -- second coordinate: tilt by the scalar density process, with zero cross-bracket
  have hZeroOp : IsIntegralOperator ℱ μ (fun _ _ => (0 : ℝ)) (fun _ _ _ => 0) := by
    have hfun0 : (0 : ℝ) • (B 0) = fun _ _ => (0 : ℝ) := by
      funext t ω
      simp
    have hop0 : (fun H => (0 : ℝ) • I0 H) =
        fun (_ : ℝ≥0 × Ω → ℝ) (_ : ℝ≥0) (_ : Ω) => (0 : ℝ) := by
      funext H t ω
      simp
    have h := hI0.const_smul (0 : ℝ)
    rw [hfun0, hop0] at h
    exact h
  have hD : IsIntegralOperator ℱ μ (covariation I0 I1 (B 0) (B 1)) (fun _ _ _ => 0) := by
    refine hZeroOp.iff_of_sub_zero.2 ?_
    filter_upwards [hCov01] with ω hω
    intro t
    simp [hω t, hω 0]
  have hCovL1 : ∀ᵐ ω ∂μ, ∀ t, covariation K I1 L (B 1) t ω = 0 := by
    filter_upwards [covariation_integral_left_ae_eq hI0 hI1 hD
      (hB.adapted 0) (fun ω => (hBc 0 ω).isCadlag)
      (hB.adapted 1) (fun ω => (hBc 1 ω).isCadlag) hHmeas hHb] with ω hω
    intro t
    exact hω t
  have hN1pre0 : IsFilteredPreBrownian
      (fun t ω => B 1 t ω - covariation I1 K (B 1) L t ω) ℱ Qhat :=
    hZden.isFilteredPreBrownian_sub_covariation hP_le_Q (hB.filtered 1) (hBc 1)
      hI1 hK hLa hLc hZeq
  have hCovL1Q : ∀ᵐ ω ∂Qhat, ∀ t, covariation K I1 L (B 1) t ω = 0 :=
    hQ_le_P.ae_le hCovL1
  have hN1pre : IsFilteredPreBrownian (B 1) ℱ Qhat := by
    refine hN1pre0.congr (hB.adapted 1) ?_
    intro t
    filter_upwards [hCovL1Q] with ω hω
    have hcomm := congrFun (congrFun (covariation_comm I1 K (B 1) L) t) ω
    simp [hcomm, hω t]

  -- the tilted pair
  let F : ℝ≥0 → Ω → ℝ := fun t ω => driftPath σ (min t T) ω
  let N0 : ℝ≥0 → Ω → ℝ := fun t ω => B 0 t ω - F t ω
  have hσint : ∀ ω, IntegrableOn (fun s => σ s ω) (Ioc 0 T) timeMeasure := by
    intro ω
    exact ((hσc ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hF : IsFiniteVariationProcess ℱ F :=
    isFiniteVariationProcess_driftPath_min hσ.predictable hσint
  have hFzero : ∀ ω, F 0 ω = 0 := hF.zero
  have hN0ad : StronglyAdapted ℱ N0 := fun t => (hB.adapted 0 t).sub (hF.adapted t)
  have hN0c : ∀ ω, Continuous fun t => N0 t ω := fun ω => (hBc 0 ω).sub (hF.continuous ω)
  have hN0zero : ∀ ω, N0 0 ω = 0 := fun ω => by simp [N0, hBzero 0, hFzero ω]
  have hN0pre : IsFilteredPreBrownian N0 ℱ Qhat := by
    simpa [N0, F, driftPath] using hstep1.2
  let IF : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := hF.toIsCadlagFiniteVariation.stieltjesOperator
  have hIFop : IsIntegralOperator ℱ μ F IF := hF.toIsCadlagFiniteVariation.isIntegralOperator
  let J0 : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun G => I0 G + (-1 : ℝ) • IF G
  have hJ0add : IsIntegralOperator ℱ μ (B 0 + (-1 : ℝ) • F) J0 :=
    hI0.add (hIFop.const_smul (-1))
  have hJ0 : IsIntegralOperator ℱ μ N0 J0 := by
    refine hJ0add.iff_of_sub_zero.2 ?_
    filter_upwards with ω
    intro t
    simp [N0, F, hBzero 0, hFzero, Pi.add_apply, sub_eq_add_neg]
  have hCovFB1 : ∀ᵐ ω ∂μ, ∀ t, covariation IF I1 F (B 1) t ω = 0 :=
    covariation_ae_eq_zero hIFop hI1 hF.adapted (fun ω => (hF.continuous ω).isCadlag)
      (ae_of_all _ fun ω => hF.boundedVariation ω) (hB.adapted 1)
      (fun ω => (hBc 1 ω).isCadlag)
      (ae_of_all _ fun ω t => Or.inl ((hF.continuous ω).continuousAt))
  have hN0plus : N0 = B 0 + (-1 : ℝ) • F := by
    funext t ω
    simp [N0, Pi.add_apply, sub_eq_add_neg]
  have hBilin := covariation_add_smul_ae_eq (X := B 0) (X' := F) (a := (-1 : ℝ))
    (Y := B 1) hJ0add hI0 hIFop hI1
    (hB.adapted 0) (fun ω => (hBc 0 ω).isCadlag)
    hF.adapted (fun ω => (hF.continuous ω).isCadlag)
    (hB.adapted 1) (fun ω => (hBc 1 ω).isCadlag)
  have hCovN0B1 : ∀ᵐ ω ∂μ, ∀ t, covariation J0 I1 N0 (B 1) t ω = 0 := by
    rw [hN0plus]
    filter_upwards [hBilin, hCov01, hCovFB1] with ω hbil h01 hfb
    intro t
    rw [hbil t, h01 t, hfb t]
    ring
  have hJ0Q : IsIntegralOperator ℱ Qhat N0 J0 :=
    hJ0.of_absolutelyContinuous hQ_le_P hP_le_Q
  have hI1Q : IsIntegralOperator ℱ Qhat (B 1) I1 :=
    hI1.of_absolutelyContinuous hQ_le_P hP_le_Q
  have hCovQ : ∀ᵐ ω ∂Qhat, ∀ t, covariation J0 I1 N0 (B 1) t ω = 0 :=
    hQ_le_P.ae_le hCovN0B1

  -- local martingales and Levy characterization
  have hN0locQ : IsLocalMartingale N0 ℱ Qhat :=
    isLocalMartingale_brownian hN0pre hN0c
  have hN1locQ : IsLocalMartingale (B 1) ℱ Qhat :=
    isLocalMartingale_brownian hN1pre (hBc 1)
  haveI : IsFilteredPreBrownian N0 ℱ Qhat := hN0pre
  haveI : IsFilteredPreBrownian (B 1) ℱ Qhat := hN1pre
  have hProdSubQ : IsLocalMartingale
      ((fun t ω => N0 t ω * B 1 t ω - N0 0 ω * B 1 0 ω) -
        covariation J0 I1 N0 (B 1)) ℱ Qhat :=
    isLocalMartingale_mul_sub_covariation hN0locQ hN0ad (fun ω => (hN0c ω).isCadlag)
      hN1locQ (hB.adapted 1) (fun ω => (hBc 1 ω).isCadlag) hJ0Q hI1Q
  have hProdQ : IsLocalMartingale (fun t ω => N0 t ω * B 1 t ω) ℱ Qhat := by
    refine isLocalMartingale_congr_ae hProdSubQ
      (fun t => (hN0ad t).mul (hB.adapted 1 t))
      (fun ω => ((hN0c ω).mul (hBc 1 ω)).isCadlag) ?_
    filter_upwards [hCovQ] with ω hω t
    simp [Pi.sub_apply, hω t, hN0zero ω, hBzero 1 ω]
  have hQfam : IsBrownianFamily ![N0, B 1] ℱ Qhat := by
    refine isBrownianFamily_of_localMartingale_local (M := ![N0, B 1])
      (by intro j; fin_cases j <;> simp [hN0ad, hB.adapted 1])
      (by intro j ω; fin_cases j <;> simp [hN0c, hBc 1])
      (by intro j ω; fin_cases j <;> simp [hN0zero, hBzero 1])
      (by intro j; fin_cases j <;> simp [hN0locQ, hN1locQ])
      (by
        intro j
        fin_cases j
        · exact Martingale.IsLocalMartingale
            (IsFilteredPreBrownian.squareSubTime_isMartingale (X := N0) (𝓕 := ℱ) (P := Qhat))
            (fun ω => (((hN0c ω).pow 2).sub NNReal.continuous_coe).isCadlag)
        · exact Martingale.IsLocalMartingale
            (IsFilteredPreBrownian.squareSubTime_isMartingale (X := B 1) (𝓕 := ℱ) (P := Qhat))
            (fun ω => (((hBc 1 ω).pow 2).sub NNReal.continuous_coe).isCadlag))
      (by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · simpa using hProdQ
        · simpa [mul_comm] using hProdQ
        · exact False.elim (hij rfl))
  have hfam_eq : (![N0, B 1] : Fin 2 → ℝ≥0 → Ω → ℝ) =
      ![fun t ω => B 0 t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure, B 1] := by
    funext j t ω
    fin_cases j <;> simp [N0, F, driftPath]
  rw [hfam_eq] at hQfam
  exact ⟨hProbQ, hQfam⟩

/-- **Paper Step 1 (unit linear combination).**  For `a² + b² = 1`, under the share measure
`Qhat` the combination `a B⁰ + b B¹ − a ∫₀^{t∧T} σ ds` is a pre-Brownian motion. -/
theorem step1_multi_driver_linear_combination
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete μ] [ℱ.IsRightContinuous]
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
    {σ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    (hBzero : ∀ j ω, B j 0 ω = 0)
    (hσad : StronglyAdapted ℱ σ)
    (hσc : ∀ ω, Continuous fun t => σ t ω)
    (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hmean : (∫ ω, Real.exp (localItoMod (hB.filtered 0) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure) ∂μ) = 1)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    let Qhat : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal
      (Real.exp (localItoMod (hB.filtered 0) hσ T ω -
        (1 / 2) * ∫ s in Ioc 0 T, (σ s ω) ^ 2 ∂timeMeasure))
    IsProbabilityMeasure Qhat ∧
      IsFilteredPreBrownian
        (fun t ω => a * B 0 t ω + b * B 1 t ω -
          a * ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure) ℱ Qhat := by
  intro Qhat
  have hmain := step1_multi_driver_share_measure_tilt
    (B := B) (hB := hB) hBc hBzero hσad hσc hσ hmean
  change IsProbabilityMeasure Qhat ∧
    IsBrownianFamily
      ![fun t ω => B 0 t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure,
        B 1] ℱ Qhat at hmain
  have hlin : IsFilteredPreBrownian
      (linearNoise a b (fun t ω => B 0 t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure)
        (B 1)) ℱ Qhat :=
    hmain.2.linear_brownian a b hab
  have hproc : linearNoise a b
      (fun t ω => B 0 t ω - ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure) (B 1) =
      fun t ω => a * B 0 t ω + b * B 1 t ω -
        a * ∫ s in Ioc 0 (min t T), σ s ω ∂timeMeasure := by
    funext t ω
    simp [linearNoise]
    ring
  rw [hproc] at hlin
  exact ⟨hmain.1, hlin⟩

end RoughLogSVStochastic
