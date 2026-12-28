import RoughLogSVContinuity.CompletelyMonotone.MomentUniqueness
import MathFinLib.Probability.Analysis.CompleteMonotonicity.Approximation

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

open MathFinLib.CompleteMonotonicity

def atoms {ι : Type*} (s : Finset ι) (c z : ι → ℝ) :=
  ∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (z i)

section
variable {ι : Type*} (u : Finset ι) (c z : ι → ℝ)
instance atoms_fin : IsFiniteMeasure (atoms u c z) := by
  constructor
  simp only [atoms,sum_apply,smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
lemma atoms_supp {S : Set ℝ} (hz : ∀ i, z i ∈ S) :
    ∀ᵐ x ∂atoms u c z, x ∈ S := by
  rw [ae_iff,atoms,sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [Measure.dirac_apply,hz]
lemma atoms_eval (hc : ∀ i, 0 ≤ c i) (f : ℝ → ℝ) :
    (∫ y, f y ∂atoms u c z) = ∑ i ∈ u, c i * f (z i) := by
  unfold atoms
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by finiteness)).smul_measure
    ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (hc i)]
end

def pathPow (t : ℝ) (ht : 0 < t) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (min (max x 0) 1)^t, (Real.continuous_rpow_const ht.le).comp
      ((continuous_id.max continuous_const).min continuous_const)⟩ 1 (by
      have hb (x : ℝ) : (min (max x 0) 1)^t ∈ Icc (0:ℝ) 1 := by
        have hn : 0 ≤ min (max x 0) 1 := le_min (le_max_right _ _) zero_le_one
        exact ⟨by positivity,Real.rpow_le_one hn (min_le_right _ _) ht.le⟩
      intro x y
      change dist ((min (max x 0) 1)^t) ((min (max y 0) 1)^t) ≤ _
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2])

lemma pathPow_eq (ht : 0 < t) (hy : y ∈ Icc (0:ℝ) 1) :
    pathPow t ht y = y^t := by
  change (min (max y 0) 1)^t = _
  rw [max_eq_left hy.1,min_eq_left hy.2]

/-- Approximate the shift by positive mixtures, compactifying the rate
variable by exp(-x). No finite total mass is required at shift zero. -/
theorem shifted_bernstein (h : CM K) (ha : 0 < a) :
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ), UnitSupp μ ∧
      ∀ t : ℝ, 0 < t → (∫ y, y^t ∂μ) = K (a+t) := by
  obtain ⟨A,C,hA,he⟩ := cm_approximation (f := K) (T := a)
    (fun t ht => h _ (ha.trans_le ht))
  let u := fun n : ℕ => Finset.range (n^2+1)
  let z := fun n j : ℕ => Real.exp (-((j:ℝ)/n))
  have hz (n j) : z n j ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  let D := fun n => atoms (u n) (A n) (z n)
  let F : ℕ → FiniteMeasure ℝ := fun n => ⟨D n,inferInstance⟩
  have hb (n) : F n ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ C.toNNReal ∧ μ (Icc 0 1)ᶜ = 0} := by
    constructor
    · have hg := atoms_eval (u n) (A n) (z n) (hA.nonneg n) (fun _ => 1)
      simp only [integral_const,smul_eq_mul,mul_one] at hg
      exact NNReal.coe_le_coe.mp (hg.le.trans ((hA.bound n).trans (Real.le_coe_toNNReal _)))
    change (D n (Icc 0 1)ᶜ).toNNReal = 0
    have hd : D n (Icc 0 1)ᶜ = 0 := ae_iff.mp (atoms_supp (u n) (A n) (z n) (hz n))
    rw [hd]; rfl
  obtain ⟨μ,hm,hpt⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact C.toNNReal (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_mapClusterPt
      (u := F) (f := atTop) (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hb)))
  let l := 𝓝 μ ⊓ map F atTop
  have : NeBot l := hpt
  have hlim : Tendsto id l (𝓝 μ) := tendsto_id.mono_left inf_le_left
  have hs : UnitSupp (μ:Measure ℝ) := by
    have hh := congrArg (fun t : ℝ≥0 => (t:ℝ≥0∞)) hm.2
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero] at hh
    exact ae_iff.mpr hh
  refine ⟨μ,inferInstance,hs,?_⟩
  intro t ht
  have hh := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (pathPow t ht)
  have hw (n : ℕ) : (∫ y, pathPow t ht y ∂(F n:Measure ℝ)) = mixSum A n t := by
    refine (atoms_eval (u n) (A n) (z n) (hA.nonneg n) (pathPow t ht)).trans ?_
    exact Finset.sum_congr rfl fun j _ => by
      rw [pathPow_eq ht (hz n j),show z n j = Real.exp (-((j:ℝ)/n)) from rfl,← Real.exp_mul]
  have ht' : Tendsto (fun N : FiniteMeasure ℝ => ∫ y, pathPow t ht y ∂(N:Measure ℝ))
      l (𝓝 (K (a+t))) := by
    refine Tendsto.mono_left ?_ (show l ≤ map F atTop from inf_le_right)
    rw [tendsto_map'_iff]
    exact (he t ht).congr fun n => (hw n).symm
  exact (integral_congr_ae (hs.mono fun _ hy => (pathPow_eq ht hy).symm)).trans
    (tendsto_nhds_unique hh ht')

end Kernels
