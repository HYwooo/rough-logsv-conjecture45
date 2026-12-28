import RoughLogSVContinuity.Entropy.Tails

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

def loc (n i : ℕ) := (i:ℝ≥0) * rad n
def pt (n : ℕ) (t : ℝ≥0) := loc n ⌊t * (M n : ℝ≥0)⌋₊
def mesh (T : ℝ≥0) (n : ℕ) := (Finset.range (⌊T * (M n:ℝ≥0)⌋₊+1)).image (loc n)

lemma p_le (n : ℕ) (t : ℝ≥0) : pt n t ≤ t := by
  have h : 0 < (M n:ℝ≥0) := by exact_mod_cast Mp n
  rw [pt,loc,rad,← div_eq_mul_inv,div_le_iff₀ h]
  exact Nat.floor_le zero_le

lemma p_gap (n : ℕ) (t : ℝ≥0) : t - pt n t ≤ rad n := by
  have h : 0 < (M n:ℝ≥0) := by exact_mod_cast Mp n
  rw [tsub_le_iff_right,pt,loc,← one_add_mul,rad,← div_eq_mul_inv,le_div_iff₀ h,add_comm]
  exact (Nat.lt_floor_add_one _).le

lemma p_mem (ht : t ≤ T) (n : ℕ) : pt n t ∈ mesh T n := by
  refine Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
  exact Nat.floor_mono (mul_le_mul_left ht _)

lemma mesh_le (h : t ∈ mesh T n) : t ≤ T := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact le_trans (b := pt n T) (mul_le_mul_left
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _) (p_le n T)

lemma mesh_card (T : ℝ≥0) (n : ℕ) :
    ((mesh T n).card:ℝ) ≤ ((T:ℝ)+1) * (M n:ℝ) := by
  have h : ((mesh T n).card:ℝ≥0) ≤ (T+1) * M n := by
    unfold mesh
    refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (Nat.floor_le zero_le) (by exact_mod_cast (show 1 ≤ M n from Mp n))
  exact_mod_cast h

lemma loc_best (h : loc n i ≤ t) : loc n i ≤ pt n t := by
  have hp : 0 < (M n:ℝ≥0) := by exact_mod_cast Mp n
  rw [loc,rad,← div_eq_mul_inv,div_le_iff₀ hp] at h
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.le_floor h)) _

lemma parent_pt (n : ℕ) (t : ℝ≥0) : pt n (pt (n+1) t) = pt n t := by
  apply le_antisymm (loc_best ((p_le _ _).trans (p_le _ _)))
  apply loc_best
  obtain ⟨d,hd⟩ : M n ∣ M (n+1) := pow_dvd_pow _ (by unfold L;rw [pow_succ];omega)
  have hm : (M (n+1):ℝ≥0) = M n * (d:ℝ≥0) := by exact_mod_cast hd
  have h : 0 < (M (n+1):ℝ≥0) := by exact_mod_cast Mp _
  have hd' : (d:ℝ≥0) ≠ 0 := by intro he;rw [hm,he,mul_zero] at h;exact lt_irrefl _ h
  have e (i : ℕ) : loc n i = loc (n+1) (i*d) := by
    rw [loc,loc,rad,rad,hm,Nat.cast_mul,mul_inv];field_simp
  change pt n t ≤ pt (n+1) t
  have he := p_le n t
  rw [pt,e] at he ⊢
  exact loc_best he

lemma pt_lim (t : ℝ≥0) : Tendsto (fun n => pt n t) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(NNReal.tendsto_coe.mpr rlim).eventually_lt_const hε] with n hn
  rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (p_le _ _))),
    ← NNReal.coe_sub (p_le _ _)]
  exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr (p_gap n t)) hn

end Entropy
