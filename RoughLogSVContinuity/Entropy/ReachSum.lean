import RoughLogSVContinuity.Entropy.Reach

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

lemma E_le (hk : LocSq k) (hs : s ≤ t) (ht : t ≤ 1) : E k s ≤ E k t :=
  integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hs))
    (ae_of_all _ fun _ => sq_nonneg _) ((ksq hk).integrable_sq.mono_measure
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)))

lemma band_pos (hk : LocSq k) (n : ℕ) : 0 ≤ band k n :=
  sub_nonneg.mpr (E_le hk (ranti (Nat.le_succ _)) (rle _))

def BandsFinite (k : ℝ → ℝ) := Summable (wgt k)

lemma sum_of_reach (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) {A : Set Ω} (hA : MeasurableSet A) (hp : 1/2 ≤ μ.real A)
    (hd : d ≤ 1) (hd0 : 0 < d) (hc : CM k) (hn : Nonzero k) (hk : LocSq k)
    (hb : ∀ {n x}, Reach hW A k d n x → x ≤ R) : BandsFinite k := by
  obtain ⟨n,h⟩ := (rlim.eventually_lt_const hd0).exists
  let F := fun j => wgt k (j+(n+1))
  have he (m : ℕ) : ∃ x y, Reach hW A k d (m+n) x ∧ Reach hW A k d (m+n+1) y ∧
      (∑ i ∈ Finset.range m, F i) = x+y := by
    induction m with
    | zero =>
      rw [zero_add]
      exact ⟨0,0,start hW hw hp h.le k,start hW hw hp ((ranti (Nat.le_succ _)).trans h.le) k,by simp⟩
    | succ m ih =>
      obtain ⟨x,y,hx,hy,hs⟩ := ih
      rw [Finset.sum_range_succ,hs,show m.succ+n=m+n+1 by omega]
      refine ⟨y,x+wgt k (m+n+1),hy,hx.next hw h0 hA hd hc hn hk,?_⟩
      simp only [F,← Nat.add_assoc];ring
  apply (summable_nat_add_iff (n+1)).mp
  refine summable_of_sum_range_le (fun i => wpos k _) (c := R+R) (fun m => ?_)
  obtain ⟨x,y,hx,hy,hs⟩ := he m
  exact hs.trans_le (add_le_add (hb hx) (hb hy))

end Entropy
