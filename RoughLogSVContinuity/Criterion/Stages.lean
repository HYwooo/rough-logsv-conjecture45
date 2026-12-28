import RoughLogSVContinuity.Criterion.SeriesSq
import RoughLogSVContinuity.Criterion.LinStable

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

structure Stage (hB : IsBrownianFamily B ℱ μ) (n : ℕ) where
  k : ℝ → ℝ
  good : Good n k
  y : Sol hB good.ok

def Step (s : Stage hB n) (c : ℝ) (z : Stage hB (n+1)) :=
  0 < c ∧ c ≤ eps n ∧
  eLpNorm (fun x => c * P (n+1) x) 2 (volume.restrict (Icc 0 ((n:ℝ)+1))) ≤ ENNReal.ofReal (eps n) ∧
  z.k = (fun t => s.k t + c * P (n+1) t) ∧
  μ (Bad (n+1) (eps n) s.y.x z.y.x) ≤ ENNReal.ofReal (eps n)

lemma next (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (s : Stage hB n) : ∃ (c : ℝ) (z : Stage hB (n+1)), Step s c z := by
  obtain ⟨δ,hd,hs⟩ := stable hB hw s.good.ok (pg (n+1)).ok (n+1) (ep n)
  obtain ⟨c,hc,hδ,he,hf⟩ := tiny n hd
  obtain ⟨Y⟩ := linear hB hw h0 (s.good.next hc).ok
  refine ⟨c,⟨_,s.good.next hc,Y⟩,hc,he,hf,rfl,?_⟩
  have hh {k : ℝ≥0 → ℝ} (hk : k = (fun r => onAxis s.k r + c * onAxis (P (n+1)) r))
      {hl : IsVolterraKernel k (2 * H (n+1))} (W : Sol hB hl) :
      μ (Bad (n+1) (eps n) s.y.x W.x) ≤ ENNReal.ofReal (eps n) := by
    subst k
    exact hs hc hδ s.y W
  refine hh ?_ Y
  funext r
  by_cases h : r = 0 <;> simp [onAxis,h]

def partialK (a : ℕ → ℝ) (n : ℕ) (t : ℝ) := 1 + ∑ i ∈ Finset.range n, term a i t

lemma series (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ (a : ℕ → ℝ) (s : ∀ n, Stage hB n), Small a ∧ (∀ n, (s n).k = partialK a n) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t ≤ (n:ℝ≥0)+1,
      dist ((s n).y.x t ω) ((s (n+1)).y.x t ω) ≤ eps n := by
  choose c z h using fun n (s : Stage hB n) => next hw h0 s
  obtain ⟨X⟩ := linear hB hw h0 one_good.ok
  let s : ∀ n, Stage hB n := Nat.rec (motive := Stage hB) ⟨_,one_good,X⟩ z
  let a := fun n => c n (s n)
  have hs (n : ℕ) : Step (s n) (a n) (s (n+1)) := h n (s n)
  refine ⟨a,s,⟨fun n => (hs n).1,fun n => (hs n).2.1,fun n => (hs n).2.2.1⟩,?_,?_⟩
  · intro n
    induction n with
    | zero => funext t;change 1 = _;simp [partialK]
    | succ n ih =>
      rw [(hs n).2.2.2.1,ih]
      funext t
      simp only [partialK,Finset.sum_range_succ,term,add_assoc]
  let E := fun (n : ℕ) => Bad (n+1) (eps n) (s n).y.x (s (n+1)).y.x
  have hE : ∑' n, μ (E n) ≠ ∞ := by
    refine (lt_of_le_of_lt (tsum_le_tsum (f := fun n => μ (E n)) (g := fun n => ENNReal.ofReal (eps n)) (fun n => (hs n).2.2.2.2)) ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ep n).le) es]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem (μ := μ) (s := E) hE] with ω hω
  filter_upwards [hω] with n hn
  exact fun t ht => le_of_not_gt fun h => hn ⟨t,ht,h⟩

end Criterion
