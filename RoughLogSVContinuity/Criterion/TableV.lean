import RoughLogSVContinuity.Criterion.LimitDom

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

abbrev ArrayV (Ω : Type*) := ℕ → ℕ → Ω → ℝ

def idx (n : ℕ) (t : ℝ≥0) := min ⌊(t:ℝ) * (n+1)⌋₊ (n*(n+1))
def point (n i : ℕ) : ℝ≥0 := (i:ℝ≥0)/(n+1)

def readV (A : ArrayV Ω) (n : ℕ) : Proc Ω := fun t => A n (idx n t)
def tab (v : Proc Ω) : ArrayV Ω := fun n i => v (point n i)

lemma before (n : ℕ) (t : ℝ≥0) : point n (idx n t) ≤ t := by
  rw [← NNReal.coe_le_coe,point,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast,
    NNReal.coe_natCast,div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))

lemma near_grid (n : ℕ) (ht : t ≤ n) :
    dist t (point n (idx n t)) < 1 / ((n:ℝ)+1) := by
  have h : (t:ℝ) ≤ n := by exact_mod_cast ht
  have hh : ⌊(t:ℝ) * (n+1)⌋₊ ≤ n*(n+1) := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    exact (Nat.floor_le (by positivity)).trans (by gcongr)
  rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (before n t)))]
  simp only [point,idx,min_eq_left hh,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
  rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ (by positivity),add_comm (1:ℝ)]
  exact Nat.lt_floor_add_one _

lemma tab_ad (hv : Nice ℱ v) (n : ℕ) : StronglyAdapted ℱ (readV (tab v) n) :=
  fun t => (hv.ad _).mono (ℱ.mono (before n t))

omit mΩ in
lemma tab_tracks {ω : Ω} (hc : Continuous fun t => v t ω) : Tracks (readV (tab v)) v ω := by
  intro T
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := (0:ℝ≥0)) (b := T) |>.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  filter_upwards [eventually_ge_atTop ⌈T⌉₊,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd] with n hn h t ht
  exact hδ t ⟨zero_le,ht⟩ _ ⟨zero_le,(before _ _).trans ht⟩
    ((near_grid n ((show t ≤ T from ht).trans ((Nat.le_ceil T).trans (Nat.cast_le.mpr hn)))).trans h)

def Coherent (A : ArrayV Ω) (ω : Ω) :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ m ≥ N, ∀ n ≥ N, ∀ s ≤ T, ∀ t ≤ T, dist s t < δ →
    dist (readV A m s ω) (readV A n t ω) < ε

omit mΩ in
lemma coherent_of_tracks {ω : Ω} {A : ArrayV Ω} (hc : Continuous fun t => v t ω)
    (he : Tracks (readV A) v ω) : Coherent A ω := by
  intro T ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (he T) _ hp)
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := (0:ℝ≥0)) (b := T) |>.uniformContinuousOn_of_continuous hc.continuousOn) _ hp
  refine ⟨N,δ,hd,fun m hm n hn s hs t ht hst => ?_⟩
  refine lt_of_le_of_lt (dist_triangle4 _ (v s ω) (v t ω) _) ?_
  rw [dist_comm (readV A m s ω)]
  linarith [hN m hm s hs, hN n hn t ht, hh s ⟨zero_le,hs⟩ t ⟨zero_le,ht⟩ hst]

end Criterion
