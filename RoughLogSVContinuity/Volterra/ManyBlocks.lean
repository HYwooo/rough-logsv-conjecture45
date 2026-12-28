import RoughLogSVContinuity.Volterra.CellEnergy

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

def window (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0)+1)

lemma windows : Tendsto window atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa [window, Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)

lemma survival (hst : IsStop ℱ τ) (hp : ∀ᵐ ω ∂μ, 0 < τ ω) :
    ∀ᶠ n in atTop, 1/2 ≤ μ.real (live τ (window n)) := by
  let E := fun n => live τ (window n)
  have hm : Monotone E := by
    intro i j hij ω hω
    have hl : window j ≤ window i := by
      unfold window
      gcongr
    exact hl.trans_lt hω
  have h1 : μ (⋃ n, E n) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun n => ℱ.le _ _ (live_meas hst (window n)))]
    refine le_antisymm (nonpos_iff_eq_zero.mpr ?_) zero_le
    apply ae_iff.mp
    filter_upwards [hp] with ω hω
    obtain ⟨n,hn⟩ := (windows.eventually_lt_const hω).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [h1] at h
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at ht
  exact (ht.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).mono fun _ h => h.le

def node (n i : ℕ) := ((i:ℝ)/speed n).toNNReal
lemma node_val (n i : ℕ) : (node n i : ℝ) = (i:ℝ)/speed n :=
  Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg i) (speed_pos n).le)
lemma node_step (n i : ℕ) :
    speed n * ((node n (i+1):ℝ) - node n i) = 1 := by
  have hs := speed_pos n
  rw [node_val,node_val,Nat.cast_succ]; field_simp;ring
lemma node_mono (n : ℕ) : Monotone (node n) := by
  intro i j hij
  apply NNReal.coe_le_coe.mp
  rw [node_val,node_val]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (speed_pos n).le
lemma last_node (n : ℕ) : node n (blocks n) = window n := by
  have hb : 0 < (blocks n:ℝ) := by unfold blocks;positivity
  apply NNReal.coe_injective
  rw [node_val,speed]
  simp only [window,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast]
  field_simp

lemma impossible_grid (n : ℕ)
    (hs : ∀ i < blocks n, 1 ≤ 64 * penalty n *
      (μ.real (live τ (node n i)) - μ.real (live τ (node n (i+1))))) : False := by
  let p := fun i => μ.real (live τ (node n i))
  have hp : 0 < penalty n := Real.exp_pos _
  have step (i : ℕ) (hi : i ≤ blocks n) :
      (i:ℝ) ≤ 64 * penalty n * (p 0 - p i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 : 1 ≤ 64 * penalty n * (p i - p (i+1)) := hs i hi
      rw [Nat.cast_succ];linarith
  have h : p 0 - p (blocks n) ≤ 1 :=
    (sub_le_self _ measureReal_nonneg).trans (by
      have he := measureReal_mono (μ := μ) (subset_univ (live τ (node n 0)))
      simpa only [probReal_univ] using he)
  have h' := (step _ le_rfl).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hl : 64 * penalty n < (blocks n:ℝ) := by
    unfold blocks
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil (64 * penalty n)]
  linarith

end Barrier
