import RoughLogSVContinuity.Criterion.Powers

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

def Tracks (F : ℕ → Proc Ω) (v : Proc Ω) (ω : Ω) :=
  ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => F n t ω) (fun t => v t ω) atTop (Iic T)

def Fits (F : ℕ → Proc Ω) (ω : Ω) :=
  ∃ x : ℝ≥0 → ℝ, Continuous x ∧ ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => F n t ω) x atTop (Iic T)

variable {F : ℕ → Proc Ω} {ω : Ω}

omit mΩ in
lemma Tracks.at_time (h : Tracks F v ω) (t : ℝ≥0) :
    Tendsto (fun n => F n t ω) atTop (𝓝 (v t ω)) :=
  (h t).tendsto_at (mem_Iic.mpr le_rfl)

omit [IsProbabilityMeasure μ] in
lemma limit_nice (h0 : nullsAlg mΩ μ ≤ ℱ 0) (ha : ∀ n, StronglyAdapted ℱ (F n))
    (he : ∀ᵐ ω ∂μ, Fits F ω) : ∃ v : Proc Ω, Nice ℱ v ∧ ∀ᵐ ω ∂μ, Tracks F v ω := by
  classical
  obtain ⟨G,hG,hN,hg⟩ := ItoLocalMartingale.exists_nullsAlg_of_ae he
  let x := fun (ω : Ω) => if h : ω ∈ G then (hg ω h).choose else fun _ : ℝ≥0 => (0:ℝ)
  let v : Proc Ω := fun s ω => x ω s
  have ht (ω : Ω) (h : ω ∈ G) : Tracks F v ω := by
    simpa only [Tracks,v,x,dite_eq_left h] using (hg ω h).choose_spec.2
  have hh : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hN
  refine ⟨v,⟨?_,?_⟩,hh.mono ht⟩
  · intro t
    refine stronglyMeasurable_of_tendsto atTop (fun n => (ha n t).indicator
      (ℱ.mono zero_le _ (h0 _ hG))) (tendsto_pi_nhds.mpr (fun ω => ?_))
    by_cases h : ω ∈ G
    · simpa only [indicator_of_mem h] using (ht ω h).at_time t
    · simp only [indicator_of_notMem h,v,x,dite_eq_right h,tendsto_const_nhds]
  · intro ω
    by_cases h : ω ∈ G
    · simpa only [v,x,dite_eq_left h] using (hg ω h).choose_spec.1
    · simp [v,x,h,continuous_const]

omit mΩ in
lemma geo_fits (hc : ∀ n, Continuous fun t => F n t ω)
    (he : ∀ᶠ n : ℕ in atTop, ∀ t ≤ (n:ℝ≥0)+1, dist (F n t ω) (F (n+1) t ω) ≤ eps n) :
    Fits F ω := by
  let v := fun t => limUnder atTop (fun n => F n t ω)
  have hu (T : ℝ≥0) : TendstoUniformlyOn (fun n t => F n t ω) v atTop (Iic T) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop ⌈T⌉₊))
    have hb (t : ℝ≥0) (ht : t ≤ T) (m : ℕ) (hm : N ≤ m) (i : ℕ) :
        dist (F (m+i) t ω) (F (m+(i+1)) t ω) ≤ eps m * (1/2:ℝ)^i := by
      obtain ⟨h,h'⟩ := hN (m+i) (hm.trans (Nat.le_add_right _ _))
      simp only [← Nat.add_assoc,eps,← pow_add]
      exact h t ((ht.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr h'))).trans le_self_add)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop N,
      es.tendsto_atTop_zero.eventually_lt_const (half_pos hε)] with n hn hδ
    intro t ht
    have hs := cauchySeq_of_le_geometric (1/2) (eps n) (f := fun i => F (n+i) t ω)
      (by norm_num) (hb t ht n hn)
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hs
    have he' : Tendsto (fun n => F n t ω) atTop (𝓝 l) :=
      (tendsto_add_atTop_iff_nat n).mp (by simpa only [Nat.add_comm n] using hl)
    have hv : v t = l := tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,he'⟩) he'
    rw [hv,dist_comm]
    have h := dist_le_of_le_geometric_of_tendsto (1/2) (eps n) (by norm_num) (hb t ht n hn) hl 0
    simp only [Nat.add_zero,pow_zero,mul_one] at h
    exact h.trans_lt ((div_lt_iff₀ (by norm_num : (0:ℝ)<1-1/2)).mpr (by linarith))
  refine ⟨v,continuous_iff_continuousAt.mpr (fun t => ?_),hu⟩
  exact ((hu (t+1)).continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    (hc n).continuousOn))).continuousAt (Iic_mem_nhds (lt_add_one _))

end Criterion
