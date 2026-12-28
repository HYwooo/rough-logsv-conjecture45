import RoughLogSVContinuity.Regular.RGSign
import RoughLogSVContinuity.CompletelyMonotone.GammaKernel

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
open Paper Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {K : ℝ → ℝ} {p : Model} {h : LocSq K} {H : ℝ}

/-- Both equations on every finite horizon, without sign or moment hypotheses. -/
structure Raw (p : Model) (h : LocSq K) (hB : IsBrownianFamily B ℱ μ)
    (S₀ : ℝ) (v S : Proc Ω) : Prop where
  vol : Nice ℱ v
  stock : Nice ℱ S
  price : ∀ t, PEq hB t S₀ v S
  eqn : SignedEquation p h hB vol

theorem raw_complete (hc : CM K) (hn : Nonzero K)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hx : Raw p h hB S₀ v S) : GlobalSolution p h hB S₀ v S :=
  ⟨hx.vol,hx.stock,cm_global_nonnegative hc hn hw h0 hx.vol hx.eqn,hx.price,hx.eqn⟩

theorem signed_corollary4 (hc : CM K) (hn : Nonzero K)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) (hx : Raw p h hB S₀ v S) :
    (∀ᵐ ω ∂μ, ∀ t, 0 ≤ v t ω) ∧
    (∀ v' S', Raw p h hB S₀ v' S' →
        ∀ᵐ ω ∂μ, ∀ t, v t ω = v' t ω ∧ S t ω = S' t ω) ∧ Strict μ ℱ S S₀ := by
  have sol := raw_complete hc hn hw h0 hx
  exact ⟨sol.nonneg,fun _ _ hy => Barrier.unique_complete hc hn hw sol
    (raw_complete hc hn hw h0 hy),corollary4 p h hc hn hw hz h0 hs sol⟩

def WellPosed (K : ℝ → ℝ) (p : Model) (hB : IsBrownianFamily B ℱ μ) (S₀ : ℝ) : Prop :=
  ∃ (h : LocSq K) (v S : Proc Ω), Raw p h hB S₀ v S ∧
    (∀ᵐ ω ∂μ, ∀ t, 0 ≤ v t ω ∧ 0 < S t ω) ∧
    (∀ v' S', Raw p h hB S₀ v' S' →
        ∀ᵐ ω ∂μ, ∀ t, v t ω = v' t ω ∧ S t ω = S' t ω) ∧ Strict μ ℱ S S₀

theorem from_power (p : Model) (h : LocSq K) (hc : CM K) (hn : Nonzero K)
    (hp : 0 < H) (hu : H ≤ 1/2) (hb : NearZero K H)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    WellPosed K p hB S₀ := by
  obtain ⟨v,S,sol,hp',_⟩ := regular_complete p h hc hn hp hu hb hB hw hz h0 hs
  have hx : Raw p h hB S₀ v S := ⟨sol.vol,sol.stock,sol.price,sol.eqn⟩
  exact ⟨h,v,S,hx,hp',(signed_corollary4 hc hn hw hz h0 hs hx).2⟩

/-- The separating assumption has real content. -/
theorem no_power (hp : 0 < H) (hu : H ≤ 1/2) : ¬ NearZero Barrier.rough H := by
  intro hb
  obtain ⟨⟨hsq,hc,hn⟩,Ω',m,Q,hQ,F,W,hW,hw,hz,h0,hbad,_⟩ := Barrier.counterexample
  obtain ⟨v,S,sol,_⟩ := regular_complete Barrier.params hsq hc hn hp hu hb
    hW hw hz h0 zero_lt_one
  exact hbad hsq v S sol

theorem examples (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    (∀ a η : ℝ, 1/2 < a → a < 1 → 0 ≤ η → WellPosed (gammaK a η) p hB S₀) ∧
    (∀ n : ℕ, 0 < n → ∀ c z : Fin n → ℝ, (∀ i, 0 < c i) → (∀ i, 0 ≤ z i) →
      WellPosed (fun t => ∑ i, c i * expK (z i) t) p hB S₀) ∧
    (∀ a η : ℝ, a < 1 → 0 < η → WellPosed (shifted a η) p hB S₀) := by
  constructor
  · intro a η ha ha' hη
    obtain ⟨hc,hn,h⟩ := eq35 ha ha' hη
    refine from_power p h hc hn (H := a-1/2) (by linarith) (by linarith) ?_ hB hw hz h0 hs
    have hg := Real.Gamma_pos_of_pos (by linarith : 0 < a)
    refine ⟨((Real.Gamma a)⁻¹).toNNReal,fun t ht _ => ?_⟩
    rw [gammaK,show a-1/2-1/2=a-1 by ring,Real.coe_toNNReal _ (inv_pos.mpr hg).le,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg ht.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) ht.le)))
      (inv_pos.mpr hg).le
  constructor
  · intro n hn c z hc hz'
    obtain ⟨hcm,hne,h⟩ := finite_mix hn c z hc hz'
    refine from_power p h hcm hne (H := 1/2) (by norm_num) le_rfl ?_ hB hw hz h0 hs
    refine ⟨(∑ i, c i).toNNReal,fun t ht _ => ?_⟩
    rw [sub_self,Real.rpow_zero,mul_one]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (Real.le_coe_toNNReal _)
    exact mul_le_of_le_one_right (hc i).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hz' i)) ht.le))
  · intro a η ha hη
    obtain ⟨hc,hn,h,_⟩ := shifted_family ha hη
    refine from_power p h hc hn (H := 1/2) (by norm_num) le_rfl ?_ hB hw hz h0 hs
    refine ⟨(η^(a-1)).toNNReal,fun t ht _ => ?_⟩
    rw [sub_self,Real.rpow_zero,mul_one]
    exact (Real.rpow_le_rpow_of_nonpos hη (le_add_of_nonneg_left ht.le)
      (sub_nonpos.mpr ha.le)).trans (Real.le_coe_toNNReal _)

end RegularSV
