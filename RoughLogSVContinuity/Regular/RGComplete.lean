import RoughLogSVContinuity.Regular.RGBridge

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

variable {K : ℝ → ℝ} {H : ℝ} {p : Model} {X : Vol Ω}

/-- Only small positive times matter. H = 1/2 allows bounded kernels. -/
def NearZero (K : ℝ → ℝ) (H : ℝ) := ∃ C : ℝ≥0, ∀ t : ℝ, 0 < t → t ≤ 1 →
  K t ≤ (C:ℝ) * t ^ (H-1/2)

lemma growth_of_near (hc : CM K) (hn : Nonzero K) (hH : H ≤ 1/2)
    (hb : NearZero K H) : Growth (onAxis K) H := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨M,_,_,hM,he⟩ := eq39 hc hn
  intro T
  let R := max (T:ℝ) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq : 0 < R ^ (H-1/2) := Real.rpow_pos_of_pos hR _
  let D := K 1 / R ^ (H-1/2)
  refine ⟨max C D.toNNReal,fun r hr ht => ?_⟩
  rw [onAxis_pos _ hr]
  have hr' := NNReal.coe_pos.mpr hr
  rcases le_total (r:ℝ) 1 with h|h
  · exact (hC _ hr' h).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_left _ _)) (Real.rpow_nonneg r.coe_nonneg _))
  have ha : K r ≤ K 1 := by
    rw [he _ hr',he _ zero_lt_one]
    exact integral_mono_ae (hM.int _ hr') (hM.int _ zero_lt_one)
      (hM.supp.mono fun _ hx => expK_anti hx h)
  refine ha.trans ?_
  have hd : K 1 ≤ (max C D.toNNReal : ℝ≥0) * R ^ (H-1/2) :=
    (div_le_iff₀ hq).mp ((Real.le_coe_toNNReal D).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))
  exact hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr' ((NNReal.coe_le_coe.mpr ht).trans (le_max_left _ _))
      (sub_nonpos.mpr hH)) (NNReal.coe_nonneg _))

def completeData (p : Model) (h : Shape (onAxis K) H) (hp : 0 < H) (hu : H ≤ 1/2) : Coeff :=
  ⟨H,p.σ₀,p.κ₁,p.κ₂,p.θ,p.β,p.ε,hp,hu,p.hσ,p.h1,p.h2,p.hθ.le,_,h⟩

lemma global_sign {c : Coeff}
    (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀)
    (hx : Global c hB S₀ X S) :
    ∀ᵐ ω ∂μ, ∀ t, 0 ≤ coord X t ω ∧ 0 < S t ω := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    (vol_nonnegative hw h0 (hx.2 n).1).and ((hx.2 n).positive hw hs)] with ω h t
  exact ⟨(h ⌈t⌉₊).1 t (Nat.le_ceil _),(h ⌈t⌉₊).2 t (Nat.le_ceil _)⟩

lemma to_global (hsq : LocSq K) (hc : CM K) (hn : Nonzero K)
    {h : Shape (onAxis K) H} {hp : 0 < H} {hu : H ≤ 1/2}
    (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀)
    (hx : Global (completeData p h hp hu) hB S₀ X S) :
    GlobalSolution p hsq hB S₀ (coord X) S := by
  refine ⟨nice_vol (hx.2 0).1,hx.1,(global_sign hw h0 hs hx).mono fun _ h t => (h t).1,
    fun t => (hx.2 t).2,?_⟩
  intro U hU
  obtain ⟨L,hL,_,he⟩ := (hc.decreasing hn hsq.localInt).exists_local hU
  let g : General.G := ⟨p.σ₀,p.κ₁,p.κ₂,p.θ,p.β,p.ε,U,L,K,p.hσ,p.h1,p.h2,p.hθ.le,p.hβ,hU,
    measure_ne_top _ _,hsq _ hU,he⟩
  exact scalar_eq (g := g) (h := h) (hp := hp) (hu := hu) (X := X) (hB := hB)
    hw (fun _ hr _ => onAxis_pos K hr) (hx.2 (General.horizon g)).1

/-- Corollary 4 with existence derived from the coefficients and a local power bound. -/
theorem regular_complete (p : Model) (hsq : LocSq K) (hc : CM K) (hn : Nonzero K)
    (hp : 0 < H) (hu : H ≤ 1/2) (hb : NearZero K H)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    ∃ v S, GlobalSolution p hsq hB S₀ v S ∧
      (∀ᵐ ω ∂μ, ∀ t, 0 ≤ v t ω ∧ 0 < S t ω) ∧
      (∀ v' S', GlobalSolution p hsq hB S₀ v' S' →
        ∀ᵐ ω ∂μ, ∀ t, v t ω = v' t ω ∧ S t ω = S' t ω) ∧
      Strict μ ℱ S S₀ := by
  have ha := cm_shape hc hn (growth_of_near hc hn hu hb)
  obtain ⟨X,S,hx⟩ := global_exists (completeData p ha hp hu) hB hw h0 S₀
  have sol := to_global hsq hc hn hw h0 hs hx
  exact ⟨_,_,sol,global_sign hw h0 hs hx,fun _ _ hy => Barrier.unique_complete hc hn hw sol hy,
    corollary4 p hsq hc hn hw hz h0 hs sol⟩

end RegularSV
