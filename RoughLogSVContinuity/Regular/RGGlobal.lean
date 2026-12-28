import RoughLogSVContinuity.Regular.RGEquation

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {X Y : Vol Ω} {S S' : Proc Ω} {S₀ : ℝ}

lemma path_coeff (p : Coeff) (t : ℝ≥0) :
    PathIntegrableCoeff (convCoeff (kernel p) (b p) t) (convCoeff (kernel p) (a p) t) t := by
  have hm : Measurable (Function.uncurry (b p)) := by unfold Function.uncurry b drift; fun_prop
  have ha : Measurable (Function.uncurry (a p)) := by unfold Function.uncurry a; fun_prop
  refine PathIntegrableCoeff.convCoeff (kernel_ok p).measurable ((kernel_ok p).integrableOn_sq t)
    hm ha (fun R => ?_) le_rfl
  obtain ⟨L,hL⟩ := clipped_lipschitz p R t
  refine ⟨L * (R + 1:ℝ), fun s hs x hx => ?_⟩
  rw [← cut_agrees p R s x hx]
  have h := mul_le_mul_of_nonneg_left (add_le_add hx (le_refl (1:ℝ))) L.coe_nonneg
  exact ⟨(hL.norm_drift_le hs x).trans h,(hL.norm_diffusion_le hs x).trans h⟩

lemma EqOne.congr (hx : EqOne p hB T S₀ X S) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (ha : StronglyAdapted ℱ Y) (hc : ∀ ω, Continuous fun t => Y t ω)
    (he : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω ∧ S t ω = S' t ω) :
    EqOne p hB T S₀ Y S' := by
  refine ⟨hx.1.congr hw (fun _ _ => path_coeff _ _) ha hc
    (he.mono fun _ h t ht => (h t ht).1.symm),?_,hx.2.2.congr
    (he.mono fun _ h t ht => (h t ht).2) (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩
  · filter_upwards [he,hx.2.1] with ω h h'
    exact (h 0 zero_le).2.symm.trans h'
  intro j
  filter_upwards [he] with ω h
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [priceNoise,coord,(h t ht.2).1,(h t ht.2).2]

/-- The same paths on all finite horizons, without any further moment or sign assumptions. -/
def Global (p : Coeff) (hB : IsBrownianFamily B ℱ μ) (S₀ : ℝ) (X : Vol Ω) (S : Proc Ω) :=
  Nice ℱ S ∧ ∀ T, EqOne p hB T S₀ X S

theorem global_exists (p : Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (S₀ : ℝ) :
    ∃ X S, Global p hB S₀ X S := by
  choose X S hx hs _ using fun n : ℕ => solve p hB hw h0 n S₀
  have hp (n m : ℕ) : ∀ᵐ ω ∂μ, n ≤ m → ∀ t ≤ (n:ℝ≥0),
      X n t ω = X m t ω ∧ S n t ω = S m t ω := by
    by_cases h : n ≤ m
    · exact ((hx n).unique ((hx m).restrict hw (Nat.cast_le.mpr h)) hw).mono fun _ h' _ => h'
    · exact ae_of_all _ fun _ h' => (h h').elim
  obtain ⟨G,hG,hN,hg⟩ := ItoLocalMartingale.exists_nullsAlg_of_ae
    (ae_all_iff.mpr fun n => ae_all_iff.mpr (hp n))
  let Y : Vol Ω := fun s => G.indicator (X ⌈s⌉₊ s)
  let U : Proc Ω := fun s => G.indicator (S ⌈s⌉₊ s)
  have hY : StronglyAdapted ℱ Y := fun s =>
    ((hx ⌈s⌉₊).1.adapted s).indicator (ℱ.mono zero_le _ (h0 _ hG))
  have hU : StronglyAdapted ℱ U := fun s =>
    ((hs ⌈s⌉₊).ad s).indicator (ℱ.mono zero_le _ (h0 _ hG))
  have agree (ω : Ω) (h : ω ∈ G) (m : ℕ) (t : ℝ≥0) (ht : t ≤ m) :
      Y t ω = X m t ω ∧ U t ω = S m t ω := by
    simp only [Y,U,indicator_of_mem h]
    exact hg ω h _ m (Nat.ceil_le.mpr ht) t (Nat.le_ceil t)
  have hc (ω : Ω) : Continuous (fun t => Y t ω) ∧ Continuous (fun t => U t ω) := by
    by_cases h : ω ∈ G
    · rw [continuous_iff_continuousAt,continuous_iff_continuousAt,← forall_and]
      intro t
      obtain ⟨m,hm⟩ := exists_nat_gt t
      have hh : ∀ᶠ s in 𝓝 t, Y s ω = X m s ω ∧ U s ω = S m s ω :=
        (gt_mem_nhds hm).mono fun s hs => agree ω h m s (le_of_lt hs)
      exact ⟨((hx m).1.continuous ω).continuousAt.congr (hh.mono fun _ h' => h'.1.symm),
        ((hs m).cont ω).continuousAt.congr (hh.mono fun _ h' => h'.2.symm)⟩
    · simp only [Y,U,indicator_of_notMem h,continuous_const,and_self]
  refine ⟨Y,U,⟨hU,fun ω => (hc ω).2⟩,fun T => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt T
  apply ((hx m).restrict hw hm.le).congr hw hY (fun ω => (hc ω).1)
  filter_upwards [show ∀ᵐ ω ∂μ, ω ∈ G from ae_iff.mpr hN] with ω h t ht
  have hh := agree ω h m t (ht.trans hm.le)
  exact ⟨hh.1.symm,hh.2.symm⟩

theorem Global.unique (hx : Global p hB S₀ X S) (hy : Global p hB S₀ Y S')
    (hw : ∀ j ω, Continuous fun t => B j t ω) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω ∧ S t ω = S' t ω := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (hx.2 n).unique (hy.2 n) hw] with ω h t
  exact h ⌈t⌉₊ t (Nat.le_ceil t)

theorem Global.local_martingale (hx : Global p hB S₀ X S)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    IsLocalMartingale S ℱ μ :=
  HasItoDifferential.isLocalMartingale (hB := hB) h0 hw hx.1.ad
    (fun ω => (hx.1.cont ω).isCadlag) (fun T => ⟨_,(hx.2 T).2.2⟩)
end RegularSV
