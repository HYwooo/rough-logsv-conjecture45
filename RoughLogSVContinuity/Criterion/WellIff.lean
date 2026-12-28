import RoughLogSVContinuity.Criterion.CostLimit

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
variable {p : Model} {k : ℝ → ℝ}

def HasVol (p : Model) {k : ℝ → ℝ} (h : LocSq k) (hB : IsBrownianFamily B ℱ μ) :=
  ∃ (v : Proc Ω) (hv : Nice ℱ v), SignedEquation p h hB hv

theorem well_iff {h : LocSq k} (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    WellPosed k p hB S₀ ↔ HasVol p h hB := by
  constructor
  · rintro ⟨h',v,S,hx,_⟩
    exact ⟨v,hx.vol,hx.eqn⟩
  rintro ⟨v,hv,he⟩
  choose X hx ha using fun n : ℕ => ChangeSign.stock hB hw h0 n S₀ hv
  have hp (n m : ℕ) : ∀ᵐ ω ∂μ, n ≤ m → ∀ t ≤ (n:ℝ≥0), X n t ω = X m t ω := by
    by_cases hnm : n ≤ m
    · have hh : PEq hB n S₀ v (X m) :=
        ⟨(hx m).1,(hx m).2.mono_horizon hw (Nat.cast_le.mpr hnm)⟩
      exact (price_unique hw hv (hx n) hh).mono fun ω h' _ => h'
    exact ae_of_all _ fun _ h' => False.elim (hnm h')
  obtain ⟨G,hG,hN,hg⟩ := ItoLocalMartingale.exists_nullsAlg_of_ae
    (ae_all_iff.mpr fun n => ae_all_iff.mpr (hp n))
  let U : Proc Ω := fun s => G.indicator (X ⌈s⌉₊ s)
  have agree (ω : Ω) (hω : ω ∈ G) (m : ℕ) (t : ℝ≥0) (ht : t ≤ m) :
      U t ω = X m t ω := by
    simp only [U,indicator_of_mem hω]
    exact hg ω hω _ m (Nat.ceil_le.mpr ht) t (Nat.le_ceil t)
  have hu : Nice ℱ U := by
    refine ⟨fun s => ((ha ⌈s⌉₊).ad s).indicator (ℱ.mono zero_le _ (h0 _ hG)),fun ω => ?_⟩
    by_cases hω : ω ∈ G
    · rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨m,hm⟩ := exists_nat_gt t
      exact ((ha m).cont ω).continuousAt.congr
        ((gt_mem_nhds hm).mono fun s hs => (agree ω hω m s (le_of_lt hs)).symm)
    · simp only [U,indicator_of_notMem hω,continuous_const]
  have pe (T : ℝ≥0) : PEq hB T S₀ v U := by
    obtain ⟨m,hm⟩ := exists_nat_gt T
    have hh : ∀ᵐ ω ∂μ, ∀ t ≤ T, X m t ω = U t ω := by
      filter_upwards [show ∀ᵐ ω ∂μ, ω ∈ G from ae_iff.mpr hN] with ω hω t ht
      exact (agree ω hω m _ (ht.trans hm.le)).symm
    refine ⟨?_,((hx m).2.mono_horizon hw hm.le).congr hh
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩
    · filter_upwards [hh,(hx m).1] with ω h1 h2
      exact (h1 _ zero_le).symm.trans h2
    intro j
    filter_upwards [hh] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [hω s hs.2]
  have hx' : Raw p h hB S₀ v U := ⟨hv,hu,pe,he⟩
  obtain ⟨h1,h2,h3⟩ := signed_corollary4 hc hn hw hz h0 hs hx'
  refine ⟨h,v,U,hx',?_,h2,h3⟩
  filter_upwards [h1,ae_all_iff.mpr fun n : ℕ => price_representation hw hv (pe n)] with ω hω hp' t
  refine ⟨hω t,?_⟩
  rw [hp' ⌈t⌉₊ t (Nat.le_ceil t),price]
  exact mul_pos hs (Real.exp_pos _)

end Criterion
