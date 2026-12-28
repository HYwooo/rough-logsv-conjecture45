import RoughLogSVContinuity.CompletelyMonotone.InversionCM

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

/-- Smooth, alternating derivatives on the open positive half-line. -/
def CM (K : ℝ → ℝ) := ∀ t : ℝ, 0 < t → ContDiffAt ℝ ∞ K t ∧
    ∀ j : ℕ, 0 ≤ (-1:ℝ)^j * iteratedDeriv j K t
def Nonzero (K : ℝ → ℝ) := ∃ t, 0 < t ∧ K t ≠ 0
def LocSq (K : ℝ → ℝ) := ∀ t : ℝ, 0 < t → MemLp K 2 (volume.restrict (Icc 0 t))
def LocInt (K : ℝ → ℝ) := ∀ t : ℝ, 0 ≤ t → IntervalIntegrable K volume 0 t

theorem LocSq.localInt (h : LocSq K) : LocInt K := by
  intro t ht
  rcases ht.eq_or_lt with rfl|hr
  · simp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,← integrableOn_Icc_iff_integrableOn_Ioc]
  exact (h t hr).integrable one_le_two

theorem CM.decreasing (h : CM K) (hn : Nonzero K) (hi : LocInt K) : Decreasing K := by
  have h₀ (t) (ht : 0 < t) : 0 ≤ K t := by simpa using (h t ht).2 0
  have hc : ContinuousOn K (Ioi 0) := fun t ht => (h t ht).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := hn
  refine ⟨h₀,?_,hc,⟨t,ht,lt_of_le_of_ne (h₀ t ht) ht'.symm⟩,hi⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) hc ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => ((h x hx).1.differentiableAt (by simp)).differentiableWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro x hx
  simpa using (h x hx).2 1

open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto ClassicalSV
open MathFinLib.ItoIntegralL2 (measurableEmbedding_nnrealCoe measurePreserving_sub_left_timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open ProbabilityTheory Paper RoughLogSVConjecture45
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P}
  {σ S : Proc Ω} {S₀ : ℝ}

structure Model where
  σ₀ : ℝ
  κ₁ : ℝ
  κ₂ : ℝ
  θ : ℝ
  β : ℝ
  ε : ℝ
  hσ : 0 < σ₀
  h1 : 0 ≤ κ₁
  h2 : 0 ≤ κ₂
  hθ : 0 < θ
  hβ : κ₂ < β
  hε : 0 ≤ ε

def lag (h : LocSq K) (hT : 0 < T) (t s : ℝ≥0) :=
  (h T hT).aestronglyMeasurable.mk K ((t-s:ℝ≥0):ℝ)

lemma lagM (h : LocSq K) (hT : 0 < T) (t : ℝ≥0) : Measurable (lag h hT t) :=
  ((h T hT).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
    measurableEmbedding_nnrealCoe.measurable).comp (measurable_const.sub measurable_id)

lemma lagSq (h : LocSq K) (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T.toNNReal) :
    MemLp (lag h hT t) 2 (timeMeasureT t) := by
  have ht' : (t:ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans_eq (Real.coe_toNNReal _ hT.le)
  have hh := ((h T hT).ae_eq (h T hT).aestronglyMeasurable.ae_eq_mk).mono_measure
    (Measure.restrict_mono_set volume (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right ht')))
  exact (hh.comp_measurePreserving (General.time_real t)).comp_measurePreserving
    (measurePreserving_sub_left_timeMeasure t)

/-- The solution is given without supplying any resolvent or change of measure. -/
structure GlobalSolution (p : Model) (h : LocSq K) (hB : IsBrownianFamily B ℱ P)
    (S₀ : ℝ) (σ S : Proc Ω) : Prop where
  vol : Nice ℱ σ
  stock : Nice ℱ S
  nonneg : ∀ᵐ z ∂P, ∀ t, 0 ≤ σ t z
  price : ∀ U, PEq hB U S₀ σ S
  eqn : ∀ T (hT : 0 < T) t (ht : t ≤ T.toNNReal), ∀ᵐ z ∂P,
    σ t z - p.σ₀ = (∫ s, lag h hT t s * ((p.κ₁+p.κ₂*σ s z)*(p.θ-σ s z)) ∂timeMeasureT t) +
      (localItoMod (hB.filtered 0) (General.sq_times (lagM h hT t) (lagSq h hT ht)
        (nc p.β vol)) t z +
       localItoMod (hB.filtered 1) (General.sq_times (lagM h hT t) (lagSq h hT ht)
        (nc p.ε vol)) t z)

def Strict (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (S : Proc Ω) (S₀ : ℝ) :=
  ∀ t : ℝ≥0, 0 < t → IsLocalMartingale (hold t S) ℱ P ∧ ¬ Martingale (hold t S) ℱ P ∧
    Integrable (S t) P ∧ (∫ z, S t z ∂P) < S₀

theorem strict_of_decreasing (p : Model) (h : LocSq K) (hd : Decreasing K)
    (hw : ∀ j z, Continuous fun t => B j t z) (hz : ∀ j z, B j 0 z = 0)
    (h₀ : nullsAlg mΩ P ≤ ℱ 0) (hp : 0 < S₀) (hx : GlobalSolution p h hB S₀ σ S) :
    Strict P ℱ S S₀ := by
  intro t ht
  have ht' : 0 < (t:ℝ) := ht
  obtain ⟨L,hL,_,he⟩ := hd.exists_local ht'
  let g : GeneralKernelParams :=
    ⟨p.σ₀,p.κ₁,p.κ₂,p.θ,p.β,p.ε,t,L,K,p.hσ,p.h1,p.h2,p.hθ.le,p.hβ,ht',
      measure_ne_top _ _,h _ ht',he⟩
  have heq : General.horizon g = t := by exact Real.toNNReal_coe
  have hs : General.Solution g hB S₀ σ S :=
    ⟨hx.vol,hold_nice _ hx.stock,hx.price _,hx.nonneg.mono fun _ hz u _ => hz u,hx.eqn _ ht'⟩
  have hh := (General.theorem3 g hw hz h₀ hp hs).2.2.2.2.2.2
  rw [heq] at hh
  exact hh

/-- Corollary 4 on p. 9. -/
theorem corollary4 (p : Model) (h : LocSq K) (hc : CM K) (hn : Nonzero K)
    (hw : ∀ j z, Continuous fun t => B j t z) (hz : ∀ j z, B j 0 z = 0)
    (h₀ : nullsAlg mΩ P ≤ ℱ 0) (hp : 0 < S₀) (hx : GlobalSolution p h hB S₀ σ S) :
    Strict P ℱ S S₀ :=
  strict_of_decreasing p h (hc.decreasing hn h.localInt) hw hz h₀ hp hx

end Kernels
