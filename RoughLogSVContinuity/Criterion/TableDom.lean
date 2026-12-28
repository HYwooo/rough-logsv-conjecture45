import RoughLogSVContinuity.Criterion.Coherence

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
variable {k : ℝ → ℝ} {F : ℕ → Proc Ω} {ω : Ω} {U : ℝ} {d : ℝ → ℝ} {p : Model}

def val (k : ℝ → ℝ) (t : ℝ≥0) (d : ℝ → ℝ) (v : Proc Ω) : Proc Ω :=
  fun s ω => k ((t-s:ℝ≥0):ℝ) * d (v s ω)

lemma val_ad (k : ℝ → ℝ) (t : ℝ≥0) (hd : Continuous d) (hv : StronglyAdapted ℱ v) :
    StronglyAdapted ℱ (val k t d v) :=
  fun s => stronglyMeasurable_const.mul (hd.comp_stronglyMeasurable (hv s))

lemma cell_tendsto {i : ℕ → ℕ} (hi : ∀ n, i n < n+1)
    (hm : ∀ n, s ∈ Ioc (q t n (i n)) (q t n (i n+1))) :
    Tendsto (fun n => q t n (i n)) atTop (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (eventually_abs_sub_unifPart_lt t NNReal.continuous_coe.continuousOn hε)] with n hn
  rw [NNReal.dist_eq,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hm n).1.le))]
  exact lt_of_le_of_lt ((sub_le_sub (NNReal.coe_le_coe.mpr (hm n).2)
    (le_refl (q t n (i n) : ℝ))).trans (le_abs_self _)) (hn _ (hi n))

lemma track_dom (hc : CM k) (hn : Nonzero k) (h : LocSq k)
    (hu : 0 < U) (ht : t ≤ U.toNNReal) (hd : Continuous d)
    (hv : Nice ℱ v) (he : Tracks F v ω) :
    Dominated t (fun n s => left t n (val k t d (F n)) s ω)
      (fun s => lag h hu t s * d (v s ω)) := by
  obtain ⟨C,hC,hvC,hf⟩ := he.bound (hv.cont ω) t
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hd.continuousOn
  have hb (x : ℝ) (hx : |x| ≤ C) : |d x| ≤ D := by simpa using hD x (abs_le.mp hx)
  have hd0 : 0 ≤ D := (abs_nonneg _).trans (hb _ (hvC t le_rfl))
  have hlag := lag_exact h hu ht
  constructor
  · filter_upwards [ae_open t,hlag] with s hs hl
    choose i hi hm using cell (T := t) (s := s) ⟨hs.1,hs.2.le⟩
    have ht' := cell_tendsto hi hm
    have hs' := NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2)
    have hh := (hc _ hs').1.continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_const_nhds.sub ht'))
    have hg := he.moving hv (t := t) (fun n => (hm n).1.le.trans hs.2.le) ht'
    simp only [fun n => left_eq (hi n) (hm n) (val k t d (F n)) ω,val,hl]
    exact hh.mul (hd.continuousAt.tendsto.comp hg)
  refine ⟨_,(lagSq h hu ht).const_mul D,?_⟩
  filter_upwards [hf] with n hfn
  filter_upwards [ae_open t,hlag] with s hs hl
  obtain ⟨i,hi,hm⟩ := cell (T := t) (s := s) ⟨hs.1,hs.2.le⟩ n
  have h1 := NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2)
  have h2 := NNReal.coe_pos.mpr (tsub_pos_of_lt (hm.1.trans hs.2))
  obtain ⟨hp,hanti⟩ := cm_order hc hn
  have h3 := hanti (mem_Ioi.mpr h1) (mem_Ioi.mpr h2)
    (NNReal.coe_le_coe.mpr (tsub_le_tsub_left hm.1.le t))
  rw [left_eq hi hm,hl]
  simp only [val,abs_mul,abs_of_pos (hp _ h1),abs_of_pos (hp _ h2),abs_of_nonneg hd0]
  rw [mul_comm D]
  exact ⟨mul_le_mul h3 (hb _ (hfn _ (hm.1.trans hs.2).le)) (abs_nonneg _) (hp _ h1).le,
    mul_le_mul_of_nonneg_left (hb _ (hvC _ hs.2.le)) (hp _ h1).le⟩

end Criterion
