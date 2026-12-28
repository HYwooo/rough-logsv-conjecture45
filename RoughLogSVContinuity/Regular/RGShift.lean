import RoughLogSVContinuity.Regular.RGStability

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

open General
variable {k : ℝ → ℝ} {g : G}
def off (m : ℕ) := (Barrier.window m : ℝ)
lemma off_pos (m : ℕ) : 0 < off m := NNReal.coe_pos.mpr (by unfold Barrier.window;positivity)
lemma off_lim : Tendsto off atTop (𝓝 0) := NNReal.tendsto_coe.mpr Barrier.windows
def smooth (k : ℝ → ℝ) (m : ℕ) (s : ℝ) := k (s + off m)

lemma cm_order (hc : CM k) (hn : Nonzero k) :
    (∀ t : ℝ, 0 < t → 0 < k t) ∧ AntitoneOn k (Ioi 0) := by
  obtain ⟨M,hnM,_,hM,he⟩ := eq39 hc hn
  constructor
  · intro t ht
    rw [he _ ht]
    exact hM.mix_pos hnM ht
  intro x hx y hy h
  rw [he _ hx,he _ hy]
  exact integral_mono_ae (hM.int _ hy) (hM.int _ hx)
    (hM.supp.mono fun _ ha => expK_anti ha h)

lemma shape_smooth (hc : CM k) (hn : Nonzero k) (m : ℕ) :
    Shape (onAxis (smooth k m)) (1/2) := by
  have hp := off_pos m
  obtain ⟨hpos,hd⟩ := cm_order hc hn
  have hs : CM (smooth k m) := by
    intro t ht
    have hh := hc (t+off m) (by positivity)
    refine ⟨hh.1.comp t (contDiffAt_id.add contDiffAt_const),fun j => ?_⟩
    unfold smooth
    rw [iteratedDeriv_comp_add_const]
    exact hh.2 j
  have hn' : Nonzero (smooth k m) :=
    ⟨1,zero_lt_one,(hpos _ (add_pos zero_lt_one hp)).ne'⟩
  refine cm_shape hs hn' (growth_of_near hs hn' le_rfl ?_)
  refine ⟨(k (off m)).toNNReal,fun t ht _ => ?_⟩
  rw [sub_self,Real.rpow_zero,mul_one]
  exact (hd hp (add_pos ht hp) (le_add_of_nonneg_left ht.le)).trans (Real.le_coe_toNNReal _)

lemma axis_meas (hc : CM k) : Measurable (onAxis k) := by
  refine measurable_of_measurable_on_compl_singleton 0 (Continuous.measurable ?_)
  apply continuous_iff_continuousAt.mpr
  intro r
  have hr : 0 < r.val := pos_of_ne_zero r.prop
  exact (((hc _ (NNReal.coe_pos.mpr hr)).1.continuousAt.comp
    NNReal.continuous_coe.continuousAt).comp continuous_subtype_val.continuousAt).congr
      (Eventually.of_forall fun s => (onAxis_pos k (pos_of_ne_zero s.prop)).symm)

lemma axis_ae (g : G) :
    ∀ᵐ r ∂timeMeasureT (horizon g), onAxis g.K r = General.K g r := by
  have hh : (horizon g:ℝ) ≤ g.T := (horizon_eq g).le
  have h := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh)) (rep_eq g)
  filter_upwards [(time_real (horizon g)).quasiMeasurePreserving.ae h,
    ae_open (horizon g)] with r hr hs
  rw [onAxis_pos _ hs.1]
  exact hr

lemma axis_square (g : G) :
    ∫⁻ r in Ioc 0 (horizon g), ‖onAxis g.K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞ := by
  refine ne_of_eq_of_ne (lintegral_congr_ae ?_) (Barrier.sq_fin g)
  filter_upwards [axis_ae g] with r hr
  rw [hr]

lemma axis_le (hc : CM k) (hn : Nonzero k) (m : ℕ) (r : ℝ≥0) :
    ‖onAxis (smooth k m) r‖ₑ ≤ ‖onAxis k r‖ₑ := by
  rcases (zero_le (a := r)).eq_or_lt with e|hr
  · simp [onAxis,← e]
  obtain ⟨hp,hd⟩ := cm_order hc hn
  have ht := NNReal.coe_pos.mpr hr
  have ht' := add_pos ht (off_pos m)
  rw [onAxis_pos _ hr,onAxis_pos _ hr,eNorm_le_iff_norm_le,smooth,
    Real.norm_of_nonneg (hp _ ht').le,Real.norm_of_nonneg (hp _ ht).le]
  exact hd ht ht' (le_add_of_nonneg_right (off_pos m).le)

lemma smooth_converges (hc : CM g.K) (hn : Nonzero g.K) :
    Tendsto (fun m => residual (General.K g) (onAxis (smooth g.K m)) (horizon g)) atTop (𝓝 0) := by
  let f := fun m (r : ℝ≥0) => ‖General.K g r - onAxis (smooth g.K m) r‖ₑ^2
  have hm (m : ℕ) : Measurable (onAxis (smooth g.K m)) :=
    ((shape_smooth hc hn m).ok (by norm_num) le_rfl).measurable
  have hf (m : ℕ) : Measurable (f m) := ((K_meas g).sub (hm m)).eNorm.pow_const _
  have hh := tendsto_lintegral_of_dominated_convergence (μ := timeMeasureT (horizon g))
    (f := fun _ => 0) (fun r => ‖onAxis g.K r‖ₑ^2) hf
  simp only [lintegral_zero] at hh
  refine hh ?_ (axis_square g) ?_
  · intro m
    filter_upwards [axis_ae g] with r hr
    have hs := (shape_smooth hc hn m).nonneg r
    unfold f
    rw [← hr]
    have hl := eNorm_le_iff_norm_le.mp (axis_le hc hn m r)
    rw [Real.norm_of_nonneg hs] at hl
    refine pow_le_pow_left' (eNorm_le_iff_norm_le.mpr ?_) _
    rw [Real.norm_eq_abs,abs_le]
    have h0 : 0 ≤ onAxis g.K r := by
      rcases (zero_le (a := r)).eq_or_lt with e|e
      · simp [onAxis,← e]
      · rw [onAxis_pos _ e];exact ((cm_order hc hn).1 _ (NNReal.coe_pos.mpr e)).le
    rw [Real.norm_of_nonneg h0] at hl ⊢
    constructor <;> linarith
  · filter_upwards [axis_ae g,ae_open (horizon g)] with r hr hs
    have h1 := (hc _ (NNReal.coe_pos.mpr hs.1)).1.continuousAt.tendsto
    have h2 := off_lim.const_add (r:ℝ)
    rw [add_zero] at h2
    have h3 := (ENNReal.continuous_rpow_const (y := (2:ℝ))).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := g.K r)).sub (h1.comp h2)).eNorm
    simpa only [ENNReal.rpow_two,f,← hr,onAxis_pos _ hs.1,smooth,sub_self,eNorm_zero,zero_pow,
      Function.comp_def,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using h3

end RegularSV
