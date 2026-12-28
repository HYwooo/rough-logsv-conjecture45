import RoughLogSVContinuity.Ito.MFVolterra

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open DirectSV
variable {v : Proc Ω} {p : ModelParams} {hB : IsBrownianFamily B ℱ μ}

def Nonnegative (μ : Measure Ω) (T : ℝ≥0) (v : Proc Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ v t ω

lemma vol_regular (hw : ∀ j ω, Continuous fun t => B j t ω) {X : Vol Ω}
    (hx : VEq p hB (endT p) X) (hn : Nonnegative μ (endT p) (coord X)) :
    Regular (fractional p) (drivers hB) (realProc (coord X)) := by
  have hv := nice_vol hx
  refine ⟨fun t => (hv.ad t.toNNReal).measurable, ?_⟩
  filter_upwards [hx.zero_ae hw,hn] with ω h h'
  refine ⟨((hv.cont ω).comp (show Continuous Real.toNNReal by fun_prop)).continuousOn,
    fun _ ht => h' _ (Real.toNNReal_mono ht.2), ?_⟩
  rw [realProc,Real.toNNReal_zero]
  exact congrFun h ()

lemma vol_joint (hv : Nice ℱ v) : Joint (realProc v) := by
  have h := ((hv.square 1).predictable.mono ℱ.predictable_le_prod).measurable
  exact h.comp (((show Continuous Real.toNNReal by fun_prop).measurable.comp measurable_fst).prodMk measurable_snd)

lemma mild (hw : ∀ j ω, Continuous fun t => B j t ω) {X : Vol Ω}
    (hx : VEq p hB (endT p) X) (hn : Nonnegative μ (endT p) (coord X)) :
    Mild (fractional p) (drivers hB) (realProc (coord X)) (regularGrid p.T p.hT_pos) :=
  ⟨vol_regular hw hx hn,vol_joint (nice_vol hx),regular_refines p.T p.hT_pos,
   (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
     ((volterra_iff p hB hw X).mp hx).2 _ ht⟩

variable {D : Drivers μ} {σ : Ω → ℝ → ℝ} {S₀ : ℝ} {Y : Ω → ℝ}

lemma product_of_exp {P : Params} (hr : Regular P D σ)
    (hw : ∀ᵐ ω ∂μ, ContinuousOn (fun t => (D.W t ω).1) (Icc 0 P.T))
    {g : ℕ → Grid P.T} (hg : Grid.Refines g) (h0 : 0 < S₀)
    (he : ExponentialPrice D σ g S₀ Y) : ProductPrice D σ g S₀ Y := by
  obtain ⟨I,hi,hs⟩ := he
  intro ε hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a,ha,hae⟩ := (hi.comp hns).exists_seq_tendsto_ae
  let j := ns ∘ a
  have hj : Tendsto j atTop atTop := hns.comp ha.tendsto_atTop
  obtain ⟨b,hb,hbe⟩ := qv_subseq hr (g := fun n => g (j n)) (fun d hd => hj.eventually (hg d hd))
  let k := j ∘ b
  let G := fun n => g (k n)
  have hG : Grid.Refines G := fun d hd => (hj.comp hb).eventually (hg d hd)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => relProduct (G n).N (first D σ (G n) ω))
      atTop (𝓝 (Y ω / S₀)) := by
    filter_upwards [hae,hbe,hr.2,hw,hs] with ω h1 h2 h3 h4 h5
    have hsm := first_small D σ ω hG h3.1 h4
    have hsq := sq_limit D σ ω hG P.hT_pos h3.1 h2
    have hsum : Tendsto (fun n => ∑ i ∈ Finset.range (G n).N, first D σ (G n) ω i)
        atTop (𝓝 (I ω)) := h1.comp hb
    have hl := ((log_correction hsm hsq).add (hsum.sub (hsq.div_const 2))).rexp
    rw [zero_add] at hl
    rw [h5,mul_div_cancel_left₀ _ h0.ne']
    apply hl.congr'
    filter_upwards [hsm 1 zero_lt_one] with n hn
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, sub_add_cancel]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i h => ?_
    have hpos := (abs_lt.mp (hn i (Finset.mem_range.mp h))).1
    exact Real.exp_log (by linarith)
  have hm (n : ℕ) : Measurable (fun ω => relProduct (G n).N (first D σ (G n) ω)) := by
    have hD (s : ℝ) : Measurable (D.W s) := (D.adapted _).mono (D.F.le _) le_rfl
    have hσ (s : ℝ) : Measurable (fun ω => σ ω s) := (hr.1 _).mono (D.F.le _) le_rfl
    unfold relProduct first stepW
    fun_prop
  exact ⟨a ∘ b, tendstoInMeasure_of_tendsto_ae
    (fun n => (hm n).aestronglyMeasurable) hlim ε hε⟩

lemma driver_cont (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (r : ℝ) : ∀ᵐ ω ∂μ, ContinuousOn (fun t => ((drivers hB).W t ω).1) (Icc 0 r) :=
  ae_of_all _ fun ω => ((hw 0 ω).comp (show Continuous Real.toNNReal by fun_prop)).continuousOn

theorem product_iff (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hr : Regular (fractional p) (drivers hB) (realProc v)) (hv : Nice ℱ v)
    (h0 : 0 < S₀) :
    ProductPrice (drivers hB) (realProc v) (regularGrid p.T p.hT_pos) S₀ Y ↔
      Y =ᵐ[μ] price hB (endT p) S₀ hv (endT p) := by
  have h := (exponential_iff (hB := hB) hw hv p.hT_pos (S₀ := S₀)
    (S := price hB (endT p) S₀ hv (endT p))).mpr EventuallyEq.rfl
  have hp := product_of_exp hr (driver_cont hB hw _) (regular_refines _ _) h0 h
  refine ⟨fun hY => ?_,fun hY => product_of_exp hr (driver_cont hB hw _) (regular_refines _ _)
    h0 ((exponential_iff hw hv p.hT_pos).mpr hY)⟩
  filter_upwards [tendstoInMeasure_ae_unique hY hp] with ω e
  exact (div_left_inj₀ h0.ne').mp e

/-- Both equations use the same two classical Brownian drivers. No discrete
limits, exponential representation or moment estimates are inputs. -/
theorem classical_conjecture45 (p : ModelParams) {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {X : Vol Ω} {S : Proc Ω}
    (hx : VEq p hB (endT p) X) (hn : Nonnegative μ (endT p) (coord X))
    (h0 : 0 < S₀) (hs : PEq hB (endT p) S₀ (coord X) S) :
    Integrable (S (endT p)) μ ∧ (∫ ω, S (endT p) ω ∂μ) < S₀ := by
  refine DirectSV.conjecture45 p (B := drivers hB) (σ := realProc (coord X)) h0
    ⟨driver_cont hB hw _,regularGrid p.T p.hT_pos,mild hw hx hn,
      (product_iff hw (vol_regular hw hx hn) (nice_vol hx) h0).mpr ?_⟩
  exact (price_representation hw (nice_vol hx) hs).mono fun _ h => h _ le_rfl

end ClassicalSV
