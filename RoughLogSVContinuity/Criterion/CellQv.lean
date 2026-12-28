import RoughLogSVContinuity.Criterion.EnergyAt
import RoughLogSVContinuity.Criterion.Rotate
import RoughLogSVContinuity.Criterion.Loss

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

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

def tau (p : Model) (r : ℝ) (v : Proc Ω) :=
  exitCap 1 v (Ioo (p.σ₀-r) (p.σ₀+r))
lemma stopping (p : Model) (r : ℝ) (hv : Nice ℱ v) : IsStop ℱ (tau p r v) :=
  isStop_exitCap isOpen_Ioo hv.ad hv.cont
def mult (p : Model) (r : ℝ) := (1/(2*r)*(normB p * (p.σ₀/2)))^2
def raw (p : Model) (hk : LocSq k) (t : ℝ≥0) (v : Proc Ω) :=
  General.times (lag hk one_pos t) (fun s ω => normB p * v s ω)
def scaled (p : Model) (r : ℝ) (hk : LocSq k) (t : ℝ≥0) (v : Proc Ω) : Proc Ω :=
  fun s ω => (1/(2*r))*raw p hk t v s ω
lemma raw_sq (p : Model) (hk : LocSq k) (ht : t ≤ (1:ℝ).toNNReal) (hv : Nice ℱ v) :
    PathwiseSquareIntegrable ℱ t (raw p hk t v) :=
  General.sq_times (lagM hk one_pos t) (lagSq hk one_pos ht) (nc (normB p) hv)
lemma scl_sq (p : Model) (r : ℝ) (hk : LocSq k) (ht : t ≤ (1:ℝ).toNNReal) (hv : Nice ℱ v) :
    PathwiseSquareIntegrable ℱ t (scaled p r hk t v) := (raw_sq p hk ht hv).const_mul _

lemma mult_pos (p : Model) (hr : 0 < r) : 0 < mult p r := by
  have h := p.hσ
  have h' := normB_pos p
  unfold mult
  positivity

lemma weight_est (p : Model) (r l x : ℝ) (hl : p.σ₀/2 ≤ x) (hu : x ≤ 3*(p.σ₀/2)) :
    mult p r * l^2 ≤ ((1/(2*r))*(l*(normB p*x)))^2 ∧
    ((1/(2*r))*(l*(normB p*x)))^2 ≤ 9*(mult p r * l^2) := by
  have hp := half_pos p.hσ
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 2)
    (sq_nonneg (1/(2*r)*l*normB p))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.le.trans hl) hu 2)
    (sq_nonneg (1/(2*r)*l*normB p))
  unfold mult
  constructor <;> linarith only [h1,h2]

lemma cell_qv (hk : LocSq k) (hv : Nice ℱ v) (hr : r ≤ p.σ₀/2)
    (hst : s ≤ t) (ht : t ≤ (1:ℝ).toNNReal) (ω : Ω) :
    let Q := qv (block (tau p r v) s (scaled p r hk t v)) t ω
    Q ≤ 9*(mult p r * E k (t-s)) ∧
    (ω ∈ live (tau p r v) t → mult p r * E k (t-s) ≤ Q) := by
  have hf := block_sq (scl_sq p r hk ht hv) (stopping p r hv) s
  have hi := (cut_int hk s ht).const_mul (mult p r)
  have hb (u : ℝ≥0) (hu : 0 < u) (h : u ≤ tau p r v ω) :
      p.σ₀/2 ≤ v u ω ∧ v u ω ≤ 3*(p.σ₀/2) := by
    have ha : v u ω ∈ Icc (p.σ₀-r) (p.σ₀+r) :=
      mem_of_pos_of_le_exitCap (hv.cont ω) isClosed_Icc Ioo_subset_Icc_self hu h
    constructor <;> linarith [ha.1,ha.2]
  dsimp only
  rw [← cut_eq hk hst ht,← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono_ae (hf.integrable_sq ω) (hi.const_mul 9) ?_
    filter_upwards [ae_open t] with u hu
    rw [eval_block]
    by_cases h : s < u ∧ u ≤ tau p r v ω
    · obtain ⟨ha,hb⟩ := hb u hu.1 h.2
      rw [ite_eq_left h,cutE,indicator_of_mem (mem_Ioi.mpr h.1)]
      exact (weight_est p r _ _ ha hb).2
    rw [ite_eq_right h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    have : 0 ≤ cutE hk s t u := indicator_nonneg (fun _ _ => sq_nonneg _) _
    unfold mult
    positivity
  · intro hω
    refine integral_mono_ae hi (hf.integrable_sq ω) ?_
    filter_upwards [ae_open t] with u hu
    have hu' := (hu.2.trans (show t < tau p r v ω from hω)).le
    by_cases h : s < u
    · obtain ⟨ha,hb⟩ := hb u hu.1 hu'
      rw [eval_block,ite_eq_left ⟨h,hu'⟩,cutE,indicator_of_mem (mem_Ioi.mpr h)]
      exact (weight_est p r _ _ ha hb).1
    rw [cutE,indicator_of_notMem (show u ∉ Ioi s from h),mul_zero]
    exact sq_nonneg _

end Criterion
