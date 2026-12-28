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
variable {a : ℕ → ℝ} {n : ℕ} {x : ℝ}

def H (n : ℕ) : ℝ := 1/((n:ℝ)+3)
def P (n : ℕ) (x : ℝ) := x ^ (H n-1/2)
def eps (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma hp (n : ℕ) : 0 < H n := by unfold H;positivity
lemma hu (n : ℕ) : H n < 1/2 := by
  unfold H
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]
lemma hdec (n : ℕ) : H (n+1) ≤ H n := by
  unfold H
  push_cast
  gcongr
  linarith

lemma ep (n : ℕ) : 0 < eps n := by unfold eps;positivity
lemma es : Summable eps := summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma pp (n : ℕ) (hx : 0 < x) : 0 < P n x := Real.rpow_pos_of_pos hx _
lemma pm (n : ℕ) : CM (P n) :=
  (shifted_cm (a := H n+1/2) (by linarith [hu n]) (le_refl (0:ℝ))).congr
    fun t _ => by simp only [P,add_zero,Kernels.shifted,show H n+1/2-1=H n-1/2 by ring]

lemma ps (n : ℕ) : LocSq (P n) := by
  intro t ht
  have hi : IntegrableOn (fun u : ℝ => u ^ ((H n-1/2) * 2)) (Icc 0 t) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith [hp n])
  have hm : Measurable (P n) := by unfold P;fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact hi.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [P,Real.rpow_mul hx.1,Real.rpow_two])

structure Good (n : ℕ) (k : ℝ → ℝ) : Prop where
  cm : CM k
  pos : ∀ t, 0 < t → 0 < k t
  near : NearZero k (H n)

variable {k : ℝ → ℝ}
lemma Good.ok (h : Good n k) : IsVolterraKernel (onAxis k) (2 * H n) := by
  have hn : Nonzero k := ⟨1,one_pos,(h.pos _ one_pos).ne'⟩
  exact (cm_shape h.cm hn (growth_of_near h.cm hn (hu n).le h.near)).ok (hp n) (hu n).le

lemma pg (n : ℕ) : Good n (P n) :=
  ⟨pm n,fun _ h => pp n h,1,by simp [P]⟩

lemma one_good : Good 0 (fun _ => 1) := by
  refine ⟨(exp_cm (le_refl (0:ℝ))).congr (fun _ _ => by simp [expK]),fun _ _ => one_pos,1,?_⟩
  intro t ht h
  simpa using Real.rpow_le_rpow_of_exponent_ge ht h (show H 0-1/2 ≤ 0 by linarith [hu 0])

lemma Good.next (h : Good n k) {b : ℝ} (hb : 0 < b) :
    Good (n+1) (fun t => k t + b * P (n+1) t) := by
  refine ⟨h.cm.add ((pm _).scale hb.le),fun t ht => add_pos (h.pos t ht) (mul_pos hb (pp _ ht)),?_⟩
  obtain ⟨C,hC⟩ := h.near
  refine ⟨C+b.toNNReal,fun t ht ht' => ?_⟩
  rw [NNReal.coe_add,Real.coe_toNNReal _ hb.le,add_mul]
  exact add_le_add ((hC _ ht ht').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht' (sub_le_sub_right (hdec _) _)) C.2)) le_rfl

end Criterion
