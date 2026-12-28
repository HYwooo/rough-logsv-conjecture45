import RoughLogSVContinuity.Ito.MFEstimates
import RoughLogSVContinuity.Ito.MFClassical

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
open scoped BigOperators
namespace Euler
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {d : ℝ → ℝ}
  {X : Vol Ω} {n : ℕ} {t : ℝ≥0}

def D (d : ℝ → ℝ) (_ : ℝ≥0) (x : State) : State := fun _ => d (x ())
abbrev Law (p : Coeff) (d : ℝ → ℝ) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff (kernel p) (D d)) (convCoeff (kernel p) (a p)) T (forcing p) X
abbrev Good (p : Coeff) (d : ℝ → ℝ) := IsLipschitzCoeff (D d) (a p)
def Moment (μ : Measure Ω) (T : ℝ≥0) (X : Vol Ω) :=
  ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ (2:ℝ) ∂μ ≤ M

def mesh (T : ℝ≥0) (n : ℕ) := T / ((n:ℝ≥0)+1)
lemma mesh_pos (hT : 0 < T) (n : ℕ) : 0 < mesh T n := by unfold mesh; positivity
lemma q_eq (T : ℝ≥0) (n i : ℕ) : q T n i = i * mesh T n := by
  simp only [q, unifPart, mesh, Nat.cast_add,Nat.cast_one, div_mul_eq_mul_div,mul_div_assoc]
lemma q_sub (T : ℝ≥0) (n i : ℕ) : q T n (i+1) - q T n i = mesh T n := by
  rw [q_eq,q_eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_tsub_cancel_left]
lemma q_strict (hT : 0 < T) (n : ℕ) : StrictMono (q T n) := by
  intro i j hij
  rw [q_eq,q_eq]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (mesh_pos hT n)
lemma q_le (h : n ≤ k+1) : q T k n ≤ T := unifPart_le_T h
lemma mesh_le (T : ℝ≥0) (n : ℕ) : mesh T n ≤ T :=
  div_le_self zero_le (le_add_self)
lemma mesh_zero (T : ℝ≥0) : Tendsto (mesh T) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa [mesh,Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).comp (tendsto_add_atTop_nat 1)

def gain (p : Coeff) (B : Fin 2 → Proc Ω) (T : ℝ≥0) (n i : ℕ) (ω : Ω) :=
  ∑ j, normC p * amp p j * (B j (q T n (i+1)) ω - B j (q T n i) ω)

def update (p : Coeff) (d : ℝ → ℝ) (B : Fin 2 → Proc Ω) (T : ℝ≥0) (n i : ℕ)
    (ω : Ω) (x : ℝ) := d x * mesh T n + x * gain p B T n i ω

def approx (p : Coeff) (d : ℝ → ℝ) (B : Fin 2 → Proc Ω) (T : ℝ≥0) (n : ℕ)
    (k : ℕ) (ω : Ω) : ℝ :=
  p.σ₀ + ∑ i ∈ Finset.range k, if _hi : i < k then
    kernel p (q T n k - q T n i) * update p d B T n i ω (approx p d B T n i ω) else 0
termination_by k

omit mΩ in
lemma recurrence (p : Coeff) (d : ℝ → ℝ) (B : Fin 2 → Proc Ω)
    (T : ℝ≥0) (n k : ℕ) (ω : Ω) :
    approx p d B T n k ω = p.σ₀ + ∑ i ∈ Finset.range k,
    kernel p (q T n k - q T n i) * update p d B T n i ω (approx p d B T n i ω) := by
  rw [approx]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => dite_eq_left (Finset.mem_range.mp hi))

omit [IsProbabilityMeasure μ] in
lemma adapt (p : Coeff) (hd : Continuous d) (hB : IsBrownianFamily B ℱ μ)
    (T : ℝ≥0) (n k : ℕ) : Measurable[ℱ (q T n k)] (approx p d B T n k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let : MeasurableSpace Ω := ℱ (q T n k)
    rw [show approx p d B T n k = _ from funext (recurrence p d B T n k)]
    have ha : ∀ i ∈ Finset.range k, Measurable fun ω =>
        kernel p (q T n k - q T n i) * update p d B T n i ω (approx p d B T n i ω) := by
      intro i hi
      have h := Finset.mem_range.mp hi
      have hA : Measurable (approx p d B T n i) :=
        (ih i h).mono (ℱ.mono (qmono T n h.le)) le_rfl
      have hw (j : Fin 2) (r : ℕ) (hr : r ≤ k) : Measurable (B j (q T n r)) :=
        (hB.adapted _ _).measurable.mono (ℱ.mono (qmono T n hr)) le_rfl
      have hh : Measurable (gain p B T n i) := by
        refine Finset.measurable_fun_sum _ fun j _ => ?_
        exact measurable_const.mul ((hw j (i+1) h).sub (hw j i h.le))
      exact measurable_const.mul (((hd.measurable.comp hA).mul measurable_const).add (hA.mul hh))
    exact measurable_const.add (Finset.measurable_fun_sum _ ha)

def nodes (p : Coeff) (d : ℝ → ℝ) (B : Fin 2 → Proc Ω) (T : ℝ≥0) (n : ℕ) : Proc Ω :=
  fun s ω => ∑ i ∈ Finset.range (n+1), if q T n i = s then approx p d B T n i ω else 0

omit mΩ in
lemma nodes_at (hT : 0 < T) {i : ℕ} (hi : i < n+1) (ω : Ω) :
    nodes p d B T n (q T n i) ω = approx p d B T n i ω := by
  unfold nodes
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (fun e => hj ((q_strict hT n).injective e))

omit [IsProbabilityMeasure μ] in
lemma nodes_ad (p : Coeff) (hd : Continuous d) (hB : IsBrownianFamily B ℱ μ)
    (T : ℝ≥0) (n : ℕ) : StronglyAdapted ℱ (nodes p d B T n) := by
  intro s
  have had := adapt p hd hB T n
  let : MeasurableSpace Ω := ℱ s
  apply Measurable.stronglyMeasurable
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  by_cases h : q T n i = s
  · simp only [ite_eq_left h]
    exact (had i).mono (ℱ.mono h.le) le_rfl
  · simp only [ite_eq_right h]
    exact measurable_const
end Euler
end ClassicalSV
