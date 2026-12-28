import RoughLogSVContinuity.CompletelyMonotone.ExponentialMix

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Barrier
open Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

/-- At scale n we fit count n test intervals inside the initial
window of length 1/(n+1). The weights after division by the square
root of the frequencies are summable. -/
def b (n : ℕ) := (1/2 : ℝ)^n
def tiltSize (n : ℕ) := 8 + 4 / (b n)^2
def penalty (n : ℕ) := Real.exp ((tiltSize n)^2 * n)
def blocks (n : ℕ) := ⌈64 * penalty n⌉₊ + 1
def speed (n : ℕ) : ℝ := (n+1:ℝ) * blocks n
def mass (n : ℕ) := (2 * Real.exp 1 * b n) * Real.sqrt (1 + speed n)
def atom (n : ℕ) := ENNReal.ofReal (mass n) • Measure.dirac (speed n)
def spectrum : Measure ℝ := Measure.sum atom
def rough := mix spectrum

lemma bpos (n : ℕ) : 0 < b n := by unfold b; positivity
lemma speed_pos (n : ℕ) : 0 < speed n := by unfold speed blocks; positivity
lemma mass_pos (n : ℕ) : 0 < mass n := by
  have := bpos n
  have := speed_pos n
  unfold mass; positivity
lemma atom_finite (n : ℕ) : IsFiniteMeasure (atom n) := by
  constructor
  simp [atom,ENNReal.ofReal_lt_top]
instance : SFinite spectrum := by
  have : ∀ i, IsFiniteMeasure (atom i) := atom_finite
  unfold spectrum
  infer_instance

lemma spectrum_pos : PositiveAxis spectrum := by
  refine Measure.ae_sum_iff.mpr fun n => ?_
  rw [ae_iff,atom,smul_apply]
  have h := (speed_pos n).le
  simp [Measure.dirac_apply,h]

lemma spectrum_ne : spectrum ≠ 0 := by
  have hh := Measure.le_sum atom 0 univ
  simp only [atom,smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one] at hh
  intro he
  exact (ENNReal.ofReal_pos.mpr (mass_pos 0)).not_ge
    (hh.trans (show spectrum univ ≤ 0 from by simp [he]))

lemma atom_half (n : ℕ) : (∫ x, ‖halfTest x‖ ∂atom n) = 2 * Real.exp 1 * b n := by
  have h := speed_pos n
  unfold atom
  rw [integral_smul_measure, integral_dirac,ENNReal.toReal_ofReal (mass_pos n).le,smul_eq_mul]
  simp only [halfTest, Real.rpow_neg (by positivity : 0 ≤ 1 + speed n),← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (1 + speed n))⁻¹)]
  unfold mass
  rw [mul_assoc _ (Real.sqrt _),mul_inv_cancel₀ (by positivity),mul_one]

lemma spectrum_energy : Energy spectrum := by
  apply energy_sufficient spectrum_pos
  apply integrable_sum_measure
  · intro i
    rw [atom,integrable_smul_measure (ENNReal.ofReal_pos.mpr (mass_pos i)).ne' ENNReal.ofReal_ne_top]
    exact integrable_dirac (by finiteness)
  simp_rw [atom_half]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

lemma rates : Rates spectrum := spectrum_energy.rates spectrum_pos spectrum_ne

theorem admissible : LocSq rough ∧ CM rough ∧ Nonzero rough :=
  ⟨rates.eq40.mpr spectrum_energy,rates.cm,⟨1,zero_lt_one,(rates.mix_pos spectrum_ne zero_lt_one).ne'⟩⟩

lemma lower (n : ℕ) {u : ℝ} (hu : 0 < u) (h : speed n * u ≤ 1) :
    2 * b n * Real.sqrt (speed n) ≤ rough u := by
  have hi := rates.int u hu
  have he := integral_mono_measure (Measure.le_sum atom n)
    (ae_of_all _ fun x => (expK_pos x u).le) hi
  change _ ≤ mix spectrum u
  refine le_trans ?_ he
  rw [atom,integral_smul_measure,integral_dirac, ENNReal.toReal_ofReal (mass_pos n).le,smul_eq_mul]
  have hx : Real.exp (-1) ≤ expK (speed n) u := Real.exp_le_exp.mpr (by linarith)
  have hs := speed_pos n
  have hb := bpos n
  calc
    _ ≤ 2 * b n * Real.sqrt (1+speed n) := by gcongr;linarith
    _ = mass n * Real.exp (-1) := by
      unfold mass
      rw [Real.exp_neg];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (mass_pos n).le

end Barrier
