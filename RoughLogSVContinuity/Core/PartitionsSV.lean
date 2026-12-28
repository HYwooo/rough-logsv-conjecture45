import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace DirectSV

/-- Deterministic partitions with left tags. Values past the last index
    do not enter any sum. Arbitrary mesh sizes are allowed. -/
structure Grid (T : ℝ) where
  N : ℕ
  t : ℕ → ℝ
  mono : Monotone t
  start : t 0 = 0
  finish : t N = T

variable {T : ℝ}
namespace Grid

def dt (g : Grid T) (i : ℕ) := g.t (i+1) - g.t i
def left (g : Grid T) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range g.N, f (g.t i) * g.dt i

lemma mem (g : Grid T) {i : ℕ} (hi : i ≤ g.N) : g.t i ∈ Icc 0 T :=
  ⟨g.start.symm.le.trans (g.mono (Nat.zero_le i)), (g.mono hi).trans_eq g.finish⟩

lemma total (g : Grid T) : ∑ i ∈ Finset.range g.N, g.dt i = T := by
  unfold dt
  rw [Finset.sum_range_sub, g.start, g.finish, sub_zero]

def Refines (g : ℕ → Grid T) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ i < (g n).N, (g n).dt i < d

theorem riemann {g : ℕ → Grid T} (hg : Refines g) (ht : 0 < T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun n => (g n).left f) atTop (𝓝 (∫ t in Icc 0 T, f t)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (2*T)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) ht)
  obtain ⟨d, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  filter_upwards [hg d hd] with n hn
  let p := g n
  have hi (i : ℕ) (h : i < p.N) : IntervalIntegrable f volume (p.t i) (p.t (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (p.mono (Nat.le_succ i))]
    exact hf.mono (Icc_subset_Icc (p.mem h.le).1 (p.mem h).2)
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := p.t) (n := p.N) hi
  rw [p.start, p.finish] at he
  change dist (p.left f) _ < ε
  rw [Real.dist_eq, ← he, left, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ i ∈ Finset.range p.N,
        ‖f (p.t i)*p.dt i - ∫ u in p.t i..p.t (i+1), f u‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range p.N, η * p.dt i := by
      apply Finset.sum_le_sum
      intro i h
      have h' := Finset.mem_range.mp h
      have ha := p.mono (Nat.le_succ i)
      have hx : (∫ _u in p.t i..p.t (i+1), f (p.t i)) = f (p.t i) * p.dt i := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]; rfl
      rw [← hx, ← intervalIntegral.integral_sub intervalIntegrable_const (hi i h')]
      have hh : ∀ u ∈ Set.uIoc (p.t i) (p.t (i+1)), ‖f (p.t i) - f u‖ ≤ η := by
        intro u hu
        rw [uIoc_of_le ha] at hu
        have huT : u ∈ Icc 0 T := ⟨(p.mem h'.le).1.trans hu.1.le, hu.2.trans (p.mem h').2⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        apply le_of_lt (hδ _ (p.mem h'.le) _ huT _)
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        exact lt_of_le_of_lt (sub_le_sub hu.2 le_rfl) (hn i h')
      simpa only [dt, abs_of_nonneg (sub_nonneg.mpr ha)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => f (p.t i)-f u) hh
    _ < ε := by
      rw [← Finset.mul_sum, p.total]
      have ht' : η*T = ε/2 := by unfold η; field_simp
      linarith

end Grid
end DirectSV
