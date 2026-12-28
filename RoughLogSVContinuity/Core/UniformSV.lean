import RoughLogSVContinuity.Core.Conjecture45

/-! A concrete grid corollary. This version spells out both limits
and uses no solution structure in its hypotheses. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV

def regularGrid (T : ℝ) (hT : 0 < T) (n : ℕ) : Grid T where
  N := n+1
  t i := (i:ℝ) * (T / ((n:ℝ)+1))
  start := by simp
  finish := by push_cast; field_simp
  mono := fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

lemma regular_refines (T : ℝ) (hT : 0 < T) : Grid.Refines (regularGrid T hT) := by
  intro d hd
  have h : Tendsto (fun n : ℕ => T / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  filter_upwards [(tendsto_order.mp h).2 _ hd] with n hn
  intro i _
  unfold Grid.dt regularGrid
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
  exact hn

/-- For a reader starting from Eq. (1). The volatility process is given
on the original space and S is the terminal price. Uniform grids have
n+1 intervals, and the volatility limit below is imposed at each fixed t. -/
theorem uniform_conjecture45 {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (p : ModelParams) (B : Drivers Q) (σ : Ω → ℝ → ℝ) (S₀ : ℝ) (S : Ω → ℝ)
    (h₀ : 0 < S₀)
    (hw : ∀ᵐ ω ∂Q, ContinuousOn (fun t => (B.W t ω).1) (Icc 0 p.T))
    (had : ∀ t, Measurable[B.F t] (fun ω => σ ω t))
    (hj : Measurable (fun u : ℝ × Ω => σ u.2 u.1))
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (σ ω) (Icc 0 p.T) ∧
      (∀ t ∈ Icc 0 p.T, 0 ≤ σ ω t) ∧ σ ω 0 = p.σ₀)
    (hv : ∀ t ∈ Icc 0 p.T, TendstoInMeasure Q
      (fun n => atTime (fractional p) B σ (regularGrid p.T p.hT_pos n) t)
        atTop (fun ω => σ ω t - p.σ₀))
    (hp : TendstoInMeasure Q
      (fun n ω => ∏ i ∈ Finset.range (n+1), (1+first B σ (regularGrid p.T p.hT_pos n) ω i))
        atTop (fun ω => S ω / S₀)) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ := by
  apply conjecture45 p (B := B) (σ := σ) h₀
  exact ⟨hw, regularGrid p.T p.hT_pos,
    ⟨⟨had,hc⟩,hj,regular_refines p.T p.hT_pos,(ae_restrict_mem measurableSet_Icc).mono hv⟩,hp⟩

end DirectSV
