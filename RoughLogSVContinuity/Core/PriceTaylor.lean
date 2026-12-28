import RoughLogSVContinuity.Core.WeightedQV

/-! Pathwise passage from multiplicative price increments to the
compensated exponential. No continuous-time Itô formula is invoked. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {T : ℝ}

def first (B : Drivers Q) (σ : Ω → ℝ → ℝ) (g : Grid T) (ω : Ω) (i : ℕ) :=
  σ ω (g.t i) * stepW B g i ω

def Small (g : ℕ → Grid T) (u : ℕ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i < (g n).N, |u n i| < ε

theorem first_small (B : Drivers Q) (σ : Ω → ℝ → ℝ) (ω : Ω)
    {g : ℕ → Grid T} (hg : Grid.Refines g) (hx : ContinuousOn (σ ω) (Icc 0 T))
    (hw : ContinuousOn (fun t => (B.W t ω).1) (Icc 0 T)) :
    Small g (fun n => first B σ (g n) ω) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  intro ε hε
  have hr : 0 < |R|+1 := by positivity
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hw) (ε/(|R|+1)) (by positivity)
  filter_upwards [hg d hd] with n hn
  intro i hi
  have hdist : dist ((g n).t (i+1)) ((g n).t i) < d := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((g n).mono (Nat.le_succ i)))]
    exact hn i hi
  have he := hδ _ ((g n).mem hi) _ ((g n).mem hi.le) hdist
  rw [Real.dist_eq, div_eq_mul_inv] at he
  have hs := hR _ ((g n).mem hi.le)
  rw [Real.norm_eq_abs] at hs
  unfold first stepW
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (hs.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _))
    ((lt_div_iff₀' hr).mp (by simpa only [div_eq_mul_inv] using he))

lemma sq_limit (B : Drivers Q) (σ : Ω → ℝ → ℝ) (ω : Ω)
    {g : ℕ → Grid T} (hg : Grid.Refines g) (ht : 0 < T) (hx : ContinuousOn (σ ω) (Icc 0 T))
    (hq : Tendsto (fun n => qvError B σ (g n) ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (g n).N, (first B σ (g n) ω i)^2)
      atTop (𝓝 (∫ t in Icc 0 T, (σ ω t)^2)) := by
  have eq (j : Grid T) :
      ∑ i ∈ Finset.range j.N, (first B σ j ω i)^2 =
      qvError B σ j ω + j.left (fun t => (σ ω t)^2) := by
    unfold first qvError bracket centered Grid.left
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [eq]
  simpa only [zero_add] using hq.add (Grid.riemann (f := fun t => (σ ω t)^2) hg ht (hx.pow 2))

private lemma log_step_bound (x : ℝ) (hx : |x| < 1/2) :
    |Real.log (1+x) - (x - x^2/2)| ≤ 2*|x| * x^2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ, sub_neg_eq_add] at h
  rw [show Real.log (1+x) - (x-x^2/2) = -x + x^2/2 + Real.log (1+x) by ring]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|), pow_succ, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hx.le (mul_nonneg (abs_nonneg x) (sq_nonneg x))]

theorem log_correction {g : ℕ → Grid T} {u : ℕ → ℕ → ℝ} (hu : Small g u)
    {L : ℝ} (hl : Tendsto (fun n => ∑ i ∈ Finset.range (g n).N, (u n i)^2) atTop (𝓝 L)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (g n).N,
      (Real.log (1+u n i) - (u n i - (u n i)^2/2))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := |L|+1
  have hr : 0 < R := by unfold R; positivity
  let d := ε/(4*R)
  have hd : 0 < d := by unfold d; positivity
  have hb : L < R := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  filter_upwards [hu (1/2) (by norm_num), hu d hd, (tendsto_order.mp hl).2 R hb] with n hn hm hs
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ ∑ i ∈ Finset.range (g n).N, |Real.log (1+u n i) - (u n i - (u n i)^2/2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (g n).N, 2*d*(u n i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      exact (log_step_bound _ (hn i h)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hm i h).le (by norm_num)) (sq_nonneg _))
    _ ≤ 2*d*R := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs.le (by positivity)
    _ = ε/2 := by unfold d; field_simp; ring
    _ < ε := half_lt_self hε

def relProduct (n : ℕ) (u : ℕ → ℝ) := ∏ i ∈ Finset.range n, (1+u i)

theorem premium_of_products (B : Drivers Q) (σ : Ω → ℝ → ℝ) (ω : Ω)
    {g : ℕ → Grid T} (hg : Grid.Refines g) (ht : 0 < T) (hx : ContinuousOn (σ ω) (Icc 0 T))
    {u : ℕ → ℕ → ℝ} (hu : Small g u)
    (hl : Tendsto (fun n => ∑ i ∈ Finset.range (g n).N, (u n i)^2) atTop
      (𝓝 (∫ t in Icc 0 T, (σ ω t)^2)))
    (he : Tendsto (fun n => ∑ i ∈ Finset.range (g n).N, (u n i - first B σ (g n) ω i))
      atTop (𝓝 0))
    {y : ℝ} (hp : Tendsto (fun n => relProduct (g n).N (u n)) atTop (𝓝 y)) :
    Tendsto (fun n => premium B σ (g n) ω) atTop (𝓝 y) := by
  have hR := Grid.riemann (f := fun t => (σ ω t)^2) hg ht (hx.pow 2)
  let corr (n : ℕ) := (∑ i ∈ Finset.range (g n).N, Real.log (1+u n i)) - approxLog B σ (g n) ω
  have hc : Tendsto corr atTop (𝓝 0) := by
    have h := ((log_correction hu hl).add he).sub ((hl.sub hR).div_const 2)
    rw [sub_self, zero_div, add_zero, sub_zero] at h
    apply h.congr'
    filter_upwards with n
    unfold corr approxLog Grid.left
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold first stepW
    ring
  have h := hp.div (hc.rexp) (Real.exp_pos _).ne'
  rw [Real.exp_zero, div_one] at h
  apply h.congr'
  filter_upwards [hu 1 zero_lt_one] with n hn
  have heq : relProduct (g n).N (u n) =
      Real.exp (∑ i ∈ Finset.range (g n).N, Real.log (1+u n i)) := by
    unfold relProduct
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    have hpos := (abs_lt.mp (hn i (Finset.mem_range.mp hi))).1
    exact (Real.exp_log (by linarith : 0 < 1+u n i)).symm
  unfold premium corr
  simp only [Pi.div_apply]
  rw [heq, ← Real.exp_sub, sub_sub_cancel]

end DirectSV
