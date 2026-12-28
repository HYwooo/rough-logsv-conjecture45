import RoughLogSVContinuity.Regular.RGSmall

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
open scoped BigOperators
namespace Euler
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {d : ℝ → ℝ}
  {X : Vol Ω} {n : ℕ} {t : ℝ≥0}

variable {C A : ℝ} {Y : Vol Ω}

def Between (C A : ℝ) (d : ℝ → ℝ) :=
  ∀ x : ℝ, 0 ≤ x → -C*x ≤ d x ∧ d x ≤ A

omit mΩ in
lemma grid_compare (hT : 0 < T) (hd : Between C A d) (hscale : Scale p T n) (ω : Ω)
    (h : ∀ i < n+1, 0 ≤ rho p + kernel p (mesh T n)*(gain p B T n i ω - C * mesh T n))
    (hz : ∀ i < n+1, 0 ≤ rho p + kernel p (mesh T n)*(gain p B T n i ω - 0 * mesh T n)) :
    0 ≤ approx p d B T n (n+1) ω ∧
      approx p d B T n (n+1) ω ≤ approx p (fun _ => A) B T n (n+1) ω := by
  let X := fun k => approx p d B T n k ω
  let Y := fun k => approx p (fun _ => A) B T n k ω
  let u := fun k => update p d B T n k ω (X k)
  let v := fun k => update p (fun _ => A) B T n k ω (Y k)
  have hx : ∀ j ≤ n+1, 0 ≤ X j := by
    refine positive_nodes p hT hscale p.hσ₀_pos.le u X (fun j => recurrence _ _ _ _ _ _ _) ?_
    intro i hi h0
    have ha := mul_nonneg (h i hi) h0
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd _ h0).1
      (mesh T n).coe_nonneg) (kpos p (mesh T n))
    unfold u update
    linarith
  have hy : ∀ j ≤ n+1, 0 ≤ Y j - X j := by
    refine positive_nodes (n := n) p hT hscale (x := 0) le_rfl (fun i => v i-u i)
      (fun i => Y i-X i) ?_ ?_
    · intro j
      unfold hist Y X
      rw [recurrence,recurrence,add_sub_add_left_eq_sub,zero_add,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
    intro i hi h0
    have ha := mul_nonneg (hz i hi) h0
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd _ (hx i hi.le)).2
      (mesh T n).coe_nonneg) (kpos p (mesh T n))
    unfold v u update
    linarith
  exact ⟨hx _ le_rfl,sub_nonneg.mp (hy _ le_rfl)⟩

theorem compare_at (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hd : Continuous d) (hL : Good p d) (hU : Good p (fun _ => A)) (hb : Between C A d)
    (hx : Law p d hB T X) (hy : Law p (fun _ => A) hB T Y)
    (hm : Moment μ T X) (hm' : Moment μ T Y) :
    ∀ᵐ ω ∂μ, 0 ≤ coord X T ω ∧ coord X T ω ≤ coord Y T ω := by
  rcases (zero_le (a := T)).eq_or_lt with h|hT
  · subst T
    filter_upwards [hx.zero_ae hw,hy.zero_ae hw] with ω h1 h2
    rw [coord,coord,h1,h2]
    exact ⟨p.hσ₀_pos.le,le_rfl⟩
  obtain ⟨l,hl,hle⟩ := good_scales p hT
  obtain ⟨j,hj,hje⟩ := ((endpoint_converges hw hT hd hL hx hm).comp
    hl.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,hke⟩ := ((endpoint_converges hw hT continuous_const hU hy hm').comp
    (hl.tendsto_atTop.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hje,hke,small_noise p hB hT C,small_noise p hB hT 0] with ω h1 h2 h3 h4
  have ht := h1.comp hk.tendsto_atTop
  have ha := (hl.tendsto_atTop.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)).eventually (h3.and h4)
  exact ⟨ge_of_tendsto ht (ha.mono fun i h => (grid_compare hT hb (hle (j (k i))) ω h.1 h.2).1),
    le_of_tendsto_of_tendsto ht h2
      (ha.mono fun i h => (grid_compare hT hb (hle (j (k i))) ω h.1 h.2).2)⟩

theorem comparison (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hd : Continuous d) (hL : Good p d) (hU : Good p (fun _ => A)) (hb : Between C A d)
    (hx : ∀ t, Law p d hB t X) (hy : ∀ t, Law p (fun _ => A) hB t Y)
    (hm : ∀ t, Moment μ t X) (hm' : ∀ t, Moment μ t Y) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ coord X t ω ∧ coord X t ω ≤ coord Y t ω := by
  have hp (t : ℝ≥0) := compare_at hw hd hL hU hb (hx t) (hy t) (hm t) (hm' t)
  have hc (ω : Ω) : Continuous (fun t => coord X t ω) :=
    (continuous_apply ()).comp ((hx T).continuous ω)
  have hc' (ω : Ω) : Continuous (fun t => coord Y t ω) :=
    (continuous_apply ()).comp ((hy T).continuous ω)
  have h1 := ae_forall_eq_of_continuousOn (μ := μ) (X := fun t ω => max 0 (coord X t ω))
    (Y := coord X) T (ae_of_all _ fun ω => (continuous_const.max (hc ω)).continuousOn)
    (ae_of_all _ fun ω => (hc ω).continuousOn)
    (fun t _ => (hp t).mono fun _ h => max_eq_right h.1)
  have h2 := ae_forall_eq_of_continuousOn (μ := μ) (X := fun t ω => max (coord X t ω) (coord Y t ω))
    (Y := coord Y) T (ae_of_all _ fun ω => ((hc ω).max (hc' ω)).continuousOn)
    (ae_of_all _ fun ω => (hc' ω).continuousOn)
    (fun t _ => (hp t).mono fun _ h => max_eq_right h.2)
  filter_upwards [h1,h2] with ω h h' t ht
  exact ⟨max_eq_right_iff.mp (h t ht), max_eq_right_iff.mp (h' t ht)⟩

end Euler
end RegularSV
