import RoughLogSVContinuity.Criterion.Count
import RoughLogSVContinuity.Criterion.Survive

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

lemma charge (hk : LocSq k) (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (he : RegularSV.SignedEquation p hk hB hv)
    (hr : 0 < r) (hr' : r ≤ p.σ₀/2) :
    ∃ C : ℝ, ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, mult p r * (E k h * Real.log (1/(h:ℝ))) ≤
      144 + mult p r * E k h * C := by
  obtain ⟨d,hd,hd',hp,he'⟩ := alive hk hc hn hw hv he hr
  have hm := mult_pos p hr
  have h1 := (energy_zero hk).const_mul (mult p r)
  rw [mul_zero] at h1
  refine ⟨Real.log (65/(d:ℝ)),?_⟩
  filter_upwards [show ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin,
    (h1.mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos] with h hh hb
  rcases (energy_pos k h).eq_or_lt with ha|ha
  · rw [← ha];norm_num
  rw [← mul_assoc]
  refine count_bound (F := fun t => μ.real (live (tau p r v) t)) hd hh (mul_pos hm ha)
    (by simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ (live (tau p r v) 0))) (fun _ => measureReal_nonneg) ?_
  intro s t hs ht hh'
  have hτ := stopping p r hv
  have hleft : 1/2 ≤ μ.real (live (tau p r v) s) :=
    hp.trans (measureReal_mono fun _ hω => (hs.trans ht).trans_lt hω)
  have hq := cell_qv hk hv hr' hs (ht.trans hd')
  rw [← hh']
  have hlt : mult p r * E k (t-s) ≤ 1 := by rw [hh'];exact hb.le
  refine loss_step (wb p hB) (wp_cont p hw) h0 hτ hs
    (scl_sq p r hk (ht.trans hd') hv) hleft (by rw [hh'];exact mul_pos hm ha) hlt
    (fun ω => (hq ω).1) (fun ω => (hq ω).2) (he' t ht (ht.trans hd'))

lemma scale_choice (p : Model) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ p.σ₀/2 ∧ 144 < mult p r * (ε/2) := by
  have hb := normB_pos p
  have hσ := p.hσ
  have h : Tendsto (fun r : ℝ => 144 * (2*r)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous fun r : ℝ => 144 * (2*r)^2 by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have h1 := h.eventually_lt_const (show 0 < (normB p * (p.σ₀/2))^2 * (ε/2) by positivity)
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < p.σ₀/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hσ))
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,h4,h5,h6⟩ := (h1.and (h2.and h3)).exists
  refine ⟨r,h6,h5.le,?_⟩
  unfold mult
  field_simp at h4 ⊢
  linarith

end Criterion
