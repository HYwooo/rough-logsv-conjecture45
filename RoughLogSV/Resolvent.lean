/-
  RoughLogSV/Resolvent.lean
  ==============================================================================
  Step 2 deterministic resolvent/Fubini reduction for Conjecture 4.5.

  This file adds:
  * the triangular interval Fubini swap,
  * the deterministic Fubini weight identity for the resolvent
    (both the singular branch `0 < α < 1` and the `α = 1` branch),
  * the Beta/resolvent kernel integral identity.
-/

import RoughLogSVConjecture45
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Real MeasureTheory Set Filter

noncomputable section

namespace RoughLogSVConjecture45

/-! ## Auxiliary interval-integral lemmas -/

/-- Indicator of an upper ray inside an interval integral. -/
lemma intervalIntegral_indicator_Ici {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {g : ℝ → ℝ} :
    ∫ x in a..c, Set.indicator {x | b ≤ x} g x = ∫ x in b..c, g x := by
  have hac : a ≤ c := hab.trans hbc
  rw [intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hbc]
  change ∫ x in Ioc a c, (Set.Ici b).indicator g x = ∫ x in Ioc b c, g x
  rw [setIntegral_indicator measurableSet_Ici]
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null ?_ (measure_singleton b)
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici,
      Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨⟨hax, hxc⟩, hbx⟩, hnot⟩
    by_contra hne
    exact hnot ⟨lt_of_le_of_ne hbx (Ne.symm hne), hxc⟩
  · have hsub : Set.Ioc b c ⊆ Set.Ioc a c ∩ Set.Ici b := by
      intro x hx
      exact ⟨⟨lt_of_le_of_lt hab hx.1, hx.2⟩, le_of_lt hx.1⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

/-- Integral of the singular resolvent kernel `(T-u)(u-s)^(-α)` over `[s,T]`. -/
lemma integral_sub_mul_rpow_neg_eq {s T α : ℝ} (hs : s ≤ T) (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ u in s..T, (T - u) * (u - s) ^ (-α) = (T - s) ^ (2 - α) / ((1 - α) * (2 - α)) := by
  have h1subα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h2subα_pos : 0 < 2 - α := by linarith
  have h1subα_ne : (1 - α) ≠ 0 := ne_of_gt h1subα_pos
  have h2subα_ne : (2 - α) ≠ 0 := ne_of_gt h2subα_pos
  have hnegα_ne : (-α) ≠ 0 := by linarith
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · simp [Real.zero_rpow h2subα_ne]
  · set d : ℝ := T - s
    have hd_pos : 0 < d := sub_pos.mpr hs_lt
    have hShift :
        (∫ u in s..T, (T - u) * (u - s) ^ (-α)) =
          ∫ v in (0 : ℝ)..d, (d - v) * v ^ (-α) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun v => (T - (v + s)) * v ^ (-α)) s (a := s) (b := T)
      -- The above substitution gives `T - (v + s) = d - v` where `d = T - s`.
      simpa [d, sub_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hcomp
    have hCongr :
        (∫ v in (0 : ℝ)..d, (d - v) * v ^ (-α)) =
          ∫ v in (0 : ℝ)..d, (d * v ^ (-α) - v ^ (1 - α)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (le_of_lt hd_pos)] at hv
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · simp [Real.zero_rpow h1subα_ne]
      · have hPowV : v ^ (1 : ℝ) * v ^ (-α) = v ^ (1 - α) := by
          have hExpV : (1 : ℝ) + (-α) = 1 - α := by ring
          rw [← Real.rpow_add hv_pos, hExpV]
        calc
          (d - v) * v ^ (-α) = d * v ^ (-α) - v * v ^ (-α) := by ring
          _ = d * v ^ (-α) - v ^ (1 : ℝ) * v ^ (-α) := by rw [Real.rpow_one]
          _ = d * v ^ (-α) - v ^ (1 - α) := by rw [hPowV]
    have hInt1 : IntervalIntegrable (fun v : ℝ => d * v ^ (-α)) volume 0 d := by
      have hbase : IntervalIntegrable (fun v : ℝ => v ^ (-α)) volume 0 d :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact hbase.const_mul d
    have hInt2 : IntervalIntegrable (fun v : ℝ => v ^ (1 - α)) volume 0 d :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hVal1 :
        (∫ v in (0 : ℝ)..d, d * v ^ (-α)) = d ^ (2 - α) / (1 - α) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      have hExp : -α + 1 = 1 - α := by ring
      rw [hExp, Real.zero_rpow h1subα_ne, sub_zero]
      have hPow : d * d ^ (1 - α) = d ^ (2 - α) := by
        have hExpD : (1 : ℝ) + (1 - α) = 2 - α := by ring
        conv_lhs => arg 1; rw [← Real.rpow_one d]
        rw [← Real.rpow_add hd_pos, hExpD]
      rw [← mul_div_assoc, hPow]
    have hVal2 :
        (∫ v in (0 : ℝ)..d, v ^ (1 - α)) = d ^ (2 - α) / (2 - α) := by
      rw [integral_rpow (Or.inl (by linarith))]
      have hExp : (1 - α) + 1 = 2 - α := by ring
      rw [hExp, Real.zero_rpow h2subα_ne, sub_zero]
    rw [hShift, hCongr, intervalIntegral.integral_sub hInt1 hInt2, hVal1, hVal2]
    field_simp [h1subα_ne, h2subα_ne]
    ring

/-- Integral of the normalized singular resolvent kernel over `[s,T]`. -/
lemma integral_sub_mul_rpow_neg_div_Gamma_eq {s T α : ℝ} (hs : s ≤ T)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ u in s..T, (T - u) * (u - s) ^ (-α) / Real.Gamma (1 - α) =
      (T - s) ^ (2 - α) / Real.Gamma (3 - α) := by
  have h1subα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h2subα_pos : 0 < 2 - α := by linarith
  have h1subα_ne : (1 - α) ≠ 0 := ne_of_gt h1subα_pos
  have h2subα_ne : (2 - α) ≠ 0 := ne_of_gt h2subα_pos
  have hΓ1_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1subα_pos
  have hΓ1_ne : Real.Gamma (1 - α) ≠ 0 := ne_of_gt hΓ1_pos
  have hΓ : Real.Gamma (3 - α) = (2 - α) * ((1 - α) * Real.Gamma (1 - α)) := by
    have h2 : (2 : ℝ) - α = (1 - α) + 1 := by ring
    have h3 : (3 : ℝ) - α = (2 - α) + 1 := by ring
    rw [h3, Real.Gamma_add_one h2subα_ne, h2, Real.Gamma_add_one h1subα_ne]
  have hPull :
      (∫ u in s..T, (T - u) * (u - s) ^ (-α) / Real.Gamma (1 - α)) =
        (∫ u in s..T, (T - u) * (u - s) ^ (-α)) / Real.Gamma (1 - α) := by
    simp [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [hPull, integral_sub_mul_rpow_neg_eq hs hα0 hα1, hΓ]
  field_simp [h1subα_ne, h2subα_ne, hΓ1_ne]

/-! ## Triangular interval Fubini swap -/

/-- The triangle `0 < s ≤ u ≤ T` in `(s,u)` coordinates. -/
def triangleSet (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}

/-- Swapping the two variables of `f` and extending by zero off the triangle. -/
def triSwap (T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T then f p.2 p.1 else 0

lemma measurableSet_triangleSet (T : ℝ) : MeasurableSet (triangleSet T) := by
  dsimp only [triangleSet]
  measurability

lemma integrableOn_triangle_iff_integrable_triSwap {T : ℝ} {f : ℝ → ℝ → ℝ} :
    IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (triangleSet T) ↔
      Integrable (triSwap T f) (volume.prod volume) := by
  have hTri : MeasurableSet (triangleSet T) := measurableSet_triangleSet T
  have hEq : triSwap T f =
      (Set.indicator (triangleSet T) (fun p : ℝ × ℝ => f p.1 p.2)) ∘ Prod.swap := by
    funext p
    rcases p with ⟨u, s⟩
    simp only [triSwap, triangleSet, Function.comp_apply, Prod.swap_prod_mk,
      Set.indicator]
    by_cases h : 0 < s ∧ s ≤ u ∧ u ≤ T <;> simp [h]
  rw [hEq]
  change IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (triangleSet T) (volume.prod volume) ↔
    Integrable (((triangleSet T).indicator fun p => f p.1 p.2) ∘ Prod.swap)
      (volume.prod volume)
  rw [← integrable_indicator_iff hTri]
  exact integrable_swap_iff.symm

/-- Core triangular Fubini swap, assuming integrability of the off-diagonal extension. -/
lemma intervalIntegral_triangle_swap_of_integrable_triSwap {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ → ℝ}
    (hInt : Integrable (triSwap T f) (volume.prod volume)) :
    ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u, f s u =
      ∫ s in (0 : ℝ)..T, ∫ u in s..T, f s u := by
  let F : ℝ → ℝ → ℝ :=
    fun u s => if 0 < s ∧ s ≤ u ∧ u ≤ T then f s u else 0
  have hF : Function.uncurry F = triSwap T f := by
    funext p
    rcases p with ⟨u, s⟩
    rfl
  have hswap :
      (∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, F u s) =
        ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, F u s := by
    apply intervalIntegral_intervalIntegral_swap
    rw [hF]
    exact hInt.integrableOn
  have hL :
      (∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u, f s u) =
        ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, F u s := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro u hu
    rw [uIoc_of_le hT] at hu
    have hinner : ∫ s in (0 : ℝ)..T, F u s =
        ∫ s in (0 : ℝ)..T, Set.indicator {s : ℝ | s ≤ u} (fun s => f s u) s := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro s hs
      rw [uIoc_of_le hT] at hs
      simp only [F, Set.indicator]
      by_cases hsu : s ≤ u
      · have hcond : 0 < s ∧ s ≤ u ∧ u ≤ T := ⟨hs.1, hsu, hu.2⟩
        simp [hcond]
      · have hcond : ¬(0 < s ∧ s ≤ u ∧ u ≤ T) := by tauto
        simp [hsu]
    calc
      ∫ s in (0 : ℝ)..u, f s u
          = ∫ s in (0 : ℝ)..T, Set.indicator {s : ℝ | s ≤ u} (fun s => f s u) s :=
              (intervalIntegral.integral_indicator (μ := volume)
                (f := fun s => f s u) (a₁ := (0 : ℝ)) (a₂ := u) (a₃ := T)
                ⟨hu.1.le, hu.2⟩).symm
      _ = ∫ s in (0 : ℝ)..T, F u s := hinner.symm
  have hR :
      (∫ s in (0 : ℝ)..T, ∫ u in s..T, f s u) =
        ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, F u s := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro s hs
    rw [uIoc_of_le hT] at hs
    have hinner : ∫ u in (0 : ℝ)..T, F u s =
        ∫ u in (0 : ℝ)..T, Set.indicator {u : ℝ | s ≤ u} (fun u => f s u) u := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro u hu
      rw [uIoc_of_le hT] at hu
      simp only [F, Set.indicator]
      by_cases hsu : s ≤ u
      · have hcond : 0 < s ∧ s ≤ u ∧ u ≤ T := ⟨hs.1, hsu, hu.2⟩
        simp [hcond]
      · have hcond : ¬(0 < s ∧ s ≤ u ∧ u ≤ T) := by tauto
        simp [hsu]
    calc
      ∫ u in s..T, f s u
          = ∫ u in (0 : ℝ)..T, Set.indicator {u : ℝ | s ≤ u} (fun u => f s u) u :=
              (intervalIntegral_indicator_Ici hs.1.le hs.2).symm
      _ = ∫ u in (0 : ℝ)..T, F u s := hinner.symm
  calc
    ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u, f s u
        = ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, F u s := hL
    _ = ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, F u s := hswap
    _ = ∫ s in (0 : ℝ)..T, ∫ u in s..T, f s u := hR.symm

/-- **Triangular interval Fubini swap** on `0 ≤ s ≤ u ≤ T`. -/
theorem intervalIntegral_triangle_swap {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (triangleSet T)) :
    ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u, f s u =
      ∫ s in (0 : ℝ)..T, ∫ u in s..T, f s u :=
  intervalIntegral_triangle_swap_of_integrable_triSwap hT
    ((integrableOn_triangle_iff_integrable_triSwap).mp hf)

/-- Continuous-on-compact specialization of the triangular Fubini swap. -/
theorem intervalIntegral_triangle_swap_of_continuousOn {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u, f s u =
      ∫ s in (0 : ℝ)..T, ∫ u in s..T, f s u := by
  apply intervalIntegral_triangle_swap hT
  have hcompact : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hint :
      IntegrableOn (Function.uncurry f) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) volume :=
    hf.integrableOn_compact hcompact
  refine hint.mono_set ?_
  intro p hp
  simp only [Set.mem_prod, Set.mem_Icc] at hp ⊢
  exact ⟨⟨le_of_lt hp.1, hp.2.1.trans hp.2.2⟩,
    ⟨le_trans (le_of_lt hp.1) hp.2.1, hp.2.2⟩⟩

/-! ## Beta / resolvent kernel identity -/

/-- **Beta/resolvent kernel identity**:
    for `0 < α < 1` and `0 < t`,
    `∫_0^t r^(-α) (t-r)^(α-1) dr = Γ(1-α) Γ(α)`. -/
theorem resolvent_beta_integral_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ r in (0 : ℝ)..t, r ^ (-α) * (t - r) ^ (α - 1) =
      Real.Gamma (1 - α) * Real.Gamma α := by
  have hα1pos : 0 < 1 - α := sub_pos.mpr hα1
  have hcast :
      ((∫ r in (0 : ℝ)..t, r ^ (-α) * (t - r) ^ (α - 1) : ℝ) : ℂ) =
        ∫ r in (0 : ℝ)..t,
          (r : ℂ) ^ ((-α : ℝ) : ℂ) * ((t : ℂ) - (r : ℂ)) ^ ((α - 1 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro r hr
    rw [uIoc_of_le ht.le] at hr
    have hr0 : 0 ≤ r := le_of_lt hr.1
    have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
    have h1 : ((r ^ (-α) : ℝ) : ℂ) = (r : ℂ) ^ ((-α : ℝ) : ℂ) :=
      Complex.ofReal_cpow hr0 (-α)
    have h2 : (((t - r) ^ (α - 1) : ℝ) : ℂ) =
        ((t - r : ℝ) : ℂ) ^ ((α - 1 : ℝ) : ℂ) :=
      Complex.ofReal_cpow htr (α - 1)
    rw [Complex.ofReal_mul, h1, h2, Complex.ofReal_sub]
  have hbeta :
      (∫ r in (0 : ℝ)..t,
        (r : ℂ) ^ ((-α : ℝ) : ℂ) * ((t : ℂ) - (r : ℂ)) ^ ((α - 1 : ℝ) : ℂ)) =
        Complex.betaIntegral ((1 - α : ℝ) : ℂ) (α : ℂ) := by
    have h := Complex.betaIntegral_scaled ((1 - α : ℝ) : ℂ) (α : ℂ) ht
    have hs : (((1 - α : ℝ) : ℂ) - 1) = ((-α : ℝ) : ℂ) := by push_cast; ring
    have hv : ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) := by push_cast; ring
    have hst : (((1 - α : ℝ) : ℂ) + (α : ℂ) - 1) = 0 := by push_cast; ring
    rw [hs, hv, hst, Complex.cpow_zero, one_mul] at h
    exact h
  have hGamma :
      Complex.betaIntegral ((1 - α : ℝ) : ℂ) (α : ℂ) =
        ((Real.Gamma (1 - α) * Real.Gamma α : ℝ) : ℂ) := by
    have hs : 0 < Complex.re ((1 - α : ℝ) : ℂ) := by simpa using hα1pos
    have hv : 0 < Complex.re ((α : ℂ)) := by simpa using hα0
    have hgm := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := ((1 - α : ℝ) : ℂ)) (t := (α : ℂ)) hs hv
    have hsum : ((1 - α : ℝ) : ℂ) + (α : ℂ) = 1 := by push_cast; ring
    rw [hsum, Complex.Gamma_one, one_mul] at hgm
    rw [← hgm, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.ofReal_mul]
  have hfinal :
      ((∫ r in (0 : ℝ)..t, r ^ (-α) * (t - r) ^ (α - 1) : ℝ) : ℂ) =
        ((Real.Gamma (1 - α) * Real.Gamma α : ℝ) : ℂ) := by
    rw [hcast, hbeta, hGamma]
  exact Complex.ofReal_inj.mp hfinal

/-! ## Deterministic Fubini weight identity -/

/-- The Step 2 singular resolvent integrand `2 (T-u) f(s) (u-s)^(-α) / Γ(1-α)`. -/
def resolventKernel (T α : ℝ) (f : ℝ → ℝ) (s u : ℝ) : ℝ :=
  2 * (T - u) * f s * ((u - s) ^ (-α) / Real.Gamma (1 - α))

/-- For fixed `s`, the resolvent kernel extended by zero is integrable on `ℝ`. -/
lemma integrable_fixed_s_resolventKernel {T α : ℝ} (_hT : 0 ≤ T)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} (s : ℝ) :
    Integrable (fun u : ℝ =>
      if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0) volume := by
  by_cases hs : 0 < s ∧ s ≤ T
  · have hΓ_pos : 0 < Real.Gamma (1 - α) :=
      Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hΓ_ne : Real.Gamma (1 - α) ≠ 0 := ne_of_gt hΓ_pos
    have hIntOn : IntegrableOn (fun u : ℝ =>
        if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0)
        (Set.Ioc s T) volume := by
      have hbase : IntervalIntegrable (fun u : ℝ => (u - s) ^ (-α)) volume s T := by
        have h0 : IntervalIntegrable (fun v : ℝ => v ^ (-α)) volume 0 (T - s) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        simpa [zero_add, sub_add_cancel] using h0.comp_sub_right s
      have hcont : Continuous
          (fun u : ℝ => 2 * (T - u) * f s / Real.Gamma (1 - α)) := by
        fun_prop
      have hmult : IntervalIntegrable
          (fun u : ℝ => (u - s) ^ (-α) * (2 * (T - u) * f s / Real.Gamma (1 - α)))
          volume s T :=
        hbase.mul_continuousOn hcont.continuousOn
      have hEqOn : EqOn
          (fun u : ℝ => (u - s) ^ (-α) * (2 * (T - u) * f s / Real.Gamma (1 - α)))
          (fun u : ℝ => resolventKernel T α f s u) (Set.uIoc s T) := by
        intro u hu
        rw [uIoc_of_le hs.2] at hu
        dsimp only [resolventKernel]
        field_simp [hΓ_ne]
      have hk : IntervalIntegrable (fun u : ℝ => resolventKernel T α f s u) volume s T :=
        (intervalIntegrable_congr hEqOn).mp hmult
      have hIntKernel : IntegrableOn (fun u : ℝ => resolventKernel T α f s u)
          (Set.Ioc s T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp hk
      refine hIntKernel.congr_fun ?_ measurableSet_Ioc
      intro u hu
      have hcond : 0 < s ∧ s ≤ u ∧ u ≤ T := ⟨hs.1, le_of_lt hu.1, hu.2⟩
      simp [hcond]
    have hzero : ∀ u, u ∉ Set.Ioc s T →
        (if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0) = 0 := by
      intro u hu
      have hnot : ¬ (s < u ∧ u ≤ T) := by simpa [Set.mem_Ioc] using hu
      by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ T
      · have hsu : s ≤ u := hcond.2.1
        have huT : u ≤ T := hcond.2.2
        have hnot_lt : ¬ s < u := fun hlt => hnot ⟨hlt, huT⟩
        have heq : u = s := le_antisymm (le_of_not_gt hnot_lt) hsu
        rw [ite_eq_left hcond]
        dsimp only [resolventKernel]
        rw [heq, sub_self, Real.zero_rpow (by linarith : (-α) ≠ 0)]
        ring
      · rw [ite_eq_right hcond]
    exact hIntOn.integrable_of_forall_notMem_eq_zero hzero
  · have hzero : ∀ u, (if 0 < s ∧ s ≤ u ∧ u ≤ T then
        resolventKernel T α f s u else 0) = 0 := by
      intro u
      by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ T
      · exfalso
        exact hs ⟨hcond.1, hcond.2.1.trans hcond.2.2⟩
      · rw [ite_eq_right hcond]
    have hfun : (fun u : ℝ => if 0 < s ∧ s ≤ u ∧ u ≤ T then
        resolventKernel T α f s u else 0) = fun _ => 0 := by
      funext u
      exact hzero u
    rw [hfun]
    exact integrable_zero ℝ ℝ volume

/-- For fixed `s ∈ (0,T]`, the integral of the norm of the extended resolvent kernel. -/
lemma integral_norm_fixed_s_resolventKernel {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hsT : s ≤ T) :
    ∫ u in Set.uIoc 0 T, ‖(if 0 < s ∧ s ≤ u ∧ u ≤ T then
      resolventKernel T α f s u else 0)‖ =
      2 * |f s| * ((T - s) ^ (2 - α) / Real.Gamma (3 - α)) := by
  have hΓ1_pos : 0 < Real.Gamma (1 - α) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hΓ1_ne : Real.Gamma (1 - α) ≠ 0 := ne_of_gt hΓ1_pos
  let ψ : ℝ → ℝ :=
    fun u => 2 * (T - u) * |f s| * ((u - s) ^ (-α) / Real.Gamma (1 - α))
  have hpoint : ∀ u ∈ Set.uIoc 0 T,
      ‖(if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0)‖ =
        (Set.Ioc s T).indicator ψ u := by
    intro u hu
    rw [uIoc_of_le hT] at hu
    by_cases hIoc : u ∈ Set.Ioc s T
    · have hu_lt : s < u := hIoc.1
      have hu_le_T : u ≤ T := hIoc.2
      have hcond : 0 < s ∧ s ≤ u ∧ u ≤ T := ⟨hs, le_of_lt hu_lt, hu_le_T⟩
      have hnorm : ‖resolventKernel T α f s u‖ = ψ u := by
        dsimp only [resolventKernel, ψ]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sub_nonneg.mpr hu_le_T),
          abs_of_nonneg (div_nonneg
            (le_of_lt (Real.rpow_pos_of_pos (sub_pos.mpr hu_lt) _))
            (le_of_lt hΓ1_pos))]
      rw [ite_eq_left hcond, hnorm]
      simp [Set.indicator, hIoc]
    · by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ T
      · have hsu : s ≤ u := hcond.2.1
        have hu_le_s : u ≤ s := by
          by_contra hgt
          have hgt' : s < u := lt_of_not_ge hgt
          exact hIoc ⟨hgt', hcond.2.2⟩
        have heq : u = s := le_antisymm hu_le_s hsu
        have hzero : resolventKernel T α f s u = 0 := by
          dsimp only [resolventKernel]
          rw [heq, sub_self, Real.zero_rpow (by linarith : (-α) ≠ 0)]
          ring
        rw [ite_eq_left hcond, hzero, norm_zero]
        simp [Set.indicator, hIoc]
      · rw [ite_eq_right hcond, norm_zero]
        simp [Set.indicator, hIoc]
  calc
    ∫ u in Set.uIoc 0 T, ‖(if 0 < s ∧ s ≤ u ∧ u ≤ T then
          resolventKernel T α f s u else 0)‖
        = ∫ u in Set.uIoc 0 T, (Set.Ioc s T).indicator ψ u :=
            setIntegral_congr_fun measurableSet_uIoc hpoint
    _ = ∫ u in Set.Ioc s T, ψ u := by
          rw [setIntegral_indicator measurableSet_Ioc]
          have hsub : Set.Ioc s T ⊆ Set.uIoc 0 T := by
            intro u hu
            rw [uIoc_of_le hT]
            exact ⟨lt_trans hs hu.1, hu.2⟩
          rw [Set.inter_eq_right.mpr hsub]
    _ = ∫ u in s..T, ψ u := by
          rw [← intervalIntegral.integral_of_le hsT]
    _ = ∫ u in s..T, (2 * |f s|) *
          ((T - u) * (u - s) ^ (-α) / Real.Gamma (1 - α)) := by
          apply intervalIntegral.integral_congr_ae
          refine Filter.Eventually.of_forall ?_
          intro u _
          dsimp only [ψ]
          field_simp [hΓ1_ne]
    _ = (2 * |f s|) * ∫ u in s..T,
          ((T - u) * (u - s) ^ (-α) / Real.Gamma (1 - α)) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (2 * |f s|) * ((T - s) ^ (2 - α) / Real.Gamma (3 - α)) := by
          rw [integral_sub_mul_rpow_neg_div_Gamma_eq hsT hα0 hα1]
    _ = 2 * |f s| * ((T - s) ^ (2 - α) / Real.Gamma (3 - α)) := by
          ring

/-- Product integrability of the resolvent kernel on the triangle. -/
lemma integrable_triSwap_resolventKernel {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Integrable (triSwap T (resolventKernel T α f)) (volume.prod volume) := by
  classical
  let K : ℝ × ℝ → ℝ := fun p =>
    if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T then resolventKernel T α f p.2 p.1 else 0
  have hK_eq : K = triSwap T (resolventKernel T α f) := by
    funext p
    rcases p with ⟨u, s⟩
    rfl
  let O : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < T}
  let G : ℝ × ℝ → ℝ := fun p => resolventKernel T α f p.2 p.1
  have hO_open : IsOpen O := by
    dsimp only [O]
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h2 : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
    have h3 : IsOpen {p : ℝ × ℝ | p.1 < T} := isOpen_lt continuous_fst continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter h3)
  have hGcont : ContinuousOn G O := by
    refine continuousOn_of_forall_continuousAt ?_
    intro p hp
    have hp_s_Ioo : p.2 ∈ Set.Ioo (0 : ℝ) T := ⟨hp.1, lt_trans hp.2.1 hp.2.2⟩
    have hf_at : ContinuousAt f p.2 := by
      refine hf.continuousAt ?_
      exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp_s_Ioo)
        (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hf_s : ContinuousAt (fun q : ℝ × ℝ => f q.2) p :=
      hf_at.comp continuous_snd.continuousAt
    have hsub : ContinuousAt (fun q : ℝ × ℝ => q.1 - q.2) p :=
      continuous_fst.continuousAt.sub continuous_snd.continuousAt
    have hpow : ContinuousAt (fun q : ℝ × ℝ => (q.1 - q.2) ^ (-α)) p := by
      have hne : p.1 - p.2 ≠ 0 := ne_of_gt (sub_pos.mpr hp.2.1)
      exact ContinuousAt.comp' (g := fun y : ℝ => y ^ (-α))
        (f := fun q : ℝ × ℝ => q.1 - q.2)
        (Real.continuousAt_rpow_const (p.1 - p.2) (-α) (Or.inl hne)) hsub
    have hlin : ContinuousAt (fun q : ℝ × ℝ => (2 : ℝ) * (T - q.1)) p := by fun_prop
    dsimp only [G, resolventKernel]
    exact (hlin.mul hf_s).mul (hpow.div_const _)
  have hpiece_meas : Measurable (O.piecewise G (fun _ : ℝ × ℝ => 0)) :=
    ContinuousOn.measurable_piecewise hGcont continuousOn_const hO_open.measurableSet
  have hR_meas : MeasurableSet (Set.uIoc (0 : ℝ) T ×ˢ Set.uIoc (0 : ℝ) T) :=
    measurableSet_uIoc.prod measurableSet_uIoc
  have hK_eq_piece : K =ᵐ[(volume.restrict (Set.uIoc (0 : ℝ) T)).prod
      (volume.restrict (Set.uIoc (0 : ℝ) T))] O.piecewise G (fun _ => 0) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hR_meas] with p hpR
    rcases p with ⟨u, s⟩
    simp only [Set.mem_prod] at hpR
    rw [uIoc_of_le hT] at hpR
    simp only [Set.mem_Ioc] at hpR
    by_cases hpO : (u, s) ∈ O
    · have hpO' : 0 < s ∧ s < u ∧ u < T := by simpa [O] using hpO
      have hcond : 0 < s ∧ s ≤ u ∧ u ≤ T :=
        ⟨hpO'.1, le_of_lt hpO'.2.1, le_of_lt hpO'.2.2⟩
      rw [Set.piecewise_eq_of_mem O G (fun _ : ℝ × ℝ => 0) hpO]
      simp [K, G, hcond]
    · have hKzero : K (u, s) = 0 := by
        have hnotO : ¬ (0 < s ∧ s < u ∧ u < T) := by
          intro h
          exact hpO (by simpa [O] using h)
        by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ T
        · have hs' : 0 < s := hcond.1
          have hsu : s ≤ u := hcond.2.1
          have huT : u ≤ T := hcond.2.2
          have hcases : u = s ∨ u = T := by
            by_cases hlt : s < u
            · have hTu : T ≤ u := by
                by_contra hge
                exact hnotO ⟨hs', hlt, lt_of_not_ge hge⟩
              exact Or.inr (le_antisymm huT hTu)
            · exact Or.inl (le_antisymm (le_of_not_gt hlt) hsu)
          have hres : resolventKernel T α f s u = 0 := by
            rcases hcases with heq | heq
            · dsimp only [resolventKernel]
              rw [heq, sub_self, Real.zero_rpow (by linarith : (-α) ≠ 0)]
              ring
            · dsimp only [resolventKernel]
              rw [heq, sub_self]
              ring
          dsimp only [K]
          rw [ite_eq_left hcond, hres]
        · dsimp only [K]
          rw [ite_eq_right hcond]
      rw [Set.piecewise_eq_of_notMem O G (fun _ : ℝ × ℝ => 0) hpO]
      exact hKzero
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Set.uIoc (0 : ℝ) T)).prod
        (volume.restrict (Set.uIoc (0 : ℝ) T))) := by
    have hpiece_ae : AEStronglyMeasurable (O.piecewise G (fun _ : ℝ × ℝ => 0))
        ((volume.restrict (Set.uIoc (0 : ℝ) T)).prod
          (volume.restrict (Set.uIoc (0 : ℝ) T))) :=
      hpiece_meas.aestronglyMeasurable
    exact hpiece_ae.congr hK_eq_piece.symm
  have hcond1 : ∀ᵐ s ∂(volume.restrict (Set.uIoc (0 : ℝ) T)),
      Integrable (fun u => K (u, s)) (volume.restrict (Set.uIoc (0 : ℝ) T)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hT] at hs
    have hglobal : Integrable (fun u : ℝ =>
        if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0) volume :=
      integrable_fixed_s_resolventKernel hT hα0 hα1 s
    have hEq : (fun u : ℝ => K (u, s)) = fun u : ℝ =>
        if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0 := by
      funext u
      dsimp only [K]
    rw [hEq]
    exact hglobal.integrableOn
  let φ : ℝ → ℝ := fun s => 2 * (|f s| * ((T - s) ^ (2 - α) / Real.Gamma (3 - α)))
  have hpow_cont : Continuous (fun s : ℝ => (T - s) ^ (2 - α)) :=
    (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - α)).comp
      (continuous_const.sub continuous_id)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun s : ℝ =>
        |f s| * ((T - s) ^ (2 - α) / Real.Gamma (3 - α))) (Set.Icc 0 T) :=
      hf.abs.mul (hpow_cont.continuousOn.div_const _)
    simpa only [φ] using h1.const_mul (2 : ℝ)
  have hφ_intOn : IntegrableOn φ (Set.Icc 0 T) volume :=
    hφ_cont.integrableOn_Icc
  have hφ_int : IntegrableOn φ (Set.uIoc 0 T) volume := by
    refine hφ_intOn.mono_set ?_
    intro x hx
    rw [uIoc_of_le hT] at hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  have hnorm_eq : ∀ s ∈ Set.uIoc (0 : ℝ) T,
      (∫ u, ‖K (u, s)‖ ∂(volume.restrict (Set.uIoc (0 : ℝ) T))) = φ s := by
    intro s hs
    rw [uIoc_of_le hT] at hs
    have hKfun : ∀ u : ℝ, K (u, s) =
        (if 0 < s ∧ s ≤ u ∧ u ≤ T then resolventKernel T α f s u else 0) := by
      intro u
      dsimp only [K]
    have hintegral : (∫ u, ‖K (u, s)‖ ∂(volume.restrict (Set.uIoc (0 : ℝ) T))) =
        ∫ u in Set.uIoc 0 T, ‖(if 0 < s ∧ s ≤ u ∧ u ≤ T then
          resolventKernel T α f s u else 0)‖ := by
      apply integral_congr_ae
      filter_upwards with u
      dsimp only
    rw [hintegral, integral_norm_fixed_s_resolventKernel hT hα0 hα1 hs.1 hs.2]
    dsimp only [φ]
    ring
  have hcond2 : Integrable (fun s => ∫ u, ‖K (u, s)‖
      ∂(volume.restrict (Set.uIoc (0 : ℝ) T)))
      (volume.restrict (Set.uIoc (0 : ℝ) T)) :=
    (integrableOn_congr_fun hnorm_eq measurableSet_uIoc).2 hφ_int
  have hKprod : Integrable K
      ((volume.restrict (Set.uIoc (0 : ℝ) T)).prod
        (volume.restrict (Set.uIoc (0 : ℝ) T))) :=
    (integrable_prod_iff' hK_meas).2 ⟨hcond1, hcond2⟩
  have hKOnR : IntegrableOn K (Set.uIoc (0 : ℝ) T ×ˢ Set.uIoc (0 : ℝ) T) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact hKprod
  have hzeroR : ∀ p : ℝ × ℝ,
      p ∉ Set.uIoc (0 : ℝ) T ×ˢ Set.uIoc (0 : ℝ) T → K p = 0 := by
    intro p hp
    rcases p with ⟨u, s⟩
    dsimp only [K]
    by_cases hcond : 0 < s ∧ s ≤ u ∧ u ≤ T
    · exfalso
      apply hp
      have hu0 : 0 < u := lt_of_lt_of_le hcond.1 hcond.2.1
      have huT : u ≤ T := hcond.2.2
      have hsT : s ≤ T := hcond.2.1.trans hcond.2.2
      simp only [Set.mem_prod]
      rw [uIoc_of_le hT]
      exact ⟨⟨hu0, huT⟩, ⟨hcond.1, hsT⟩⟩
    · rw [ite_eq_right hcond]
  have hKglobal : Integrable K (volume.prod volume) :=
    hKOnR.integrable_of_forall_notMem_eq_zero hzeroR
  rw [← hK_eq]
  exact hKglobal

/-- Resolvent output `Z u = ∫_0^u f(u-r) r^(-α)/Γ(1-α) dr`. -/
def resolventZ (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..u, f (u - r) * (r ^ (-α) / Real.Gamma (1 - α))

/-- The singular-branch resolvent test weight `W₂(s)`. -/
def resolventW2 (T α : ℝ) (s : ℝ) : ℝ :=
  2 * ∫ u in s..T, (T - u) * (u - s) ^ (-α) / Real.Gamma (1 - α)

/-- **Step 2 deterministic Fubini weight identity** in the singular branch `0 < α < 1`. -/
theorem deterministic_resolvent_weight_identity {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    2 * ∫ u in (0 : ℝ)..T, (T - u) * resolventZ α f u =
      ∫ s in (0 : ℝ)..T, f s * resolventW2 T α s := by
  have hΓ1_pos : 0 < Real.Gamma (1 - α) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hΓ1_ne : Real.Gamma (1 - α) ≠ 0 := ne_of_gt hΓ1_pos
  have hIntTriSwap :
      Integrable (triSwap T (resolventKernel T α f)) (volume.prod volume) :=
    integrable_triSwap_resolventKernel hT hα0 hα1 hf
  have hTri :
      IntegrableOn (fun p : ℝ × ℝ => resolventKernel T α f p.1 p.2)
        (triangleSet T) volume :=
    (integrableOn_triangle_iff_integrable_triSwap).mpr hIntTriSwap
  have hswap := intervalIntegral_triangle_swap hT hTri
  have hker_mul : ∀ s u : ℝ,
      2 * ((T - u) * (f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) =
        resolventKernel T α f s u := by
    intro s u
    dsimp only [resolventKernel]
    ring
  have hL :
      2 * ∫ u in (0 : ℝ)..T, (T - u) * resolventZ α f u =
        ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u,
          resolventKernel T α f s u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro u hu
    rw [uIoc_of_le hT] at hu
    have hZsub : resolventZ α f u =
        ∫ s in (0 : ℝ)..u,
          f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun s : ℝ => f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)))
        u (a := (0 : ℝ)) (b := u)
      dsimp only [resolventZ]
      simpa [sub_sub_cancel, sub_self, sub_zero] using hcomp
    rw [hZsub]
    have hpull1 :
        (T - u) * (∫ s in (0 : ℝ)..u,
          f s * ((u - s) ^ (-α) / Real.Gamma (1 - α))) =
        ∫ s in (0 : ℝ)..u,
          (T - u) * (f s * ((u - s) ^ (-α) / Real.Gamma (1 - α))) := by
      rw [← intervalIntegral.integral_const_mul]
    have hpull2 :
        2 * (∫ s in (0 : ℝ)..u,
          (T - u) * (f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) =
        ∫ s in (0 : ℝ)..u,
          2 * ((T - u) * (f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) := by
      rw [← intervalIntegral.integral_const_mul]
    calc
      2 * ((T - u) * (∫ s in (0 : ℝ)..u,
            f s * ((u - s) ^ (-α) / Real.Gamma (1 - α))))
          = 2 * (∫ s in (0 : ℝ)..u,
              (T - u) * (f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) := by
                rw [hpull1]
      _ = ∫ s in (0 : ℝ)..u,
            2 * ((T - u) * (f s * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) := hpull2
      _ = ∫ s in (0 : ℝ)..u, resolventKernel T α f s u := by
            apply intervalIntegral.integral_congr_ae
            refine Filter.Eventually.of_forall ?_
            intro s _
            exact hker_mul s u
  have hR :
      ∫ s in (0 : ℝ)..T, ∫ u in s..T, resolventKernel T α f s u =
        ∫ s in (0 : ℝ)..T, f s * resolventW2 T α s := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro s _
    have hRpoint : f s * resolventW2 T α s =
        ∫ u in s..T, resolventKernel T α f s u := by
      dsimp only [resolventW2]
      have hK0 : (fun u : ℝ => (T - u) * (u - s) ^ (-α) / Real.Gamma (1 - α)) =
          fun u : ℝ => (T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α)) := by
        funext u
        rw [mul_div_assoc]
      rw [hK0]
      have hpull1 :
          f s * (∫ u in s..T,
            (T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α))) =
          ∫ u in s..T,
            f s * ((T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α))) := by
        rw [← intervalIntegral.integral_const_mul]
      have hpull2 :
          2 * (∫ u in s..T,
            f s * ((T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) =
          ∫ u in s..T,
            2 * (f s * ((T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) := by
        rw [← intervalIntegral.integral_const_mul]
      calc
        f s * (2 * ∫ u in s..T,
            (T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α)))
            = 2 * (f s * ∫ u in s..T,
                (T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α))) := by ring
        _ = 2 * (∫ u in s..T,
              f s * ((T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) := by
                rw [hpull1]
        _ = ∫ u in s..T,
              2 * (f s * ((T - u) * ((u - s) ^ (-α) / Real.Gamma (1 - α)))) := hpull2
        _ = ∫ u in s..T, resolventKernel T α f s u := by
              apply intervalIntegral.integral_congr_ae
              refine Filter.Eventually.of_forall ?_
              intro u _
              dsimp only [resolventKernel]
              ring
    exact hRpoint.symm
  calc
    2 * ∫ u in (0 : ℝ)..T, (T - u) * resolventZ α f u
        = ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..u,
            resolventKernel T α f s u := hL
    _ = ∫ s in (0 : ℝ)..T, ∫ u in s..T,
          resolventKernel T α f s u := hswap
    _ = ∫ s in (0 : ℝ)..T, f s * resolventW2 T α s := hR

/-- **Step 2 deterministic Fubini weight identity** for the `α = 1` branch. -/
theorem deterministic_resolvent_weight_identity_alpha_one {T : ℝ} (_hT : 0 ≤ T)
    {f : ℝ → ℝ} (_hf : ContinuousOn f (Set.Icc 0 T)) :
    2 * ∫ u in (0 : ℝ)..T, (T - u) * f u =
      ∫ s in (0 : ℝ)..T, f s * (2 * (T - s)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall (fun u _ => by ring)

namespace ModelParams

/-- **Step 2 deterministic Fubini weight identity for `ModelParams`**:
    with `Z u = ∫_0^u f(u-r) r^(-α)/Γ(1-α) dr` for `α < 1` and `Z u = f u` for `α = 1`,
    `2 ∫_0^T (T-u) Z u = ∫_0^T f(s) W₂(s) ds`. -/
theorem resolvent_weight_identity (p : ModelParams)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 p.T)) :
    2 * ∫ u in (0 : ℝ)..p.T, (p.T - u) *
        (if p.α < 1 then resolventZ p.α f u else f u) =
      ∫ s in (0 : ℝ)..p.T, f s * p.W₂ s := by
  by_cases hα : p.α < 1
  · have hmain := deterministic_resolvent_weight_identity (T := p.T) (α := p.α)
      (le_of_lt p.hT_pos) p.α_pos hα hf
    simpa [resolventW2, ModelParams.W₂, hα] using hmain
  · have hα_eq : p.α = 1 := le_antisymm p.α_le_one (not_lt.mp hα)
    have hmain := deterministic_resolvent_weight_identity_alpha_one (T := p.T)
      (le_of_lt p.hT_pos) hf
    simpa [ModelParams.W₂, hα, hα_eq] using hmain

end ModelParams

end RoughLogSVConjecture45
