import RoughLogSVContinuity.Regular.RGContraction

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
open Paper Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {X Y : Vol Ω} {p : Coeff} {n : ℕ} {L A C : ℝ≥0∞} {k g w : ℝ≥0 → ℝ}

def residual (k g : ℝ≥0 → ℝ) (T : ℝ≥0) :=
  ∫⁻ r in Ioc 0 T, ‖k r-g r‖ₑ ^ 2 ∂timeMeasure

def envelope (t : ℝ≥0) (k g w : ℝ≥0 → ℝ) (A L : ℝ≥0∞) (τ : Ω → ℝ≥0)
    (X Y : Vol Ω) (s : ℝ≥0) (ω : Ω) :=
  if s = 0 then (⊤ : ℝ≥0∞) else
    ‖k (t-s)-g (t-s)‖ₑ * A + (‖w (t-s)‖ₑ * L) * ‖diff τ X Y s ω‖ₑ

lemma mean_envelope (t : ℝ≥0) (ht : t ≤ T)
    (hk : Measurable k) (hg : Measurable g) (hL : L ≠ ∞) (hA : A ≠ ∞) :
    (∫⁻ s in Ioc 0 t, ∫⁻ ω, envelope t k g w A L τ X Y s ω ^ 2 ∂μ ∂timeMeasure) ≤
      (4*A^2) * residual k g T + (4*L^2) *
        ∫⁻ s in Ioc 0 t, ‖w (t-s)‖ₑ^2 * loss μ τ X Y s ∂timeMeasure := by
  let r := fun s => ‖k s-g s‖ₑ ^ 2
  have hr : Measurable r := (hk.sub hg).eNorm.pow_const _
  have hs : Measurable (fun s => 4*A^2*r (t-s)) :=
    measurable_const.mul (hr.comp (measurable_const.sub measurable_id))
  have hf : (∫⁻ s in Ioc 0 t, r (t-s) ∂timeMeasure) ≤ residual k g T :=
    (Euler.flipped t hr).le.trans (lintegral_mono_set (Ioc_subset_Ioc_right ht))
  refine le_trans (b := ∫⁻ s in Ioc 0 t, 4*A^2*r (t-s) +
    (4*L^2)*(‖w (t-s)‖ₑ^2 * loss μ τ X Y s) ∂timeMeasure) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioc fun s h => ?_
    let V := 4*L^2*‖w (t-s)‖ₑ^2
    calc
      _ ≤ ∫⁻ ω, 4*A^2*r (t-s) + V * ‖diff τ X Y s ω‖ₑ ^ 2 ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [envelope,ite_eq_right h.1.ne']
        exact (Euler.square _ _).trans_eq (by unfold V r; ring)
      _ = _ := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
          lintegral_const_mul' _ _ (by unfold V; finiteness)]
        unfold V loss
        ring
  · rw [lintegral_add_left hs,lintegral_const_mul' _ _ (by finiteness),
      lintegral_const_mul' _ _ (by finiteness)]
    exact add_le_add (mul_le_mul' le_rfl hf) le_rfl

def ClipBound (p : Coeff) (n : ℕ) (T : ℝ≥0) (A L : ℝ≥0∞) :=
  ∀ s ≤ T, ∀ x y : State, ‖x‖ ≤ n →
    ‖b p s x‖ₑ ≤ A ∧ ‖a p s x‖ₑ ≤ A ∧
    ‖b p s x - bc p n s y‖ₑ ≤ L * ‖x-y‖ₑ ∧
    ‖a p s x - a p s y‖ₑ ≤ L * ‖x-y‖ₑ

lemma clip_bound (p : Coeff) (n : ℕ) (T : ℝ≥0) :
    ∃ A L, A ≠ ∞ ∧ L ≠ ∞ ∧ ClipBound p n T A L := by
  obtain ⟨L,hL⟩ := clipped_lipschitz p n T
  refine ⟨ENNReal.ofReal (L*((n:ℝ)+1)),L,by finiteness,by finiteness,?_⟩
  intro s hs x y hx
  rw [← cut_agrees p n s x (by exact_mod_cast hx)]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hx (le_refl (1:ℝ))) L.coe_nonneg
  refine ⟨?_,?_,enorm_sub_le_of_lipschitzWith (hL.lipschitz_drift s hs) _ _,
    enorm_sub_le_of_lipschitzWith (hL.lipschitz_diffusion s hs) _ _⟩
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hL.norm_drift_le hs x).trans hh)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hL.norm_diffusion_le hs x).trans hh)

end RegularSV
