import RoughLogSVContinuity.Regular.RGStep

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

variable {X Y : Vol Ω} {p : Coeff} {n : ℕ} {k g w : ℝ≥0 → ℝ}

lemma stability (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : Measurable k) (hw' : Measurable w)
    (hfin : ∫⁻ r in Ioc 0 T, ‖w r‖ₑ^2 ∂timeMeasure ≠ ∞)
    (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T)
    (hτb : ∀ ω s, 0 < s → s ≤ τ ω → ‖X s ω‖ ≤ n)
    (hx : Full p k hB T X) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {g : ℝ≥0 → ℝ} {Y : Vol Ω},
      Measurable g → (∀ r, ‖g r‖ₑ ≤ ‖w r‖ₑ) →
      Truncated p n g hB T Y → Euler.Moment μ T Y →
      ∀ t, 0 < t → t ≤ T → loss μ τ X Y t ≤ D * residual k g T := by
  obtain ⟨C,hC,hEst⟩ := scalar_estimate hB hw T
  obtain ⟨A,L,hA,hL,hb⟩ := clip_bound p n T
  obtain ⟨R,hR,hr⟩ := convolution_estimate (hw'.eNorm.pow_const 2)
    (fun _ => by finiteness) hfin (c := C*(4*L^2)) (by finiteness)
  refine ⟨R * (C*(4*A^2)),by finiteness,?_⟩
  intro g Y hg hle hy hm t ht ht'
  obtain ⟨M,hM,hm'⟩ := loss_bound hτb hm
  rw [mul_assoc R]
  apply hr hM hm' _ t ht ht'
  intro r hrt
  refine (stopped_step hw hEst hb hk hg hw' hle hτ hτT hτb hx hy r hrt).trans ?_
  exact (mul_le_mul' le_rfl (mean_envelope _ hrt hk hg hL hA)).trans_eq (by ring)

lemma sign_of_limit (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : Measurable k) (hw' : Measurable w)
    (hfin : ∫⁻ r in Ioc 0 T, ‖w r‖ₑ^2 ∂timeMeasure ≠ ∞)
    (hx : Full p k hB T X)
    (G : ℕ → ℝ≥0 → ℝ) (hg : ∀ m, Measurable (G m))
    (hle : ∀ m r, ‖G m r‖ₑ ≤ ‖w r‖ₑ)
    (hconv : Tendsto (fun m => residual k (G m) T) atTop (𝓝 0))
    (hex : ∀ n m, ∃ Y, Truncated p n (G m) hB T Y ∧ Euler.Moment μ T Y ∧
      Nonnegative μ T (coord Y)) : Nonnegative μ T (coord X) := by
  obtain ⟨τ,hτ,hT,hb,he⟩ := exists_isStop_norm_le hx.adapted hx.continuous T
  have step (n : ℕ) (t : ℝ≥0) (ht : 0 < t) (ht' : t ≤ T) :
      ∀ᵐ ω ∂μ, t ≤ τ n ω → 0 ≤ coord X t ω := by
    obtain ⟨D,hD,hd⟩ := stability hw hk hw' hfin (hτ n) (hT n) (hb n) hx
    let Z := fun ω => max 0 (-(coord X t ω)) * stopFactor (τ n) (t,ω)
    have hm : Measurable Z := by
      have h1 : Measurable (coord X t) :=
        (continuous_apply ()).measurable.comp ((hx.adapted t).mono (ℱ.le t)).measurable
      have h2 := ((measurable_stopFactor (hτ n)).mono ℱ.predictable_le_prod le_rfl).comp
        (measurable_const.prodMk measurable_id : Measurable (fun x : Ω => (t,x)))
      exact (measurable_const.max h1.neg).mul h2
    have hy (m : ℕ) : (∫⁻ ω, ‖Z ω‖ₑ^2 ∂μ) ≤ D * residual k (G m) T := by
      obtain ⟨Y,hs,hM,hp⟩ := hex n m
      refine le_trans ?_ (hd (hg m) (hle m) hs hM t ht ht')
      refine lintegral_mono_ae ?_
      filter_upwards [hp] with ω hω
      refine pow_le_pow_left' (eNorm_le_iff_norm_le.mpr ?_) _
      by_cases h : t ≤ τ n ω
      · simp only [Z,diff,stopFactor_apply,ite_eq_left h,one_smul,mul_one,Real.norm_eq_abs,
          abs_of_nonneg (le_max_left (0:ℝ) _)]
        refine max_le (norm_nonneg _) (le_trans ?_ (norm_le_pi_norm (X t ω - Y t ω) ()))
        rw [Pi.sub_apply,Real.norm_eq_abs]
        exact le_trans (by unfold coord;linarith [show 0 ≤ Y t ω () from hω t ht'])
          (neg_le_abs (X t ω () - Y t ω ()))
      · simp [Z,diff,stopFactor_apply,h]
    have hh := ENNReal.Tendsto.const_mul (a := D) hconv (Or.inr hD)
    rw [mul_zero] at hh
    have hz := nonpos_iff_eq_zero.mp (ge_of_tendsto' hh hy)
    filter_upwards [(lintegral_eq_zero_iff (hm.eNorm.pow_const 2)).mp hz] with ω h h'
    have hZ : Z ω = 0 := eNorm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (show ‖Z ω‖ₑ^2 = 0 from h))
    simp only [Z,stopFactor_apply,ite_eq_left h',mul_one] at hZ
    exact neg_nonpos.mp ((le_max_right _ _).trans_eq hZ)
  have hs (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, max 0 (coord X t ω) = coord X t ω := by
    rcases (zero_le (a := t)).eq_or_lt with rfl | ht0
    · filter_upwards [hx.zero_ae hw] with ω hh
      rw [coord,hh]
      exact max_eq_right p.hσ₀_pos.le
    filter_upwards [ae_all_iff.mpr fun n => step n t ht0 ht] with ω h
    obtain ⟨n,hn⟩ := (he ω).exists
    exact max_eq_right (h n (ht.trans_eq hn.symm))
  have hc (ω : Ω) : Continuous (fun t => coord X t ω) :=
    (continuous_apply ()).comp (hx.continuous ω)
  have h := ae_forall_eq_of_continuousOn (μ := μ) (X := fun t ω => max 0 (coord X t ω))
    (Y := coord X) T (ae_of_all _ fun ω => (continuous_const.max (hc ω)).continuousOn)
    (ae_of_all _ fun ω => (hc ω).continuousOn) hs
  exact h.mono fun _ hh t ht => max_eq_right_iff.mp (hh t ht)

end RegularSV
