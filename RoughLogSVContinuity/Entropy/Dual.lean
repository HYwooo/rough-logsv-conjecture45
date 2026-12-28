import RoughLogSVContinuity.Entropy.Reach

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

lemma back (hw : ∀ ω, Continuous fun u => W u ω)
    (hf : PathwiseSquareIntegrable ℱ T f) (ht : t ≤ T) (hz : ∀ s, t < s → ∀ ω, f s ω = 0) :
    localItoMod hW hf T =ᵐ[μ] localItoMod hW (hf.mono_horizon ht) t := by
  have hh := localItoMod_stop hW hw hf hf (isStop_const t) (by
    refine ae_of_all _ fun ω => ae_of_all _ fun s => ?_
    by_cases h : s ≤ t
    · simp [stopFactor_apply,h]
    simp [hz s (lt_of_not_ge h) ω])
  filter_upwards [hh,localItoMod_eq_of_le_horizon hW hw (hf.mono_horizon ht) hf ht] with ω h1 h2
  rw [h1 T le_rfl,min_eq_right ht,h2 _ le_rfl]

lemma dual_bound (hw : ∀ ω, Continuous fun u => W u ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (ha : Adm a) (hz : ∀ s, t < s → a s = 0) (ht : t ≤ 1)
    (hb : Adm b) (hf : PathwiseSquareIntegrable ℱ t f)
    {A : Set Ω} (hA : MeasurableSet A) (hp : 1/4 ≤ ∫ ω in A, D hW ha ω ∂μ)
    (h1 : ∀ ω, qv f t ω ≤ R)
    (h2 : ∀ᵐ ω ∂μ, ω ∈ A → |localItoMod hW hf t ω| ≤ 1)
    (h3 : ∀ ω ∈ A, ∀ᵐ s ∂timeMeasureT t, r*(a s*b s) ≤ a s * f s ω) :
    r * ip a b ≤ 5 + R/2 := by
  have hq : (∫ s, a s^2 ∂timeMeasureT t) = en a := by
    rw [energy_sq, narrow (f := fun x => (a x)^2) ht (by intro s h;simp [hz s h])]
  have hip : (∫ s, a s*b s ∂timeMeasureT t) = ip a b := by
    rw [ip,narrow (f := fun x => a x*b x) ht (by intro s h;simp [hz s h])]
  have ha' := (ha.det ℱ).mono_horizon ht
  have hg := ha'.sub hf
  have hq' (ω : Ω) : qv (fun s ω => a s - f s ω) t ω ≤ 2 * (en a + R) := by
    have h := integral_mono (hg.integrable_sq ω)
      (((ha'.integrable_sq ω).add (hf.integrable_sq ω)).const_mul 2) (fun s => by
        change (a s - f s ω)^2 ≤ 2*(a s^2+f s ω^2)
        nlinarith [sq_nonneg (a s + f s ω)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul,integral_add (ha'.integrable_sq ω) (hf.integrable_sq ω),hq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h1 ω)) (by norm_num))
  obtain ⟨he,Z,hm,heq⟩ := true_dd hW hw h0 hg (ae_of_all _ hq')
  have hi : Integrable (expo hW hg t) μ := (hm.integrable t).congr
    (heq.mono fun ω hh => by simpa only [min_self] using hh t)
  have hD := (D_int hW hw h0 ha).1
  by_contra! h
  have huv : ∀ᵐ ω ∂μ, 5 * A.indicator (D hW ha) ω ≤ expo hW hg t ω := by
    filter_upwards [h2,localItoMod_sub hW hw ha' hf hg,
      back (hW := hW) hw (ha.det ℱ) ht (fun s hs _ => hz s hs)] with ω hω hs he'
    by_cases hω' : ω ∈ A
    · have hh := integral_mono_ae (hg.integrable_sq ω)
        (((ha'.integrable_sq ω).add (hf.integrable_sq ω)).sub
          (((ha.sq.integrable_mul hb.sq).mono_measure
            (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht))).const_mul (2*r)))
        ((h3 ω hω').mono (fun s hh => by
          change (a s-f s ω)^2 ≤ a s^2 + f s ω^2 - 2*r*(a s*b s)
          linarith))
      simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply] at hh
      rw [integral_sub (by exact (ha'.integrable_sq ω).add (hf.integrable_sq ω))
        (by exact ((ha.sq.integrable_mul hb.sq).mono_measure
          (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht))).const_mul (2*r)),
        integral_add (ha'.integrable_sq ω) (hf.integrable_sq ω),integral_const_mul,hip,hq] at hh
      rw [indicator_of_mem hω']
      refine le_trans (mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ Real.exp 4 by
        linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le) ?_
      unfold D expo exponent
      rw [← Real.exp_add,Real.exp_le_exp,he',hs t le_rfl]
      have hqa : qv (fun s (_ : Ω) => a s) 1 ω = en a := (energy_sq _).symm
      rw [hqa]
      have hqω := h1 ω
      unfold qv driftPath at hqω ⊢
      simp only [timeMeasureT] at hh hqω ⊢
      linarith only [hh,hqω,h,(abs_le.mp (hω hω')).1]
    rw [indicator_of_notMem hω',mul_zero]
    exact (Real.exp_pos _).le
  have hj := integral_mono_ae ((hD.indicator hA).const_mul 5) hi huv
  rw [integral_const_mul,integral_indicator hA,he] at hj
  linarith

end Entropy
