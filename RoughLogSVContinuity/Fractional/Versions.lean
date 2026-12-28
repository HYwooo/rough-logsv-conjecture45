import RoughLogSVContinuity.Fractional.Section3
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedNoise

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

lemma parameters (p : ModelParams) :
    1/2 < p.α ∧ p.α ≤ 1 ∧ 0 < p.q ∧ 0 < p.β ∧ p.β ≤ p.ϑ := by
  refine ⟨p.α_gt_half,p.α_le_one,p.q_pos,p.β_pos,?_⟩
  exact (Real.sqrt_sq p.β_pos.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

omit [IsProbabilityMeasure μ] in
theorem normalized_noise (p : ModelParams) (hB : IsBrownianFamily B ℱ μ) :
    IsFilteredPreBrownian (fun t ω => (p.β * B 0 t ω + p.ε * B 1 t ω) / p.ϑ) ℱ μ := by
  have hh := hB.linearCombination (direction p) (by rw [Fin.sum_univ_two];exact direction_unit p)
  convert hh using 1
  funext t ω
  simp only [Fin.sum_univ_two,direction,amp,dataOf,ite_true,one_ne_zero,ite_false]
  ring

/-- A continuous version of the stochastic convolution for (5) and (7).
The first equality has the fixed-time quantifier. The second holds simultaneously. -/
theorem continuous_noise_version (p : ModelParams) (M : ℝ)
    (hW : IsFilteredPreBrownian W ℱ μ) (hv : Nice ℱ v) (he : moved p M hW hv) :
    ∃ N : Proc Ω, (∀ ω, Continuous fun t => N t ω) ∧
      (∀ t ≤ endT p, N t =ᵐ[μ] localItoMod hW (nice_weight p t (ns p (nd p hv))) t) ∧
      ∀ ω t, v t ω - p.σ₀ =
        (∫ s, weight p t (scaled p (rate p M v)) s ω ∂timeMeasureT t) + N t ω := by
  let D := fun t ω => ∫ s, weight p t (scaled p (rate p M v)) s ω ∂timeMeasureT t
  have hc (ω : Ω) : Continuous fun t => D t ω := by
    refine MathFinLib.Volterra.continuous_kernel_integral (kernel_ok p).measurable
      (fun t => ?_) ((ns p (nr p M hv)).cont ω)
    let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) :=
      (inferInstance : IsFiniteMeasure (timeMeasureT t))
    exact ((memLp_two_iff_integrable_sq (kernel_ok p).measurable.aestronglyMeasurable).mpr
      ((kernel_ok p).integrableOn_sq t)).integrable one_le_two
  refine ⟨fun t ω => v t ω - p.σ₀ - D t ω,fun ω =>
    ((hv.cont ω).sub continuous_const).sub (hc ω),fun t ht => ?_,fun ω t => ?_⟩
  · filter_upwards [he t ht] with ω hω
    rw [hω]
    exact add_sub_cancel_left _ _
  exact (add_sub_cancel _ _).symm

/-- The process defined in (8) has a semimartingale version on the whole horizon. -/
theorem eq8 (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hv : Nice ℱ v) :
    ∃ Z N A : Proc Ω, IsSemimartingaleDecomposition ℱ μ Z N A ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ endT p, Z t ω = Zproc p M hW hv t ω) ∧
      (∀ᵐ ω ∂μ, ∀ t, A t ω = driftPath (rate p M v) (min t (endT p)) ω) ∧
      HasItoDifferential (IsBrownianFamily.singleton hW) (endT p) N (fun _ _ => 0)
        (fun _ => diff p v) := by
  obtain ⟨Z,N,A,hz,_,he,ha,hn⟩ :=
    (zdiff p M hW hv).exists_isSemimartingaleDecomposition h₀ (fun _ => hw)
  exact ⟨Z,N,A,hz,he,ha,hn⟩

/-- Tonelli in the paragraph after (9). No restriction on atoms of L.
The exceptional times may change after convolution. -/
theorem preserves_ae (L : Measure ℝ) [IsFiniteMeasure L] {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {T : ℝ}
    (h : f =ᵐ[volume.restrict (Icc 0 T)] g) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∫ r in Icc 0 t, f (t-r) ∂L) = ∫ r in Icc 0 t, g (t-r) ∂L := by
  have he : ∀ᵐ t : ℝ, ∀ᵐ r ∂L, t-r ∈ Icc 0 T → f (t-r) = g (t-r) := by
    have hs : MeasurableSet {x : ℝ × ℝ | x.1-x.2 ∈ Icc 0 T → f (x.1-x.2) = g (x.1-x.2)} := by
      simp only [imp_iff_not_or]
      exact ((measurable_fst.sub measurable_snd) measurableSet_Icc).compl.union
        (measurableSet_eq_fun (hf.comp (measurable_fst.sub measurable_snd))
          (hg.comp (measurable_fst.sub measurable_snd)))
    apply (Measure.ae_ae_comm hs).mpr
    filter_upwards with r
    exact (measurePreserving_sub_right volume r).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Icc).mp h)
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Icc] with t ht hT
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Icc] with r hr hrt
  exact hr ⟨sub_nonneg.mpr hrt.2,(sub_le_self _ hrt.1).trans hT.2⟩

omit mΩ in
/-- Expansion of the bracket in (11) at any time. -/
theorem bracket_formula (p : ModelParams) (v : Proc Ω) (ω : Ω) (t : ℝ≥0) :
    qv (integrand p v) t ω = p.ϑ^2 *
      ∫ s in (0:ℝ)..(t:ℝ), (p.T-s)^4 * (asReal v ω s)^2 := by
  have he := time_integral t.coe_nonneg (fun s => (integrand p v s ω)^2)
  rw [Real.toNNReal_coe,integral_Icc_eq_integral_Ioc] at he
  rw [qv,driftPath,he,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le t.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp only [test,integrand,diff,asReal,Real.coe_toNNReal _ hs.1.le]
  ring

theorem constant_novikov (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℝ) (T : ℝ≥0) :
    Integrable (fun _ : Ω => Real.exp ((1/2) * ∫ _s in Ioc 0 T, M^2 ∂timeMeasure)) μ :=
  integrable_const _

end Paper
