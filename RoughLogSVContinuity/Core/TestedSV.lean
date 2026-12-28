import RoughLogSVContinuity.Core.GridLaw

/-!
Testing an original-law stochastic convolution. First apply the adjoint identity
to each individual summand, then pass to the limit. No exchange of stochastic
integrals is assumed.
-/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {p : Params} (hk : Resolves p.T p.K p.L) (B : Drivers Q) (σ : Ω → ℝ → ℝ)
include hk

theorem approx_integrable (g : Grid p.T) (ω : Ω) :
    IntegrableOn (approxVol p B σ g ω) (Icc 0 p.T) := by
  unfold approxVol
  exact integrable_finsetSum _ (fun i _ =>
    ((shifted_int hk.int (g.t i)).mul_const (noise p B σ g ω i)).integrableOn)

theorem tested_grid (g : Grid p.T) (ω : Ω) :
    (∑ i ∈ Finset.range g.N, phi p (g.t i) * noise p B σ g ω i) =
    ∫ t in Icc 0 p.T, p.W₂ t * approxVol p B σ g ω t := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.W₂_continuousOn
  have hw := p.W₂_continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), ‖p.W₂ t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Icc).mono hC
  unfold approxVol
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_mul_const]
    exact congrArg (fun z => z * noise p B σ g ω i)
      (adjoint hk (g.mem (Finset.mem_range.mp hi).le)).symm
  · intro i _
    exact ((shifted_int hk.int (g.t i)).integrableOn.bdd_mul hw hb).mul_const _

theorem tested_limit (g : ℕ → Grid p.T) (ω : Ω)
    (hc : ContinuousOn (σ ω) (Icc 0 p.T))
    (he : Tendsto (fun n => ∫ t in Icc 0 p.T, |approxVol p B σ (g n) ω t -
      (σ ω t - p.σ₀)|) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (g n).N, phi p ((g n).t i) * noise p B σ (g n) ω i)
      atTop (𝓝 (∫ t in Icc 0 p.T, p.W₂ t * (σ ω t - p.σ₀))) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.W₂_continuousOn
  have hw := p.W₂_continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), ‖p.W₂ t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Icc).mono hC
  have hz : IntegrableOn (fun t => σ ω t - p.σ₀) (Icc 0 p.T) := (hc.sub (continuousOn_const (c := p.σ₀))).integrableOn_compact
    (μ := volume) isCompact_Icc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he' := he.const_mul C
  rw [mul_zero] at he'
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ he'
  intro n
  have hv := approx_integrable hk B σ (g n) ω
  have ha := hv.bdd_mul hw hb
  have hd := hz.bdd_mul hw hb
  simp only [tested_grid hk B σ]
  rw [← integral_sub ha hd, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (ha.sub hd).norm ((hv.sub hz).abs.const_mul _) ?_)
  filter_upwards [hb] with t ht
  simp only [← mul_sub, norm_mul, Real.norm_eq_abs] at ht ⊢
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

end DirectSV
