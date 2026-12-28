import RoughLogSVContinuity.Resolvent.TimeOrder
import RoughLogSVContinuity.Fractional.Balance

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

open RoughLogSVAudit (Inverted Tested)

/-- (31), with both orders of multiplication as printed. -/
theorem eq31 (g : G) (x : ℝ → ℝ) (hc : ContinuousOn x (Icc 0 g.T)) (hz : x 0 = g.σ₀) :
    (2*(∫ u in (0:ℝ)..g.T, (g.T-u)*(∫ r in Icc 0 u, (x (u-r)-g.σ₀) ∂g.L)) =
        ∫ s in (0:ℝ)..g.T, (x s-g.σ₀)*(2*∫ r in Icc 0 (g.T-s), (g.T-s-r) ∂g.L)) ∧
    (∫ s in (0:ℝ)..g.T, (x s-g.σ₀)*(2*∫ r in Icc 0 (g.T-s), (g.T-s-r) ∂g.L)) =
        ∫ s in (0:ℝ)..g.T, g.W₂ s*(x s-g.σ₀) := by
  have h : (∫ s in (0:ℝ)..g.T, (x s-g.σ₀)*(2*∫ r in Icc 0 (g.T-s), (g.T-s-r) ∂g.L)) =
        ∫ s in (0:ℝ)..g.T, g.W₂ s*(x s-g.σ₀) :=
    intervalIntegral.integral_congr (fun s _ => mul_comm _ (g.W₂ s))
  exact ⟨(RoughLogSVAudit.exchange g.hT_pos g.hL_fin (f := fun s => x s-g.σ₀)
    (hc.sub continuousOn_const) (by simp [hz])).trans h.symm,h⟩

lemma gen_inversion_test (p : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe (par p) μ v) (he : afterTilt p M hW hv) :
    ∀ᵐ ω ∂μ, Inverted p.T p.σ₀ p.c₀ (p.A_M M) p.q p.L (asReal v ω) (terminal (par p) hW hv ω) := by
  let Z := Zproc (par p) M hW hv
  filter_upwards [inversion_author hW hw hv hs he,hs,ibp (par p) M hW hw h₀ hv,
    localItoMod_continuousOn hW hw ((nd (par p) hv).square (horizon p))] with ω h₁ h₂ h₃ h₄
  have hx := cont_real hv ω
  refine ⟨hx.continuousOn,fun u hu => h₂.2 _ (Real.toNNReal_mono hu.2),
    by rw [asReal,Real.toNNReal_zero,h₂.1]; rfl,asReal Z ω,
    (ae_restrict_mem measurableSet_Icc).mono h₁,?_⟩
  have hc : ContinuousOn (fun t => Z t ω) (Icc 0 (horizon p)) :=
    ((nice_int (nr (par p) M hv)).cont ω).continuousOn.add h₄
  have hc' : ContinuousOn (asReal Z ω) (Icc 0 p.T) :=
    hc.comp (show Continuous Real.toNNReal by fun_prop).continuousOn
      (fun _ hu => ⟨zero_le,Real.toNNReal_mono hu.2⟩)
  let G := fun u => (p.T-u)^2 *
    (p.c₀ + p.A_M M * asReal v ω u + p.q * (asReal v ω u)^2)
  let R := fun u => (p.T-u) * asReal Z ω u
  have hg : IntervalIntegrable G volume 0 p.T := by
    apply Continuous.intervalIntegrable
    unfold G
    fun_prop
  have hr : IntervalIntegrable R volume 0 p.T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.hT_pos.le]
    exact (continuousOn_const.sub continuousOn_id).mul hc'
  have hstep := toReal (par p) (fun s => test (par p) s * rate (par p) M v s ω + Z s ω * phiD (par p) s)
    (fun u => G u - 2 * R u) (by
      intro u hu
      simp only [test,rate,G,R,asReal,phiD,par,ModelParams.c₀,ModelParams.c₁,ModelParams.A_M,ModelParams.ϑ,ModelParams.q,
        GeneralKernelParams.c₀,GeneralKernelParams.c₁,GeneralKernelParams.A_M,GeneralKernelParams.ϑ,GeneralKernelParams.q,Real.coe_toNNReal _ hu.1]
      ring)
  change _ = ∫ u in (0:ℝ)..p.T, G u - 2 * R u at hstep
  rw [intervalIntegral.integral_sub hg (hr.const_mul 2),intervalIntegral.integral_const_mul] at hstep
  change (∫ u in (0:ℝ)..p.T, G u) + terminal (par p) hW hv ω = 2 * ∫ u in (0:ℝ)..p.T, R u
  change (∫ s, (test (par p) s * rate (par p) M v s ω + Z s ω * phiD (par p) s) ∂timeMeasureT (endT (par p))) +
    terminal (par p) hW hv ω = 0 at h₃
  rw [hstep] at h₃
  linarith

theorem tested_general (p : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe (par p) μ v) (he : afterTilt p M hW hv) :
    ∀ᵐ ω ∂μ, Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ (asReal v ω) (terminal (par p) hW hv ω) := by
  filter_upwards [gen_inversion_test p M hW hw h₀ hv hs he] with ω h
  obtain ⟨hc,hn,hz,Z,hZ,hi⟩ := h
  refine ⟨hc,hn,hi.trans ?_⟩
  obtain ⟨ha,hb⟩ := eq31 p (asReal v ω) hc hz
  refine Eq.trans ?_ (ha.trans hb)
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le p.hT_pos.le]
  exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hZ).mono
    (fun u hu => congrArg (fun y => (p.T-u)*y) hu)

end General
