import RoughLogSVContinuity.Fractional.ItoTest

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

open RoughLogSVAudit (Inverted RL Tested)
variable {p : ModelParams} {M : ℝ} {f : Proc Ω}

lemma toReal (p : ModelParams) (f : ℝ≥0 → ℝ) (g : ℝ → ℝ)
    (h : ∀ x ∈ Icc 0 p.T, f x.toNNReal = g x) :
    (∫ s, f s ∂timeMeasureT (endT p)) = ∫ s in (0:ℝ)..p.T, g s := by
  rw [timeMeasureT,endT,time_integral p.hT_pos.le f,intervalIntegral.integral_of_le p.hT_pos.le,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc h

lemma cont_real (hv : Nice ℱ v) (ω : Ω) : Continuous (asReal v ω) :=
  (hv.cont ω).comp (show Continuous Real.toNNReal by fun_prop)

def terminal (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ) (hv : Nice ℱ v) :=
  Ito hW (endT p) (nice_test p hv) (endT p)

lemma inversion_test (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe p μ v) (he : moved p M hW hv) :
    ∀ᵐ ω ∂μ, Inverted p.T p.σ₀ p.c₀ (p.A_M M) p.q (RL p) (asReal v ω) (terminal p hW hv ω) := by
  let Z := Zproc p M hW hv
  filter_upwards [eq10_real hW hw hv hs he,hs,ibp p M hW hw h₀ hv,
    localItoMod_continuousOn hW hw ((nd p hv).square (endT p))] with ω h₁ h₂ h₃ h₄
  have hx := cont_real hv ω
  refine ⟨hx.continuousOn,fun u hu => h₂.2 _ (Real.toNNReal_mono hu.2),
    by rw [asReal,Real.toNNReal_zero,h₂.1],asReal Z ω,
    (ae_restrict_mem measurableSet_Icc).mono h₁,?_⟩
  have hc : ContinuousOn (fun t => Z t ω) (Icc 0 (endT p)) :=
    ((nice_int (nr p M hv)).cont ω).continuousOn.add h₄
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
  have hstep := toReal p (fun s => test p s * rate p M v s ω + Z s ω * phiD p s)
    (fun u => G u - 2 * R u) (by
      intro u hu
      simp only [test,rate,G,R,asReal,phiD,Real.coe_toNNReal _ hu.1]
      ring)
  rw [intervalIntegral.integral_sub hg (hr.const_mul 2),intervalIntegral.integral_const_mul] at hstep
  change (∫ u in (0:ℝ)..p.T, G u) + terminal p hW hv ω = 2 * ∫ u in (0:ℝ)..p.T, R u
  change (∫ s, (test p s * rate p M v s ω + Z s ω * phiD p s) ∂timeMeasureT (endT p)) +
    terminal p hW hv ω = 0 at h₃
  rw [hstep] at h₃
  linarith

theorem eq14 (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0)
    (hv : Nice ℱ v) (hs : Safe p μ v) (he : moved p M hW hv) :
    ∀ᵐ ω ∂μ, Tested p.T p.σ₀ p.c₀ (p.A_M M) p.q p.W₂ (asReal v ω) (terminal p hW hv ω) :=
  (inversion_test p M hW hw h₀ hv hs he).mono fun _ h =>
    h.tested p.hT_pos (RoughLogSVAudit.RL_finite p) (fun _ hu => RoughLogSVAudit.RL_weight p hu.2)

end Paper
