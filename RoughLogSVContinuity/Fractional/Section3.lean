import RoughLogSVContinuity.Fractional.Boundary
import RoughLogSV.Stochastic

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

variable {S₀ : ℝ} {X : Vol Ω}

def shareLaw (μ : Measure Ω) (S : Proc Ω) (S₀ : ℝ) (T : ℝ≥0) :=
  density μ (ratio S S₀ T T)

def hatB (p : ModelParams) (B : Fin 2 → Proc Ω) (v : Proc Ω) :=
  project B (direction p) v (endT p)

/-- (4)–(7). Terminal densities are specified, the same volatility is used
under all three measures. The equality of price expectations is a premise
only in this reductio step. -/
theorem step1 (p : ModelParams) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Global p hB S₀ X S) (he : (∫ ω, S (endT p) ω ∂μ) = S₀)
    (M : ℝ) :
    let P := shareLaw μ S S₀ (endT p)
    let Y := hatB p B (coord X)
    let Q := tiltLaw P Y M (endT p)
    let hv := nice_vol (hx.2 (endT p)).1
    (∃ (_ : IsProbabilityMeasure P) (hY : IsFilteredPreBrownian Y ℱ P),
      P ≪ μ ∧ μ ≪ P ∧ Martingale (ratio S S₀ (endT p)) ℱ μ ∧
      IsDensityProcess ℱ μ P (ratio S S₀ (endT p)) ∧ moved p 0 hY hv) ∧
    (∃ (_ : IsProbabilityMeasure Q) (hU : IsFilteredPreBrownian (shifted p B M (coord X)) ℱ Q),
      Q ≪ P ∧ P ≪ Q ∧ Q ≪ μ ∧ μ ≪ Q ∧ moved p M hU hv) := by
  obtain ⟨hP,ha,hb,hm,hd,hY⟩ := (first p hw hz h₀ h hx (endT p)).2.2 he
  have hy : shifted p B 0 (coord X) = hatB p B (coord X) := by
    funext t ω
    simp [shifted,tiltPath,hatB]
  have ht : IsFilteredPreBrownian (shifted p B 0 (coord X)) ℱ
      (shareLaw μ S S₀ (endT p)) := hy.symm ▸ (show IsFilteredPreBrownian
        (hatB p B (coord X)) ℱ (shareLaw μ S S₀ (endT p)) from hY)
  have h5 := transport p hw (hx.2 (endT p)).1 ha ht
  have hp' : IsProbabilityMeasure (shareLaw μ S S₀ (endT p)) := hP
  have hs : ∃ hY : IsFilteredPreBrownian (hatB p B (coord X)) ℱ
      (shareLaw μ S S₀ (endT p)), moved p 0 hY (nice_vol (hx.2 (endT p)).1) := by
    rw [← hy]
    exact ⟨ht,h5⟩
  obtain ⟨_,hs⟩ := hs
  obtain ⟨hQ,hc,hd',hU⟩ := second hY M (endT p)
  exact ⟨⟨hP,hY,ha,hb,hm,hd,hs⟩,⟨hQ,hU,hc,hd',hc.trans ha,hb.trans hd',
    transport (M := M) p hw (hx.2 (endT p)).1 (hc.trans ha) hU⟩⟩

/-- Steps 2–4 on the doubly tilted probability space. -/
theorem contradiction_under_tilt (p : ModelParams) (M : ℝ) (hA : 0 < p.A_M M)
    (hd : p.δ_M M ≤ p.T) (hgap : p.tailTerm M < p.leadingTerm)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hv : Nice ℱ v) (hs : Safe p μ v) (he : moved p M hW hv) :
    False :=
  eq24 p M hA hd hgap _ _ (eq14 p M hW hw h₀ hv hs he) (eq15 p hW hw h₀ hv hs)

/-- Section 3, using the nonnegative solution in the statement on p. 2.
No existence, uniqueness or previous strict inequality is used here. -/
theorem section3 (p : ModelParams) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Global p hB S₀ X S) (hn : Nonnegative μ (endT p) (coord X)) :
    Integrable (S (endT p)) μ ∧ (∫ ω, S (endT p) ω ∂μ) < S₀ := by
  obtain ⟨hi,hle,_⟩ := first p hw hz h₀ h hx (endT p)
  refine ⟨hi,lt_of_le_of_ne hle ?_⟩
  intro he
  obtain ⟨M,hM,hA,hd,hgap⟩ := (large_M p).2.2.exists
  obtain ⟨_,hQ,hW,_,_,ha,hb,h7⟩ := step1 p hw hz h₀ h hx he M
  have hv := nice_vol (hx.2 (endT p)).1
  have hw' : ∀ ω, Continuous fun t => shifted p B M (coord X) t ω := fun ω =>
    ((nice_project hB hw (direction p) hv (endT p)).cont ω).sub
      (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hs : Safe p μ (coord X) := by
    filter_upwards [(hx.2 (endT p)).1.zero_ae hw, hn] with ω h₁ h₂
    exact ⟨congrFun h₁ (),h₂⟩
  exact contradiction_under_tilt p M hA hd hgap hW hw' (null_transfer hb h₀) hv (ha.ae_le hs) h7

/-- Nonnegativity can also be proved from (1). -/
theorem from_equation (p : ModelParams) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (h : 0 < S₀)
    (hx : Global p hB S₀ X S) :
    Integrable (S (endT p)) μ ∧ (∫ ω, S (endT p) ω ∂μ) < S₀ :=
  section3 p hw hz h₀ h hx (vol_nonnegative hw h₀ (hx.2 (endT p)).1)

/-- Construct the driving space and solve (1) before applying Section 3. -/
theorem witness (p : ModelParams) (h : 0 < S₀) :
    ∃ (Ω' : Type) (m : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (F : Filtration ℝ≥0 m) (W : Fin 2 → Proc Ω') (hW : IsBrownianFamily W F Q)
      (X : Vol Ω') (S : Proc Ω'), Global p hW S₀ X S ∧
      Integrable (S (endT p)) Q ∧ (∫ ω, S (endT p) ω ∂Q) < S₀ := by
  obtain ⟨Ω',m,Q,hQ,F,W,hW,hw,hz⟩ := RoughLogSVStochastic.exists_two_brownian_family
  have h0 : nullsAlg m Q ≤ (ItoLocalMartingale.nullAugmentation F Q) 0 := le_sup_right
  obtain ⟨X,S,hx⟩ := global_exists p hW.nullAugmentation hw h0 S₀
  exact ⟨Ω',m,Q,hQ,_,W,hW.nullAugmentation,X,S,hx,from_equation p hw hz h0 h hx⟩

end Paper
