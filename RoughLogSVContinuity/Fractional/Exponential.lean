import RoughLogSVContinuity.Fractional.ItoTest
import MathFinLib.Probability.Martingales.BoundedLocalMartingale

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

variable {g : Proc Ω}
def exponent (hW : IsFilteredPreBrownian W ℱ μ) (hg : PathwiseSquareIntegrable ℱ T g) :
    Proc Ω := fun t ω => -localItoMod hW hg t ω - (2:ℝ)⁻¹ * qv g t ω
def expo (hW : IsFilteredPreBrownian W ℱ μ) (hg : PathwiseSquareIntegrable ℱ T g) :
    Proc Ω := fun t ω => Real.exp (exponent hW hg t ω)

theorem dd_diff (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hg : PathwiseSquareIntegrable ℱ T g) :
    HasItoDifferential (IsBrownianFamily.singleton hW) T (expo hW hg) (fun _ _ => 0)
      (fun _ t ω => -g t ω * expo hW hg t ω) := by
  let hB := IsBrownianFamily.singleton hW
  have hi : HasItoDifferential hB T (localItoMod hW hg) (fun _ _ => 0)
      (fun _ => g) := by
    refine .of_eq (x := fun _ => 0) measurable_const (.const 0) (fun _ => hg)
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards with ω t _
    simp only [driftPath,integral_zero,Fintype.sum_unique,zero_add]
  have hd : HasItoDifferential hB T (qv g) (fun s ω => (g s ω)^2) (fun _ _ _ => 0) := by
    refine .of_driftPath _ (fun _ => hw) (x := fun _ => 0) measurable_const
      ⟨fun s ω => (g s ω)^2,by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (hg.predictable.measurable.pow_const (2:ℕ)).stronglyMeasurable,fun ω => memLp_one_iff_integrable.mpr (hg.integrable_sq ω),
        ae_of_all _ fun _ => ae_of_all _ fun _ => rfl⟩ (ae_of_all _ fun _ _ _ => (zero_add _).symm)
  have hl : HasItoDifferential hB T (exponent hW hg) (fun s ω => -(2:ℝ)⁻¹ * (g s ω)^2)
      (fun _ s ω => -g s ω) := by
    have he := (hi.const_mul (fun _ => hw) (-1)).sub (hd.const_mul (fun _ => hw) (2:ℝ)⁻¹)
      (fun _ => hw)
    refine he.congr (ae_of_all _ fun _ _ _ => by simp [exponent])
      (ae_of_all _ fun _ => ae_of_all _ fun _ => by ring)
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => by ring)
  refine (hl.rexp (fun _ => hw) h₀).congr (ae_of_all _ fun _ _ _ => rfl)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => ?_)
    (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  rw [Fintype.sum_unique,neg_sq]
  ring

/-- Novikov's condition for the stopped integrand yields the full martingale
property up to the horizon, as well as mean one. -/
theorem true_dd (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hg : PathwiseSquareIntegrable ℱ T g)
    {C : ℝ} (hb : ∀ᵐ ω ∂μ, qv g T ω ≤ C) :
    (∫ ω, expo hW hg T ω ∂μ) = 1 ∧
    ∃ Z : Proc Ω, Martingale Z ℱ μ ∧ ∀ᵐ ω ∂μ, ∀ t, Z t ω = expo hW hg (min t T) ω := by
  have hn : (∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ * (∫ s in Ioc 0 T,
      g s ω ^ 2 ∂timeMeasure))) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (2⁻¹ * C)) ∂μ)
      (by simp) (lintegral_mono_ae ?_)
    filter_upwards [hb] with ω h
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h (by norm_num)))
  have hm := memLp_trim_of_novikov T hg.predictable (ae_of_all μ hg.integrable_sq) hn
  have hi := localItoMod_ae_eq_itoProcessCLM hW hw hg hm le_rfl
  rw [itoProcessCLM_terminal_eq] at hi
  have he : (∫ ω, expo hW hg T ω ∂μ) = 1 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_contDoleansExp_eq_one_of_novikov
      hW T hg.predictable _ hm.coeFn_toLp hn)
    filter_upwards [hi] with ω h
    rw [expo,exponent,h]
    rfl
  refine ⟨he,?_⟩
  have hz : expo hW hg 0 =ᵐ[μ] fun _ => 1 := by
    filter_upwards [localItoMod_zero_ae hW hw hg] with ω h
    simp [expo,exponent,h,qv,driftPath]
  obtain ⟨N,hmN,ha,hc,hzN,_,hE⟩ := (dd_diff hW hw h₀ hg).exists_isLocalMartingale h₀
    (fun _ => hw)
  let Z : Proc Ω := fun t ω => 1 + N (min t T) ω
  have hZ : Nice ℱ Z := ⟨fun t => stronglyMeasurable_const.add
    ((ha _).mono (ℱ.mono (min_le_left t T))),fun ω =>
    continuous_const.add ((hc ω).comp (continuous_id.min continuous_const))⟩
  have hl : IsLocalMartingale Z ℱ μ := isLocalMartingale_add
    (isLocalMartingale_const (ξ := fun _ => 1) stronglyMeasurable_const)
    (isLocalMartingale_min_const hmN hc T)
  have hZe : ∀ᵐ ω ∂μ, ∀ t, Z t ω = expo hW hg (min t T) ω := by
    filter_upwards [hE,hz] with ω hw' h t
    simpa only [Z,min_assoc,min_self,h,driftPath,integral_zero,add_zero] using (hw' (min t T)).symm
  have hp : ∀ᵐ ω ∂μ, ∀ t, 0 < Z t ω := hZe.mono fun ω hh t => by
    rw [hh t];exact Real.exp_pos _
  have hz' : Z 0 =ᵐ[μ] fun _ => 1 := ae_of_all _ fun ω => by simp [Z,hzN]
  have hsm := supermartingale_of_isLocalMartingale_of_integrable_le hl hZ.ad
    ((integrable_const _).congr hz'.symm)
    (fun _ => ⟨fun _ => 0,integrable_const _,hp.mono fun _ hω t _ => (hω t).le⟩)
  have he' : (∫ ω, Z T ω ∂μ) = 1 :=
    (integral_congr_ae (hZe.mono fun _ h => by simpa only [min_self] using h T)).trans he
  obtain ⟨_,hd⟩ := share hsm hZ hp hz' he' (by intro t;funext; simp [Z])
  exact ⟨Z,hd.martingale,hZe⟩

end Paper
