import RoughLogSVContinuity.Resolvent.GeneralFubini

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
/-- Both terms in Z are stopped. For each fixed horizon T, X is a jointly
measurable version of the convolution indexed by the lag r. -/
theorem gen_stopped_identity (p : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par p) μ v)
    (ht : T ≤ horizon p) (n : ℕ) :
    let τ := tau (horizon p) v n
    ∃ X : ℝ × Ω → ℝ, Measurable X ∧
      (∀ᵐ r ∂gen_resol p T, ∀ᵐ ω ∂μ, X (r,ω) = gen_D p T (halted (rate (par p) M v) τ) r ω +
        localItoMod hW (gen_cut_ok p (nd (par p) hv) ht (lag_le T r)) (min T (τ ω)) ω) ∧
      ∀ᵐ ω ∂μ, Integrable (fun r => X (r,ω)) (gen_resol p T) ∧
        (∫ r, X (r,ω) ∂gen_resol p T) = Zproc (par p) M hW hv (min T (τ ω)) ω := by
  let _ := gen_fin_res p ht
  let τ := tau (horizon p) v n
  have hτ := stop hv (horizon p) n
  have hm : Measurable τ := measurable_of_Iic fun s => ℱ.le s _ (hτ s)
  obtain ⟨I,hI⟩ := stopped_operator hW hw (nd (par p) hv) hτ
    (mul_nonneg p.ϑ_pos.le (Nat.cast_nonneg _)) (bound (par p) hv hs n) T
  obtain ⟨U,hU,hu,hi⟩ := gen_exchange_ito p ht I
  let b := rate (par p) M v
  have hb := nr (par p) M hv
  let b' := halted b τ
  refine ⟨fun z => gen_D p T b' z.1 z.2 + U z,(gen_D_meas p T (halted_meas hb hm)).add hU,?_,?_⟩
  · filter_upwards [hu] with r hr
    have hl' := lag_le T r
    have h₁ := hI (gen_piece p ht r) _ (cutK_spec p ht hl').1.coeFn_toLp (gen_cut_ok p (nd (par p) hv) ht hl')
    filter_upwards [hr,h₁] with ω h₂ h₃
    exact congrArg (gen_D p T b' r ω + ·) (h₂.trans h₃)
  have hu₁ : PathwiseSquareIntegrable ℱ T (fun s ω => 1 * diff (par p) v s ω) := by
    simp only [one_mul]
    exact (nd (par p) hv).square T
  have hstep := hI (unity T) _ (memLp_const (1:ℝ)).coeFn_toLp hu₁
  have hg := localItoMod_congr hW hw hu₁ (((nd (par p) hv).square (horizon p)).mono_horizon ht)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => (one_mul _).symm)
  have heq := localItoMod_eq_of_le_horizon hW hw
    (((nd (par p) hv).square (horizon p)).mono_horizon ht) ((nd (par p) hv).square (horizon p)) ht
  filter_upwards [hi,hstep,hg,heq] with ω hω h₁ h₂ h₃
  have hb' : MemLp (fun s => b' s ω) 2 (timeMeasureT T) :=
    ((hb.square T).memLp ω).indicator measurableSet_Iic.nullMeasurableSet
  have h₄ := gen_exchange_drift p ht hb'
  change Integrable (fun r => gen_D p T b' r ω) (gen_resol p T) ∧
    (∫ r, gen_D p T b' r ω ∂gen_resol p T) = ∫ s, halted b τ s ω ∂timeMeasureT T at h₄
  refine ⟨h₄.1.add hω.1,?_⟩
  change (∫ r, gen_D p T b' r ω + U (r,ω) ∂gen_resol p T) = Zproc (par p) M hW hv (min T (τ ω)) ω
  rw [integral_add h₄.1 hω.1,h₄.2,halted_drift,hω.2,h₁,
    ← h₂ _ (min_le_left T (τ ω)),h₃ _ (min_le_left T (τ ω))]
  rfl

end General
