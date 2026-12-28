import RoughLogSVContinuity.Resolvent.ContinuousShift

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

def origDrift (g : G) (v : Proc Ω) : Proc Ω :=
  fun s ω => (g.κ₁+g.κ₂*v s ω)*(g.θ-v s ω)
lemma orig_nice (g : G) (hv : Nice ℱ v) : Nice ℱ (origDrift g v) := by
  constructor
  · intro s; have := hv.ad s; unfold origDrift; fun_prop
  · intro ω; have := hv.cont ω; unfold origDrift; fun_prop

/-- Equation (1) on the finite interval, with the two original local Itô
integrals. K is the given L² class, evaluated via its Borel representative. -/
def volatilityEq (g : G) (hB : IsBrownianFamily B ℱ μ) (hv : Nice ℱ v) : Prop :=
  ∀ t, ∀ ht : t ≤ horizon g, ∀ᵐ ω ∂μ,
    v t ω - g.σ₀ = (∫ s, lagK g t s * origDrift g v s ω ∂timeMeasureT t) +
      (localItoMod (hB.filtered 0) (sq_times (lag_meas g t) (lag_sq g ht) (nc g.β hv)) t ω +
       localItoMod (hB.filtered 1) (sq_times (lag_meas g t) (lag_sq g ht) (nc g.ε hv)) t ω)

/-- No global SDE, no assumed Girsanov invariance, moment bound or uniqueness. -/
structure Solution (g : G) (hB : IsBrownianFamily B ℱ μ) (S₀ : ℝ) (v S : Proc Ω) : Prop where
  vol : Nice ℱ v
  stock : Nice ℱ (hold (horizon g) S)
  price : PEq hB (horizon g) S₀ v S
  nonneg : Nonnegative μ (horizon g) v
  eqn : volatilityEq g hB vol

theorem initial (g : G) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (he : volatilityEq g hB hv) : v 0 =ᵐ[μ] fun _ => g.σ₀ := by
  filter_upwards [he 0 zero_le,
    localItoMod_zero_ae (hB.filtered 0) (hw 0) (sq_times (lag_meas g 0)
      (lag_sq g zero_le) (nc g.β hv)),
    localItoMod_zero_ae (hB.filtered 1) (hw 1) (sq_times (lag_meas g 0)
      (lag_sq g zero_le) (nc g.ε hv))] with ω h h₀ h₁
  simpa [h₀,h₁,timeMeasureT,sub_eq_zero] using h

def afterTilt (g : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ) (hv : Nice ℱ v) : Prop :=
  ∀ t, ∀ ht : t ≤ horizon g, ∀ᵐ ω ∂μ,
    v t ω - g.σ₀ = (∫ s, lagK g t s * rate (par g) M v s ω ∂timeMeasureT t) +
      localItoMod hW (sq_times (lag_meas g t) (lag_sq g ht) (nd (par g) hv)) t ω

omit [IsProbabilityMeasure μ] in
lemma pass_ae {a b : ℕ → Ω → ℝ} {A D : Ω → ℝ} {c : ℕ → Ω → ℝ} {C : Ω → ℝ}
    (ha : TendstoInMeasure μ a atTop A) (hb : TendstoInMeasure ν b atTop D)
    (hac : ν ≪ μ) (hc : ∀ ω, Tendsto (fun n => c n ω) atTop (𝓝 (C ω)))
    (he : ∀ n, ∀ᵐ ω ∂ν, b n ω + c n ω = a n ω) : ∀ᵐ ω ∂ν, D ω + C ω = A ω := by
  obtain ⟨l,hl,h⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨k,hk,h'⟩ := (hb.comp hl.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hac.ae_le h,h',ae_all_iff.mpr he] with ω h₁ h₂ hω
  have h₃ := h₂.add ((hc ω).comp (hl.tendsto_atTop.comp hk.tendsto_atTop))
  exact tendsto_nhds_unique (h₃.congr (fun n => hω _)) (h₁.comp hk.tendsto_atTop)

/-- The change of integrator for a deterministic L² weight. The same
continuous approximants are used on both probability spaces. -/
theorem shift_L2 [IsProbabilityMeasure ν] (g : G) (M : ℝ) (ht : T ≤ horizon g)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hac : ν ≪ μ) (hY : IsFilteredPreBrownian (shifted (par g) B M v) ℱ ν)
    {k : ℝ≥0 → ℝ} (hm : Measurable k) (hk : MemLp k 2 (timeMeasureT T)) :
    ∀ᵐ ω ∂ν, localItoMod hY (sq_times hm hk (nd (par g) hv)) T ω +
      (∫ s, k s * correction g M v s ω ∂timeMeasureT T) =
      localItoMod (hB.filtered 0) (sq_times hm hk (nc g.β hv)) T ω +
      localItoMod (hB.filtered 1) (sq_times hm hk (nc g.ε hv)) T ω := by
  obtain ⟨a,u,ha,hu,hl⟩ := dense_time (hk.toLp _)
  have h₀ := ito_L2 (hB.filtered 0) (hw 0) (nc g.β hv) hk (sq_times hm hk (nc g.β hv)) ha hu hl
  have h₁ := ito_L2 (hB.filtered 1) (hw 1) (nc g.ε hv) hk (sq_times hm hk (nc g.ε hv)) ha hu hl
  have h₂ := ito_L2 hY (shifted_cont g M hB hw hv) (nd (par g) hv) hk (sq_times hm hk (nd (par g) hv)) ha hu hl
  exact pass_ae (prob_add h₀ h₁) h₂ hac
    (fun ω => drift_L2 hk ((correction_nice g M hv).cont ω) hu hl)
    (fun n => continuous_shift g M ht hB hw hv hac hY (ha n))

theorem transport_general [IsProbabilityMeasure ν] (g : G) (M : ℝ)
    (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (he : volatilityEq g hB hv) (hac : ν ≪ μ)
    (hY : IsFilteredPreBrownian (shifted (par g) B M v) ℱ ν) :
    afterTilt g M hY hv := by
  intro t ht
  have hq := lag_sq g ht
  have hm := lag_meas g t
  filter_upwards [hac.ae_le (he t ht),shift_L2 g M ht hB hw hv hac hY hm hq] with ω h h'
  have hsum : (∫ s, lagK g t s * rate (par g) M v s ω ∂timeMeasureT t) =
      (∫ s, lagK g t s * origDrift g v s ω ∂timeMeasureT t) +
      ∫ s, lagK g t s * correction g M v s ω ∂timeMeasureT t := by
    have h₁ := ((sq_times hm hq (orig_nice g hv)).memLp ω).integrable one_le_two
    have h₂ := ((sq_times hm hq (correction_nice g M hv)).memLp ω).integrable one_le_two
    erw [← integral_add h₁ h₂]
    apply integral_congr_ae
    filter_upwards with s
    simp only [rate,origDrift,correction,times,par,ModelParams.c₀,
      ModelParams.A_M,ModelParams.c₁,ModelParams.q,ModelParams.ϑ,GeneralKernelParams.ϑ]
    ring
  rw [h,← h',hsum]
  ring

end General
