import RoughLogSVContinuity.Fractional.Transport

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

variable {X : Vol Ω} {t : ℝ≥0} {M : ℝ}

lemma nc (M : ℝ) (hv : Nice ℱ v) : Nice ℱ (fun s ω => M * v s ω) :=
  ⟨fun s => stronglyMeasurable_const.mul (hv.ad s),fun ω => continuous_const.mul (hv.cont ω)⟩

def moved (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hv : Nice ℱ v) : Prop :=
  ∀ t ≤ endT p, ∀ᵐ ω ∂μ, v t ω - p.σ₀ =
    (∫ s, weight p t (scaled p (rate p M v)) s ω ∂timeMeasureT t) +
    localItoMod hW (nice_weight p t (ns p (nd p hv))) t ω

lemma int_w (p : ModelParams) (hv : Nice ℱ v) (t : ℝ≥0) (ω : Ω) :
    Integrable (fun s => weight p t v s ω) (timeMeasureT t) :=
  ((nice_weight p t hv).memLp ω).integrable one_le_two

lemma combine (p : ModelParams) (hv : Nice ℱ v) (M : ℝ) (t : ℝ≥0) (ω : Ω) :
    (∫ s, weight p t (scaled p (rate p M v)) s ω ∂timeMeasureT t) =
    (∫ s, weight p t (db p v) s ω ∂timeMeasureT t) +
    (∫ s, weight p t (da p v 0) s ω * v s ω ∂timeMeasureT t) +
    (∫ s, weight p t (scaled p (fun s ω => M * diff p v s ω)) s ω ∂timeMeasureT t) := by
  have hi := int_w p (nice_db p hv) t ω
  have hj := int_w p (ns p (nc M (nd p hv))) t ω
  have hk : Integrable (fun s => weight p t (da p v 0) s ω * v s ω) (timeMeasureT t) := ((nice_weight p t (nice_da p hv 0)).memLp ω).integrable_mul
    ((hv.square t).memLp ω)
  rw [← integral_add hi hk]
  erw [← integral_add (hi.add hk) hj]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Pi.add_apply,ClassicalSV.weight,scaled,rate,db,da,diff,drift,amp,ModelParams.c₀,ModelParams.c₁,
    ModelParams.A_M,ModelParams.q,dataOf, ite_true]
  ring

omit [IsProbabilityMeasure μ] in
/-- Same finite sums on both spaces. Successive subsequences allow
passage to the probability limits without any integrability of dν/dμ beyond L¹. -/
lemma pass {a b : ℕ → Ω → ℝ} {A D : Ω → ℝ} {c : ℕ → Ω → ℝ} {C : Ω → ℝ}
    (ha : TendstoInMeasure μ a atTop A) (hb : TendstoInMeasure ν b atTop D)
    (hac : ν ≪ μ) (hc : ∀ ω, Tendsto (fun n => c n ω) atTop (𝓝 (C ω)))
    (he : ∀ n ω, b n ω + c n ω = a n ω) : ∀ᵐ ω ∂ν, D ω + C ω = A ω := by
  obtain ⟨l,hl,h⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨k,hk,h'⟩ := (hb.comp hl.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hac.ae_le h,h'] with ω h₁ h₂
  have h₃ := h₂.add ((hc ω).comp (hl.tendsto_atTop.comp hk.tendsto_atTop))
  exact tendsto_nhds_unique (h₃.congr (fun n => he _ ω)) (h₁.comp hk.tendsto_atTop)

theorem transport [IsProbabilityMeasure ν] (p : ModelParams)
    (hw : ∀ j ω, Continuous fun s => B j s ω)
    (hx : VEq p hB (endT p) X)
    (hac : ν ≪ μ)
    (hY : IsFilteredPreBrownian (shifted p B M (coord X)) ℱ ν) :
    moved p M hY (nice_vol hx) := by
  let v := coord X
  have hv := nice_vol hx
  have hc : ∀ ω, Continuous fun s => shifted p B M v s ω := fun ω =>
    ((nice_project hB hw (direction p) hv (endT p)).cont ω).sub
      (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  intro t ht
  have ha (j : Fin 2) := noise_limit p (le_refl t) (hB.filtered j) (hw j)
    (nice_da p hv j) (nice_weight p t (nice_da p hv j))
  have hb := noise_limit p (le_refl t) hY hc (ns p (nd p hv)) (nice_weight p t (ns p (nd p hv)))
  have hd (ω : Ω) := (drift_shift p t ((nice_da p hv 0).cont ω) (hv.cont ω)).add
    (drift_limit p (le_refl t) ((ns p (nc M (nd p hv))).cont ω))
  have hi := pass (prob_add (ha 0) (ha 1)) hb hac hd (fun n ω => by
    rw [← add_assoc];exact shift_sum p B M v ht n ω)
  filter_upwards [hac.ae_le (hx.equation t ht),hi] with ω h₁ h₂
  have h₃ : v t ω = p.σ₀ + convolution p hB hv t ω := by
    unfold ClassicalSV.convolution
    rw [← add_assoc]
    exact h₁ ()
  rw [combine p hv M t ω]
  unfold ClassicalSV.convolution at h₃
  rw [Fin.sum_univ_two] at h₃
  change v t ω - _ = _
  rw [h₃,add_sub_cancel_left,← h₂]
  unfold timeMeasureT
  ring

end Paper
