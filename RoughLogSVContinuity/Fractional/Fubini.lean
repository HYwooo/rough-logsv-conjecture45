import RoughLogSVContinuity.Fractional.Slices
import MathFinLib.Probability.Analysis.JointVersion
import MathFinLib.Probability.Brownian.Ito.Filtered.ClockKernel
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon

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

open StochasticFubini
lemma multiplier {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure E} {Q : Measure F} {a : E → F} (ha : MeasurePreserving a P Q)
    {d : E → ℝ} (hd : Measurable d) {b : ℝ} (hb : ∀ᵐ x ∂P, ‖d x‖ ≤ b) :
    ∃ L : Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 P, ∀ k : Lp ℝ 2 Q,
      ⇑(L k) =ᵐ[P] fun x => d x * k (a x) := by
  let f (k : Lp ℝ 2 Q) (x : E) := d x * k (a x)
  have h (k : Lp ℝ 2 Q) : MemLp (f k) 2 P := by
    refine ((Lp.memLp k).comp_measurePreserving ha).of_le_mul (c := b)
      (hd.mul ((Lp.stronglyMeasurable k).measurable.comp ha.measurable)).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    simp only [f,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let G (k : Lp ℝ 2 Q) := (h k).toLp _
  let L : Lp ℝ 2 Q →ₗ[ℝ] Lp ℝ 2 P := {
    toFun := G
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [(h (u+v)).coeFn_toLp,Lp.coeFn_add (G u) (G v),
        (h u).coeFn_toLp,(h v).coeFn_toLp,ha.quasiMeasurePreserving.ae (Lp.coeFn_add u v)]
        with x h1 h2 h3 h4 h5
      change G (u+v) x = (G u + G v) x
      change G u x = _ at h3
      change G v x = _ at h4
      change G (u+v) x = _ at h1
      simp only [h1,h2,Pi.add_apply,h3,h4,f,h5,mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [(h (c • u)).coeFn_toLp,Lp.coeFn_smul c (G u),
        (h u).coeFn_toLp,ha.quasiMeasurePreserving.ae (Lp.coeFn_smul c u)]
        with x h1 h2 h3 h4
      change G (c • u) x = (c • G u) x
      change G u x = _ at h3
      change G (c • u) x = _ at h1
      simp only [h1,h2,Pi.smul_apply,h3,f,h4,smul_eq_mul]
      ring }
  have bound (k : Lp ℝ 2 Q) : ‖L k‖ ≤ b * ‖k‖ := by
    rw [← Lp.norm_compMeasurePreserving k ha]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(h k).coeFn_toLp, Lp.coeFn_compMeasurePreserving k ha,hb] with x h1 h2 hx
    change L k x = _ at h1
    rw [h1,h2]
    simp only [f,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨L.mkContinuous b bound, fun k => (h k).coeFn_toLp⟩

lemma fst_pres (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    @MeasurePreserving (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst (trimMeasureT (μ := μ) T ℱ)
      (timeMeasureT T) := by
  have he (s : Set ℝ≥0) (hs : MeasurableSet s) :
      ((timeMeasureT T).prod μ) (Prod.fst ⁻¹' s) = timeMeasureT T s := by
    rw [← Measure.map_apply measurable_fst hs,Measure.map_fst_prod,measure_univ,one_smul]
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable[ℱ.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    simpa using (measurable_time_predictable (ℱ := ℱ)).real_toNNReal
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,trimMeasureT,trim_measurableSet_eq _ (hm hs),
    he s hs]

lemma exchange_ito (p : ModelParams) (ht : T ≤ endT p)
    (I : Htime T →L[ℝ] Lp ℝ 2 μ) :
    ∃ X : ℝ × Ω → ℝ, Measurable X ∧
      (∀ᵐ r ∂resol p T, (fun ω => X (r,ω)) =ᵐ[μ] I (piece p T r)) ∧
      ∀ᵐ ω ∂μ, Integrable (fun r => X (r,ω)) (resol p T) ∧
        (∫ r, X (r,ω) ∂resol p T) = I (unity T) ω := by
  let _ := fin_res p ht
  obtain ⟨hi,he⟩ := slices p ht
  have hh := I.integrable_comp hi
  obtain ⟨X,hm,hx⟩ := Lp.exists_jointVersion_ae hh.aestronglyMeasurable
  let ψ := fun r ω => X (r,ω)
  have hg : ∀ᵐ r ∂resol p T, ⇑(I (piece p T r)) =ᵐ[μ] ψ r := hx.mono fun _ h => h.symm
  have hj := jointIntegrable_of_integrable_lp _ hh ψ hm.aestronglyMeasurable hg
  have h₁ := coeFn_integral_ae_eq _ hh ψ hj hg
  have h₂ : Integrable X ((resol p T).prod μ) := hj
  change ⇑(∫ r, I (piece p T r) ∂resol p T) =ᵐ[μ] _ at h₁
  rw [I.integral_comp_comm hi,he] at h₁
  exact ⟨X,hm.measurable,hx,(h₂.prod_left_ae.and h₁.symm)⟩

lemma exchange_drift (p : ModelParams) (ht : T ≤ endT p) {f : ℝ≥0 → ℝ}
    (hm : MemLp f 2 (timeMeasureT T)) :
    Integrable (fun r => ∫ s, cutK p (lag T r) s * f s ∂timeMeasureT T) (resol p T) ∧
    (∫ r, (∫ s, cutK p (lag T r) s * f s ∂timeMeasureT T) ∂resol p T)
      = ∫ s, f s ∂timeMeasureT T := by
  let L := innerSL ℝ (hm.toLp _)
  have h (g : Htime T) (k : ℝ≥0 → ℝ) (he : ⇑g =ᵐ[timeMeasureT T] k) :
      L g = ∫ s, k s * f s ∂timeMeasureT T := by
    change inner ℝ (hm.toLp _) g = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp,he] with s h1 h2
    rw [h1,h2]
    rfl
  have hh : (fun r => L (piece p T r)) =
      (fun r => ∫ s, cutK p (lag T r) s * f s ∂timeMeasureT T) :=
    funext fun r => h _ _ (cutK_spec p (lag_le T r)).1.coeFn_toLp
  obtain ⟨hi,he⟩ := slices p ht
  rw [← hh]
  refine ⟨L.integrable_comp hi, ?_⟩
  rw [L.integral_comp_comm hi,he,h (unity T) _ (memLp_const (1:ℝ)).coeFn_toLp]
  simp

end Paper
