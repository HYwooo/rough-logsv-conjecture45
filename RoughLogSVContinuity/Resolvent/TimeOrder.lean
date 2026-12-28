import RoughLogSVContinuity.Resolvent.JointTime
import RoughLogSVContinuity.Resolvent.GeneralInversion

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

set_option maxHeartbeats 350000
variable {g : G} {M : ℝ}

def finiteL (g : G) := g.L.restrict (Icc 0 g.T)
instance (g : G) : IsFiniteMeasure (finiteL g) := isFiniteMeasure_restrict.mpr g.hL_fin

lemma conv_finite (g : G) (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ g.T) :
    RoughLogSVAudit.convolution (finiteL g) f t = RoughLogSVAudit.convolution g.L f t := by
  rw [RoughLogSVAudit.convolution,RoughLogSVAudit.convolution,finiteL,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc_right ht)]

lemma conv_meas (g : G) {X : ℝ × Ω → ℝ} (hX : Measurable X) :
    Measurable fun z : ℝ × Ω => RoughLogSVAudit.convolution (finiteL g) (fun u => X (u,z.2)) z.1 := by
  let Y := fun z : (ℝ × Ω) × ℝ => (Icc 0 z.1.1).indicator (fun r => X (z.1.1-r,z.1.2)) z.2
  have hm : Measurable Y := by
    have he : Y = {z : (ℝ × Ω) × ℝ | 0 ≤ z.2 ∧ z.2 ≤ z.1.1}.indicator
        (fun z => X (z.1.1-z.2,z.1.2)) := rfl
    rw [he]
    exact (hX.comp ((measurable_fst.fst.sub measurable_snd).prodMk measurable_fst.snd)).indicator
      ((measurableSet_le (measurable_const (a := (0:ℝ))) (measurable_snd (α := ℝ × Ω))).inter
        (measurableSet_le measurable_snd measurable_fst.fst))
  have hh : Measurable (fun z : ℝ × Ω => ∫ r, Y (z,r) ∂finiteL g) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  simpa only [Y,integral_indicator measurableSet_Icc,RoughLogSVAudit.convolution] using hh

lemma Z_meas (g : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) :
    Measurable (Function.uncurry (Zproc (par g) M hW hv)) :=
  (joint (nice_int (nr (par g) M hv))).add
    (((localItoMod_isStronglyPredictable hW hw ((nd (par g) hv).square
      (horizon g))).measurable).mono ℱ.predictable_le_prod le_rfl)

omit [IsProbabilityMeasure μ] in
lemma joint_stop_meas (D : Proc Ω) (τ : Ω → ℝ≥0) (hD : Measurable (Function.uncurry D))
    (hm : Measurable τ) :
    Measurable (fun z : ℝ × Ω => D (min z.1.toNNReal (τ z.2)) z.2) := by
  have hp : Measurable (fun z : ℝ × Ω => (min z.1.toNNReal (τ z.2), z.2)) :=
    (measurable_fst.real_toNNReal.min (hm.comp measurable_snd)).prodMk measurable_snd
  exact hD.comp hp

/-- Two uses of Tonelli on time × Ω. The time measure here is Lebesgue measure.
The passage through the resolvent can change the exceptional time set. -/
theorem time_tonelli (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par g) μ v)
    (he : afterTilt g M hW hv) (n : ℕ) :
    ∀ᵐ ω ∂μ, tau (horizon g) v n ω = horizon g →
      ∀ᵐ t ∂volume.restrict (Icc 0 g.T), asReal (Zproc (par g) M hW hv) ω t =
        RoughLogSVAudit.convolution g.L (fun u => asReal v ω u - g.σ₀) t := by
  let τ := tau (horizon g) v n
  let Z := Zproc (par g) M hW hv
  have hτ := stop hv (horizon g) n
  have hm : Measurable τ := measurable_of_Iic fun s => ℱ.le s _ (hτ s)
  obtain ⟨X,hx⟩ := joint_stopped g M hW hw hv hs n
  have hc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 g.T),
      Z (min t.toNNReal (τ ω)) ω = RoughLogSVAudit.convolution (finiteL g) (fun u => X (u,ω)) t := by
    have hz : Measurable (fun z : ℝ × Ω => Z (min z.1.toNNReal (τ z.2)) z.2) :=
      joint_stop_meas Z τ (Z_meas g M hW hw hv) hm
    have hset : MeasurableSet {z : ℝ × Ω | Z (min z.1.toNNReal (τ z.2)) z.2 =
        RoughLogSVAudit.convolution (finiteL g) (fun u => X (u,z.2)) z.1} :=
      measurableSet_eq_fun hz (conv_meas g hx.1)
    apply (Measure.ae_ae_comm hset).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hh := convolution_stopped hW hw hv hs hx (Real.toNNReal_mono ht.2)
    simp only [gen_resol, Real.coe_toNNReal _ ht.1] at hh
    filter_upwards [hh] with ω hw'
    rw [conv_finite g _ ht.2,RoughLogSVAudit.convolution]
    exact hw'
  have hu : ∀ᵐ ω ∂μ, ∀ᵐ u ∂volume.restrict (Icc 0 g.T),
      τ ω = horizon g → X (u,ω) = asReal v ω u - g.σ₀ := by
    have hset : MeasurableSet {z : ℝ × Ω | τ z.2 = horizon g →
        X (z.1,z.2) = asReal v z.2 z.1 - g.σ₀} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const).compl.union
        (measurableSet_eq_fun hx.1 (((joint hv).comp
          (measurable_fst.real_toNNReal.prodMk measurable_snd)).sub measurable_const))
    apply (Measure.ae_ae_comm hset).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hh := coincide_stopped hW hv he hx (Real.toNNReal_mono hu.2)
    rw [Real.coe_toNNReal _ hu.1] at hh
    exact hh
  filter_upwards [hc,hu] with ω hcω huω hg
  have hpre := preserves_ae (finiteL g) (f := fun u => X (u,ω))
    (g := fun u => asReal v ω u - g.σ₀) (T := g.T)
    (hx.1.comp (measurable_id.prodMk measurable_const))
    ((cont_real hv ω).measurable.sub measurable_const) (huω.mono fun _ h => h hg)
  filter_upwards [hcω,hpre,ae_restrict_mem measurableSet_Icc] with t ht hp hT
  change τ ω = _ at hg
  rw [hg,min_eq_left (show t.toNNReal ≤ horizon g from Real.toNNReal_mono hT.2)] at ht
  exact ht.trans (hp.trans (conv_finite g (fun u => asReal v ω u - g.σ₀) hT.2))

theorem inversion_author (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par g) μ v)
    (he : afterTilt g M hW hv) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 g.T, asReal (Zproc (par g) M hW hv) ω t =
      RoughLogSVAudit.convolution g.L (fun u => asReal v ω u - g.σ₀) t := by
  filter_upwards [ae_all_iff.mpr (time_tonelli hW hw hv hs he),hs,
    localItoMod_continuousOn hW hw ((nd (par g) hv).square (horizon g))] with ω hn hsω hI
  obtain ⟨n,ht⟩ := (exhaust (horizon g) v ω (hv.cont ω)).exists
  have hmap : MapsTo Real.toNNReal (Icc 0 g.T) (Icc 0 (horizon g)) :=
    fun _ hu => ⟨zero_le,Real.toNNReal_mono hu.2⟩
  have hc : ContinuousOn (fun t => Zproc (par g) M hW hv t ω) (Icc 0 (horizon g)) :=
    ((nice_int (nr (par g) M hv)).cont ω).continuousOn.add hI
  have hnn : ContinuousOn Real.toNNReal (Icc 0 g.T) :=
    (show Continuous Real.toNNReal by fun_prop).continuousOn
  have hconv : ContinuousOn (RoughLogSVAudit.convolution g.L (fun u => asReal v ω u - g.σ₀))
      (Icc 0 g.T) := by
    refine ((gen_inv_cont g _ (hv.cont ω) hsω.1).comp hnn hmap).congr ?_
    intro u hu
    simp only [Function.comp_apply,gen_resol,Real.coe_toNNReal _ hu.1,RoughLogSVAudit.convolution]
    symm
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have hh : lag u.toNNReal r = (u-r).toNNReal := by
      apply NNReal.coe_injective
      rw [lag_real u.toNNReal r (by rwa [Real.coe_toNNReal _ hu.1]),
        Real.coe_toNNReal _ hu.1,Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
    simp [hh,asReal]
  have hd := Measure.eqOn_Icc_of_ae_eq volume g.hT_pos.ne (hn n ht) (hc.comp hnn hmap) hconv
  exact fun _ ht => hd ht

end General
