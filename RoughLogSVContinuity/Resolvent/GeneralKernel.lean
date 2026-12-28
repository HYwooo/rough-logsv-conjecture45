import RoughLogSVContinuity.Fractional.Section3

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

abbrev G := GeneralKernelParams

/-- Common scalar parameters for the kernel-independent calculations of Section 3.
The auxiliary index 1/2 gives a unit weight in an ordinary Itô sum only.
The Volterra kernel in this proof is always g.K (up to null sets). -/
def par (g : G) : ModelParams :=
  ⟨1/2,g.σ₀,g.κ₁,g.κ₂,g.θ,g.β,g.ε,g.T,by norm_num,le_rfl,g.hσ₀_pos,
    g.hκ₁_nonneg,g.hκ₂_nonneg,g.hθ_nonneg,g.hβ_gt_κ₂,g.hT_pos⟩

abbrev horizon (g : G) := endT (par g)
lemma horizon_eq (g : G) : (horizon g:ℝ) = g.T := end_coe (par g)

/-- Choose a Borel representative of the given L² kernel, not an extra regularity assumption. -/
def rep (g : G) := g.hK_memLp.aestronglyMeasurable.mk g.K
lemma rep_meas (g : G) : Measurable (rep g) :=
  (g.hK_memLp.aestronglyMeasurable.stronglyMeasurable_mk).measurable
lemma rep_eq (g : G) : g.K =ᵐ[volume.restrict (Icc 0 g.T)] rep g :=
  g.hK_memLp.aestronglyMeasurable.ae_eq_mk

set_option maxHeartbeats 800000 in
/-- Even if the original representative is only a.e. measurable and L has atoms,
the first-kind identity transfers to the Borel version almost everywhere. -/
theorem rep_resolves (g : G) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 g.T), (∫ r in Icc 0 t, rep g (t-r) ∂g.L) = 1 := by
  let R := g.L.restrict (Icc 0 g.T)
  have : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr g.hL_fin
  have hu := (ae_restrict_iff' measurableSet_Icc).mp (rep_eq g)
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  have hgood : ∀ᵐ t : ℝ, ∀ᵐ r ∂R, t-r ∉ N := by
    apply (Measure.ae_ae_comm (show MeasurableSet {x : ℝ × ℝ | x.1-x.2 ∉ N} from
      ((measurable_fst.sub measurable_snd) hm).compl)).mpr
    filter_upwards with r
    exact (measurePreserving_sub_right volume r).quasiMeasurePreserving.ae
      (p := fun x : ℝ => x ∉ N) (show ∀ᵐ x : ℝ, x ∉ N by simpa [ae_iff] using hz)
  filter_upwards [ae_restrict_of_ae hgood,g.hKL_ae,ae_restrict_mem measurableSet_Ioc] with t h he ht
  rw [← he]
  apply integral_congr_ae
  have hh : ∀ᵐ r ∂g.L.restrict (Icc 0 t), t-r ∉ N :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) h
  filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with r hr hrt
  have he' : t-r ∈ Icc 0 g.T := ⟨sub_nonneg.mpr hrt.2,(sub_le_self _ hrt.1).trans ht.2⟩
  by_contra hn
  exact hr (hN (fun hp => hn (hp he').symm))

open MathFinLib.ItoIntegralL2 (measurableEmbedding_nnrealCoe measurePreserving_sub_left_timeMeasure)
lemma time_real (t : ℝ≥0) :
    MeasurePreserving NNReal.toReal (timeMeasureT t) (volume.restrict (Ioc 0 (t:ℝ))) := by
  refine ⟨measurableEmbedding_nnrealCoe.measurable,?_⟩
  have he : Ioc (0:ℝ≥0) t = NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) := by
    ext s
    simp
  rw [timeMeasureT,he,← measurableEmbedding_nnrealCoe.restrict_map,timeMeasure,
    measurableEmbedding_nnrealCoe.map_comap,Measure.restrict_restrict measurableSet_Ioc]
  rw [inter_eq_self_of_subset_left]
  intro x hx
  exact ⟨x.toNNReal,Real.coe_toNNReal x hx.1.le⟩

def K (g : G) (s : ℝ≥0) := rep g s
lemma K_meas (g : G) : Measurable (K g) :=
  (rep_meas g).comp measurableEmbedding_nnrealCoe.measurable

lemma k_sq (g : G) (ht : T ≤ horizon g) : MemLp (K g) 2 (timeMeasureT T) := by
  have hh : (T:ℝ) ≤ g.T := (NNReal.coe_le_coe.mpr ht).trans_eq (horizon_eq g)
  exact ((g.hK_memLp.ae_eq (rep_eq g)).mono_measure
    (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right hh)))).comp_measurePreserving (time_real T)

def lagK (g : G) (t s : ℝ≥0) := K g (t-s)
lemma lag_meas (g : G) (t : ℝ≥0) : Measurable (lagK g t) :=
  (K_meas g).comp (measurable_const.sub measurable_id)
lemma lag_sq (g : G) (ht : T ≤ horizon g) : MemLp (lagK g T) 2 (timeMeasureT T) :=
  (k_sq g ht).comp_measurePreserving (measurePreserving_sub_left_timeMeasure T)

theorem lag_rep (g : G) (ht : T ≤ horizon g) :
    ∀ᵐ s ∂timeMeasureT T, lagK g T s = g.K ((T:ℝ)-s) := by
  have hh : (T:ℝ) ≤ g.T := (NNReal.coe_le_coe.mpr ht).trans_eq (horizon_eq g)
  have ha := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh)) (rep_eq g)
  filter_upwards [((time_real T).comp (measurePreserving_sub_left_timeMeasure T)).quasiMeasurePreserving.ae ha,
    ae_open T] with s h hs
  simpa only [Function.comp_apply,lagK,K,NNReal.coe_sub hs.2.le] using h.symm

end General
