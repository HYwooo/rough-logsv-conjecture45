import RoughLogSVContinuity.Resolvent.GeneralStopped
import RoughLogSVContinuity.Resolvent.GeneralEquation
import RoughLogSVContinuity.Fractional.Versions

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

variable {u : ℝ≥0} {f : Proc Ω}
lemma cut_all (p : G) (hf : Nice ℱ f) (ht : T ≤ horizon p) (hu : u ≤ T)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂μ, ∀ a ≤ T, localItoMod hW (gen_cut_ok p hf ht hu) a ω =
      localItoMod hW (sq_times (lag_meas p u) (lag_sq p (hu.trans ht)) hf) (min u a) ω := by
  have h := gen_cut_ok p hf ht hu
  have ha := localItoMod_stop hW hw h h (isStop_const u) (by
    filter_upwards with ω
    filter_upwards [ae_open T] with s hs
    by_cases hs' : s ≤ u <;> simp [stopFactor_apply,hs',gen_cutK,hs.1])
  have he := localItoMod_eq_of_le_horizon hW hw (h.mono_horizon hu) h hu
  have hg := localItoMod_congr hW hw (h.mono_horizon hu)
    (sq_times (lag_meas p u) (lag_sq p (hu.trans ht)) hf) (by
    filter_upwards with ω
    filter_upwards [ae_open u] with s hs
    simp only [gen_cutK,indicator_of_mem (show s ∈ Ioc 0 u from ⟨hs.1,hs.2.le⟩),times,lagK])
  filter_upwards [ha,he,hg] with ω h₁ h₂ h₃ a hₐ
  rw [h₁ a hₐ,min_comm a,← h₂ _ (min_le_left u a),h₃ _ (min_le_left u a)]

def limited (T : ℝ≥0) (x : ℝ) := min x.toNNReal T

lemma limited_meas (T : ℝ≥0) : Measurable (limited T) :=
  measurable_id.real_toNNReal.min measurable_const

def Dtime (g : G) (b : Proc Ω) (x : ℝ) (ω : Ω) :=
  ∫ s, gen_cutK g (limited (horizon g) x) s * b s ω ∂timeMeasureT (horizon g)

lemma Dtime_meas (g : G) (hb : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (Dtime g f)) := by
  have hm : Measurable fun z : (ℝ × Ω) × ℝ≥0 =>
      gen_cutK g (limited (horizon g) z.1.1) z.2 * f z.2 z.1.2 :=
    ((cutK_meas g).comp (((limited_meas _).comp measurable_fst.fst).prodMk measurable_snd)).mul
      (hb.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The pointwise version requirement for the stopped convolution. -/
def IsStoppedVersion (g : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hv : Nice ℱ v) (n : ℕ) (X : ℝ × Ω → ℝ) : Prop :=
  Measurable X ∧
  ∀ u, ∀ hu : u ≤ horizon g, ∀ᵐ ω ∂μ,
    X ((u:ℝ),ω) = (∫ s, lagK g u s * halted (rate (par g) M v) (tau (horizon g) v n) s ω
                      ∂timeMeasureT u) +
      localItoMod hW (sq_times (lag_meas g u) (lag_sq g hu) (nd (par g) hv))
        (min u (tau (horizon g) v n ω)) ω

open StochasticFubini in
theorem joint_stopped (g : G) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par g) μ v)
    (n : ℕ) : ∃ X, IsStoppedVersion g M hW hv n X := by
  let t := horizon g
  let τ := tau t v n
  have hτ := stop hv t n
  have hm : Measurable τ := measurable_of_Iic fun s => ℱ.le s _ (hτ s)
  obtain ⟨I,hI⟩ := stopped_operator hW hw (nd (par g) hv) hτ
    (mul_nonneg g.ϑ_pos.le (Nat.cast_nonneg _)) (bound (par g) hv hs n) t
  let k := fun x => gen_cutK g (limited t x)
  have hk : Measurable (Function.uncurry k) :=
    (cutK_meas g).comp (((limited_meas t).comp measurable_fst).prodMk measurable_snd)
  have hsq (x : ℝ) : MemLp (k x) 2 (timeMeasureT t) :=
    (cutK_spec g le_rfl (min_le_right _ _)).1
  have hstrong : StronglyMeasurable (fun x => (hsq x).toLp (k x)) := by
    let : MeasurableSpace (Lp ℝ 2 (timeMeasureT t)) := borel _
    have : BorelSpace (Lp ℝ 2 (timeMeasureT t)) := ⟨rfl⟩
    have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    exact (measurable_toLp_kernel hk hsq).stronglyMeasurable
  obtain ⟨U,hU,hu⟩ := Lp.exists_jointVersion (I.continuous.comp_stronglyMeasurable hstrong)
  let b := halted (rate (par g) M v) τ
  refine ⟨fun z => Dtime g b z.1 z.2 + U z,
    (Dtime_meas g (halted_meas (nr (par g) M hv) hm)).add hU.measurable,?_⟩
  intro u hle
  have hlim : limited t (u:ℝ) = u := by simp [limited,t,min_eq_left hle]
  have he : ⇑((hsq (u:ℝ)).toLp _) =ᵐ[timeMeasureT t] gen_cutK g u := by
    have hh : k (u:ℝ) = gen_cutK g u := by unfold k; rw [hlim]
    exact (hsq (u:ℝ)).coeFn_toLp.trans (EventuallyEq.of_eq hh)
  have hi := hI _ _ he (gen_cut_ok g (nd (par g) hv) le_rfl hle)
  filter_upwards [hu u,hi,cut_all g (nd (par g) hv) le_rfl hle hW hw] with ω h₁ h₂ h₃
  have hd : Dtime g b u ω = ∫ s, lagK g u s * b s ω ∂timeMeasureT u := by
    unfold Dtime
    rw [show limited (horizon g) (u:ℝ) = u from hlim,gen_drift_eq g hle]
  change Dtime g b u ω + U (u,ω) = _
  rw [hd,h₁,h₂,h₃ _ (min_le_left _ _),← min_assoc,min_eq_left hle]

variable {g : G} {M : ℝ} {n : ℕ} {X : ℝ × Ω → ℝ}

/-- Compare the common jointly measurable version with each fixed-time
Fubini identity, even when L charges exceptional Lebesgue-null sets. -/
theorem convolution_stopped (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe (par g) μ v)
    (hx : IsStoppedVersion g M hW hv n X) (ht : T ≤ horizon g) :
    ∀ᵐ ω ∂μ, Zproc (par g) M hW hv (min T (tau (horizon g) v n ω)) ω =
      ∫ r, X ((T:ℝ)-r,ω) ∂gen_resol g T := by
  let _ := gen_fin_res g ht
  let τ := tau (horizon g) v n
  obtain ⟨U,hU,hu,hi⟩ := gen_stopped_identity g M hW hw hv hs ht n
  have hh : ∀ᵐ ω ∂μ, ∀ᵐ r ∂gen_resol g T, U (r,ω) = X ((T:ℝ)-r,ω) := by
    have hset : MeasurableSet {z : ℝ × Ω | U (z.1,z.2) = X ((T:ℝ)-z.1,z.2)} :=
      measurableSet_eq_fun hU (hx.1.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
    apply (Measure.ae_ae_comm hset).mp
    filter_upwards [hu,ae_restrict_mem (μ := g.L) (s := Icc 0 (T:ℝ)) measurableSet_Icc]
      with r hr hrt
    have hl := lag_le T r
    filter_upwards [hr,hx.2 _ (hl.trans ht),cut_all g (nd (par g) hv) ht hl hW hw]
      with ω h₁ h₂ h₃
    rw [lag_real T r hrt] at h₂
    rw [h₁,h₂,gen_D,gen_drift_eq g hl,h₃ _ (min_le_left _ _),← min_assoc,min_eq_left hl]
  filter_upwards [hi,hh] with ω h₁ h₂ using h₁.2.symm.trans (integral_congr_ae h₂)

/-- Locality of the stochastic integral on the no-exit event. -/
theorem coincide_stopped (hW : IsFilteredPreBrownian W ℱ μ)
    (hv : Nice ℱ v) (he : afterTilt g M hW hv)
    (hx : IsStoppedVersion g M hW hv n X) (ht : T ≤ horizon g) :
    ∀ᵐ ω ∂μ, tau (horizon g) v n ω = horizon g → X (T,ω) = v T ω - g.σ₀ := by
  filter_upwards [hx.2 _ ht,he _ ht] with ω h₁ h₂ hτ
  rw [h₁,h₂,hτ,min_eq_left ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_open T] with s hs
  have hm : s ∈ Iic (tau (horizon g) v n ω) := mem_Iic.mpr (hs.2.le.trans (ht.trans_eq hτ.symm))
  simp only [halted,indicator_of_mem hm]

end General
