import RoughLogSVContinuity.Fractional.Stopped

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

/-- Exact stopping rule in the paper. -/
def tau (T : ℝ≥0) (v : Proc Ω) (n : ℕ) : Ω → ℝ≥0 := exitCap T v (Iio (n:ℝ))

lemma stop (hv : Nice ℱ v) (T : ℝ≥0) (n : ℕ) : IsStop ℱ (tau T v n) :=
  isStop_exitCap isOpen_Iio hv.ad hv.cont

omit mΩ in
/-- Refutation of the quantifier in the submitted manuscript p. 4, after (9). -/
theorem bad_level (v : Proc Ω) (ω : Ω) (T : ℝ≥0) {n : ℕ} (h : (n:ℝ) < v 0 ω) :
    tau T v n ω = 0 ∧ ¬ (∀ s ∈ Icc 0 (tau T v n ω), v s ω ≤ n) := by
  have he : tau T v n ω = 0 := by
    by_contra hn
    exact h.not_ge (le_of_lt (mem_of_lt_exitCap (X := v) (V := Iio (n:ℝ))
      (T := T) (ω := ω) (pos_iff_ne_zero.mpr hn)))
  exact ⟨he,fun hall => h.not_ge (hall 0 ⟨le_rfl,zero_le⟩)⟩

omit mΩ in
theorem level_ok {T : ℝ≥0} {v : Proc Ω} {ω : Ω} {n : ℕ}
    (hc : Continuous fun s => v s ω) (h : v 0 ω ≤ n) :
    ∀ s ≤ tau T v n ω, v s ω ≤ n :=
  fun _ hs => mem_of_le_exitCap hc isClosed_Iic Iio_subset_Iic_self h hs

omit mΩ in
lemma exhaust (T : ℝ≥0) (v : Proc Ω) (ω : Ω) (hc : Continuous fun s => v s ω) :
    ∀ᶠ n in atTop, tau T v n ω = T := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [eventually_gt_atTop ⌈C⌉₊] with n hn
  exact le_antisymm (exitCap_le _ _ _) (le_exitCap isOpen_Iio hc le_rfl fun s hs =>
    lt_of_le_of_lt ((le_abs_self _).trans (by simpa using hC s ⟨zero_le,hs⟩))
      (lt_of_le_of_lt (Nat.le_ceil C) (Nat.cast_lt.mpr hn)))

def Safe (p : ModelParams) (μ : Measure Ω) (v : Proc Ω) :=
  ∀ᵐ ω ∂μ, v 0 ω = p.σ₀ ∧ ∀ s ≤ endT p, 0 ≤ v s ω

omit [IsProbabilityMeasure μ] in
lemma bound (p : ModelParams) (hv : Nice ℱ v) (hs : Safe p μ v) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ s, 0 < s → s ≤ tau (endT p) v n ω → ‖diff p v s ω‖ ≤ p.ϑ * (n:ℝ) := by
  filter_upwards [hs] with ω hω s hs₀ ht
  have hn : v s ω ≤ n := mem_of_pos_of_le_exitCap (hv.cont ω) isClosed_Iic Iio_subset_Iic_self hs₀ ht
  have hp := hω.2 s (ht.trans (exitCap_le _ _ _))
  rw [diff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p.ϑ_pos.le hp)]
  exact mul_le_mul_of_nonneg_left hn p.ϑ_pos.le

lemma joint (hv : Nice ℱ v) : Measurable (Function.uncurry v) :=
  measurable_uncurry_of_continuous_of_measurable hv.cont fun s =>
    ((hv.ad s).mono (ℱ.le s)).measurable

def D (p : ModelParams) (T : ℝ≥0) (v : Proc Ω) (r : ℝ) (ω : Ω) :=
  ∫ s, cutK p (lag T r) s * v s ω ∂timeMeasureT T

lemma D_meas (p : ModelParams) (T : ℝ≥0) (hv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (D p T v)) := by
  have hm : Measurable fun x : (ℝ × Ω) × ℝ≥0 =>
      cutK p (lag T x.1.1) x.2 * v x.2 x.1.2 :=
    ((cutK_meas p).comp ((measurable_const.sub
      (measurable_fst.fst.real_toNNReal)).prodMk measurable_snd)).mul
        (hv.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def Zproc (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hv : Nice ℱ v) : Proc Ω := fun t ω =>
    driftPath (rate p M v) t ω + localItoMod hW ((nd p hv).square (endT p)) t ω

open RoughLogSVAudit (RL)

def halted (b : Proc Ω) (τ : Ω → ℝ≥0) : Proc Ω :=
  fun s ω => (Iic (τ ω)).indicator (fun u => b u ω) s

lemma halted_meas (hb : Nice ℱ v) {τ : Ω → ℝ≥0} (hm : Measurable τ) :
    Measurable (Function.uncurry (halted v τ)) := by
  have hh : Function.uncurry (halted v τ) =
      {x : ℝ≥0 × Ω | x.1 ≤ τ x.2}.indicator (Function.uncurry v) := rfl
  rw [hh]
  exact (joint hb).indicator (measurableSet_le measurable_fst (hm.comp measurable_snd))

omit mΩ in
lemma halted_drift (b : Proc Ω) (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    (∫ s, halted b τ s ω ∂timeMeasureT T) = driftPath b (min T (τ ω)) ω := by
  have he : Iic (τ ω) ∩ Ioc 0 T = Ioc 0 (min T (τ ω)) := by
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    tauto
  rw [show (fun s => halted b τ s ω) = (Iic (τ ω)).indicator (fun s => b s ω) from rfl,
    integral_indicator measurableSet_Iic,timeMeasureT,Measure.restrict_restrict measurableSet_Iic,he]
  rfl

/-- Both terms in Z are stopped. For each fixed horizon T, X is a jointly
measurable version of the convolution indexed by the lag r. -/
theorem stopped_identity (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe p μ v)
    (ht : T ≤ endT p) (n : ℕ) :
    let τ := tau (endT p) v n
    ∃ X : ℝ × Ω → ℝ, Measurable X ∧
      (∀ᵐ r ∂resol p T, ∀ᵐ ω ∂μ, X (r,ω) = D p T (halted (rate p M v) τ) r ω +
        localItoMod hW (cut_ok p (nd p hv) (lag_le T r)) (min T (τ ω)) ω) ∧
      ∀ᵐ ω ∂μ, Integrable (fun r => X (r,ω)) (resol p T) ∧
        (∫ r, X (r,ω) ∂resol p T) = Zproc p M hW hv (min T (τ ω)) ω := by
  let _ := fin_res p ht
  let τ := tau (endT p) v n
  have hτ := stop hv (endT p) n
  have hm : Measurable τ := measurable_of_Iic fun s => ℱ.le s _ (hτ s)
  obtain ⟨I,hI⟩ := stopped_operator hW hw (nd p hv) hτ
    (mul_nonneg p.ϑ_pos.le (Nat.cast_nonneg _)) (bound p hv hs n) T
  obtain ⟨U,hU,hu,hi⟩ := exchange_ito p ht I
  let b := rate p M v
  have hb := nr p M hv
  let b' := halted b τ
  refine ⟨fun z => D p T b' z.1 z.2 + U z,(D_meas p T (halted_meas hb hm)).add hU,?_,?_⟩
  · filter_upwards [hu] with r hr
    have hl' := lag_le T r
    have h₁ := hI (piece p T r) _ (cutK_spec p hl').1.coeFn_toLp (cut_ok p (nd p hv) hl')
    filter_upwards [hr,h₁] with ω h₂ h₃
    exact congrArg (D p T b' r ω + ·) (h₂.trans h₃)
  have hu₁ : PathwiseSquareIntegrable ℱ T (fun s ω => 1 * diff p v s ω) := by
    simp only [one_mul]
    exact (nd p hv).square T
  have hstep := hI (unity T) _ (memLp_const (1:ℝ)).coeFn_toLp hu₁
  have hg := localItoMod_congr hW hw hu₁ (((nd p hv).square (endT p)).mono_horizon ht)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => (one_mul _).symm)
  have heq := localItoMod_eq_of_le_horizon hW hw
    (((nd p hv).square (endT p)).mono_horizon ht) ((nd p hv).square (endT p)) ht
  filter_upwards [hi,hstep,hg,heq] with ω hω h₁ h₂ h₃
  have hb' : MemLp (fun s => b' s ω) 2 (timeMeasureT T) :=
    ((hb.square T).memLp ω).indicator measurableSet_Iic.nullMeasurableSet
  have h₄ := exchange_drift p ht hb'
  change Integrable (fun r => D p T b' r ω) (resol p T) ∧
    (∫ r, D p T b' r ω ∂resol p T) = ∫ s, halted b τ s ω ∂timeMeasureT T at h₄
  refine ⟨h₄.1.add hω.1,?_⟩
  change (∫ r, D p T b' r ω + U (r,ω) ∂resol p T) = Zproc p M hW hv (min T (τ ω)) ω
  rw [integral_add h₄.1 hω.1,h₄.2,halted_drift,hω.2,h₁,
    ← h₂ _ (min_le_left T (τ ω)),h₃ _ (min_le_left T (τ ω))]
  rfl

lemma localized (p : ModelParams) {M : ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (hv : Nice ℱ v) (hs : Safe p μ v)
    (he : moved p M hW hv) (ht : T ≤ endT p) (n : ℕ) :
    ∀ᵐ ω ∂μ, tau (endT p) v n ω = endT p →
      Zproc p M hW hv T ω = ∫ r, (v (lag T r) ω - p.σ₀) ∂resol p T := by
  let _ := fin_res p ht
  let τ := tau (endT p) v n
  have hτ := stop hv (endT p) n
  have hm : Measurable τ := measurable_of_Iic fun s => ℱ.le s _ (hτ s)
  obtain ⟨U,hU,hu,hi⟩ := stopped_identity p M hW hw hv hs ht n
  have hrel : ∀ᵐ ω ∂μ, ∀ᵐ r ∂resol p T, τ ω = endT p →
      v (lag T r) ω - p.σ₀ = U (r,ω) := by
    have hl : Measurable (lag T) := measurable_const.sub measurable_id.real_toNNReal
    have hmeas : MeasurableSet {x : ℝ × Ω | τ x.2 = endT p →
        v (lag T x.1) x.2 - p.σ₀ = U (x.1,x.2)} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const).compl.union
        (measurableSet_eq_fun (((joint hv).comp ((hl.comp measurable_fst).prodMk
        measurable_snd)).sub measurable_const) hU)
    apply (Measure.ae_ae_comm hmeas).mp
    filter_upwards [hu] with r hr
    have hl' := lag_le T r
    filter_upwards [hr,cut_eq p (nd p hv) hl' hW hw,he _ (hl'.trans ht)]
      with ω h₂ h₄ h₅ hgood
    change tau (endT p) v n ω = _ at hgood
    have hb : D p T (halted (rate p M v) τ) r ω = D p T (rate p M v) r ω := by
      apply integral_congr_ae
      filter_upwards [ae_open T] with s h
      have hh : s ∈ Iic (τ ω) := mem_Iic.mpr (h.2.le.trans (ht.trans_eq hgood.symm))
      simp only [halted,indicator_of_mem hh]
    rw [h₂,hgood,min_eq_left ht,h₄,hb,D,drift_eq p hl']
    exact h₅
  filter_upwards [hrel,hi] with ω hr hω hx
  rw [integral_congr_ae (hr.mono fun _ h => h hx),hω.2,hx,min_eq_left ht]

end Paper
