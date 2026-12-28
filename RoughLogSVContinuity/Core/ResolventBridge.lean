import RoughLogSVContinuity.Core.ProbabilityBridge
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Deterministic exchange of integrals in (31), including the possible
atom of L at zero. The two stochastic equalities (10) and (12)
are still inputs, not facts derived from an Itô integral library.
-/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RoughLogSVAudit
open RoughLogSVConjecture45

def weight (T : ℝ) (L : Measure ℝ) (s : ℝ) : ℝ :=
  2 * ∫ r in Icc 0 (T-s), (T-s-r) ∂L

def convolution (L : Measure ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r in Icc 0 u, f (u-r) ∂L

/-- Restrict L before invoking Fubini. It need not be finite outside [0,T]. -/
private theorem swap_box {T : ℝ} {L : Measure ℝ} (hL : L (Icc 0 T) ≠ ⊤)
    (F : ℝ → ℝ → ℝ) (hc : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc 0 T)) :
    (∫ u in Icc 0 T, ∫ r in Icc 0 T, F u r ∂L) =
      ∫ r in Icc 0 T, (∫ u in Icc 0 T, F u r) ∂L := by
  let ν := L.restrict (Icc 0 T)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hL
  have hi : Integrable (uncurry F) ((volume.restrict (Icc 0 T)).prod ν) := by
    have hk := (hc.integrableOn_compact (μ := volume.prod ν)
      (isCompact_Icc.prod isCompact_Icc)).integrable
    rw [← Measure.prod_restrict] at hk
    have he : ν.restrict (Icc 0 T) = ν := by
      unfold ν
      rw [Measure.restrict_restrict measurableSet_Icc, inter_self]
    rwa [he] at hk
  exact integral_integral_swap hi

private theorem slice_shift {T r : ℝ} (hr : r ∈ Icc 0 T) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∫ u in Icc 0 T, (T-u)*f (max (u-r) 0)) =
      ∫ s in Icc 0 T, max (T-s-r) 0 * f s := by
  have h₁ : (∫ u in Icc 0 T, (T-u)*f (max (u-r) 0)) =
      ∫ u in Icc r T, (T-u)*f (max (u-r) 0) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_left hr.1) ?_
    rintro u ⟨hu, hnu⟩
    have h : u < r := lt_of_not_ge (fun h => hnu ⟨h, hu.2⟩)
    simp [max_eq_right (sub_nonpos.mpr h.le), hf]
  have h₂ : (∫ s in Icc 0 T, max (T-s-r) 0 * f s) =
      ∫ s in Icc 0 (T-r), max (T-s-r) 0 * f s := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_right (sub_le_self _ hr.1)) ?_
    rintro s ⟨hs, hns⟩
    have h : T-r < s := lt_of_not_ge (fun h => hns ⟨hs.1,h⟩)
    rw [max_eq_right (by linarith : T-s-r ≤ 0), zero_mul]
  rw [h₁, h₂, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr.2, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2)]
  have ht := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ => max (T-s-r) 0 * f s) r (a := r) (b := T)
  rw [sub_self] at ht
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hr.2] at hu
  dsimp
  rw [max_eq_left (sub_nonneg.mpr hu.1), max_eq_left (by linarith [hu.2] : 0 ≤ T-(u-r)-r)]
  ring

/-- Eq. (31). No atomlessness of L, nor integrability of f outside [0,T]. -/
theorem exchange {T : ℝ} (hT : 0 < T) {L : Measure ℝ} (hL : L (Icc 0 T) ≠ ⊤)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) (hf : f 0 = 0) :
    2 * (∫ u in (0 : ℝ)..T, (T-u) * convolution L f u) =
      ∫ s in (0 : ℝ)..T, weight T L s * f s := by
  let F := fun u r : ℝ => (T-u) * f (max (u-r) 0)
  let G := fun s r : ℝ => max (T-s-r) 0 * f s
  have hfbox : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc 0 T) := by
    have hm : MapsTo (fun z : ℝ × ℝ => max (z.1-z.2) 0)
        (Icc 0 T ×ˢ Icc 0 T) (Icc 0 T) := by
      intro z hz
      exact ⟨le_max_right _ _, max_le ((sub_le_self _ hz.2.1).trans hz.1.2) hT.le⟩
    exact (continuousOn_const.sub continuousOn_fst).mul (hc.comp (by fun_prop) hm)
  have hgbox : ContinuousOn (uncurry G) (Icc 0 T ×ˢ Icc 0 T) := by
    have hm : MapsTo Prod.fst (Icc 0 T ×ˢ Icc 0 T) (Icc (0 : ℝ) T) := fun _ hz => hz.1
    exact ContinuousOn.mul (f := fun z : ℝ × ℝ => max (T-z.1-z.2) 0)
      (by fun_prop) (hc.comp continuousOn_fst hm)
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = 2 * (∫ u in Icc 0 T, ∫ r in Icc 0 T, F u r ∂L) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      dsimp only [convolution]
      rw [← integral_const_mul]
      symm
      trans ∫ r in Icc 0 u, F u r ∂L
      · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
          (Icc_subset_Icc_right hu.2) ?_
        rintro r ⟨hr, hnr⟩
        have h : u < r := lt_of_not_ge (fun h => hnr ⟨hr.1,h⟩)
        simp [F, max_eq_right (sub_nonpos.mpr h.le), hf]
      · apply setIntegral_congr_fun measurableSet_Icc
        intro r hr
        simp [F, max_eq_left (sub_nonneg.mpr hr.2)]
    _ = 2 * (∫ s in Icc 0 T, ∫ r in Icc 0 T, G s r ∂L) := by
      rw [swap_box hL F hfbox, swap_box hL G hgbox]
      congr 1
      exact setIntegral_congr_fun measurableSet_Icc (fun _ hr => slice_shift hr f hf)
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      dsimp only [weight]
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      trans ∫ r in Icc 0 (T-s), G s r ∂L
      · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
          (Icc_subset_Icc_right (sub_le_self _ hs.1)) ?_
        rintro r ⟨hr, hnr⟩
        have h : T-s < r := lt_of_not_ge (fun h => hnr ⟨hr.1,h⟩)
        simp [G, max_eq_right (sub_nonpos.mpr h.le)]
      · apply setIntegral_congr_fun measurableSet_Icc
        intro r hr
        simp [G, max_eq_left (sub_nonneg.mpr hr.2)]

/-- The measure in (9), restricted later to nonnegative times only. -/
def density (p : ModelParams) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r^(-p.α) / Real.Gamma (1-p.α))

def RL (p : ModelParams) : Measure ℝ :=
  if p.α < 1 then volume.withDensity (density p) else Measure.dirac 0

theorem RL_finite (p : ModelParams) : RL p (Icc 0 p.T) ≠ ⊤ := by
  unfold RL
  split_ifs with ha
  · have hi : IntegrableOn (fun r : ℝ => r^(-p.α)) (Icc 0 p.T) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le p.hT_pos.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [withDensity_apply _ measurableSet_Icc]
    exact (hi.integrable.div_const (Real.Gamma (1-p.α))).lintegral_lt_top.ne
  · exact measure_ne_top _ _

theorem RL_integral (p : ModelParams) (ha : p.α < 1) {d : ℝ} (hd : 0 ≤ d)
    (g : ℝ → ℝ) :
    (∫ r in Icc 0 d, g r ∂RL p) =
      ∫ r in (0 : ℝ)..d, g r * r ^ (-p.α) / Real.Gamma (1-p.α) := by
  have hf : Measurable (density p) := by
    unfold density
    exact ((measurable_id.pow_const (-p.α)).div_const _).ennreal_ofReal
  have ht : ∀ᵐ r ∂volume.restrict (Icc 0 d), density p r < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [RL, ite_eq_left ha, setIntegral_withDensity_eq_setIntegral_toReal_smul hf ht g measurableSet_Icc,
    intervalIntegral.integral_of_le hd, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have hp : 0 ≤ r^(-p.α) / Real.Gamma (1-p.α) :=
    div_nonneg (Real.rpow_nonneg hr.1 _) (Real.Gamma_pos_of_pos (sub_pos.mpr ha)).le
  dsimp only [density]
  rw [ENNReal.toReal_ofReal hp, smul_eq_mul]
  ring

theorem RL_weight (p : ModelParams) {s : ℝ} (hs : s ≤ p.T) :
    weight p.T (RL p) s = p.W₂ s := by
  unfold weight ModelParams.W₂
  split_ifs with ha
  · rw [RL_integral p ha (sub_nonneg.mpr hs)]
    have h := intervalIntegral.integral_comp_sub_right
      (fun r : ℝ => (p.T-s-r) * r^(-p.α) / Real.Gamma (1-p.α)) s (a := s) (b := p.T)
    rw [sub_self] at h
    simp only [sub_sub_sub_cancel_right] at h
    rw [h]
  · rw [RL, ite_eq_right ha, setIntegral_dirac, ite_eq_left (show (0:ℝ) ∈ Icc 0 (p.T-s) from
      ⟨le_rfl,sub_nonneg.mpr hs⟩), sub_zero]

/-- The existence field hKL_pos in the upstream general theorem follows
    from the paper's almost everywhere resolvent condition. -/
theorem early_witness {K : ℝ → ℝ} {L : Measure ℝ} {T : ℝ} (hT : 0 < T)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ r in Icc 0 t, K (t-r) ∂L) = 1) :
    ∃ t ∈ Ioo 0 (T/2), (∫ r in Icc 0 t, K (t-r) ∂L) = 1 := by
  have hs : Ioo 0 (T/2) ⊆ Ioc 0 T :=
    fun _ ht => ⟨ht.1, by linarith [ht.2]⟩
  have hn : (ae (volume.restrict (Ioo 0 (T/2)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hs h)).exists

/-- Pathwise input. Z is the semimartingale of (8), m the terminal
    martingale term of (11). These are equations, not a definition of Itô integration. -/
def Inverted (T s₀ c₀ A q : ℝ) (L : Measure ℝ) (x : ℝ → ℝ) (m : ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ (∀ u ∈ Icc 0 T, 0 ≤ x u) ∧ x 0 = s₀ ∧
    ∃ Z : ℝ → ℝ,
      (∀ᵐ u ∂volume.restrict (Icc 0 T), Z u = convolution L (fun s => x s - s₀) u) ∧
      (∫ u in (0 : ℝ)..T, (T-u)^2 * (c₀ + A*x u + q*(x u)^2)) + m =
        2 * ∫ u in (0 : ℝ)..T, (T-u)*Z u

theorem Inverted.tested {T s₀ c₀ A q m : ℝ} {L : Measure ℝ} {W x : ℝ → ℝ}
    (h : Inverted T s₀ c₀ A q L x m) (hT : 0 < T) (hL : L (Icc 0 T) ≠ ⊤)
    (hw : ∀ s ∈ Icc 0 T, weight T L s = W s) : Tested T s₀ c₀ A q W x m := by
  obtain ⟨hc, hn, h0, Z, hz, hi⟩ := h
  refine ⟨hc, hn, ?_⟩
  rw [hi]
  have he : (∫ u in (0 : ℝ)..T, (T-u)*Z u) =
      ∫ u in (0 : ℝ)..T, (T-u)*convolution L (fun s => x s-s₀) u := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT.le]
    exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hz).mono
      (fun u hu => congrArg (fun y => (T-u)*y) hu)
  rw [he, exchange hT hL (f := fun s => x s - s₀) (hc.sub continuousOn_const) (by simp [h0])]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hT.le] at hu
  dsimp only
  rw [hw u hu]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Remaining stochastic inputs in the shifted probability space:
    (10), (12) and the stopped exponential estimates before (15). -/
def InvertedTilt (T s₀ c₀ A q l v : ℝ) (L : Measure ℝ) (σ : Ω → ℝ → ℝ) : Prop :=
  ∃ (ν : Measure Ω) (m : Ω → ℝ), IsProbabilityMeasure ν ∧
    (∀ᵐ ω ∂ν, Inverted T s₀ c₀ A q L (σ ω) (m ω)) ∧
    Stopped ν (DD T l v σ m) 1

theorem InvertedTilt.toTilt {T s₀ c₀ A q l v : ℝ} {L : Measure ℝ} {W : ℝ → ℝ}
    {σ : Ω → ℝ → ℝ} (h : InvertedTilt T s₀ c₀ A q l v L σ)
    (hT : 0 < T) (hL : L (Icc 0 T) ≠ ⊤)
    (hw : ∀ s ∈ Icc 0 T, weight T L s = W s) : Tilt T s₀ c₀ A q l v W σ := by
  obtain ⟨ν, m, hν, hi, hd⟩ := h
  exact ⟨ν, m, hν, hi.mono (fun _ hω => hω.tested hT hL hw), hd⟩

theorem fractional_from_inversion (p : ModelParams) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (S : Ω → ℝ) (S₀ : ℝ) (h₀ : 0 < S₀) (σ : Ω → ℝ → ℝ)
    (price : Stopped Q S S₀)
    (shift : (∫ ω, S ω ∂Q) = S₀ → ∀ M : ℝ, 0 < p.A_M M →
      InvertedTilt p.T p.σ₀ p.c₀ (p.A_M M) p.q p.lam p.ϑ (RL p) σ) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ :=
  fractional_expectation p Q S S₀ h₀ σ price fun he M hM =>
    (shift he M hM).toTilt p.hT_pos (RL_finite p) (fun _ hs => RL_weight p hs.2)

theorem general_from_inversion (g : GeneralKernelParams) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (S : Ω → ℝ) (S₀ : ℝ) (h₀ : 0 < S₀) (σ : Ω → ℝ → ℝ)
    (price : Stopped Q S S₀)
    (shift : (∫ ω, S ω ∂Q) = S₀ → ∀ M : ℝ, 0 < g.A_M M →
      InvertedTilt g.T g.σ₀ g.c₀ (g.A_M M) g.q g.lam g.ϑ g.L σ) :
    Integrable S Q ∧ (∫ ω, S ω ∂Q) < S₀ :=
  general_expectation g Q S S₀ h₀ σ price fun he M hM =>
    (shift he M hM).toTilt g.hT_pos g.hL_fin (fun _ _ => rfl)

end RoughLogSVAudit
