import RoughLogSVContinuity.CompletelyMonotone.ExponentialMix
import RoughLogSVContinuity.Ito.MFEquation

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

export ClassicalSV (State Vol Proc coord Nice PEq priceNoise price price_unique price_solves
  price_representation Nonnegative q qmono slab left cell left_eq left_limit ae_open
  driftSum left_integrable drift_exact noiseSum noise_exact left_ok local_dct local_stop_dct)

/-- Quantitative behavior only at the origin, with a constant depending on the horizon. -/
def Growth (k : ℝ≥0 → ℝ) (H : ℝ) := ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ r : ℝ≥0, 0 < r →
  r ≤ T → k r ≤ (C:ℝ) * (r:ℝ) ^ (H-1/2)

/-- A sufficient class for solving (1). The ratio condition is log convexity. -/
structure Shape (k : ℝ≥0 → ℝ) (H : ℝ) : Prop where
  zero : k 0 = 0
  nonneg : ∀ r, 0 ≤ k r
  pos : ∀ {r}, 0 < r → 0 < k r
  cont : ∀ {r}, 0 < r → ContinuousAt k r
  anti : AntitoneOn k (Ioi 0)
  ratios : ∀ {u v y z : ℝ≥0}, u ≤ v → v < y → y ≤ z →
    k (z-v) / k (y-v) ≤ k (z-u) / k (y-u)
  growth : Growth k H

lemma Shape.ok {k : ℝ≥0 → ℝ} {H : ℝ} (a : Shape k H) (hh : 0 < H) (hH : H ≤ 1/2) :
    IsVolterraKernel k (2*H) := by
  have hm : Measurable k :=
    measurable_of_measurable_on_compl_singleton 0
      (show Continuous (fun x : ({0}ᶜ : Set ℝ≥0) => k x) from
        continuous_iff_continuousAt.mpr fun x =>
          (a.cont (pos_of_ne_zero x.prop)).comp continuous_subtype_val.continuousAt).measurable
  refine IsVolterraKernel.of_antitoneOn hm (fun r _ => a.nonneg r) a.anti (by positivity) ?_
  intro T
  obtain ⟨C,hc⟩ := a.growth T
  obtain ⟨D,hd⟩ := (isVolterraKernel_rpow hh hH).bound T
  refine ⟨C^2*D,fun h ht => ?_⟩
  have hb := (hd h ht).1
  have hm' : Measurable (fun r : ℝ≥0 => ‖(r:ℝ) ^ (H-1/2)‖ₑ ^ 2) := by fun_prop
  rw [ENNReal.coe_mul,ENNReal.coe_pow,mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl hb)
  rw [← lintegral_const_mul _ hm']
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [← mul_pow,Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (a.nonneg _),abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  exact pow_le_pow_left' ((ENNReal.ofReal_le_ofReal (hc _ hr.1 (hr.2.trans ht))).trans_eq
    (by rw [ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal])) _

structure Coeff where
  H : ℝ
  σ₀ : ℝ
  κ₁ : ℝ
  κ₂ : ℝ
  θ : ℝ
  β : ℝ
  ε : ℝ
  hH_pos : 0 < H
  hH_le : H ≤ 1/2
  hσ₀_pos : 0 < σ₀
  hκ₁_nonneg : 0 ≤ κ₁
  hκ₂_nonneg : 0 ≤ κ₂
  hθ_nonneg : 0 ≤ θ

  k : ℝ≥0 → ℝ
  shape : Shape k H

def kernel (p : Coeff) := p.k
def normC (_ : Coeff) : ℝ := 1
def drift (p : Coeff) (x : ℝ) := (p.κ₁ + p.κ₂*x)*(p.θ-x)
def amp (p : Coeff) (j : Fin 2) := if j = 0 then p.β else p.ε
def b (p : Coeff) (_ : ℝ≥0) (x : State) : State := fun _ => normC p * drift p (x ())
def a (p : Coeff) (_ : ℝ≥0) (x : State) : Unit → Fin 2 → ℝ :=
  fun _ j => normC p * (x () * amp p j)
def forcing (p : Coeff) : ℝ≥0 → Ω → State := fun _ _ _ => p.σ₀

abbrev VEq (p : Coeff) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff (kernel p) (b p)) (convCoeff (kernel p) (a p)) T (forcing p) X

theorem kernel_ok (p : Coeff) : IsVolterraKernel (kernel p) (2*p.H) :=
  p.shape.ok p.hH_pos p.hH_le

def clip (R : ℝ≥0) (x : ℝ) := max (-(R:ℝ)) (min (R:ℝ) x)
def bc (p : Coeff) (R : ℝ≥0) (_ : ℝ≥0) (x : State) : State :=
  fun _ => normC p * drift p (clip R (x ()))

abbrev CutEq (p : Coeff) (R : ℝ≥0) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff (kernel p) (bc p R)) (convCoeff (kernel p) (a p)) T (forcing p) X

lemma clip_le (R : ℝ≥0) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_nonpos.mpr R.coe_nonneg |>.trans R.coe_nonneg)
    (min_le_left _ _)⟩

lemma clip_eq (R : ℝ≥0) {x : ℝ} (hx : |x| ≤ R) : clip R x = x := by
  rw [clip, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

lemma clip_lip (R : ℝ≥0) (x y : ℝ) : |clip R x - clip R y| ≤ |x-y| := by
  have h : LipschitzWith 1 (clip R) :=
    (LipschitzWith.id.const_min (R:ℝ)).const_max (-(R:ℝ))
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    (lipschitzWith_iff_norm_sub_le.mp h x y)

lemma cut_agrees (p : Coeff) (R : ℝ≥0) (s : ℝ≥0) (x : State) (hx : ‖x‖ ≤ R) :
    bc p R s x = b p s x := by
  have h : |x ()| ≤ R := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x ()).trans hx
  funext i
  unfold b bc
  rw [clip_eq R h]

def bound (p : Coeff) (R : ℝ≥0) :=
  |p.κ₂*p.θ - p.κ₁| + |p.κ₂| * ((R:ℝ) + R)

lemma drift_diff (p : Coeff) (R : ℝ≥0) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |drift p x - drift p y| ≤ bound p R * |x-y| := by
  rw [show drift p x - drift p y =
    ((p.κ₂*p.θ-p.κ₁)-p.κ₂*(x+y))*(x-y) by unfold drift; ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hx hy)) (abs_nonneg _))

lemma clipped_lipschitz (p : Coeff) (R : ℝ≥0) : IsLipschitzCoeff (bc p R) (a p) := by
  let C := |normC p| * (bound p R + (|p.β| + |p.ε|))
  have hc : 0 ≤ C := by unfold C bound; positivity
  let L : ℝ≥0 := ⟨C + ‖bc p R 0 0‖ + ‖a p 0 0‖, by positivity⟩
  have hl : C ≤ (L:ℝ) := le_trans (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))
  intro T
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.measurable
    unfold Function.uncurry bc clip drift
    fun_prop
  · apply Continuous.measurable
    unfold Function.uncurry a
    fun_prop
  · intro t _
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖normC p * drift p (clip R (x ())) - normC p * drift p (clip R (y ()))‖ ≤ _
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have h1 : |x () - y ()| ≤ ‖x-y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x-y) ()
    have h2 : 0 ≤ bound p R := by unfold bound; positivity
    calc
      _ ≤ |normC p| * (bound p R * |clip R (x ()) - clip R (y ())|) :=
        mul_le_mul_of_nonneg_left (drift_diff p R (clip_le R _) (clip_le R _)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (add_nonneg (abs_nonneg p.β) (abs_nonneg p.ε))) (abs_nonneg _)).trans hl)
          ((clip_lip R _ _).trans h1) (abs_nonneg _) L.coe_nonneg
  · intro t _
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖normC p * (x () * amp p j) - normC p * (y () * amp p j)‖ ≤ _
    rw [Real.norm_eq_abs, ← mul_sub, ← sub_mul, mul_comm (x ()-y ()), ← mul_assoc,
      abs_mul, abs_mul]
    have h1 : |x () - y ()| ≤ ‖x-y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x-y) ()
    have h2 : 0 ≤ bound p R := by unfold bound; positivity
    have h3 : |amp p j| ≤ bound p R + (|p.β| + |p.ε|) := by
      unfold amp
      split <;> linarith [abs_nonneg p.β, abs_nonneg p.ε]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans hl) h1
      (abs_nonneg _) L.coe_nonneg
  · intro _ _
    exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro _ _
    exact le_add_of_nonneg_left (add_nonneg hc (norm_nonneg _))

theorem cut_exists (p : Coeff) (R : ℝ≥0) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) :
    ∃ X : Vol Ω, (∀ T, CutEq p R hB T X) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ q ∂μ ≤ M :=
  exists_isVolterraSolution_of_isLipschitzCoeff hB hw h0 (kernel_ok p)
    (clipped_lipschitz p R) (g := fun _ _ => p.σ₀) continuous_const

theorem cut_unique (p : Coeff) (R : ℝ≥0) {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {X Y : Vol Ω}
    (hx : CutEq p R hB T X) (hy : CutEq p R hB T Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω :=
  IsVolterraSolution.ae_forall_eq_of_lipschitzWith hw (kernel_ok p).measurable
    ((kernel_ok p).lintegral_sq_ne_top T)
    ((clipped_lipschitz p R).exists_lipschitzWith T) hx hy

end RegularSV
