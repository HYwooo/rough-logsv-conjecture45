import RoughLogSVContinuity.Ito.MFError
open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace ClassicalSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
open scoped BigOperators
namespace Euler
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {d : ℝ → ℝ}
  {X : Vol Ω} {n : ℕ} {t : ℝ≥0}

lemma square (x y : ℝ≥0∞) : (x+y)^2 ≤ 4*(x^2+y^2) := by
  rcases le_total x y with h|h
  · calc
      _ ≤ (y+y)^2 := pow_le_pow_left' (add_le_add h le_rfl) _
      _ = 4*y^2 := by ring
      _ ≤ _ := mul_le_mul' le_rfl le_add_self
  · calc
      _ ≤ (x+x)^2 := pow_le_pow_left' (add_le_add le_rfl h) _
      _ = 4*x^2 := by ring
      _ ≤ _ := mul_le_mul' le_rfl le_self_add

lemma one_channel {u v x y : ℝ} {K L U : ℝ≥0∞} (hv : ‖v‖ₑ ≤ K)
    (hx : ‖x‖ₑ ≤ U) (hd : ‖x-y‖ₑ ≤ L) :
    ‖u*x - v*y‖ₑ ≤ ‖u-v‖ₑ * U + K*L := by
  rw [show u*x - v*y = (u-v)*x + v*(x-y) by ring]
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_mul,eNorm_mul]
  exact add_le_add (mul_le_mul' le_rfl hx) (mul_le_mul' hv hd)

def size (p : Coeff) (d : ℝ → ℝ) (s : ℝ≥0) (x : State) :=
  ‖D d s x‖ₑ + ‖a p s x‖ₑ
def w (p : Coeff) (r : ℝ≥0) := ‖kernel p r‖ₑ ^ 2
def shift (p : Coeff) (h r : ℝ≥0) := ‖kernel p (r+h)-kernel p r‖ₑ ^ 2

lemma ratio (p : Coeff) {s r : ℝ≥0} (hs : 0 < s) (h : s ≤ r) :
    kernel p r ≤ kernel p s := Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr hs)
      (NNReal.coe_le_coe.mpr h) (sub_nonpos.mpr p.hH_le)
lemma kpos (p : Coeff) (r : ℝ≥0) : 0 ≤ kernel p r :=
  Real.rpow_nonneg (NNReal.coe_nonneg _) _

omit mΩ in
lemma error_sq {s : ℝ≥0} (hs : s ∈ Ioo 0 t) {i : ℕ} (hi : i < n+1)
    (hc : s ∈ Ioc (q T n i) (q T n (i+1))) {L : ℝ≥0}
    (hl : LipschitzWith L (D d s) ∧ LipschitzWith L (a p s)) (hT : 0 < T)
    (ω : Ω) :
    err p d X (nodes p d B T n) T t n s ω ^ 2 ≤
      36 * (shift p (mesh T n) (t-s) * size p d s (X s ω) ^ 2 +
        (w p (t-s) * L^2 * 4) *
          (‖X s ω - X (q T n i) ω‖ₑ^2 +
           ‖coord X (q T n i) ω - approx p d B T n i ω‖ₑ^2)) := by
  let u := kernel p (t-s)
  let v := kernel p (t-q T n i)
  let Y : State := fun _ => approx p d B T n i ω
  let E := ‖X s ω - X (q T n i) ω‖ₑ
  let F := ‖coord X (q T n i) ω - approx p d B T n i ω‖ₑ
  have h0 := tsub_pos_of_lt hs.2
  have h1 := ratio p h0 (tsub_le_tsub_left hc.1.le t)
  have hv : ‖v‖ₑ ≤ ‖u‖ₑ := by
    rw [eNorm_le_iff_norm_le,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (kpos _ _),
      abs_of_nonneg (kpos _ _)]
    exact h1
  have h2 : t - q T n i ≤ t-s+mesh T n := by
    have h := (tsub_le_tsub_right hc.2 (q T n i)).trans_eq (q_sub T n i)
    rw [← tsub_add_tsub_cancel hs.2.le hc.1.le]
    exact add_le_add le_rfl h
  have h3 : ‖u-v‖ₑ^2 ≤ shift p (mesh T n) (t-s) := by
    apply pow_le_pow_left'
    rw [eNorm_le_iff_norm_le,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr
      (ratio p h0 (le_self_add)))]
    linarith [ratio p (h0.trans_le (tsub_le_tsub_left hc.1.le t)) h2]
  have h4 : ‖X s ω - Y‖ₑ ≤ E + F := by
    rw [← sub_add_sub_cancel (X s ω) (X (q T n i) ω) Y]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl (pi_eBound fun _ => le_rfl))
  let U := size p d s (X s ω)
  let R := ‖u-v‖ₑ * U + ‖u‖ₑ * (L * (E+F))
  have hd : ‖dErr p d X (nodes p d B T n) T t n s ω‖ₑ ≤ R := by
    rw [dErr,left_eq hi hc,weight,weight,coeff,coeff,nodes_at hT hi]
    exact one_channel hv ((eNorm_le_iff_norm_le.2 (norm_le_pi_norm (D d s (X s ω)) ())).trans
      le_self_add) ((eNorm_le_iff_norm_le.2 (norm_le_pi_norm (D d s (X s ω)-D d s Y) ())).trans
        ((enorm_sub_le_of_lipschitzWith hl.1 _ _).trans (mul_le_mul' le_rfl h4)))
  have ha (j : Fin 2) : ‖fErr p X (nodes p d B T n) T t n j s ω‖ₑ ≤ R := by
    rw [fErr,left_eq hi hc,weight,weight,da,da,coord,nodes_at hT hi]
    have hpi (z : Unit → Fin 2 → ℝ) : ‖z () j‖ₑ ≤ ‖z‖ₑ :=
      eNorm_le_iff_norm_le.2 ((norm_le_pi_norm (z ()) j).trans (norm_le_pi_norm z ()))
    exact one_channel hv ((hpi (a p s (X s ω))).trans le_add_self)
      ((hpi (a p s (X s ω)-a p s Y)).trans
        ((enorm_sub_le_of_lipschitzWith hl.2 _ _).trans (mul_le_mul' le_rfl h4)))
  calc
    _ ≤ (R+R+R)^2 := pow_le_pow_left' (add_le_add (add_le_add hd (ha 0)) (ha 1)) _
    _ = 9 * R^2 := by ring
    _ ≤ 9 * (4 * ((‖u-v‖ₑ * U)^2 + (‖u‖ₑ * (L * (E+F)))^2)) :=
      mul_le_mul' le_rfl (square _ _)
    _ = 36 * (‖u-v‖ₑ^2 * U^2 + (w p (t-s) * (L:ℝ≥0∞)^2) * (E+F)^2) := by
      unfold w u; ring
    _ ≤ _ := by
      rw [mul_assoc (w _ _ * _) 4]
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' h3 le_rfl)
        (mul_le_mul' le_rfl (square _ _)))

def rate (p : Coeff) (T : ℝ≥0) (n : ℕ) := (mesh T n : ℝ≥0∞) ^ (2*p.H)
omit [IsProbabilityMeasure μ] in
lemma error_mean (hx : StronglyAdapted ℱ X)
    {s : ℝ≥0} (hs : s ∈ Ioo 0 t) {i : ℕ} (hi : i < n+1)
    (hc : s ∈ Ioc (q T n i) (q T n (i+1))) {L : ℝ≥0}
    (hl : LipschitzWith L (D d s) ∧ LipschitzWith L (a p s)) (hT : 0 < T)
    {M : ℝ≥0∞} (hm : ∫⁻ ω, size p d s (X s ω) ^ 2 ∂μ ≤ M)
    (hi' : ∫⁻ ω, ‖X s ω - X (q T n i) ω‖ₑ ^ 2 ∂μ ≤
      M * ((s - q T n i : ℝ≥0) : ℝ≥0∞) ^ (2*p.H)) :
    (∫⁻ ω, err p d X (nodes p d B T n) T t n s ω ^ 2 ∂μ) ≤
      36 * (shift p (mesh T n) (t-s) * M + (w p (t-s) * L^2 * 4) *
        (M * rate p T n + loss μ p d X B T n i)) := by
  have hX (r : ℝ≥0) : Measurable (X r) := (hx r).measurable.mono (ℱ.le _) le_rfl
  have h1 : Measurable fun ω => size p d s (X s ω) ^ 2 := by
    have hh := (hl.1.continuous.measurable.comp (hX s)).eNorm
    exact (hh.add (hl.2.continuous.measurable.comp (hX s)).eNorm).pow_const 2
  have h2 : Measurable fun ω => ‖X s ω - X (q T n i) ω‖ₑ ^ 2 := ((hX s).sub (hX (q T n i))).eNorm.pow_const (2:ℕ)
  refine (lintegral_mono (error_sq (X := X) (B := B) hs hi hc hl hT)).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left (f := fun ω => shift p (mesh T n) (t-s) * size p d s (X s ω)^2) (measurable_const.mul h1),
    lintegral_const_mul _ h1,lintegral_const_mul' _ _ (by unfold w; finiteness),
    lintegral_add_left h2]
  have h3 : s - q T n i ≤ mesh T n :=
    (tsub_le_tsub_right hc.2 (q T n i)).trans_eq (q_sub T n i)
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hm) (mul_le_mul' le_rfl
    (add_le_add (hi'.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (ENNReal.coe_le_coe.mpr h3) (kernel_ok p).pos.le))) le_rfl)))

lemma w_meas (p : Coeff) : Measurable (w p) := (kernel_ok p).measurable.eNorm.pow_const 2
lemma sh_meas (p : Coeff) (h : ℝ≥0) : Measurable (shift p h) :=
  (((kernel_ok p).measurable.comp (measurable_id.add measurable_const)).sub
    (kernel_ok p).measurable).eNorm.pow_const 2
lemma flipped (t : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Ioc 0 t, f (t-s) ∂timeMeasure) = ∫⁻ s in Ioc 0 t, f s ∂timeMeasure :=
  (measurePreserving_sub_left_timeMeasure t).lintegral_comp hf
end Euler
end ClassicalSV
