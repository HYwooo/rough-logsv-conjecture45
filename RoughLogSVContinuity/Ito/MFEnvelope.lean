import RoughLogSVContinuity.Ito.MFCompare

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

def cut (p : Coeff) (R : ℝ≥0) (x : ℝ) := normC p * drift p (clip R x)
def upper (p : Coeff) := normC p * ((p.κ₁+p.κ₂*p.θ)*p.θ)

lemma between (p : Coeff) (R : ℝ≥0) :
    Between (normC p * (p.κ₁+p.κ₂*R)) (upper p) (cut p R) := by
  intro x hx
  let u := clip R x
  have hn : 0 ≤ normC p := (inv_pos.mpr (Real.Gamma_pos_of_pos p.α_pos)).le
  have hu : 0 ≤ u := le_max_of_le_right (le_min R.coe_nonneg hx)
  have hur : u ≤ R := (abs_le.mp (clip_le R x)).2
  have hux : u ≤ x := max_le ((neg_nonpos.mpr R.coe_nonneg).trans hx) (min_le_right _ _)
  have hu' := add_nonneg p.hκ₁_nonneg (mul_nonneg p.hκ₂_nonneg hu)
  have hθ := p.hθ_nonneg
  change _ ≤ normC p * ((p.κ₁+p.κ₂*u)*(p.θ-u)) ∧
    normC p * ((p.κ₁+p.κ₂*u)*(p.θ-u)) ≤ _
  constructor
  · have hh := mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hur p.hκ₂_nonneg)
      : p.κ₁+p.κ₂*u ≤ p.κ₁+p.κ₂*R) hux hu
        (add_nonneg p.hκ₁_nonneg (mul_nonneg p.hκ₂_nonneg R.coe_nonneg))
    rw [show -(normC p*(p.κ₁+p.κ₂*R))*x = normC p * (-((p.κ₁+p.κ₂*R)*x)) by ring]
    apply mul_le_mul_of_nonneg_left _ hn
    linarith [mul_nonneg hu' hθ]
  · apply mul_le_mul_of_nonneg_left _ hn
    by_cases h : u ≤ p.θ
    · exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left h p.hκ₂_nonneg))
        (sub_le_self _ hu) (sub_nonneg.mpr h)
        (add_nonneg p.hκ₁_nonneg (mul_nonneg p.hκ₂_nonneg hθ))
    · exact (mul_nonpos_of_nonneg_of_nonpos hu' (sub_nonpos.mpr (le_of_not_ge h))).trans
        (mul_nonneg (add_nonneg p.hκ₁_nonneg (mul_nonneg p.hκ₂_nonneg hθ)) hθ)

lemma upper_good (p : Coeff) : Good p (fun _ => upper p) := by
  intro T
  obtain ⟨L,hL⟩ := clipped_lipschitz p 0 T
  let K := L + ‖D (fun _ => upper p) 0 0‖₊
  have h : L ≤ K := le_self_add
  refine ⟨K,measurable_const,hL.measurable_diffusion,fun s _ => ?_,
    fun s hs x y => (hL.lipschitz_diffusion s hs x y).trans
      (mul_le_mul' (ENNReal.coe_le_coe.mpr h) le_rfl),fun s _ => ?_,
    fun s hs => (hL.norm_diffusion_zero_le s hs).trans (NNReal.coe_le_coe.mpr h)⟩
  · intro x y
    change edist (fun _ : Unit => upper p) (fun _ : Unit => upper p) ≤ _
    rw [edist_self]; exact zero_le
  · exact NNReal.coe_le_coe.mpr (le_add_self : ‖D (fun _ => upper p) 0 0‖₊ ≤ K)

lemma cut_path (p : Coeff) (R t : ℝ≥0) :
    PathIntegrableCoeff (convCoeff (kernel p) (bc p R) t) (convCoeff (kernel p) (a p) t) t := by
  obtain ⟨L,hL⟩ := clipped_lipschitz p R t
  refine PathIntegrableCoeff.convCoeff (kernel_ok p).measurable ((kernel_ok p).integrableOn_sq t)
    hL.measurable_drift hL.measurable_diffusion (fun N => ⟨L * (N + 1:ℝ), fun s hs x hx => ?_⟩)
    le_rfl
  have h := mul_le_mul_of_nonneg_left (add_le_add hx (le_refl (1:ℝ))) L.coe_nonneg
  exact ⟨(hL.norm_drift_le hs x).trans h,(hL.norm_diffusion_le hs x).trans h⟩

theorem bounded_family (p : Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0) :
    ∃ (Y : Vol Ω) (Z : ℕ → Vol Ω), StronglyAdapted ℱ Y ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ (∀ n : ℕ, CutEq p n hB T (Z n)) ∧
      ∀ n ω t, t ≤ T → 0 ≤ coord (Z n) t ω ∧ ‖Z n t ω‖ ≤ ‖Y t ω‖ := by
  obtain ⟨Y,hy,hy'⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hw h0 (kernel_ok p)
    (upper_good p) (g := fun _ _ => p.σ₀) continuous_const
  have hu : ∀ t, Moment μ t Y := hy' 2 zero_le_two
  have ex (n : ℕ) : ∃ Z : Vol Ω, CutEq p n hB T Z ∧
      ∀ ω t, t ≤ T → 0 ≤ coord Z t ω ∧ ‖Z t ω‖ ≤ ‖Y t ω‖ := by
    obtain ⟨X,hx,hx'⟩ := cut_exists p n hB hw h0
    have hc : Continuous (cut p n) := by unfold cut drift clip; fun_prop
    have ha := comparison hw hc (clipped_lipschitz p n) (upper_good p) (between p n)
      hx hy (hx' 2 zero_le_two) hu T
    obtain ⟨G,hG,hN,hg⟩ := ItoLocalMartingale.exists_nullsAlg_of_ae ha
    let Z : Vol Ω := fun s => G.indicator (X s)
    have hz (ω : Ω) : Continuous fun t => Z t ω := by
      by_cases h : ω ∈ G
      · simpa only [Z,indicator_of_mem h] using (hx T).continuous ω
      · simp only [Z,indicator_of_notMem h,continuous_const]
    have had : StronglyAdapted ℱ Z := fun s =>
      ((hx T).adapted s).indicator (ℱ.mono zero_le _ (h0 _ hG))
    refine ⟨Z,(hx T).congr hw (fun t _ => cut_path p n t) had hz ?_,?_⟩
    · filter_upwards [show ∀ᵐ ω ∂μ, ω ∈ G from ae_iff.mpr hN] with ω h t _
      exact indicator_of_mem h _
    intro ω t ht
    by_cases h : ω ∈ G
    · have h' := hg ω h t ht
      simp only [coord,Z,indicator_of_mem h]
      refine ⟨h'.1,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_)⟩
      change ‖coord X t ω‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg h'.1]
      exact h'.2.trans ((le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (Y t ω) ()))
    · simp only [coord,Z,indicator_of_notMem h,Pi.zero_apply,norm_zero,le_refl,norm_nonneg,and_self]
  choose Z hz hb using ex
  exact ⟨Y,Z,(hy T).adapted,(hy T).continuous,hz,hb⟩
end Euler
end ClassicalSV
