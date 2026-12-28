import RoughLogSVContinuity.Regular.RGResults
import RoughLogSVContinuity.CompletelyMonotone.MultiScale

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
open Paper Kernels
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {H a b w q : ℝ}

/-- The two-scale example is genuinely an infinite mixture,
yet the smaller fractional index supplies the requisite power bound. -/
theorem two_scale_model (p : Model) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hz : ∀ j ω, B j 0 ω = 0)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀)
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (h1 : 0 < w) (h2 : 0 < q) :
    WellPosed (two a b w q) p hB S₀ ∧
    ∃ M : Measure ℝ, M univ = ∞ ∧ Rates M ∧ Energy M ∧
      ∀ t, 0 < t → two a b w q t = mix M t := by
  obtain ⟨hc,hn,h,_⟩ := two_scale ha hab hb h1 h2
  refine ⟨from_power p h hc hn (H := a-1/2) (by linarith) (by linarith) ?_ hB hw hz h0 hs,
    two_scale_infinite ha hab hb h1 h2⟩
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < a)
  have hg' := Real.Gamma_pos_of_pos (by linarith : 0 < b)
  refine ⟨(w/Real.Gamma a + q/Real.Gamma b).toNNReal,fun t ht ht' => ?_⟩
  have he := Real.rpow_le_rpow_of_exponent_ge ht ht' (show a-1 ≤ b-1 by linarith)
  simp only [two,gammaK,expK,neg_zero,zero_mul,Real.exp_zero,mul_one,
    show a-1/2-1/2=a-1 by ring, Real.coe_toNNReal _ (by positivity :
      0 ≤ w/Real.Gamma a + q/Real.Gamma b)]
  rw [add_mul]
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [show q * (t^(b-1)/Real.Gamma b) = q/Real.Gamma b * t^(b-1) by ring]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma finite_bound (M : Measure ℝ) [IsFiniteMeasure M] (h : Rates M) :
    NearZero (mix M) (1/2) := by
  let C := ∫ _ : ℝ, (1:ℝ) ∂M
  refine ⟨C.toNNReal,fun t ht _ => ?_⟩
  rw [sub_self,Real.rpow_zero,mul_one]
  refine le_trans (integral_mono_ae (h.int _ ht) (integrable_const (1:ℝ)) ?_)
    (Real.le_coe_toNNReal C)
  exact h.supp.mono fun x hx =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht.le)

/-- All of the spectral tests in Example 2, including its optional
sufficient test for square integrability, hold for the bad kernel. -/
theorem bad_spectrum :
    Barrier.spectrum univ = ∞ ∧ IsLocallyFiniteMeasure Barrier.spectrum ∧
    Rates Barrier.spectrum ∧ Integrable halfTest Barrier.spectrum ∧ Energy Barrier.spectrum ∧
    Tendsto Barrier.rough (𝓝[>] 0) atTop ∧
    (∀ H : ℝ, 0 < H → H ≤ 1/2 → ¬ NearZero Barrier.rough H) := by
  have hi : Barrier.spectrum univ = ∞ := by
    by_contra h
    let : IsFiniteMeasure Barrier.spectrum := ⟨lt_top_iff_ne_top.mpr h⟩
    exact no_power (H := 1/2) (by norm_num) le_rfl (finite_bound _ Barrier.rates)
  refine ⟨hi,Barrier.rates.localFinite,Barrier.rates,?_,Barrier.spectrum_energy,
    Barrier.rates.infinite hi,fun _ hp hu => no_power hp hu⟩
  apply integrable_sum_measure
  · intro i
    rw [Barrier.atom,integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (Barrier.mass_pos i)).ne' ENNReal.ofReal_ne_top]
    exact integrable_dirac (by finiteness)
  simp_rw [Barrier.atom_half]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

def spectralWeight (H x : ℝ) := (1+x)^(H-1/2)

lemma spectral_bound (hp : 0 < H) (hu : H ≤ 1/2) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1) :
    expK x t ≤ spectralWeight H x * t^(H-1/2) := by
  have h1 : 1 ≤ 1 + x*t := le_add_of_nonneg_right (mul_nonneg hx ht.le)
  have h2 : ((1+x)*t)^(1/2-H) ≤ Real.exp (x*t) := by
    calc
      _ ≤ (1+x*t)^(1/2-H) := Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr hu)
      _ ≤ (1+x*t)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ _ := by rw [Real.rpow_one,add_comm]; exact Real.add_one_le_exp _
  rw [expK,neg_mul,Real.exp_neg,spectralWeight,← Real.mul_rpow (by positivity) ht.le,
    show H-1/2 = -(1/2-H) by ring, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) h2

/-- Strengthen the exponent in the optional spectral test in Example 2 by
any positive H at most one half. This covers infinite-mass mixtures too. -/
theorem spectral_model (p : Model) (M : Measure ℝ) [SFinite M] (hM : PositiveAxis M) (hn : M ≠ 0)
    (hp : 0 < H) (hu : H ≤ 1/2) (hi : Integrable (spectralWeight H) M)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ j ω, B j 0 ω = 0) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hs : 0 < S₀) :
    WellPosed (mix M) p hB S₀ := by
  have hh : Integrable halfTest M := by
    refine hi.mono' (by apply Measurable.aestronglyMeasurable;unfold halfTest;fun_prop) (hM.mono fun x hx => ?_)
    rw [halfTest,Real.norm_of_nonneg (by positivity)]
    unfold spectralWeight
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+x) (by linarith)
  have he := energy_sufficient hM hh
  have hr := he.rates hM hn
  refine from_power p (hr.eq40.mpr he) hr.cm ⟨1,one_pos,(hr.mix_pos hn one_pos).ne'⟩
    hp hu ?_ hB hw hz h0 hs
  refine ⟨(∫ x, spectralWeight H x ∂M).toNNReal,fun t ht ht' => ?_⟩
  have h := integral_mono_ae (hr.int _ ht) (hi.mul_const (t^(H-1/2)))
    (hM.mono fun _ hx => spectral_bound hp hu hx ht ht')
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (by positivity))

end RegularSV
