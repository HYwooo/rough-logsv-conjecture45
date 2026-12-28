import RoughLogSVContinuity.Fractional.Tilt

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

open MathFinLib.ItoIntegralL2
variable {t : ℝ≥0} {g : Proc Ω}

omit mΩ in
lemma finite_drift (t : ℝ≥0) (n : ℕ) (f v : Proc Ω) (ω : Ω)
    (hc : Continuous fun s => v s ω) :
    noiseSum t t n (driftPath v) f ω =
    ∫ s, left t n f s ω * v s ω ∂timeMeasureT t := by
  have hi : ∀ u, IntegrableOn (fun s => v s ω) (Ioc 0 u) timeMeasure :=
    fun _ => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hind (a b : ℝ≥0) (z : Ω → ℝ) : (fun s => slab a b z s ω * v s ω) =
      (Ioc a b).indicator (fun s => z ω * v s ω) := by
    funext s
    by_cases h : s ∈ Ioc a b <;> simp [slab,h]
  have hs (i : ℕ) : Integrable (fun s => slab (q t n i) (q t n (i+1))
      (f (q t n i)) s ω * v s ω) (timeMeasureT t) := by
    rw [hind]
    exact ((hi t).integrable.const_mul _).indicator measurableSet_Ioc
  unfold noiseSum left
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hs i]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have he := qmono t n (Nat.le_succ i)
  have hl : q t n (i+1) ≤ t := unifPart_le_T (Finset.mem_range.mp hi')
  have hh : Ioc (q t n i) (q t n (i+1)) ⊆ Ioc 0 t := Ioc_subset_Ioc zero_le hl
  simp only [min_eq_right hl,min_eq_right (he.trans hl),hind,timeMeasureT,
    setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hh,integral_const_mul]
  have e := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl (q t n i))) measurableSet_Ioc
    (hi (q t n i)) ((hi t).mono_set hh)
  rw [Ioc_union_Ioc_eq_Ioc zero_le he] at e
  rw [driftPath,driftPath,e,add_sub_cancel_left]

omit mΩ in
lemma drift_shift (p : Coeff) (t : ℝ≥0) {ω : Ω}
    (hc : Continuous fun s => g s ω) (hv : Continuous fun s => v s ω) :
    Tendsto (fun n => noiseSum t t n (driftPath v) (weight p t g) ω) atTop
      (𝓝 (∫ s, weight p t g s ω * v s ω ∂timeMeasureT t)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_bound_of_continuousOn hv.continuousOn
  simp_rw [fun n => finite_drift t n (weight p t g) v ω hv]
  refine tendsto_integral_of_dominated_convergence (fun s => kernel p (t-s)*C*D)
    (fun n => (left_integrable _ _ _ _ _).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    ((((shifted_L2 p t).integrable one_le_two).mul_const _).mul_const _) (fun n => ?_) ?_
  · filter_upwards [ae_open t] with s hs
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (hD s ⟨zero_le,hs.2.le⟩) (norm_nonneg _)
      |>.trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (hD s ⟨zero_le,hs.2.le⟩)))
    rw [Real.norm_eq_abs]
    exact weight_bound p le_rfl hs (fun u hu => by simpa using hC u ⟨zero_le,hu.le.trans hs.2.le⟩) n
  · exact (ae_open t).mono fun _ hs => (weight_limit p le_rfl hc hs).mul_const _

def rate (p : ModelParams) (M : ℝ) (v : Proc Ω) : Proc Ω :=
  fun s ω => p.c₀ + p.A_M M * v s ω + p.q * (v s ω)^2
def diff (p : ModelParams) (v : Proc Ω) : Proc Ω := fun s ω => p.ϑ * v s ω
def scaled (p : ModelParams) (v : Proc Ω) : Proc Ω := fun s ω => normC p * v s ω

lemma nr (p : ModelParams) (M : ℝ) (hv : Nice ℱ v) : Nice ℱ (rate p M v) := by
  constructor
  · intro s; have := hv.ad s; unfold rate; fun_prop
  · intro ω; have := hv.cont ω; unfold rate; fun_prop
lemma nd (p : ModelParams) (hv : Nice ℱ v) : Nice ℱ (diff p v) :=
  ⟨fun s => stronglyMeasurable_const.mul (hv.ad s),fun ω => continuous_const.mul (hv.cont ω)⟩
lemma ns (p : ModelParams) (hv : Nice ℱ v) : Nice ℱ (scaled p v) :=
  ⟨fun s => stronglyMeasurable_const.mul (hv.ad s),fun ω => continuous_const.mul (hv.cont ω)⟩

def shifted (p : ModelParams) (B : Fin 2 → Proc Ω) (M : ℝ) (v : Proc Ω) :=
  tiltPath (project B (direction p) v (endT p)) M (endT p)

omit mΩ in
lemma shift_sum (p : ModelParams) (B : Fin 2 → Proc Ω) (M : ℝ) (v : Proc Ω)
    (ht : t ≤ endT p) (n : ℕ) (ω : Ω) :
    noiseSum t t n (shifted p B M v) (weight p t (scaled p (diff p v))) ω +
      noiseSum t t n (driftPath v) (weight p t (da p v 0)) ω +
      driftSum t t n (weight p t (scaled p (fun u x => M * diff p v u x))) ω =
    noiseSum t t n (B 0) (weight p t (da p v 0)) ω +
      noiseSum t t n (B 1) (weight p t (da p v 1)) ω := by
  unfold noiseSum driftSum
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp := p.ϑ_pos.ne'
  unfold ClassicalSV.weight
  simp only [shifted,tiltPath,project,Fin.sum_univ_two,
    min_eq_left ((min_le_left t _).trans ht), scaled,diff,da,direction,amp,dataOf,
    ite_true, one_ne_zero,ite_false]
  field_simp
  ring

end Paper
