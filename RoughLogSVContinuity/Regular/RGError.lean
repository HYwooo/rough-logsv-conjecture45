import RoughLogSVContinuity.Regular.RGEuler

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

open MathFinLib.ItoIntegralL2
open scoped BigOperators
namespace Euler
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {d : ℝ → ℝ}
  {X : Vol Ω} {n : ℕ} {t : ℝ≥0}

def coeff (d : ℝ → ℝ) (v : Proc Ω) : Proc Ω := fun s ω => d (v s ω)
def dErr (p : Coeff) (d : ℝ → ℝ) (X : Vol Ω) (V : Proc Ω) (T t : ℝ≥0) (n : ℕ) : Proc Ω :=
  fun s ω => weight p t (coeff d (coord X)) s ω - left T n (weight p t (coeff d V)) s ω
def fErr (p : Coeff) (X : Vol Ω) (V : Proc Ω) (T t : ℝ≥0) (n : ℕ) (j : Fin 2) : Proc Ω :=
  fun s ω => weight p t (da p (coord X) j) s ω - left T n (weight p t (da p V j)) s ω
def err (p : Coeff) (d : ℝ → ℝ) (X : Vol Ω) (V : Proc Ω) (T t : ℝ≥0) (n : ℕ)
    (s : ℝ≥0) (ω : Ω) :=
  ‖dErr p d X V T t n s ω‖ₑ + ‖fErr p X V T t n 0 s ω‖ₑ + ‖fErr p X V T t n 1 s ω‖ₑ

lemma meas_left {f : Proc Ω} (hf : ∀ s, Measurable (f s)) :
    Measurable (Function.uncurry (left T n f)) := by
  unfold Function.uncurry left slab
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact ((hf _).comp measurable_snd).indicator (measurable_fst measurableSet_Ioc)

lemma meas_err (hd : Continuous d) (hx : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous fun s => X s ω) {V : Proc Ω} (hv : StronglyAdapted ℱ V) :
    Measurable (Function.uncurry (err p d X V T t n)) := by
  have h (s : ℝ≥0) : Measurable (V s) := (hv s).measurable.mono (ℱ.le s) le_rfl
  have ha : Measurable (Function.uncurry (coord X)) :=
    (((show Nice ℱ (coord X) from ⟨fun s => (continuous_apply ()).comp_stronglyMeasurable
      (hx s), fun ω => (continuous_apply ()).comp (hc ω)⟩).square t).predictable.mono
        ℱ.predictable_le_prod).measurable
  have hk : Measurable fun x : ℝ≥0 × Ω => kernel p (t-x.1) :=
    (kernel_ok p).measurable.comp (by fun_prop)
  have hm (j : Fin 2) : Measurable (Function.uncurry (fErr p X V T t n j)) :=
    (hk.mul (measurable_const.mul (ha.mul measurable_const))).sub
      (meas_left (f := weight p t (da p V j)) fun s => measurable_const.mul
        (measurable_const.mul ((h s).mul measurable_const)))
  have hb : Measurable (Function.uncurry (dErr p d X V T t n)) :=
    (hk.mul (hd.measurable.comp ha)).sub
      (meas_left (f := weight p t (coeff d V)) fun s =>
        measurable_const.mul (hd.measurable.comp (h s)))
  exact (hb.eNorm.add (hm 0).eNorm).add (hm 1).eNorm

omit mΩ in
lemma rewrite_steps (hT : 0 < T) {k : ℕ} (hk : k ≤ n+1) (ω : Ω) :
    approx p d B T n k ω = p.σ₀ +
      driftSum T (q T n k) n (weight p (q T n k) (coeff d (nodes p d B T n))) ω +
      ∑ j, noiseSum T (q T n k) n (B j) (weight p (q T n k) (da p (nodes p d B T n) j)) ω := by
  rw [recurrence,add_assoc]
  congr 1
  unfold driftSum noiseSum
  rw [Finset.sum_comm (s := Finset.univ),← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono hk) ?_)
  swap
  · intro i _ hi
    have h := le_of_not_gt (mt Finset.mem_range.mpr hi)
    rw [min_eq_left (qmono T n h),min_eq_left (qmono T n (h.trans (Nat.le_succ i)))]
    simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    have hm : (q T n (i+1):ℝ) - q T n i = mesh T n := by
      rw [← q_sub T n i,NNReal.coe_sub (qmono T n (Nat.le_succ i))]
    simp only [min_eq_right (qmono T n h), min_eq_right (qmono T n h.le),hm,
      weight,coeff,da,nodes_at hT (h.trans_le hk),update,gain,Fin.sum_univ_two]
    ring

def mse (μ : Measure Ω) (x y : Ω → ℝ) := ∫⁻ ω, ‖x ω - y ω‖ₑ ^ 2 ∂μ
def loss (μ : Measure Ω) (p : Coeff) (d : ℝ → ℝ) (X : Vol Ω) (B : Fin 2 → Proc Ω)
    (T : ℝ≥0) (n k : ℕ) := mse μ (coord X (q T n k)) (approx p d B T n k)

theorem loss_bound (hw : ∀ j ω, Continuous fun t => B j t ω) (hT : 0 < T)
    (hd : Continuous d) (hx : Law p d hB T X) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n k : ℕ, k ≤ n+1 →
      loss μ p d X B T n k ≤ C * ∫⁻ s in Ioc 0 (q T n k),
        ∫⁻ ω, err p d X (nodes p d B T n) T (q T n k) n s ω ^ 2 ∂μ ∂timeMeasure := by
  obtain ⟨C,hC,h⟩ := scalar_estimate hB hw T
  refine ⟨C,hC,fun n k hk => ?_⟩
  let t := q T n k
  let V := nodes p d B T n
  have ht : t ≤ T := q_le hk
  have hv := nodes_ad p hd hB T n
  have hA (j : Fin 2) : StronglyAdapted ℱ (weight p t (da p V j)) :=
    weight_ad _ _ (fun s => stronglyMeasurable_const.mul ((hv s).mul stronglyMeasurable_const))
  have hh (j : Fin 2) : PathwiseSquareIntegrable ℱ t (fErr p X V T t n j) :=
    (hx.diffusion t ht () j).sub (left_ok (hA j) T t n)
  have he := h t ht (dErr p d X V T t n) (fErr p X V T t n) (err p d X V T t n)
    (meas_err hd hx.adapted hx.continuous hv)
    (fun s ω => le_self_add.trans le_self_add)
    (fun j s ω => by
      fin_cases j
      · exact le_add_self.trans le_self_add
      · exact le_add_self) hh
  refine le_trans ?_ he
  refine lintegral_mono_ae ?_
  filter_upwards [hx.equation t ht,ae_all_iff.mpr fun j =>
    localItoMod_sub (hB.filtered j) (hw j) (hx.diffusion t ht () j) (left_ok (hA j) T t n) (hh j),
    ae_all_iff.mpr fun j => noise_exact (hB.filtered j) (hw j) (hA j) T t n] with ω heq hsub hsum
  suffices eq : coord X t ω - approx p d B T n k ω =
      (∫ s in Ioc 0 t, dErr p d X V T t n s ω ∂timeMeasure) +
      ∑ j, localItoMod (hB.filtered j) (hh j) t ω by exact le_of_eq (by rw [eq])
  have hi : Integrable (fun s => weight p t (coeff d (coord X)) s ω) (timeMeasureT t) :=
    hx.drift t ht () ω
  have hsum' : ∀ j, localItoMod (hB.filtered j) (hh j) t ω =
      localItoMod (hB.filtered j) (hx.diffusion t ht () j) t ω -
      noiseSum T t n (B j) (weight p t (da p V j)) ω :=
    fun j => (hsub j t le_rfl).trans (congrArg (_ - ·) (hsum j).symm)
  have hi' : (∫ s in Ioc 0 t, dErr p d X V T t n s ω ∂timeMeasure) =
      (∫ s in Ioc 0 t, weight p t (coeff d (coord X)) s ω ∂timeMeasure) -
        driftSum T t n (weight p t (coeff d V)) ω :=
    (integral_sub hi (left_integrable t T n (weight p t (coeff d V)) ω)).trans
      (congrArg (_ - ·) (drift_exact _ _ _ _ _))
  rw [coord,heq (),rewrite_steps hT hk,hi',Finset.sum_congr rfl (fun j _ => hsum' j),
    Finset.sum_sub_distrib]
  unfold forcing convCoeff D weight coeff coord
  simp only [Pi.smul_apply,smul_eq_mul]
  dsimp only [V,t]
  ring
end Euler
end RegularSV
