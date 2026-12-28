import RoughLogSVContinuity.Ito.MFDrivers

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
variable {t : ℝ≥0} {f : Proc Ω}
def q (T : ℝ≥0) (n : ℕ) := unifPart T (n+1)
lemma qmono (T : ℝ≥0) (n : ℕ) : Monotone (q T n) := unifPart_mono _ _
def slab (a b : ℝ≥0) (z : Ω → ℝ) : Proc Ω :=
  fun s ω => (Ioc a b).indicator (fun _ => z ω) s
def left (T : ℝ≥0) (n : ℕ) (f : Proc Ω) : Proc Ω :=
  fun s ω => ∑ i ∈ Finset.range (n+1), slab (q T n i) (q T n (i+1)) (f (q T n i)) s ω

lemma cell {s : ℝ≥0} (hs : s ∈ Ioc 0 T) (n : ℕ) :
    ∃ i < n+1, s ∈ Ioc (q T n i) (q T n (i+1)) := by
  have hx : ∃ i, s ≤ q T n (i+1) :=
    ⟨n, by rw [q,unifPart_self _ (Nat.succ_ne_zero _)]; exact hs.2⟩
  refine ⟨Nat.find hx,Nat.lt_succ_of_le (Nat.find_min' hx
    (show s ≤ q T n (n+1) by rw [q,unifPart_self _ (Nat.succ_ne_zero _)]; exact hs.2)),
    ?_, Nat.find_spec hx⟩
  generalize hi : Nat.find hx = i
  cases i with
  | zero => simpa [q] using hs.1
  | succ i =>
    exact lt_of_not_ge (Nat.find_min hx (show i < Nat.find hx by omega))

omit mΩ in
lemma left_eq {s : ℝ≥0} {n i : ℕ} (hi : i < n+1)
    (hs : s ∈ Ioc (q T n i) (q T n (i+1))) (f : Proc Ω) (ω : Ω) :
    left T n f s ω = f (q T n i) ω := by
  unfold left slab
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),indicator_of_mem hs]
  intro j _ hji
  apply indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hgt
  · exact hs.1.not_ge (h.2.trans (qmono T n hlt))
  · exact h.1.not_ge (hs.2.trans (qmono T n hgt))

omit mΩ in
lemma left_limit {s : ℝ≥0} (hs : s ∈ Ioc 0 T) {ω : Ω}
    (h : ContinuousAt (fun x => f x ω) s) :
    Tendsto (fun n => left T n f s ω) atTop (𝓝 (f s ω)) := by
  choose i hi hm using cell hs
  simp_rw [fun n => left_eq (hi n) (hm n) f ω]
  refine h.tendsto.comp (f := fun n => q T n (i n)) ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (eventually_abs_sub_unifPart_lt T NNReal.continuous_coe.continuousOn hε)] with n hn
  rw [NNReal.dist_eq,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hm n).1.le))]
  exact lt_of_le_of_lt ((sub_le_sub (NNReal.coe_le_coe.mpr (hm n).2) (le_refl (q T n (i n) : ℝ))).trans (le_abs_self _)) (hn _ (hi n))

def weight (p : Coeff) (t : ℝ≥0) (f : Proc Ω) : Proc Ω :=
  fun s ω => kernel p (t-s) * f s ω

omit mΩ in
lemma weight_limit (p : Coeff) (ht : t ≤ T) {ω : Ω}
    (hc : Continuous fun s => f s ω) {s : ℝ≥0} (hs : s ∈ Ioo 0 t) :
    Tendsto (fun n => left T n (weight p t f) s ω) atTop (𝓝 (weight p t f s ω)) := by
  refine left_limit ⟨hs.1,hs.2.le.trans ht⟩ (ContinuousAt.mul ?_ hc.continuousAt)
  exact (NNReal.continuous_coe.comp ((continuous_const (y := t)).sub continuous_id)).continuousAt.rpow_const
    (.inl (ne_of_gt (NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2))))

omit mΩ in
lemma weight_bound (p : Coeff) (ht : t ≤ T) {ω : Ω} {s : ℝ≥0}
    (hs : s ∈ Ioo 0 t) {C : ℝ} (h : ∀ u < s, |f u ω| ≤ C) (n : ℕ) :
    |left T n (weight p t f) s ω| ≤ kernel p (t-s) * C := by
  obtain ⟨i,hi,hm⟩ := cell (show s ∈ Ioc 0 T from ⟨hs.1,hs.2.le.trans ht⟩) n
  rw [left_eq hi hm,weight,abs_mul,abs_of_nonneg
    (show 0 ≤ kernel p (t - q T n i) from Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2))
    (NNReal.coe_le_coe.mpr (tsub_le_tsub_left hm.1.le t))
    (sub_nonpos.mpr p.hH_le)) (h _ hm.1) (abs_nonneg _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

lemma shifted_L2 (p : Coeff) (t : ℝ≥0) :
    MemLp (fun s => kernel p (t-s)) 2 (timeMeasureT t) :=
  ((memLp_two_iff_integrable_sq (kernel_ok p).measurable.aestronglyMeasurable).mpr
    ((kernel_ok p).integrableOn_sq t)).comp_measurePreserving
      (measurePreserving_sub_left_timeMeasure t)

lemma ae_open (t : ℝ≥0) : ∀ᵐ s ∂timeMeasureT t, s ∈ Ioo 0 t := by
  have hn : ∀ᵐ s ∂timeMeasure, s ≠ t := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem (μ := timeMeasure) (s := Ioc 0 t) measurableSet_Ioc,
    ae_restrict_of_ae hn] with s hs he
  exact ⟨hs.1,lt_of_le_of_ne hs.2 he⟩

def driftSum (T t : ℝ≥0) (n : ℕ) (f : Proc Ω) (ω : Ω) :=
  ∑ i ∈ Finset.range (n+1), f (q T n i) ω *
    ((min t (q T n (i+1)):ℝ≥0).toReal - (min t (q T n i):ℝ≥0).toReal)

omit mΩ in
lemma left_integrable (t T : ℝ≥0) (n : ℕ) (f : Proc Ω) (ω : Ω) :
    Integrable (fun s => left T n f s ω) (timeMeasureT t) :=
  integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ioc

omit mΩ in
lemma drift_exact (t T : ℝ≥0) (n : ℕ) (f : Proc Ω) (ω : Ω) :
    (∫ s, left T n f s ω ∂timeMeasureT t) = driftSum T t n f ω := by
  unfold left slab driftSum
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator measurableSet_Ioc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioc,timeMeasureT,Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc,max_eq_left zero_le, min_comm _ t, setIntegral_const,Measure.real,
    timeMeasure_Ioc,smul_eq_mul,mul_comm]
  by_cases hi : q T n i ≤ t
  · rw [min_eq_right hi,ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
      (le_min hi (qmono T n (Nat.le_succ i)))))]
  · have hl := le_of_not_ge hi
    rw [min_eq_left hl,min_eq_left (hl.trans (qmono T n (Nat.le_succ i))),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hl)),
      ENNReal.toReal_zero,sub_self]

omit mΩ in
lemma drift_limit (p : Coeff) (ht : t ≤ T) {ω : Ω}
    (hc : Continuous fun s => f s ω) :
    Tendsto (fun n => driftSum T t n (weight p t f) ω) atTop
      (𝓝 (∫ s in Ioc 0 t, weight p t f s ω ∂timeMeasure)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_bound_of_continuousOn hc.continuousOn
  simp_rw [← drift_exact]
  refine tendsto_integral_of_dominated_convergence (fun s => kernel p (t-s)*C)
    (fun n => (left_integrable _ _ _ _ _).aestronglyMeasurable)
    (((shifted_L2 p t).integrable one_le_two).mul_const _) (fun n => ?_) ?_
  · filter_upwards [ae_open t] with s hs
    rw [Real.norm_eq_abs]
    exact weight_bound p ht hs (fun u hu => by simpa using hC u ⟨zero_le,hu.le.trans hs.2.le⟩) n
  · exact (ae_open t).mono fun _ hs => weight_limit p ht hc hs
end ClassicalSV
