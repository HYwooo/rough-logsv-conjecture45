import RoughLogSVContinuity.Core.PointwiseSV

/-! Weighted quadratic variation of Brownian motion on deterministic grids.
Only the law and past-independence of each increment are used. -/
open MeasureTheory ProbabilityTheory Filter Set RoughLogSVConjecture45
open scoped Topology ENNReal NNReal
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {T : ℝ}

def stepW (B : Drivers Q) (g : Grid T) (i : ℕ) (ω : Ω) :=
  (B.W (g.t (i+1)) ω).1 - (B.W (g.t i) ω).1

def centered (B : Drivers Q) (g : Grid T) (i : ℕ) (ω : Ω) :=
  (stepW B g i ω)^2 - g.dt i

def fourth := ∫ x : ℝ, (x^2 - 1)^2 ∂gaussianReal 0 1

lemma centered_gaussian (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x^2 - v)^2) (gaussianReal 0 v) ∧
    (∫ x : ℝ, (x^2 - v) ∂gaussianReal 0 v) = 0 ∧
    (∫ x : ℝ, (x^2 - v)^2 ∂gaussianReal 0 v) = (v:ℝ)^2 * fourth := by
  have hm (w : ℝ≥0) : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 w) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have h4 := (memLp_id_gaussianReal' (μ := 0) (v := w) (4:ℕ) (by norm_num)).integrable_norm_pow
      (by norm_num : (4:ℕ) ≠ 0)
    convert h4 using 1
    funext x
    rw [id_eq, Real.norm_eq_abs, ← pow_mul]
    exact (Even.pow_abs (by norm_num : Even (4:ℕ)) _).symm
  refine ⟨((hm v).sub (memLp_const _)).integrable_sq, ?_, ?_⟩
  · have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    simp only [sub_zero] at h
    rw [integral_sub ((hm v).integrable (by norm_num)) (integrable_const _), h]
    simp
  · have eq : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
    rw [← eq, integral_map (by fun_prop) (by fun_prop), fourth, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
    ring

lemma step_meas (B : Drivers Q) (g : Grid T) (i : ℕ) :
    Measurable[B.F (g.t (i+1))] (stepW B g i) :=
  (B.adapted _).fst.sub (((B.adapted _).mono (B.F.mono (g.mono (Nat.le_succ i))) le_rfl).fst)

lemma centered_moments (B : Drivers Q) (g : Grid T) (i : ℕ) :
    Integrable (fun ω => (centered B g i ω)^2) Q ∧
    (∫ ω, centered B g i ω ∂Q) = 0 ∧
    (∫ ω, (centered B g i ω)^2 ∂Q) = (g.dt i)^2 * fourth := by
  let v := (g.dt i).toNNReal
  have hv : (v:ℝ) = g.dt i := Real.coe_toNNReal _ (dt_nn g i)
  have hw (t : ℝ) : Measurable (B.W t) := (B.adapted t).mono (B.F.le _) le_rfl
  have hy : HasLaw (fun ω => B.W (g.t (i+1)) ω - B.W (g.t i) ω) (pairLaw v) Q :=
    ⟨((hw _).sub (hw _)).aemeasurable,
      B.gaussian _ _ (g.start.symm.le.trans (g.mono (Nat.zero_le _))) (g.mono (Nat.le_succ i))⟩
  have hz : HasLaw Prod.fst (gaussianReal 0 v) (pairLaw v) :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hl : HasLaw (stepW B g i) (gaussianReal 0 v) Q := hz.comp hy
  obtain ⟨hi,ha,hb⟩ := centered_gaussian v
  rw [hv] at hi ha hb
  exact ⟨hl.integrable_comp hi,
    (hl.integral_comp (f := fun x => x^2 - g.dt i) (by fun_prop)).trans ha,
    (hl.integral_comp hi.aestronglyMeasurable).trans hb⟩

def bracket (B : Drivers Q) (g : Grid T) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, a i ω * centered B g i ω

lemma bracket_bound [IsProbabilityMeasure Q] (B : Drivers Q) (g : Grid T)
    (a : ℕ → Ω → ℝ) (ha : ∀ i, Measurable[B.F (g.t i)] (a i))
    {C : ℝ} (hc : ∀ i ω, (a i ω)^2 ≤ C) (n : ℕ) :
    Integrable (fun ω => (bracket B g a n ω)^2) Q ∧
    (∫ ω, (bracket B g a n ω)^2 ∂Q) ≤
      ∑ i ∈ Finset.range n, C * ((g.dt i)^2 * fourth) := by
  have hm (k : ℕ) : Measurable[B.F (g.t k)] (bracket B g a k) := by
    unfold bracket
    apply Finset.measurable_fun_sum
    intro i hi
    have h : i+1 ≤ k := Finset.mem_range.mp hi
    exact ((ha i).mono (B.F.mono (g.mono (Nat.le_of_succ_le h))) le_rfl).mul
      ((((step_meas B g i).pow_const 2).sub measurable_const).mono (B.F.mono (g.mono h)) le_rfl)
  induction n with
  | zero => simp [bracket]
  | succ k ih =>
    let X := bracket B g a k
    let Z := centered B g k
    let Y := fun ω => a k ω * Z ω
    obtain ⟨hz,hz0,hz2⟩ := centered_moments B g k
    have hma := (ha k).mono (B.F.le _) le_rfl
    have hmz : Measurable Z :=
      (((step_meas B g k).mono (B.F.le _) le_rfl).pow_const 2).sub measurable_const
    have hmy : Measurable Y := hma.mul hmz
    have hle (ω : Ω) : (Y ω)^2 ≤ C * (Z ω)^2 := by
      unfold Y
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hc k ω) (sq_nonneg _)
    have hy : Integrable (fun ω => (Y ω)^2) Q := by
      apply (hz.const_mul C).mono' (hmy.pow_const 2).aestronglyMeasurable
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle ω
    have hyy : (∫ ω, (Y ω)^2 ∂Q) ≤ C * ((g.dt k)^2 * fourth) := by
      rw [← hz2, ← integral_const_mul]
      exact integral_mono hy (hz.const_mul _) hle
    have hX : MemLp X 2 Q := (memLp_two_iff_integrable_sq
      ((hm k).mono (B.F.le _) le_rfl).aestronglyMeasurable).mpr ih.1
    have hY : MemLp Y 2 Q := (memLp_two_iff_integrable_sq hmy.aestronglyMeasurable).mpr hy
    have hxy : Integrable (fun ω => X ω * Y ω) Q := hX.integrable_mul hY
    have hme : Measurable[B.F (g.t k)] (X * a k) := (hm k).mul (ha k)
    have hInd : IndepFun (X * a k) (fun ω => B.W (g.t (k+1)) ω - B.W (g.t k) ω) Q :=
      indep_of_indep_of_le_left
        (B.independent _ _ (g.start.symm.le.trans (g.mono (Nat.zero_le _))) (g.mono (Nat.le_succ k)))
        (measurable_iff_comap_le.mp hme)
    have hIZ : IndepFun (X * a k) Z Q :=
      hInd.comp measurable_id (show Measurable (fun w : ℝ × ℝ => w.1^2 - g.dt k) by fun_prop)
    have hzero : (∫ ω, X ω * Y ω ∂Q) = 0 := by
      have he := hIZ.integral_mul_eq_mul_integral
        (hme.mono (B.F.le _) le_rfl).aestronglyMeasurable hmz.aestronglyMeasurable
      change (∫ ω, ((X * a k) * Z) ω ∂Q) = _ at he
      simp only [Pi.mul_apply, mul_assoc] at he
      exact he.trans (by change _ * (∫ ω, centered B g k ω ∂Q) = _; rw [hz0,mul_zero])
    have he : bracket B g a (k+1) = X + Y := by
      funext ω
      simp [bracket, X, Y, Z, Finset.sum_range_succ]
    rw [he, Finset.sum_range_succ]
    refine ⟨(hX.add hY).integrable_sq, ?_⟩
    have he' (ω : Ω) : ((X+Y) ω)^2 = (X ω)^2 + 2*(X ω*Y ω) + (Y ω)^2 := by
      rw [Pi.add_apply]; ring
    have hj : Integrable (fun ω => (X ω)^2 + 2*(X ω*Y ω)) Q := ih.1.add (hxy.const_mul 2)
    simp_rw [he']
    rw [integral_add hj hy, integral_add hX.integrable_sq (hxy.const_mul _),
      integral_const_mul, hzero, mul_zero, add_zero]
    exact add_le_add ih.2 hyy

end DirectSV
