import RoughLogSVContinuity.Regular.RGMemory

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

lemma kernel_mesh (p : Coeff) (hT : 0 < T) {γ : ℝ} (hg : 1/2-p.H < γ) :
    Tendsto (fun n => kernel p (mesh T n) * (mesh T n:ℝ)^γ) atTop (𝓝 0) := by
  have hp : 0 < p.H-1/2+γ := by linarith
  have h := NNReal.tendsto_coe.mpr (mesh_zero T)
  have ht := h.rpow_const (p := p.H-1/2+γ) (.inr hp.le)
  rw [NNReal.coe_zero,Real.zero_rpow hp.ne'] at ht
  obtain ⟨C,hc⟩ := p.shape.growth T
  have he := ht.const_mul (C:ℝ)
  rw [mul_zero] at he
  apply squeeze_zero (fun n => mul_nonneg (kpos p _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) _ he
  intro n
  rw [Real.rpow_add (NNReal.coe_pos.mpr (mesh_pos hT n)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc _ (mesh_pos hT n) (mesh_le _ _))
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

/-- A fixed doubling lower bound is needed only along a subsequence.
If it failed eventually, K(h) h could not go to zero on dyadic meshes. -/
lemma good_scales (p : Coeff) (hT : 0 < T) : ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ i, Scale p T (l i) := by
  apply extraction_of_frequently_atTop
  by_contra he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp he)
  let f (n : ℕ) := kernel p (mesh T n) * (mesh T n:ℝ)
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using kernel_mesh p hT (γ := 1) (by linarith [p.hH_pos])
  have hp : 0 < f N := mul_pos (strict p (mesh_pos hT _)) (NNReal.coe_pos.mpr (mesh_pos hT _))
  have hstep (n : ℕ) (hn : N ≤ n) : f n ≤ f (2*n+1) := by
    let m := 2*n+1
    have h : mesh T m + mesh T m = mesh T n := by
      apply NNReal.eq
      simp only [mesh,m,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_one,
        Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      field_simp
      ring
    have hh : kernel p (mesh T n) < 1/2 * kernel p (mesh T m) := by
      have hq : ¬ Scale p T m := hN _ (by unfold m; omega)
      unfold Scale rho at hq
      rw [h] at hq
      exact (div_lt_iff₀ (strict p (mesh_pos hT _))).mp (lt_of_not_ge hq)
    have hd := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
    simp only [NNReal.coe_add] at hd
    change kernel p (mesh T n) * (mesh T n:ℝ) ≤ kernel p (mesh T m) * (mesh T m:ℝ)
    rw [← hd]
    nlinarith [mul_le_mul_of_nonneg_right hh.le (mesh T m).coe_nonneg]
  have iter (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ N ≤ n ∧ f N ≤ f n := by
    induction k with
    | zero => exact ⟨N,Nat.zero_le _,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨n,hn,hn',hn''⟩ := ih
      exact ⟨2*n+1,by omega,by omega,hn''.trans (hstep n hn')⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const hp)
  obtain ⟨n,hn,_,hf⟩ := iter k
  exact (hk n hn).not_ge hf

lemma dist_q (T : ℝ≥0) (n i : ℕ) :
    dist (q T n i) (q T n (i+1)) = (mesh T n:ℝ) := by
  rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
    (qmono T n (Nat.le_succ _)))),← q_sub T n i,NNReal.coe_sub (qmono T n (Nat.le_succ _))]

omit [IsProbabilityMeasure μ] in
lemma small_noise (p : Coeff) (hB : IsBrownianFamily B ℱ μ) (hT : 0 < T) (C : ℝ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ i < n+1,
      0 ≤ rho p + kernel p (mesh T n)*(gain p B T n i ω - C * mesh T n) := by
  let γ : ℝ≥0 := ⟨1/2-p.H/2,by linarith [p.hH_le]⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp (by change (0:ℝ) < 1/2-p.H/2; linarith [p.hH_le])
  have hγ' : γ < 2⁻¹ := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_inv,NNReal.coe_ofNat]
    change (1:ℝ)/2-p.H/2 < _
    linarith [p.hH_pos]
  have hγ'' : 1/2-p.H < (γ:ℝ) := by change _ < (1:ℝ)/2-p.H/2; linarith [p.hH_pos]
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun n : ℕ =>
    ae_all_iff.mpr fun i : ℕ => (hB.law j).mk_ae_eq (q T n i)] with ω he
  by_contra h
  rw [not_eventually] at h
  obtain ⟨m,hm,hm'⟩ := extraction_of_frequently_atTop h
  push Not at hm'
  choose i hi hbad using hm'
  obtain ⟨r,_,a,ha,hr⟩ := isCompact_Icc.tendsto_subseq (x := fun k => q T (m k) (i k))
    (fun k => ⟨zero_le, q_le (hi k).le⟩)
  let l := m ∘ a
  let u := i ∘ a
  have hl : Tendsto l atTop atTop := hm.tendsto_atTop.comp ha.tendsto_atTop
  have hr' : Tendsto (fun k => q T (l k) (u k)) atTop (𝓝 r) := hr
  have hr'' : Tendsto (fun k => q T (l k) (u k+1)) atTop (𝓝 r) := by
    apply tendsto_of_tendsto_of_dist hr'
    simp_rw [dist_q]
    exact (NNReal.tendsto_coe.mpr (mesh_zero T)).comp hl
  have hs (j : Fin 2) : Tendsto (fun k => kernel p (mesh T (l k)) *
      (B j (q T (l k) (u k+1)) ω - B j (q T (l k) (u k)) ω)) atTop (𝓝 0) := by
    obtain ⟨U,hU,R,hR⟩ := (hB.law j).memHolder_mk ω r γ hγ hγ'
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := ((kernel_mesh p hT hγ'').comp hl).mul_const (R:ℝ)
    rw [zero_mul] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    filter_upwards [hr'.eventually hU,hr''.eventually hU] with k h1 h2
    have h3 := hR.dist_le h2 h1
    rw [he,he,Real.dist_eq,dist_comm,dist_q] at h3
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (kpos _ _)]
    exact (mul_le_mul_of_nonneg_left h3 (kpos _ _)).trans_eq (by simp only [Function.comp_apply]; ring)
  have hmesh := (kernel_mesh p hT (γ := 1) (by linarith [p.hH_pos])).comp hl
  have ht := ((((hs 0).const_mul (normC p * amp p 0)).add
    ((hs 1).const_mul (normC p * amp p 1))).sub (hmesh.const_mul C)).const_add (rho p)
  simp only [mul_zero,add_zero,sub_zero,Real.rpow_one,Function.comp_apply] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_const_lt (rho_pos p)).exists
  have hfail := hbad (a k)
  change rho p + kernel p (mesh T (l k))*(gain p B T (l k) (u k) ω - C*mesh T (l k)) < 0 at hfail
  rw [gain,Fin.sum_univ_two] at hfail
  linarith
end Euler
end RegularSV
