import RoughLogSVContinuity.CompletelyMonotone.MixtureSquare

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

theorem finite_rates [IsFiniteMeasure μ] (hs : PositiveAxis μ) : Rates μ := by
  refine ⟨hs, fun t ht => Integrable.of_bound (by unfold expK;fun_prop) 1 ?_⟩
  filter_upwards [hs] with x hx
  rw [Real.norm_of_nonneg (expK_pos _ _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)

theorem finite_energy [IsFiniteMeasure μ] (hs : PositiveAxis μ) : Energy μ := by
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable;unfold test;fun_prop) 1 ?_
  filter_upwards [supp₂ hs] with z hz
  have h := add_nonneg hz.1 hz.2
  unfold test
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith

theorem finite_mix {n : ℕ} (hn : 0 < n) (c z : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hz : ∀ i, 0 ≤ z i) :
    let K := fun t => ∑ i, c i * expK (z i) t
    CM K ∧ Nonzero K ∧ LocSq K := by
  let m := atoms Finset.univ c z
  have hs : PositiveAxis m := atoms_supp _ _ _ (S := Ici 0) hz
  have he : (fun t => ∑ i, c i * expK (z i) t) = mix m := by
    funext t; exact (atoms_eval _ c z (fun i => (hc i).le) (fun x => expK x t)).symm
  have hr := finite_rates hs
  dsimp only
  rw [he]
  refine ⟨hr.cm,⟨1,one_pos,?_⟩,hr.eq40.mpr (finite_energy hs)⟩
  rw [← he]
  exact (Finset.sum_pos (fun i _ => mul_pos (hc i) (expK_pos _ _))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩).ne'

theorem zero_atom (hT : 0 < T) :
    (∫ t in Ioc 0 T, mix (Measure.dirac 0) t ^ 2) = T ∧
    (∫ z, (1-expK (z.1+z.2) T)/(z.1+z.2) ∂(Measure.dirac (0:ℝ)).prod (Measure.dirac (0:ℝ))) = 0 := by
  simp [mix,expK,Real.volume_real_Ioc,hT.le,Measure.dirac_prod_dirac]

theorem Rates.infinite (h : Rates μ) (hi : μ univ = ∞) :
    Tendsto (mix μ) (𝓝[>] 0) atTop := by
  have hlim (x : ℝ) :
      liminf (fun t => ENNReal.ofReal (expK x t)) (𝓝[>] 0) = 1 := by
    have hh : Continuous (fun t => ENNReal.ofReal (expK x t)) := ENNReal.continuous_ofReal.comp (by unfold expK;fun_prop : Continuous (expK x))
    simpa [expK] using (hh.continuousWithinAt (s := Ioi 0) (x := 0)).liminf_eq
  have hfat := lintegral_liminf_le (μ := μ) (u := 𝓝[>] 0)
    (f := fun t x => ENNReal.ofReal (expK x t)) (fun _ => by unfold expK;fun_prop)
  simp only [hlim,lintegral_const,one_mul,hi] at hfat
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (ENNReal.ofReal_lt_top (r := b)) hfat),self_mem_nhdsWithin] with t hg ht
  rw [← ofReal_integral_eq_lintegral_ofReal (h.int t ht)
    (ae_of_all _ fun _ => (expK_pos _ _).le)] at hg
  exact le_of_not_gt fun he => (not_lt_of_ge (ENNReal.ofReal_le_ofReal he.le)) hg

theorem Rates.tonelli_full (h : Rates μ) (T : ℝ) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (mix μ t ^ 2)) =
       ∫⁻ z, ENNReal.ofReal (phi T (z.1+z.2)) ∂μ.prod μ := by
  let := h.localFinite
  have he := lintegral_lintegral_swap (μ := μ.prod μ) (ν := volume.restrict (Ioc 0 T))
    (f := fun z t => ENNReal.ofReal (F z t)) (by unfold Function.uncurry F expK;fun_prop)
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← spatial]
    exact ofReal_integral_eq_lintegral_ofReal ((h.int _ ht.1).mul_prod (h.int _ ht.1))
      (ae_of_all _ fun _ => mul_nonneg (expK_pos _ _).le (expK_pos _ _).le)
  apply lintegral_congr
  intro z
  simp only [F_eq,phi]
  exact (ofReal_integral_eq_lintegral_ofReal
    (((show Continuous (expK (z.1+z.2)) by unfold expK;fun_prop).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self) (ae_of_all _ fun _ => (expK_pos _ _).le)).symm

end Kernels
