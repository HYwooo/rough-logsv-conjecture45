import RoughLogSVContinuity.Core.IntegrateSV

/-! Construct measurable localization sets and a single subsequence of
deterministic grids. No path moment assumption is introduced. -/
open MeasureTheory Filter Set RoughLogSVConjecture45
open scoped Topology
noncomputable section
namespace DirectSV
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {p : Params}

theorem localization_sets {B : Drivers Q} {σ : Ω → ℝ → ℝ} (h : Regular p B σ) :
    ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧
      (∀ n, ∀ ω ∈ A n, ∀ t ∈ Icc 0 p.T, |σ ω t| ≤ n) ∧
      (∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ω ∈ A n) := by
  have hc : ∀ᵐ ω ∂Q, ContinuousOn (σ ω) (Icc 0 p.T) := h.2.mono (fun _ hh => hh.1)
  obtain ⟨N,hN,mN,qN⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  obtain ⟨s,hs,hi,hd⟩ := TopologicalSpace.exists_countable_dense_subset (Icc 0 p.T)
  let A := fun n : ℕ => Nᶜ ∩ ⋂ t ∈ s, {ω | |σ ω t| ≤ n}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    apply mN.compl.inter
    apply MeasurableSet.biInter hs
    intro t _
    exact measurableSet_le (continuous_abs.measurable.comp ((h.1 t).mono (B.F.le _) le_rfl))
      measurable_const
  refine ⟨A, hA, ?_, ?_⟩
  · intro n ω hω t ht
    have hh : ContinuousOn (σ ω) (Icc 0 p.T) := by
      by_contra hh
      exact hω.1 (hN hh)
    have hm : MapsTo (σ ω) s (Icc (-(n:ℝ)) n) := by
      intro u hu
      exact abs_le.mp (mem_iInter₂.mp hω.2 u hu)
    have hcl := hm.closure_of_continuousOn (hh.mono (closure_minimal hi isClosed_Icc))
    rw [isClosed_Icc.closure_eq] at hcl
    exact abs_le.mpr (hcl (hd ht))
  have he : ∀ᵐ ω ∂Q, ω ∉ N := by rw [ae_iff]; simpa using qN
  filter_upwards [he,hc] with ω hω hx
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
  exact ⟨hω, mem_iInter₂.mpr fun t ht => (Real.norm_eq_abs _).ge.trans ((hr t (hi ht)).trans hn)⟩

lemma probability_of_L1 [IsProbabilityMeasure Q] {f : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (f n) Q) (hn : ∀ n ω, 0 ≤ f n ω)
    (hl : Tendsto (fun n => ∫ ω, f n ω ∂Q) atTop (𝓝 0)) :
    TendstoInMeasure Q f atTop (fun _ => (0 : ℝ)) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
  have hh := hl.div_const ε
  rw [zero_div] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ hh
  intro n
  rw [le_div_iff₀ hε, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hn n)) (hi n) ε

theorem diagonal [IsProbabilityMeasure Q] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (ha : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ω ∈ A n) {f : ℕ → Ω → ℝ}
    (hf : ∀ n ω, 0 ≤ f n ω)
    (h : ∀ m, (∀ n, Integrable (f n) (Q.restrict (A m))) ∧
      Tendsto (fun n => ∫ ω in A m, f n ω ∂Q) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ ω ∂Q, Tendsto (fun n => f (k n) ω) atTop (𝓝 0) := by
  have aux (m : ℕ) : ∃ n ≥ m, (∫ ω in A m, f n ω ∂Q) < 1/((m:ℝ)+1) :=
    ((eventually_ge_atTop m).and ((tendsto_order.mp (h m).2).2 _ (by positivity))).exists
  choose k hk hlim using aux
  let Y := fun n => (A n).indicator (f (k n))
  have hi (n : ℕ) : Integrable (Y n) Q := (integrable_indicator_iff (hA n)).mpr ((h n).1 (k n))
  have hn (n : ℕ) (ω : Ω) : 0 ≤ Y n ω := indicator_nonneg (fun _ _ => hf _ _) _
  have hl : Tendsto (fun n => ∫ ω, Y n ω ∂Q) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg (hn n)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    unfold Y
    rw [integral_indicator (hA n)]
    exact (hlim n).le
  obtain ⟨ns,hm,hs⟩ := (probability_of_L1 hi hn hl).exists_seq_tendsto_ae
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  refine ⟨k ∘ ns, ht.comp hm.tendsto_atTop, ?_⟩
  filter_upwards [ha,hs] with ω hω hy
  apply hy.congr'
  filter_upwards [hm.tendsto_atTop.eventually hω] with n hmem
  exact indicator_of_mem hmem _

end DirectSV
