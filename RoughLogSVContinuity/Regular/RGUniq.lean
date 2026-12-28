import RoughLogSVContinuity.Regular.RGModel

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal
noncomputable section
namespace RegularSV
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

theorem vol_unique (p : Coeff) {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {X Y : Vol Ω}
    (hx : VEq p hB T X) (hy : VEq p hB T Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  let Z := fun t ω => (X t ω, Y t ω, X t ω - Y t ω)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    (hx.adapted t).prodMk ((hy.adapted t).prodMk ((hx.adapted t).sub (hy.adapted t)))
  have hZc (ω : Ω) : Continuous fun t => Z t ω :=
    (hx.continuous ω).prodMk ((hy.continuous ω).prodMk ((hx.continuous ω).sub (hy.continuous ω)))
  obtain ⟨τ,hτ,hT,hb,he⟩ := exists_isStop_norm_le hZa hZc T
  have step (n : ℕ) : ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂μ, t ≤ τ n ω → X t ω - Y t ω = 0 := by
    obtain ⟨L,hL⟩ := (clipped_lipschitz p n).exists_lipschitzWith T
    have hbound (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (hu : s ≤ τ n ω) :
        ‖X s ω‖ ≤ n ∧ ‖Y s ω‖ ≤ n ∧ ‖X s ω - Y s ω‖ ≤ n := by
      simpa only [Z, Prod.norm_def, max_le_iff] using hb n ω s hs hu
    refine IsVolterraSolution.eq_before hw (kernel_ok p).measurable
      ((kernel_ok p).lintegral_sq_ne_top T) (hτ n) (hT n) n
      (fun ω s hs hu => (hbound ω s hs hu).2.2) L ?_ hx hy
    intro s ω hs hu
    have hh := hL s (hu.trans (hT n ω))
    obtain ⟨h1,h2,_⟩ := hbound ω s hs hu
    rw [← cut_agrees p n s (X s ω) h1, ← cut_agrees p n s (Y s ω) h2]
    exact ⟨enorm_sub_le_of_lipschitzWith hh.1 _ _, enorm_sub_le_of_lipschitzWith hh.2 _ _⟩
  have hp (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, X t ω = Y t ω := by
    rcases (zero_le (a := t)).eq_or_lt with rfl | ht0
    · exact (hx.zero_ae hw).trans (hy.zero_ae hw).symm
    filter_upwards [ae_all_iff.mpr fun n => step n t ht0 ht] with ω h
    obtain ⟨n,hn⟩ := (he ω).exists
    exact sub_eq_zero.mp (h n (ht.trans_eq hn.symm))
  have hh := ae_forall_eq_of_continuousOn (μ := μ) (X := coord X) (Y := coord Y) T
    (ae_of_all _ fun ω => ((continuous_apply ()).comp (hx.continuous ω)).continuousOn)
    (ae_of_all _ fun ω => ((continuous_apply ()).comp (hy.continuous ω)).continuousOn)
    (fun t ht => (hp t ht).mono fun _ h => congrFun h ())
  filter_upwards [hh] with ω h t ht
  exact funext fun i => by cases i; exact h t ht

theorem nice_vol {p : Coeff} {hB : IsBrownianFamily B ℱ μ} {X : Vol Ω}
    (hx : VEq p hB T X) : Nice ℱ (coord X) :=
  ⟨fun t => (continuous_apply ()).comp_stronglyMeasurable (hx.adapted t),
    fun ω => (continuous_apply ()).comp (hx.continuous ω)⟩

theorem joint_unique (p : Coeff) {hB : IsBrownianFamily B ℱ μ}
    (hw : ∀ j ω, Continuous fun t => B j t ω) {X Y : Vol Ω} {S₀ : ℝ} {S S' : Proc Ω}
    (hx : VEq p hB T X) (hy : VEq p hB T Y)
    (hs : PEq hB T S₀ (coord X) S) (hs' : PEq hB T S₀ (coord Y) S') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω ∧ S t ω = S' t ω := by
  have hxy := vol_unique p hw hx hy
  have hsx : PEq hB T S₀ (coord X) S' := by
    refine ⟨hs'.1, hs'.2.congr (ae_of_all _ fun _ _ _ => rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩
    intro j
    filter_upwards [hxy] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [priceNoise,coord,hω s hs.2]
  filter_upwards [hxy, price_unique hw (nice_vol hx) hs hsx] with ω h h' t ht
  exact ⟨h t ht,h' t ht⟩

end RegularSV
