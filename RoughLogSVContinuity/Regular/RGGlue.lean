import RoughLogSVContinuity.Regular.RGEnvelope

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
variable {p : Coeff} {hB : IsBrownianFamily B ℱ μ}
  {X Y : Vol Ω} {Z : ℕ → Vol Ω}

def Stable (p : Coeff) (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (Z : ℕ → Vol Ω) (X : Vol Ω) :=
  (∀ n : ℕ, CutEq p n hB T (Z n)) ∧ Nice ℱ (coord X) ∧
    Nonnegative μ T (coord X) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ t ≤ T, X t ω = Z n t ω ∧ ‖Z n t ω‖ ≤ n

lemma agree (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hz : ∀ n : ℕ, CutEq p n hB T (Z n))
    (hb : ∀ n ω t, t ≤ T → 0 ≤ coord (Z n) t ω ∧ ‖Z n t ω‖ ≤ ‖Y t ω‖)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) (ht : ∀ ω, τ ω ≤ T)
    {n m : ℕ} (hn : ∀ ω s, 0 < s → s ≤ τ ω → ‖Y s ω‖ ≤ n) (hm : n ≤ m) :
    ∀ᵐ ω ∂μ, τ ω = T → ∀ t ≤ T, Z n t ω = Z m t ω := by
  have hb' (i : ℕ) (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (hu : s ≤ τ ω) :
      ‖Z i s ω‖ ≤ (n:ℝ) :=
    (hb i ω s (hu.trans (ht ω))).2.trans (hn ω s hs hu)
  obtain ⟨L,hL⟩ := (clipped_lipschitz p n).exists_lipschitzWith T
  have step := IsVolterraSolution.eq_before hw (kernel_ok p).measurable
      ((kernel_ok p).lintegral_sq_ne_top T) hτ ht (n+n)
      (fun ω s hs hu => (norm_sub_le (Z n s ω) (Z m s ω)).trans
        ((add_le_add (hb' n ω s hs hu) (hb' m ω s hs hu)).trans_eq (Nat.cast_add _ _).symm))
      L (by
        intro s ω hs hu
        have h := hL s (hu.trans (ht ω))
        have ha : bc p m s (Z m s ω) = bc p n s (Z m s ω) := by
          rw [cut_agrees p m _ _ ((hb' m ω s hs hu).trans (Nat.cast_le.mpr hm)),
            cut_agrees p n _ _ (hb' m ω s hs hu)]
        rw [ha]
        exact ⟨enorm_sub_le_of_lipschitzWith h.1 _ _,enorm_sub_le_of_lipschitzWith h.2 _ _⟩)
      (hz n) (hz m)
  let g := fun i t ω => if τ ω = T then coord (Z i) t ω else 0
  have hg (i : ℕ) (ω : Ω) : Continuous fun t => g i t ω := by
    by_cases h : τ ω = T
    · simp only [g,ite_eq_left h,coord]
      exact (continuous_apply ()).comp ((hz i).continuous ω)
    · simp only [g,ite_eq_right h,continuous_const]
  have he (t : ℝ≥0) (hu : t ≤ T) : g n t =ᵐ[μ] g m t := by
    rcases (zero_le (a := t)).eq_or_lt with rfl|hs
    · filter_upwards [(hz n).zero_ae hw,(hz m).zero_ae hw] with ω h h'
      simp only [g,coord,h,h']
    filter_upwards [step _ hs hu] with ω h
    by_cases h' : τ ω = T
    · simp only [g,coord,sub_eq_zero.mp (h (hu.trans_eq h'.symm))]
    · simp only [g,ite_eq_right h']
  filter_upwards [ae_forall_eq_of_continuousOn T
    (ae_of_all _ fun ω => (hg n ω).continuousOn)
    (ae_of_all _ fun ω => (hg m ω).continuousOn) he] with ω h hτ' t ht'
  funext i
  simpa only [g,ite_eq_left hτ',coord] using h t ht'

theorem stable_exists (p : Coeff) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0) :
    ∃ Z X, Stable p hB T Z X := by
  obtain ⟨Y,Z,hy,hc,hz,hb⟩ := Euler.bounded_family p hB hw h0 T
  obtain ⟨τ,hτ,hT,hn,he⟩ := exists_isStop_norm_le hy hc T
  have pair (n m : ℕ) : ∀ᵐ ω ∂μ, n ≤ m → τ n ω = T → ∀ t ≤ T, Z n t ω = Z m t ω := by
    by_cases h : n ≤ m
    · exact (agree hw hz hb (hτ n) (hT n) (hn n) h).mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ h' => (h h').elim
  obtain ⟨G,hG,hN,hg⟩ := ItoLocalMartingale.exists_nullsAlg_of_ae
    (ae_all_iff.mpr fun n => ae_all_iff.mpr (pair n))
  choose k hk using fun ω => (he ω).exists
  let X : Vol Ω := fun s => G.indicator (fun ω => Z (k ω) (min s T) ω)
  have heq (ω : Ω) (h : ω ∈ G) (n : ℕ) (hu : k ω ≤ n) (t : ℝ≥0) (ht : t ≤ T) :
      X t ω = Z n t ω := by
    simp only [X,indicator_of_mem h,min_eq_left ht]
    exact hg ω h (k ω) n hu (hk ω) t ht
  have had : StronglyAdapted ℱ X := by
    intro s
    have ha (n : ℕ) : StronglyMeasurable[ℱ s] (G.indicator (Z n (min s T))) :=
      (((hz n).adapted _).mono (ℱ.mono (min_le_left s T))).indicator (ℱ.mono zero_le _ (h0 _ hG))
    have hl : Tendsto (fun n => G.indicator (Z n (min s T))) atTop (𝓝 (X s)) := by
      apply tendsto_pi_nhds.mpr
      intro ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (k ω)] with n h
      by_cases hω : ω ∈ G
      · simp only [X,indicator_of_mem hω]
        exact hg ω hω _ _ h (hk ω) _ (min_le_right s T)
      · simp only [X,indicator_of_notMem hω]
    let : MeasurableSpace Ω := ℱ s
    exact (measurable_of_tendsto_metrizable (fun n => (ha n).measurable) hl).stronglyMeasurable
  have hxc (ω : Ω) : Continuous fun t => coord X t ω := by
    by_cases h : ω ∈ G
    · simp only [coord,X,indicator_of_mem h]
      exact ((continuous_apply ()).comp ((hz (k ω)).continuous ω)).comp
        (continuous_id.min continuous_const)
    · simp only [coord,X,indicator_of_notMem h,Pi.zero_apply,continuous_const]
  have hga : ∀ᵐ ω ∂μ, ω ∈ G := ae_iff.mpr hN
  refine ⟨Z,X,hz,⟨fun s => (continuous_apply ()).comp_stronglyMeasurable (had s),hxc⟩,?_,?_⟩
  · filter_upwards [hga] with ω h t ht
    rw [coord,heq ω h _ le_rfl _ ht]
    exact (hb _ ω t ht).1
  filter_upwards [hga] with ω h
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hc ω).continuousOn
  filter_upwards [eventually_ge_atTop (k ω), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop R)] with n h1 h2 t ht
  exact ⟨heq ω h n h1 t ht,(hb _ _ _ ht).2.trans ((hR t ⟨zero_le,ht⟩).trans h2)⟩
end RegularSV
