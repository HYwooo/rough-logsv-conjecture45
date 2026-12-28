import RoughLogSV.Singular.Fubini
import RoughLogSV.Singular.Shift

/-!
# Singular resolvent inversion without a simultaneous Volterra equation

`RoughLogSVSingularFubini.resolvent_inversion_ae_forall_of_stochastic_convolution` assumed a
simultaneous-in-time Volterra equation `∀ᵐ ω, ∀ t ≤ T, ...`, stronger than the per-time equation
supplied by `IsVolterraSolution.equation` (`∀ t, ∀ᵐ ω, ...`).

Here we derive the resolvent inversion from `IsVolterraSolution` alone, using Fubini in time to
turn the per-time equation into an almost-everywhere-in-time statement for almost every path.
Because the singular Volterra stochastic convolution `convolvedMartingale` is only described by
its values for each time separately in `IsVolterraSolution`, its joint measurability in `(t, ω)` is
isolated as an explicit hypothesis; the per-time inversion itself is also proved cleanly under a
timewise equation hypothesis. The final conclusion is upgraded to all times simultaneously using
the continuity of both sides in `t`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RoughLogSVSingularNoSimultaneous

open RoughLogSVConjecture45 RoughLogSVAssembly RoughLogSVStochastic RoughLogSVModel
  RoughLogSVModel.RoughVolterraModel RoughLogSVStep2 RoughLogSVSingularFubini
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
  MathFinLib.AdaptedDrift
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc
  measurePreserving_sub_left_timeMeasure)

/-! ### Joint measurability helpers -/

/-- Joint measurability of a continuous adapted scalar coordinate. -/
lemma measurable_uncurry_X_coord
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Unit → ℝ}
    (hXad : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t => X t ω) :
    Measurable (Function.uncurry fun t (ω : Ω) => X t ω ()) := by
  have hXpred : IsStronglyPredictable ℱ X :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hXad fun ω _ =>
      (hXc ω).continuousWithinAt
  have hm : Measurable (Function.uncurry X) :=
    (hXpred.mono ℱ.predictable_le_prod).measurable
  have hcomp : Measurable fun p : ℝ≥0 × Ω => (Function.uncurry X p) () :=
    (measurable_pi_apply ()).comp hm
  have hEq : (Function.uncurry fun t (ω : Ω) => X t ω ()) =
      fun p : ℝ≥0 × Ω => (Function.uncurry X p) () := by
    funext p
    rfl
  rw [hEq]
  exact hcomp

/-- Joint measurability of the Volterra drift parameter `(u,ω) ↦ ∫₀ᵘ K(u-s) b(s,X_s(ω)) ds`.
The integral is written on the fixed horizon `[0,T]` using an indicator in `s ≤ u`. -/
lemma measurable_volterraDrift_param
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {α : ℝ}
    {X : ℝ≥0 → Ω → Unit → ℝ}
    (hXad : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t => X t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ()) :
    Measurable (Function.uncurry fun u (ω : Ω) =>
      ∫ s in Ioc 0 T,
        (if s ≤ u then fractionalKernel α (u - s) * b s (X s ω) () else 0)
        ∂timeMeasure) := by
  have hXmeas : Measurable (Function.uncurry fun s (ω : Ω) => X s ω ()) :=
    measurable_uncurry_X_coord hXad hXc
  let F : (ℝ≥0 × Ω) × ℝ≥0 → ℝ := fun p =>
    if p.2 ≤ p.1.1 then fractionalKernel α (p.1.1 - p.2) * b p.2 (X p.2 p.1.2) () else 0
  have hcond : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ≥0 | p.2 ≤ p.1.1} :=
    measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
  have hk : Measurable fun p : (ℝ≥0 × Ω) × ℝ≥0 => fractionalKernel α (p.1.1 - p.2) :=
    (fractionalKernel_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub measurable_snd)
  have hmap : Measurable fun p : (ℝ≥0 × Ω) × ℝ≥0 => (p.2, p.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hXpred : IsStronglyPredictable ℱ X :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hXad fun ω _ =>
      (hXc ω).continuousWithinAt
  have hXvec : Measurable (Function.uncurry X) :=
    (hXpred.mono ℱ.predictable_le_prod).measurable
  have hmXvec : Measurable fun p : (ℝ≥0 × Ω) × ℝ≥0 => X p.2 p.1.2 := by
    have h := hXvec.comp hmap
    have hfun : (Function.uncurry X) ∘
        (fun p : (ℝ≥0 × Ω) × ℝ≥0 => (p.2, p.1.2)) =
        (fun p : (ℝ≥0 × Ω) × ℝ≥0 => X p.2 p.1.2) := by
      funext (p : (ℝ≥0 × Ω) × ℝ≥0)
      rfl
    rw [hfun] at h
    exact h
  have hb : Measurable fun p : (ℝ≥0 × Ω) × ℝ≥0 => b p.2 (X p.2 p.1.2) () :=
    hb_cont.measurable.comp (measurable_snd.prodMk hmXvec)
  have hF : StronglyMeasurable F :=
    (Measurable.ite hcond (hk.mul hb) measurable_const).stronglyMeasurable
  have hint : StronglyMeasurable fun q : ℝ≥0 × Ω =>
      ∫ s, F (q, s) ∂(timeMeasureT T) :=
    hF.integral_prod_right' (ν := timeMeasureT T)
  have hEq : (Function.uncurry fun u (ω : Ω) =>
      ∫ s in Ioc 0 T,
        (if s ≤ u then fractionalKernel α (u - s) * b s (X s ω) () else 0) ∂timeMeasure) =
      fun q : ℝ≥0 × Ω => ∫ s, F (q, s) ∂(timeMeasureT T) := by
    funext q
    rw [Function.uncurry_apply_pair, timeMeasureT]
  rw [hEq]
  exact hint.measurable

/-- For a fixed horizon `t ≤ T`, the per-time Volterra equation of `hSol` holds for
`timeMeasure`-almost every `u ∈ (0,t]`, for `μ`-almost every path. The proof uses Fubini in the
time variable; joint measurability of `convolvedMartingale` and of the forcing `g` is assumed. -/
lemma ae_timewise_volterra_equation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hg_meas : Measurable (Function.uncurry fun u (ω : Ω) => g u ω ()))
    (hM_meas : Measurable (Function.uncurry fun u (ω : Ω) =>
      convolvedMartingale hSol u ω))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t),
      X u ω () - g u ω () =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
          + convolvedMartingale hSol u ω := by
  let D' : ℝ≥0 → Ω → ℝ := fun u ω =>
    ∫ s in Ioc 0 T,
      (if s ≤ u then fractionalKernel α (u - s) * b s (X s ω) () else 0) ∂timeMeasure
  have hXmeas : Measurable (Function.uncurry fun u (ω : Ω) => X u ω ()) :=
    measurable_uncurry_X_coord hSol.adapted hSol.continuous
  have hDmeas : Measurable (Function.uncurry D') :=
    measurable_volterraDrift_param hSol.adapted hSol.continuous hb_cont
  let P : ℝ≥0 → Ω → Prop := fun u ω =>
    X u ω () - g u ω () = D' u ω + convolvedMartingale hSol u ω
  have hSet : MeasurableSet {p : ℝ≥0 × Ω | P p.1 p.2} := by
    have hL : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2 () - g p.1 p.2 () :=
      hXmeas.sub hg_meas
    have hR : Measurable fun p : ℝ≥0 × Ω =>
        D' p.1 p.2 + convolvedMartingale hSol p.1 p.2 :=
      hDmeas.add hM_meas
    exact measurableSet_eq_fun hL hR
  have hD'_eq : ∀ u (ω : Ω), u ≤ T →
      D' u ω = volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u := by
    intro u ω huT
    have hsub : Ioc (0 : ℝ≥0) u ⊆ Ioc (0 : ℝ≥0) T := Ioc_subset_Ioc_right huT
    calc
      D' u ω = ∫ s in Ioc 0 T,
          (Ioc 0 u).indicator
            (fun s : ℝ≥0 => fractionalKernel α (u - s) * b s (X s ω) ()) s ∂timeMeasure := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        by_cases hsu : s ≤ u
        · have hmem : s ∈ Ioc 0 u := ⟨hs.1, hsu⟩
          simp [Set.indicator_of_mem hmem, hsu]
        · have hnot : s ∉ Ioc 0 u := fun h => hsu h.2
          simp [hsu]
      _ = ∫ s in Ioc 0 u,
            fractionalKernel α (u - s) * b s (X s ω) () ∂timeMeasure := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      _ = volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u := rfl
  have hEqTime : ∀ᵐ u ∂(timeMeasureT T), ∀ᵐ ω ∂μ, P u ω := by
    rw [timeMeasureT, ae_restrict_iff' measurableSet_Ioc]
    apply ae_of_all
    intro u hu
    filter_upwards [hSol.equation u hu.2] with ω hω
    have hω := hω ()
    have hD : (∫ s in Ioc 0 u,
        convCoeff (fractionalKernel α) b u s (X s ω) () ∂timeMeasure) = D' u ω := by
      rw [hD'_eq u ω hu.2]
      simp [convCoeff, volterraDrift]
    have hM : (∑ j, localItoMod (hB.filtered j)
        (hSol.diffusion u hu.2 () j) u ω) = convolvedMartingale hSol u ω := by
      simp [convolvedMartingale, hu.2]
    rw [hD, hM] at hω
    dsimp only [P]
    linarith
  have hProd : ∀ᵐ p ∂((timeMeasureT T).prod μ), P p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae (μ := timeMeasureT T) (ν := μ) hSet).2 hEqTime
  have hProdRestr : ∀ᵐ p ∂((timeMeasureT t).prod μ), P p.1 p.2 := by
    have hres : timeMeasureT t = (timeMeasureT T).restrict (Ioc (0 : ℝ≥0) t) := by
      simp only [timeMeasureT]
      rw [Measure.restrict_restrict measurableSet_Ioc]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · intro hx; exact ⟨hx, ⟨hx.1, hx.2.trans ht⟩⟩
      · intro hx; exact hx.1
    rw [hres, Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_of_ae hProd
  have hTimeFirst : ∀ᵐ u ∂(timeMeasureT t), ∀ᵐ ω ∂μ, P u ω :=
    (Measure.ae_prod_iff_ae_ae (μ := timeMeasureT t) (ν := μ) hSet).1 hProdRestr
  have hIter : ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t), P u ω :=
    (Measure.ae_ae_comm (μ := timeMeasureT t) (ν := μ) hSet).1 hTimeFirst
  filter_upwards [hIter] with ω hω
  filter_upwards [hω, ae_restrict_mem (μ := timeMeasure) (s := Ioc (0 : ℝ≥0) t)
    measurableSet_Ioc] with u hu huIoc
  dsimp only [P] at hu
  have huT : u ≤ T := huIoc.2.trans ht
  rw [hD'_eq u ω huT] at hu
  exact hu

/-- **Per-time singular resolvent inversion from a timewise Volterra equation.** For each fixed
`t ≤ T`, the almost-everywhere-in-time Volterra equation suffices for the stochastic resolvent
inversion. No simultaneous-in-time equation is used. -/
theorem resolvent_inversion_perTime_of_timewise_equation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hTimeEq : ∀ t ≤ T, ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t),
      X u ω () - g u ω () =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
          + convolvedMartingale hSol u ω)
    (hStoch : StochasticConvolutionIdentity hSol hσ_cont) :
    ∀ t ≤ T, ∀ᵐ ω ∂μ,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
  intro t ht
  have hmp : MeasurePreserving (fun r : ℝ≥0 => t - r)
      (timeMeasureT t) (timeMeasureT t) :=
    measurePreserving_sub_left_timeMeasure t
  filter_upwards [hTimeEq t ht, hStoch t ht] with ω hEq_u hStochω
  let D : ℝ≥0 → ℝ := fun u =>
    volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
  let M : ℝ≥0 → ℝ := fun u => convolvedMartingale hSol u ω
  have hEq_r : ∀ᵐ r ∂(timeMeasureT t),
      X (t - r) ω () - g (t - r) ω () = D (t - r) + M (t - r) :=
    hmp.quasiMeasurePreserving.ae hEq_u
  have hXc : Continuous fun u : ℝ≥0 => X u ω () :=
    (continuous_apply ()).comp (hSol.continuous ω)
  have hXg_cont : ContinuousOn (fun u : ℝ≥0 => X u ω () - g u ω ()) (Icc 0 T) :=
    (hXc.sub (hg_cont ω)).continuousOn
  have hf_cont : ContinuousOn (fun s : ℝ≥0 => b s (X s ω) ()) (Icc 0 T) :=
    (hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))).continuousOn
  have hD_int : Integrable (fun r : ℝ≥0 => resolventDensity α r * D (t - r))
      (timeMeasureT t) := by
    have h := integrable_resolventDensity_mul_volterraDrift hα0 hα1 hf_cont ht
    simpa [D, timeMeasureT] using h
  have hXg_int : Integrable (fun r : ℝ≥0 =>
      resolventDensity α r * (X (t - r) ω () - g (t - r) ω ())) (timeMeasureT t) := by
    have h := integrableOn_kernel_mul_comp_sub (k := resolventDensity α) (T := T)
      (integrableOn_resolventDensity hα1 T) hXg_cont ht
    change Integrable _ (timeMeasureT t)
    exact h.integrable
  have hM_eq_ae : (fun r : ℝ≥0 => resolventDensity α r * M (t - r)) =ᵐ[timeMeasureT t]
      fun r => resolventDensity α r * (X (t - r) ω () - g (t - r) ω ())
        - resolventDensity α r * D (t - r) := by
    filter_upwards [hEq_r] with r hr
    dsimp only [M]
    rw [hr]
    ring
  have hM_int : Integrable (fun r : ℝ≥0 => resolventDensity α r * M (t - r))
      (timeMeasureT t) :=
    (hXg_int.sub hD_int).congr hM_eq_ae.symm
  have hSplit : (∫ r, resolventDensity α r * (X (t - r) ω () - g (t - r) ω ())
        ∂(timeMeasureT t)) =
      (∫ r, resolventDensity α r * D (t - r) ∂(timeMeasureT t))
        + ∫ r, resolventDensity α r * M (t - r) ∂(timeMeasureT t) := by
    have h1 : (∫ r, resolventDensity α r * (X (t - r) ω () - g (t - r) ω ())
          ∂(timeMeasureT t)) =
        ∫ r, resolventDensity α r * (D (t - r) + M (t - r)) ∂(timeMeasureT t) := by
      refine integral_congr_ae ?_
      filter_upwards [hEq_r] with r hr
      rw [hr]
    have h2 : (∫ r, resolventDensity α r * (D (t - r) + M (t - r)) ∂(timeMeasureT t)) =
        ∫ r, (resolventDensity α r * D (t - r) + resolventDensity α r * M (t - r))
          ∂(timeMeasureT t) := by
      refine integral_congr_ae ?_
      filter_upwards with r
      ring
    rw [h1, h2, integral_add hD_int hM_int]
  have hD_conv : (∫ r, resolventDensity α r * D (t - r) ∂(timeMeasureT t)) =
      ∫ s in Ioc 0 t, b s (X s ω) () ∂timeMeasure := by
    have h := resolventConv_volterraDrift_fractionalKernel_eq (α := α) hα0 hα1
      (T := T) (f := fun s : ℝ≥0 => b s (X s ω) ()) hf_cont ht
    simpa [D, resolventConv, hα1, timeMeasureT] using h
  have hM_conv : (∫ r, resolventDensity α r * M (t - r) ∂(timeMeasureT t)) =
      ∑ j, localItoMod (hB.filtered j)
        (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω := by
    simpa [M, timeMeasureT] using hStochω
  have hRes : resolventConv α (fun u => X u ω () - g u ω ()) t =
      (∫ s in Ioc 0 t, b s (X s ω) () ∂timeMeasure)
        + ∑ j, localItoMod (hB.filtered j)
            (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j) t ω := by
    dsimp only [resolventConv]
    rw [ite_eq_left hα1]
    change (∫ r, resolventDensity α r * (X (t - r) ω () - g (t - r) ω ())
      ∂(timeMeasureT t)) = _
    rw [hSplit, hD_conv, hM_conv]
  have hZeq := volterraSolutionZ_eq hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
  rw [hRes, hZeq]
  simp only [driftPath]


/-- **Simultaneous-in-time singular resolvent inversion from a timewise Volterra equation.**
The per-time inversion is upgraded to all times in `[0,T]` at once by continuity in `t`. -/
theorem resolvent_inversion_ae_forall_of_timewise_equation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hTimeEq : ∀ t ≤ T, ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t),
      X u ω () - g u ω () =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
          + convolvedMartingale hSol u ω)
    (hStoch : StochasticConvolutionIdentity hSol hσ_cont) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
  have hper := resolvent_inversion_perTime_of_timewise_equation hα0 hα1 hb_cont hσ_cont
    hg_cont hSol hTimeEq hStoch
  have hZcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t =>
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω)
      (Icc 0 T) := by
    have hLocCont : ∀ᵐ ω ∂μ, ∀ j, ContinuousOn (fun t =>
        localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
          t ω) (Icc 0 T) :=
      ae_all_iff.2 fun j =>
        localItoMod_continuousOn (hB.filtered j) (hBc j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
    filter_upwards [hLocCont] with ω hω
    have ha_path : Continuous fun s : ℝ≥0 => b s (X s ω) () :=
      hb_cont.comp (continuous_id.prodMk (hSol.continuous ω))
    have hInt : IntegrableOn (fun s : ℝ≥0 => b s (X s ω) ())
        (Ioc 0 T) timeMeasure :=
      ha_path.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hdrift : ContinuousOn (fun t => driftPath (fun s ω => b s (X s ω) ()) t ω)
        (Icc 0 T) := by
      simpa only [driftPath] using AdaptedDrift.continuousOn_setIntegral_Ioc (T := T) hInt
    have hsum : ContinuousOn (fun t => ∑ j,
        localItoMod (hB.filtered j)
          (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
          t ω) (Icc 0 T) :=
      continuousOn_finsetSum _ fun j _ => hω j
    have hcont := hdrift.add hsum
    have hgoal : (fun t =>
        volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω) =
        fun t => driftPath (fun s ω => b s (X s ω) ()) t ω
          + ∑ j, localItoMod (hB.filtered j)
              (volterraSquareIntegrable (T := T) hSol.adapted hSol.continuous hσ_cont j)
              t ω := by
      funext t
      exact volterraSolutionZ_eq hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω
    rw [hgoal]
    exact hcont.congr (fun t _ => rfl)
  have hRcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t =>
      resolventConv α (fun u => X u ω () - g u ω ()) t) (Icc 0 T) := by
    filter_upwards with ω
    have hXc : Continuous fun t : ℝ≥0 => X t ω () :=
      (continuous_apply ()).comp (hSol.continuous ω)
    have hFc : ContinuousOn (fun u : ℝ≥0 => X u ω () - g u ω ()) (Icc 0 T) :=
      (hXc.sub (hg_cont ω)).continuousOn
    exact continuousOn_resolventConv hα1 hFc
  exact ae_forall_eq_of_continuousOn T hZcont hRcont hper

/-- **Singular resolvent inversion from `IsVolterraSolution` alone**, assuming the joint
measurability of the singular stochastic convolution `convolvedMartingale` and of the forcing.
The per-time equation is lifted to a timewise a.e. equation by Fubini, then inverted per time and
upgraded to all times simultaneously by continuity. -/
theorem resolvent_inversion_ae_forall_of_stochastic_convolution_noSimultaneous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hg_meas : Measurable (Function.uncurry fun u (ω : Ω) => g u ω ()))
    (hM_meas : Measurable (Function.uncurry fun u (ω : Ω) =>
      convolvedMartingale hSol u ω))
    (hStoch : StochasticConvolutionIdentity hSol hσ_cont) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
  have hTimeEq : ∀ t ≤ T, ∀ᵐ ω ∂μ, ∀ᵐ u ∂(timeMeasureT t),
      X u ω () - g u ω () =
        volterraDrift (fractionalKernel α) (fun s => b s (X s ω) ()) u
          + convolvedMartingale hSol u ω :=
    fun t ht => ae_timewise_volterra_equation hb_cont hSol hg_meas hM_meas ht
  exact resolvent_inversion_ae_forall_of_timewise_equation hα0 hα1 hBc hb_cont hσ_cont
    hg_cont hSol hTimeEq hStoch


/-- **Constant-forcing special case**: if `g` is a constant scalar forcing, only joint
measurability of the singular stochastic convolution `convolvedMartingale` remains as a
regularity hypothesis. -/
theorem resolvent_inversion_ae_forall_of_stochastic_convolution_noSimultaneous_const_g
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hBc : ∀ j ω, Continuous fun t => B j t ω)
    {b : ℝ≥0 → (Unit → ℝ) → Unit → ℝ}
    {σc : ℝ≥0 → (Unit → ℝ) → Unit → J → ℝ}
    {g X : ℝ≥0 → Ω → Unit → ℝ} {c : ℝ}
    (hb_cont : Continuous fun p : ℝ≥0 × (Unit → ℝ) => b p.1 p.2 ())
    (hσ_cont : ∀ j, Continuous fun p : ℝ≥0 × (Unit → ℝ) => σc p.1 p.2 () j)
    (hg_cont : ∀ ω, Continuous fun t : ℝ≥0 => g t ω ())
    (hg_const : ∀ t ω, g t ω () = c)
    (hSol : IsVolterraSolution hB (convCoeff (fractionalKernel α) b)
      (convCoeff (fractionalKernel α) σc) T g X)
    (hM_meas : Measurable (Function.uncurry fun u (ω : Ω) =>
      convolvedMartingale hSol u ω))
    (hStoch : StochasticConvolutionIdentity hSol hσ_cont) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      volterraSolutionZ hB T b σc X hSol.adapted hSol.continuous hσ_cont t ω =
        resolventConv α (fun u => X u ω () - g u ω ()) t := by
  have hg_meas : Measurable (Function.uncurry fun u (ω : Ω) => g u ω ()) := by
    have hfun : (Function.uncurry fun u (ω : Ω) => g u ω ()) =
        fun _ : ℝ≥0 × Ω => c := by
      funext p
      exact hg_const p.1 p.2
    rw [hfun]
    exact measurable_const
  exact resolvent_inversion_ae_forall_of_stochastic_convolution_noSimultaneous
    hα0 hα1 hBc hb_cont hσ_cont hg_cont hSol hg_meas hM_meas hStoch


end RoughLogSVSingularNoSimultaneous

