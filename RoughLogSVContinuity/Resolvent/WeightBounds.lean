import RoughLogSVContinuity.Resolvent.GeneralKernel

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace General
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {δ s : ℝ}

def mass (g : G) (x : ℝ) := g.L.real (Icc 0 x)
def quotients (g : G) (δ : ℝ) : Set ℝ :=
  (fun s => g.W₂ s / (g.T-s)^2) '' Icc 0 (g.T-δ)
def Bsup (g : G) (δ : ℝ) := sSup (quotients g δ)
def loss (g : G) (s : ℝ) := g.W₂ s ^ 2 / (2 * g.q * (g.T-s)^2)

theorem eq25 (g : G) (s : ℝ) :
    g.W₂ s = 2 * ∫ r in Icc 0 (g.T-s), (g.T-s-r) ∂g.L := rfl

theorem eq28 (g : G) (hs : s ∈ Icc 0 (g.T/4)) :
    0 < (g.T/2)*mass g (g.T/2) ∧
    (g.T/2)*mass g (g.T/2) ≤ 2 * ∫ r in Icc 0 (g.T/2), (g.T-s-r) ∂g.L ∧
    (2 * ∫ r in Icc 0 (g.T/2), (g.T-s-r) ∂g.L) ≤ g.W₂ s := by
  have ht := g.hT_pos
  have hsub : Icc 0 (g.T/2) ⊆ Icc 0 (g.T-s) := Icc_subset_Icc_right (by linarith [hs.2])
  have hi : IntegrableOn (fun r => g.T-s-r) (Icc 0 (g.T-s)) g.L := by
    have : IsFiniteMeasure (g.L.restrict (Icc 0 (g.T-s))) :=
      isFiniteMeasure_restrict.mpr (g.L_fin_subset (Icc_subset_Icc_right (sub_le_self _ hs.1)))
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr
      (g.L_fin_subset (Icc_subset_Icc_right (sub_le_self _ hs.1))))
      (continuous_const.sub continuous_id).aestronglyMeasurable g.T ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
    linarith [hs.1,hr.1]
  have : IsFiniteMeasure (g.L.restrict (Icc 0 (g.T/2))) :=
    isFiniteMeasure_restrict.mpr (g.L_fin_subset (Icc_subset_Icc_right (by linarith)))
  refine ⟨mul_pos (half_pos ht) g.L_half_pos,?_,?_⟩
  · have h : (∫ _ in Icc 0 (g.T/2), g.T/4 ∂g.L) ≤
        ∫ r in Icc 0 (g.T/2), (g.T-s-r) ∂g.L :=
      setIntegral_mono_on (integrable_const _) (hi.mono_set hsub) measurableSet_Icc
        (fun r hr => by linarith [hs.2,hr.2])
    rw [setIntegral_const,smul_eq_mul] at h
    unfold mass
    linarith
  rw [eq25]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hr => sub_nonneg.mpr hr.2)
    (Eventually.of_forall fun _ h => hsub h)) (by norm_num)

theorem leading_mass (g : G) :
    0 < g.T^2/8 * mass g (g.T/2) ∧ g.T^2/8 * mass g (g.T/2) ≤ g.I₀ := by
  have ht := g.hT_pos
  have h₀ : 0 ≤ g.T/4 := by linarith
  have h₁ : g.T/4 ≤ g.T := by linarith
  have hi : IntervalIntegrable g.W₂ volume 0 (g.T/4) :=
    (g.W₂_continuousOn.mono (by rw [uIcc_of_le h₀]; exact Icc_subset_Icc_right h₁)).intervalIntegrable
  have hj : IntervalIntegrable g.W₂ volume (g.T/4) g.T :=
    (g.W₂_continuousOn.mono (by rw [uIcc_of_le h₁]; exact Icc_subset_Icc_left h₀)).intervalIntegrable
  refine ⟨mul_pos (by positivity) g.L_half_pos,?_⟩
  rw [GeneralKernelParams.I₀,← intervalIntegral.integral_add_adjacent_intervals hi hj]
  refine le_add_of_le_of_nonneg ?_ (intervalIntegral.integral_nonneg h₁ fun u _ => g.W₂_nonneg u)
  have he : g.T^2/8 * mass g (g.T/2) =
      ∫ _ in (0:ℝ)..(g.T/4), g.T/2 * mass g (g.T/2) := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  rw [he]
  exact intervalIntegral.integral_mono_on h₀ intervalIntegrable_const hi fun u hu =>
    (eq28 g hu).2.1.trans (eq28 g hu).2.2

theorem eq29 (g : G) (hs : s ∈ Icc 0 g.T) :
    0 ≤ g.W₂ s ∧ g.W₂ s ≤ 2*(g.T-s)*mass g (g.T-s) :=
  ⟨g.W₂_nonneg s,g.W₂_le hs⟩

lemma quotient_bound (g : G) (hδ : δ ∈ Ioo 0 g.T) :
    ∀ x ∈ quotients g δ, x ≤ g.B_bound δ := by
  rintro _ ⟨s,hs,rfl⟩
  exact (div_le_iff₀ (sq_pos_of_pos (show 0 < g.T-s by linarith [hs.2,hδ.1]))).mpr
    (g.B_bound_valid hδ hs.1 hs.2)

theorem eq26 (g : G) (hδ : δ ∈ Ioo 0 g.T) :
    (quotients g δ).Nonempty ∧ BddAbove (quotients g δ) ∧
    Bsup g δ ≤ 2 * mass g g.T / δ ∧
    ∀ s ∈ Icc 0 (g.T-δ), g.W₂ s / (g.T-s)^2 ≤ Bsup g δ := by
  have hn := (nonempty_Icc.mpr (sub_nonneg.mpr hδ.2.le)).image (fun s => g.W₂ s/(g.T-s)^2)
  have hb : BddAbove (quotients g δ) := ⟨_,quotient_bound g hδ⟩
  exact ⟨hn,hb,csSup_le hn (quotient_bound g hδ),fun _ hs => le_csSup hb ⟨_,hs,rfl⟩⟩

theorem ratio_bound (g : G) (hs : s ∈ Ico 0 g.T) :
    g.W₂ s / (g.T-s) ≤ 2*mass g (g.T-s) := by
  rw [div_le_iff₀ (sub_pos.mpr hs.2),mul_right_comm]
  exact (eq29 g ⟨hs.1,hs.2.le⟩).2

theorem W_end (g : G) : g.W₂ g.T = 0 := by
  have h := eq29 g ⟨g.hT_pos.le,le_rfl⟩
  exact le_antisymm (by simpa using h.2) h.1

end General
