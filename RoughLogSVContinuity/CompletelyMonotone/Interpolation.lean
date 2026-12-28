import RoughLogSVContinuity.CompletelyMonotone.CMPrimitive
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Kernels
variable {K : ℝ → ℝ} {L μ ν : Measure ℝ} {x y t s T a b v q w η α : ℝ}

def testH (K : ℝ → ℝ) (t r : ℝ) := H K (t - max r 0)
def J (K : ℝ → ℝ) (L : Measure ℝ) (t : ℝ) := ∫ r, testH K t r ∂L

namespace Decreasing
variable (h : Decreasing K)
include h

def testBC (h : Decreasing K) (t : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨testH K t, h.contH.comp (continuous_const.sub (continuous_id.max continuous_const))⟩
    (H K t) (by
      have hb (r : ℝ) : testH K t r ∈ Icc 0 (H K t) := by
        refine ⟨?_,h.monoH (sub_le_self _ (le_max_right _ _))⟩
        rcases le_total (t-max r 0) 0 with he|he
        · exact le_of_eq (H_of_neg he).symm
        exact (H_zero K).symm.le.trans (h.monoH he)
      intro x y
      change dist (testH K t x) (testH K t y) ≤ _
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2])

lemma testInt (L : Measure ℝ) [IsFiniteMeasure L] (t : ℝ) : Integrable (testH K t) L :=
  (h.testBC t).integrable L

lemma Jcont (t : ℝ) : Continuous (fun L : FiniteMeasure ℝ => J K L t) := by
  exact continuous_iff_continuousAt.mpr (fun _ =>
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) (h.testBC t))

lemma past [IsFiniteMeasure L] (hm : ∀ᵐ r ∂L, r ∈ Icc 0 a)
    (hab : a < b) (ha : J K L a = a) (hb : J K L b = b) :
    ∀ t, b ≤ t → J K L t ≤ t := by
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · exact hb.le
  have hi : (t-b)*J K L a + (b-a)*J K L t ≤ (t-a)*J K L b := by
    unfold J
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((h.testInt L a).const_mul _) ((h.testInt L t).const_mul _)]
    refine integral_mono_ae (((h.testInt L a).const_mul _).add ((h.testInt L t).const_mul _))
      ((h.testInt L b).const_mul _) ?_
    filter_upwards [hm] with r hr
    have hx : a-r ∈ Ici (0:ℝ) := sub_nonneg.mpr hr.2
    have hz : t-r ∈ Ici (0:ℝ) := sub_nonneg.mpr (hr.2.trans (hab.le.trans ht.le))
    have hp := h.concH.neg.secant_mono_aux1 hx hz (show a-r < b-r by linarith) (by linarith)
    simp only [Pi.neg_apply] at hp
    simp only [testH,max_eq_left hr.1]
    linarith only [hp]
  rw [ha,hb] at hi
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith

/-- Fit the last observation by adding a positive atom at its predecessor.
Concavity keeps the extrapolation below the diagonal. -/
theorem interpolate (u : Finset (Ioc (0:ℝ) T)) :
    ∃ (L : Measure ℝ) (_ : IsFiniteMeasure L) (b : ℝ),
      (b = 0 ∨ ∃ z ∈ u, (z:ℝ) = b) ∧ (∀ᵐ r ∂L, r ∈ Icc 0 b) ∧
      (∀ z ∈ u, (z:ℝ) ≤ b ∧ J K L z = z) ∧ J K L b = b ∧ ∀ t, b ≤ t → J K L t ≤ t := by
  induction u using Finset.induction_on_max with
  | empty => exact ⟨0,inferInstance,0,Or.inl rfl,by simp,by simp,by simp [J],by simp [J]⟩
  | insert z u hz ih =>
    obtain ⟨L,hL,b,hb,hm,he,hj,hs⟩ := ih
    have h₀ : 0 ≤ b := by
      rcases hb with rfl|⟨i,_,rfl⟩
      · exact le_rfl
      exact i.prop.1.le
    have h₁ : b < z := by
      rcases hb with rfl|⟨i,hi,rfl⟩
      · exact z.prop.1
      exact hz i hi
    let c := ((z:ℝ)-J K L z) / H K ((z:ℝ)-b)
    have hp := h.posH (sub_pos.mpr h₁)
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (hs _ h₁.le)) hp.le
    let A := ENNReal.ofReal c • Measure.dirac b
    have : IsFiniteMeasure A := ⟨by simp [A]⟩
    have hsum (t : ℝ) : J K (L+A) t = J K L t + c * H K (t-b) := by
      unfold J
      rw [integral_add_measure (h.testInt _ _) (h.testInt _ _)]
      unfold A
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hc,smul_eq_mul,testH,max_eq_left h₀]
    have hnew : J K (L+A) z = z := by
      rw [hsum,show c * H K ((z:ℝ)-b) = (z:ℝ)-J K L z from div_mul_cancel₀ _ hp.ne']
      ring
    have hold (t : ℝ) (ht : t ≤ b) : J K (L+A) t = J K L t := by
      rw [hsum,H_of_neg (sub_nonpos.mpr ht),mul_zero,add_zero]
    have hme : ∀ᵐ r ∂(L+A), r ∈ Icc 0 b := by
      rw [ae_add_measure_iff]
      refine ⟨hm,?_⟩
      rw [ae_iff]
      simp [A,Measure.dirac_apply,h₀]
    refine ⟨L+A,inferInstance,z,Or.inr ⟨z,by simp,rfl⟩,
      hme.mono fun _ hr => ⟨hr.1,hr.2.trans h₁.le⟩,?_,hnew,
      h.past hme h₁ ((hold b le_rfl).trans hj) hnew⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨le_rfl,hnew⟩
    exact ⟨(hz i hi).le,(hold i (he i hi).1).trans (he i hi).2⟩

/-- The mass bound is uniform over the finite interpolation sets.
A test one unit beyond T avoids losing control of the last atom. -/
theorem primitive_solution (ht : 0 < T) :
    ∃ (L : Measure ℝ) (_ : IsFiniteMeasure L), (∀ᵐ r ∂L, r ∈ Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, J K L t = t := by
  let B := ((T+1)/H K 1).toNNReal
  let C := {L : FiniteMeasure ℝ | L.mass ≤ B ∧ L (Icc 0 T)ᶜ = 0}
  let D := fun z : Ioc (0:ℝ) T => {L : FiniteMeasure ℝ | J K L z = z}
  have hc : IsCompact C := isCompact_setOfPred_finiteMeasure_le_of_isCompact B isCompact_Icc
  have hd (z) : IsClosed (D z) := isClosed_eq (h.Jcont z) continuous_const
  have hf (u : Finset (Ioc (0:ℝ) T)) : (C ∩ ⋂ i ∈ u, D i).Nonempty := by
    obtain ⟨L,hL,b,hb,hm,he,_,hp⟩ := h.interpolate u
    have hbt : b ≤ T := by
      rcases hb with rfl|⟨i,_,rfl⟩
      · exact ht.le
      exact i.prop.2
    have hmass : L.real univ * H K 1 ≤ T+1 := by
      have hm' : (∫ _ : ℝ, H K 1 ∂L) ≤ J K L (T+1) := by
        refine integral_mono_ae (integrable_const _) (h.testInt _ _) ?_
        filter_upwards [hm] with r hr
        exact h.monoH (show 1 ≤ T+1-max r 0 by rw [max_eq_left hr.1];linarith [hr.2])
      rw [integral_const,smul_eq_mul] at hm'
      exact hm'.trans (hp _ (by linarith))
    refine ⟨⟨L,hL⟩,⟨?_,?_⟩,mem_iInter₂.mpr fun i hi => (he i hi).2⟩
    · exact NNReal.coe_le_coe.mp (((le_div_iff₀ (h.posH (by norm_num : (0:ℝ)<1))).mpr hmass).trans
        (Real.le_coe_toNNReal _))
    have hz : L (Icc 0 T)ᶜ = 0 := ae_iff.mp (hm.mono fun _ hr => ⟨hr.1,hr.2.trans hbt⟩)
    change (L (Icc 0 T)ᶜ).toNNReal = 0
    simp [hz]
  obtain ⟨L,hl,he⟩ := hc.inter_iInter_nonempty D hd hf
  refine ⟨L,inferInstance,?_,?_⟩
  · have hz := congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) hl.2
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero] at hz
    exact ae_iff.mpr hz
  intro t ht
  rcases ht.1.eq_or_lt with rfl|h₀
  · have hz (r : ℝ) : testH K 0 r = 0 := H_of_neg (by linarith [le_max_right r (0:ℝ)])
    simp [J,hz]
  exact mem_iInter.mp he ⟨t,h₀,ht.2⟩

end Decreasing

end Kernels
