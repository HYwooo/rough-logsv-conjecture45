import RoughLogSVContinuity.Criterion.LinearSV

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Criterion
open Paper Kernels
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open TopologicalSpace
def sample (T : ℝ≥0) (i : ℕ) := min (denseSeq ℝ≥0 i) T
def peak (r : ℝ) (T : ℝ≥0) (v : Proc Ω) (ω : Ω) := ⨆ i, ‖v (sample T i) ω‖ₑ ^ r

omit mΩ in
lemma peak_ge {ω : Ω} (hc : Continuous fun t => v t ω) (r : ℝ) {s : ℝ≥0} (hs : s ≤ T) :
    ‖v s ω‖ₑ ^ r ≤ peak r T v ω := by
  have h : Continuous (fun t => ‖v (min t T) ω‖ₑ ^ r) :=
    ENNReal.continuous_rpow_const.comp (hc.comp (continuous_id.min continuous_const)).eNorm
  have he := (denseRange_denseSeq ℝ≥0).induction_on
    (p := fun t => ‖v (min t T) ω‖ₑ ^ r ≤ peak r T v ω) s
    (isClosed_le h continuous_const) (fun i => le_iSup (fun j => ‖v (sample T j) ω‖ₑ ^ r) i)
  rwa [min_eq_left hs] at he

omit [IsProbabilityMeasure μ] in
lemma uniform_peak {r q : ℝ} (M : ℝ≥0) (hr : 1 ≤ r) (hq : 1 < q) (T : ℝ≥0) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ {v : Proc Ω}, IsKolmogorovProcess v μ r q M →
    v 0 =ᵐ[μ] 0 → ∫⁻ ω, peak r T v ω ∂μ ≤ A := by
  have hp0 : 0 < r := zero_lt_one.trans_le hr
  let N := ⌈T⌉₊
  let D := insert (0:ℝ≥0) (range (sample T))
  have hd : D ⊆ Ico 0 ((N:ℝ≥0)+1) := by
    have ht : T < (N:ℝ≥0)+1 := (Nat.le_ceil T).trans_lt (lt_add_one _)
    rintro t (h|⟨i,rfl⟩)
    · exact ⟨zero_le, h.symm ▸ (zero_le.trans_lt ht)⟩
    · exact ⟨zero_le,(min_le_right _ _).trans_lt ht⟩
  have hD : D.Countable := (countable_range _).insert _
  have : Countable D := hD
  let β : ℝ≥0 := ⟨((q-1)/r)/2, by have := hp0; positivity⟩
  have hp := div_pos (sub_pos.mpr hq) hp0
  have hβ : 0 < β := NNReal.coe_pos.mp (half_pos hp)

  have h := isCoverWithBoundedCoveringNumber_Ico_nnreal
  let B := (M:ℝ≥0∞) * constL (3 * (N + 1)) 1 r q β
  have hB : B ≠ ∞ := (ENNReal.mul_lt_top (by finiteness)
      (constL_lt_top (β := β) (h.c_ne_top N) zero_lt_one hp0 hq (half_lt_self hp))).ne
  let C := (T:ℝ≥0∞) ^ ((β:ℝ)*r)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (mul_nonneg β.coe_nonneg hp0.le) ENNReal.coe_ne_top

  refine ⟨C * B,ENNReal.mul_ne_top hC hB,fun {v} hX h0 => ?_⟩
  let H := fun ω => ⨆ (s : D) (t : D), edist (v s ω) (v t ω) ^ r / edist s t ^ ((β:ℝ)*r)
  have hH : ∫⁻ ω, H ω ∂μ ≤ B :=
    countable_kolmogorov_chentsov (h.hasBoundedCoveringNumber N)
      hX.IsAEKolmogorovProcess zero_lt_one hq hβ D hd
  have he (ω : Ω) (i : ℕ) : edist (v (sample T i) ω) (v 0 ω) ^ r ≤ C * H ω := by
    let s : D := ⟨sample T i,Or.inr ⟨i,rfl⟩⟩
    let t : D := ⟨0,Or.inl rfl⟩
    have hst : edist s t = ((sample T i : ℝ≥0):ℝ≥0∞) := by
      change edist (sample T i) (0:ℝ≥0) = _
      rw [edist_nndist,NNReal.nndist_eq,tsub_zero,zero_tsub,max_eq_left zero_le]
    rcases (zero_le (a := sample T i)).eq_or_lt with hh|hh
    · simp only [← hh,edist_self,ENNReal.zero_rpow_of_pos hX.p_pos,zero_le]
    have hu : edist (v s ω) (v t ω) ^ r / edist s t ^ ((β:ℝ)*r) ≤ H ω :=
      le_iSup_of_le s (le_iSup_of_le t le_rfl)
    rw [hst,ENNReal.div_le_iff (ENNReal.rpow_pos (by exact_mod_cast hh)
      ENNReal.coe_ne_top).ne' (ENNReal.rpow_ne_top_of_nonneg
        (mul_nonneg β.coe_nonneg hX.p_pos.le) ENNReal.coe_ne_top)] at hu
    rw [mul_comm C]
    exact hu.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (mul_nonneg β.coe_nonneg hX.p_pos.le)))

  refine le_trans (b := ∫⁻ ω, C * H ω ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [h0] with ω hω
    refine iSup_le fun i => ?_
    simpa [eDist_eq_eNorm_sub,hω] using he ω i
  rw [lintegral_const_mul' _ _ hC]
  exact mul_le_mul' le_rfl hH

end Criterion
