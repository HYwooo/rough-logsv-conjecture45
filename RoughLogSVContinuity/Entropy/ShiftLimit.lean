import RoughLogSVContinuity.Entropy.CauchySV

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Entropy
open Paper Kernels Criterion RegularSV
open MathFinLib.ItoIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

variable {k : ℝ → ℝ} {p : Model} {a b c : ℝ≥0 → ℝ} {r R : ℝ} {i m n : ℕ} {d h u : ℝ≥0}
  {hW : IsFilteredPreBrownian W ℱ μ}

variable {C : RegularSV.Coeff} {X Y : Vol Ω} {j : Fin 2} {ω : Ω}

variable {φ : ℕ → ℕ} {U : ℝ} {d : ℝ → ℝ} {F : ℕ → Proc Ω}

lemma shift_dom (a : Kernel k) (hφ : Tendsto φ atTop atTop)
    (hu : 0 < U) (ht : t ≤ U.toNNReal) (hd : Continuous d)
    (hv : Nice ℱ v) (he : Tracks F v ω) :
    Dominated t (fun n s => lagM' k (φ n) t s * d (F n s ω))
      (fun s => lag a.sq hu t s * d (v s ω)) := by
  obtain ⟨C,hC,hvC,hf⟩ := he.bound (hv.cont ω) t
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hd.continuousOn
  have hb (x : ℝ) (hx : |x| ≤ C) : |d x| ≤ D := by simpa using hD x (abs_le.mp hx)
  have hd0 : 0 ≤ D := (abs_nonneg _).trans (hb _ (hvC t le_rfl))
  have hlag := lag_exact a.sq hu ht
  constructor
  · filter_upwards [ae_open t,hlag] with s hs hl
    have hh := (a.cm _ (NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2))).1.continuousAt.tendsto
    have ht' := (off_lim.comp hφ).const_add ((t-s:ℝ≥0):ℝ)
    rw [add_zero] at ht'
    simp only [lagM',lagAt,hl,onAxis_pos _ (tsub_pos_of_lt hs.2)]
    exact (hh.comp ht').mul (hd.continuousAt.tendsto.comp (he.at_time s))
  refine ⟨_,(lagSq a.sq hu ht).const_mul D,?_⟩
  filter_upwards [hf] with n hfn
  filter_upwards [ae_open t,hlag] with s hs hl
  simp only [lagM',lagAt,onAxis_pos _ (tsub_pos_of_lt hs.2),hl,abs_mul,abs_of_nonneg hd0]
  rw [mul_comm D]
  exact ⟨mul_le_mul (sm_low a.cm a.ne _ (NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2)))
    (hb _ (hfn _ hs.2.le)) (abs_nonneg _) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb _ (hvC _ hs.2.le)) (abs_nonneg _)⟩

lemma ito_shift (a : Kernel k) (hφ : Tendsto φ atTop atTop)
    (hu : 0 < U) (ht : t ≤ U.toNNReal) (b : ℝ)
    (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun u => W u ω)
    (hv : Nice ℱ v) (he : ∀ᵐ ω ∂μ, Tracks F v ω)
    (hF : ∀ n, PathwiseSquareIntegrable ℱ t
      (fun s ω => lagM' k (φ n) t s * (b * F n s ω))) :
    TendstoInMeasure μ (fun n => localItoMod hW (hF n) t) atTop
      (localItoMod hW (General.sq_times (lagM a.sq hu t) (lagSq a.sq hu ht) (nc b hv)) t) := by
  have hd : Continuous (fun x : ℝ => b*x) := continuous_const.mul continuous_id
  have hf := General.sq_times (lagM a.sq hu t) (lagSq a.sq hu ht) (nc b hv)
  refine ito_limit hW hw hF hf ?_
  filter_upwards [he] with ω hω
  apply Dominated.cost hF hf
  exact shift_dom a hφ hu ht hd hv hω

end Entropy
