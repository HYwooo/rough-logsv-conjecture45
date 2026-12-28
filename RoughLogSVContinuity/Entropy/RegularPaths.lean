import RoughLogSVContinuity.Entropy.ChainUpper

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

structure Kernel (k : ℝ → ℝ) : Prop where
  sq : LocSq k
  cm : CM k
  ne : Nonzero k

structure Sol (C : RegularSV.Coeff) (k : ℝ → ℝ) (hB : IsBrownianFamily B ℱ μ) (m : ℕ) (X : Vol Ω) : Prop where
  ok : Kernel k
  eq : ∀ T, Full C (onAxis (smooth k m)) hB T X
  pos : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ coord X t ω

def stop (T : ℝ≥0) (R : ℝ) (X : Vol Ω) := exitCap T (coord X) (Ioo (-R) R)
omit mΩ in
lemma stop_le (T : ℝ≥0) (R : ℝ) (X : Vol Ω) (ω : Ω) : stop T R X ω ≤ T :=
  exitCap_le _ _ _

def gain (C : RegularSV.Coeff) := |C.β| + |C.ε| + 1
lemma gp (C : RegularSV.Coeff) : 0 < gain C := by unfold gain;positivity
lemma amp_le (C : RegularSV.Coeff) (j : Fin 2) : |RegularSV.amp C j| ≤ gain C := by
  unfold RegularSV.amp gain
  split <;> linarith [abs_nonneg C.β,abs_nonneg C.ε]

def lagM' (k : ℝ → ℝ) (m : ℕ) := lagAt (smooth k m)
def input (C : RegularSV.Coeff) (X : Vol Ω) (j : Fin 2) : Proc Ω :=
  fun s ω => 1 * (coord X s ω * RegularSV.amp C j)
def noiseIn (C : RegularSV.Coeff) (k : ℝ → ℝ) (m : ℕ) (X : Vol Ω) (T : ℝ≥0) (R : ℝ) (j : Fin 2)
    (t : ℝ≥0) : Proc Ω := fun s ω => stopFactor (stop T R X) (s,ω) *
      (lagM' k m (min t T) s * input C X j s ω)
def driftIn (C : RegularSV.Coeff) (X : Vol Ω) : Proc Ω := fun s ω => 1 * RegularSV.drift C (coord X s ω)
def trend (C : RegularSV.Coeff) (k : ℝ → ℝ) (m : ℕ) (X : Vol Ω) (T : ℝ≥0) : Proc Ω :=
  fun t ω => ∫ s, lagM' k m t s * driftIn C X s ω ∂timeMeasureT T

namespace Sol
variable (z : Sol C k hB m X)
include z
lemma nice : Nice ℱ (coord X) :=
  ⟨fun t => (continuous_apply ()).comp_stronglyMeasurable ((z.eq t).adapted t),
    fun ω => (continuous_apply ()).comp ((z.eq 0).continuous ω)⟩
lemma st (T : ℝ≥0) (R : ℝ) : IsStop ℱ (stop T R X) :=
  isStop_exitCap isOpen_Ioo z.nice.ad z.nice.cont
lemma small (hh : 0 < s) (h : s ≤ stop T R X ω) : |coord X s ω| ≤ R :=
  abs_le.mpr (mem_of_pos_of_le_exitCap (z.nice.cont ω) isClosed_Icc Ioo_subset_Icc_self hh h)
lemma size (hh : 0 < s) (h : s ≤ stop T R X ω) : ‖X s ω‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (z.small hh h))).mpr
    (fun _ => z.small hh h)
lemma ls (ht : t ≤ T) : MemLp (lagM' k m t) 2 (timeMeasureT T) :=
  lag_lp (sm_sq z.ok.sq z.ok.cm z.ok.ne m) ht
lemma lmod (hs : s ≤ t) (ht : t ≤ T) (hd : t-s ≤ rad n) :
    (∫ u, (lagM' k m t u-lagM' k m s u)^2 ∂timeMeasureT T) ≤ 2*E k (rad n) :=
  (lag_mod (sm_sq z.ok.sq z.ok.cm z.ok.ne m) (sm_cm z.ok.cm m) (sm_ne z.ok.cm z.ok.ne m) hs ht).trans
    (mul_le_mul_of_nonneg_left ((sm_e z.ok.sq z.ok.cm z.ok.ne m _).trans
      (e_mono z.ok.sq hd)) (by norm_num))
lemma input_nice (j : Fin 2) : Nice ℱ (input C X j) :=
  ⟨fun s => stronglyMeasurable_const.mul ((z.nice.ad s).mul stronglyMeasurable_const),
    fun ω => continuous_const.mul ((z.nice.cont ω).mul continuous_const)⟩
lemma ino (T : ℝ≥0) (R : ℝ) (t : ℝ≥0) (j : Fin 2) :
    PathwiseSquareIntegrable ℱ T (noiseIn C k m X T R j t) :=
  (General.sq_times (lag_meas (sm_cm z.ok.cm m) _) (z.ls (min_le_right t T))
    (z.input_nice j)).stopFactor_mul (z.st _ _)
omit z in
def out (z : Sol C k hB m X) (T : ℝ≥0) (R : ℝ) : Proc Ω :=
  fun t ω => ∑ j, localItoMod (hB.filtered j) (z.ino T R t j) T ω
end Sol

end Entropy
