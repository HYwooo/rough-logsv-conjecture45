import RoughLogSVContinuity.Entropy.NoiseMod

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

lemma time_mass (T : ℝ≥0) : (timeMeasureT T).real univ = T := by
  rw [measureReal_def,timeMeasureT,Measure.restrict_apply_univ,timeMeasure_Ioc,NNReal.coe_zero,sub_zero,
    ENNReal.toReal_ofReal T.coe_nonneg]

lemma avg_abs {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasureT T))
    (hr : 0 < r) (he : (∫ u, g u ^ 2 ∂timeMeasureT T) ≤ 2*r^2) :
    (∫ u, |g u| ∂timeMeasureT T) ≤ ((T:ℝ)+2)*r := by
  apply le_of_mul_le_mul_left _ hr
  rw [← integral_const_mul]
  refine le_trans (b := ∫ u, g u ^ 2 + r^2 ∂timeMeasureT T) ?_ ?_
  · refine integral_mono (((hg.integrable one_le_two).abs).const_mul r)
      (hg.integrable_sq.add (integrable_const _)) (fun u => ?_)
    dsimp;nlinarith [sq_abs (g u),sq_nonneg (|g u|-r)]
  rw [integral_add hg.integrable_sq (integrable_const _),integral_const,time_mass,smul_eq_mul]
  linarith

open RegularSV.Euler
def topDrift (C : RegularSV.Coeff) (k : ℝ → ℝ) (T : ℝ≥0) :=
  C.σ₀ + |upper C| *(E k T + (T:ℝ))

lemma drift_le (C : RegularSV.Coeff) {x : ℝ} (hx : 0 ≤ x) :
    1 * RegularSV.drift C x ≤ |upper C| := by
  have he := (between C x.toNNReal x hx).2
  rw [cut,RegularSV.clip_eq _ (by rw [abs_of_nonneg hx];exact Real.le_coe_toNNReal _)] at he
  exact he.trans (le_abs_self _)

namespace Sol
variable (z : Sol C k hB m X)
include z
lemma tr_int (ht : t ≤ T) (ω : Ω) :
    Integrable (fun s => lagM' k m t s * driftIn C X s ω) (timeMeasureT T) := by
  have hc : Continuous fun s => driftIn C X s ω := by
    unfold driftIn RegularSV.drift
    have := z.nice.cont ω
    fun_prop
  obtain ⟨R,hR⟩ := isCompact_Icc (a := (0:ℝ≥0)) (b := T) |>.exists_bound_of_continuousOn hc.continuousOn
  have hm : MemLp (fun s => driftIn C X s ω) 2 (timeMeasureT T) :=
    MemLp.of_bound hc.aestronglyMeasurable R ((ae_open T).mono fun s h => hR s ⟨h.1.le,h.2.le⟩)
  exact (z.ls ht).integrable_mul hm

lemma tr_top (ht : t ≤ T) (hp : ∀ t, 0 ≤ coord X t ω) :
    C.σ₀ + trend C k m X T t ω ≤ topDrift C k T := by
  refine add_le_add le_rfl (le_trans (b := ∫ u, |upper C| * ((lagM' k m t u)^2 + 1) ∂timeMeasureT T)
    (integral_mono (z.tr_int ht ω) (((z.ls ht).integrable_sq.add (integrable_const _)).const_mul _) ?_) ?_)
  · intro u
    have hh := drift_le C (hp u)
    have hl : 0 ≤ lagM' k m t u := at_pos (sm_cm z.ok.cm m) (sm_ne z.ok.cm z.ok.ne m) _ _
    dsimp
    rw [mul_comm (lagM' _ _ _ _)]
    exact mul_le_mul hh (by nlinarith) hl (abs_nonneg _)
  rw [integral_const_mul,integral_add (z.ls ht).integrable_sq (integrable_const _),
    integral_const,time_mass,smul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold lagM'
  rw [lag_e (sm_sq z.ok.sq z.ok.cm z.ok.ne m) ht]
  exact add_le_add ((sm_e z.ok.sq z.ok.cm z.ok.ne m t).trans (e_mono z.ok.sq ht)) le_rfl

lemma upper_path (hw : ∀ j ω, Continuous fun s => B j s ω) (ht : t ≤ T) (R : ℝ) :
    ∀ᵐ ω ∂μ, t ≤ stop T R X ω →
      |coord X t ω| ≤ topDrift C k T + z.out T R t ω := by
  filter_upwards [z.eqn hw ht R,z.pos] with ω he hp h
  rw [abs_of_nonneg (hp t),he h]
  exact add_le_add (z.tr_top ht hp) le_rfl
end Sol

end Entropy
