import RoughLogSVContinuity.Fractional.Inversion
import MathFinLib.Probability.Brownian.Ito.Filtered.ItoMoments

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z Y v S W : Proc Ω}

variable {p : ModelParams} {M : ℝ} {f : Proc Ω}

omit [IsProbabilityMeasure μ] in
lemma null_transfer (h : μ ≪ ν) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) : nullsAlg mΩ ν ≤ ℱ 0 :=
  by
    apply le_trans _ h₀
    exact MeasurableSpace.generateFrom_mono fun _ hs => ⟨hs.1,h hs.2⟩

def test (p : ModelParams) (s : ℝ≥0) := (p.T - (s:ℝ))^2
def phiD (p : ModelParams) (s : ℝ≥0) := -2 * (p.T - (s:ℝ))
def integrand (p : ModelParams) (v : Proc Ω) : Proc Ω :=
  fun s ω => test p s * diff p v s ω
lemma nice_test (p : ModelParams) (hv : Nice ℱ v) : Nice ℱ (integrand p v) :=
  ⟨fun t => stronglyMeasurable_const.mul ((nd p hv).ad t),fun ω =>
    (show Continuous (test p) by unfold test;fun_prop).mul ((nd p hv).cont ω)⟩

def Ito (hW : IsFilteredPreBrownian W ℱ μ) (T : ℝ≥0) (hf : Nice ℱ f) :=
  localItoMod hW (hf.square T)
def qv (f : Proc Ω) := driftPath (fun s ω => f s ω ^ 2)

lemma pure_differential (hW : IsFilteredPreBrownian W ℱ μ) (hf : Nice ℱ f) (T : ℝ≥0) :
    HasItoDifferential (IsBrownianFamily.singleton hW) T (Ito hW T hf) (fun _ _ => 0)
      (fun _ => f) := by
  refine .of_eq (x := fun _ => 0) measurable_const (.const 0) (fun _ => hf.square T)
    (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards with ω t _
  simp only [driftPath,integral_zero,Fintype.sum_unique,zero_add]
  rfl

/-- (11). Both the local martingale and the bracket, on one full-measure set. -/
theorem eq11 (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hf : Nice ℱ f) (T : ℝ≥0) :
    ∃ N : Proc Ω, IsLocalMartingale N ℱ μ ∧ Nice ℱ N ∧ (∀ ω, N 0 ω = 0) ∧
      HasItoDifferential (IsBrownianFamily.singleton hW) T N (fun _ _ => 0) (fun _ => f) ∧
      IsLocalBracket ℱ μ N (hold T (qv f)) ∧ ∀ᵐ ω ∂μ, ∀ t, Ito hW T hf (min t T) ω = N t ω := by
  obtain ⟨N,hm,ha,hc,hz,hd,hq,he⟩ := (pure_differential hW hf T).exists_isLocalBracket h₀
    (fun _ => hw) (fun _ => hf.square T) (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  refine ⟨N,hm,⟨ha,hc⟩,hz,hd,?_,?_⟩
  · simp only [Fintype.sum_unique] at hq
    exact hq
  filter_upwards [he,localItoMod_zero_ae hW hw (hf.square T)] with ω h h' t
  simpa only [Ito,h',Pi.zero_apply,driftPath,integral_zero,add_zero,zero_add] using h t

lemma zdiff (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ) (hv : Nice ℱ v) :
    HasItoDifferential (IsBrownianFamily.singleton hW) (endT p) (Zproc p M hW hv)
      (rate p M v) (fun _ => diff p v) := by
  have hh := nr p M hv
  refine .of_eq (x := fun _ => 0) measurable_const
    (.of_continuousOn (hh.square (endT p)).predictable (fun ω => (hh.cont ω).continuousOn))
    (fun _ => (nd p hv).square (endT p)) (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards with ω t _
  simp only [Fintype.sum_unique,zero_add]
  rfl

lemma test_diff (p : ModelParams) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) :
    HasItoDifferential (IsBrownianFamily.singleton hW) (endT p)
      (fun s _ => test p s) (fun s _ => phiD p s) (fun _ _ _ => 0) := by
  have ha : HasItoDifferential (IsBrownianFamily.singleton hW) (endT p)
      (fun t _ => p.T - (t:ℝ)) (fun _ _ => -1) (fun _ _ _ => 0) :=
    .of_driftPath _ (fun _ => hw) (x := fun _ => p.T) measurable_const (.const (-1))
      (ae_of_all _ fun _ t _ => by rw [driftPath_const];ring)
  exact (ha.mul (fun _ => hw) h₀ ha).congr (ae_of_all _ fun _ _ _ => (pow_two _).symm)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [phiD];ring)
    (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => by ring)

lemma ibp (p : ModelParams) (M : ℝ) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun t => W t ω) (h₀ : nullsAlg mΩ μ ≤ ℱ 0) (hv : Nice ℱ v) :
    ∀ᵐ ω ∂μ, (∫ s, (test p s * rate p M v s ω + Zproc p M hW hv s ω * phiD p s)
      ∂timeMeasureT (endT p)) + Ito hW (endT p) (nice_test p hv) (endT p) ω = 0 := by
  have h := (test_diff p hW hw h₀).mul (fun _ => hw) h₀ (zdiff p M hW hv)
  simp only [zero_mul,Finset.sum_const_zero,add_zero,mul_zero] at h
  have he := h.ae_forall_eq (fun _ => hw) (fun _ => (nice_test p hv).square (endT p))
    (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  filter_upwards [he,localItoMod_zero_ae hW hw ((nd p hv).square (endT p))] with ω hω h0
  have hz : Zproc p M hW hv 0 ω = 0 := by simp [Zproc,h0,driftPath]
  have ht : test p (endT p) = 0 := by rw [test,end_coe,sub_self];norm_num
  have hh := (hω (endT p) le_rfl).symm
  simp only [ht,hz,mul_zero,zero_add,zero_mul,Fintype.sum_unique] at hh
  exact hh

end Paper
