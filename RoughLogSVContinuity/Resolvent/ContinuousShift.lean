import RoughLogSVContinuity.Resolvent.GeneralKernel
import RoughLogSVContinuity.Resolvent.GeneralDensity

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

variable {k : ℝ≥0 → ℝ} {f : Proc Ω}
lemma plain_noise (g : G) (t : ℝ≥0) (hW : IsFilteredPreBrownian W ℱ μ)
    (hw : ∀ ω, Continuous fun s => W s ω) (hf : Nice ℱ f) :
    TendstoInMeasure μ (fun n => noiseSum t t n W f) atTop
      (localItoMod hW (hf.square t) t) := by
  have he : weight (par g) t f = f := by
    funext s ω
    simp [ClassicalSV.weight,kernel,dataOf,par]
  have h : ∀ u : Proc Ω, u = f → ∀ hsq : PathwiseSquareIntegrable ℱ t u,
      TendstoInMeasure μ (fun n => noiseSum t t n W u) atTop (localItoMod hW hsq t) →
      TendstoInMeasure μ (fun n => noiseSum t t n W f) atTop (localItoMod hW (hf.square t) t) := by
    rintro _ rfl _ ht
    exact ht
  exact h _ he _ (noise_limit (par g) le_rfl hW hw hf (nice_weight _ t hf))

def betaV (g : G) (v : Proc Ω) : Proc Ω := fun s ω => g.β * v s ω
def epsV (g : G) (v : Proc Ω) : Proc Ω := fun s ω => g.ε * v s ω
def correction (g : G) (M : ℝ) (v : Proc Ω) : Proc Ω :=
  fun s ω => v s ω * (g.β * v s ω + g.ϑ * M)
lemma correction_nice (g : G) (M : ℝ) (hv : Nice ℱ v) : Nice ℱ (correction g M v) :=
  ⟨fun s => (hv.ad s).mul ((stronglyMeasurable_const.mul (hv.ad s)).add stronglyMeasurable_const),
   fun ω => (hv.cont ω).mul ((continuous_const.mul (hv.cont ω)).add continuous_const)⟩

omit mΩ in
theorem finite_shift (g : G) (M : ℝ) (ht : T ≤ horizon g) (B : Fin 2 → Proc Ω)
    (v : Proc Ω) (k : ℝ≥0 → ℝ) (n : ℕ) (ω : Ω) :
    noiseSum T T n (shifted (par g) B M v) (times k (diff (par g) v)) ω +
      noiseSum T T n (driftPath v) (times k (betaV g v)) ω +
      driftSum T T n (times k (fun s ω => M * diff (par g) v s ω)) ω =
    noiseSum T T n (B 0) (times k (betaV g v)) ω +
      noiseSum T T n (B 1) (times k (epsV g v)) ω := by
  unfold noiseSum driftSum
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp := (par g).ϑ_pos.ne'
  change T ≤ endT (par g) at ht
  simp only [shifted,tiltPath,project,Fin.sum_univ_two,min_eq_left ((min_le_left T _).trans ht),
    times,diff,direction,amp,dataOf,betaV,epsV,ite_true,one_ne_zero,ite_false,
    show (par g).β = g.β from rfl,show (par g).ε = g.ε from rfl]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
lemma shifted_cont (g : G) (M : ℝ) (hB : IsBrownianFamily B ℱ μ)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hv : Nice ℱ v) (ω : Ω) :
    Continuous fun t => shifted (par g) B M v t ω :=
  ((nice_project hB hw (direction (par g)) hv (horizon g)).cont ω).sub
    (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

theorem continuous_shift [IsProbabilityMeasure ν] (g : G) (M : ℝ) (ht : T ≤ horizon g)
    (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hac : ν ≪ μ) (hY : IsFilteredPreBrownian (shifted (par g) B M v) ℱ ν)
    (hc : Continuous k) :
    ∀ᵐ ω ∂ν, localItoMod hY ((nice_times hc (nd (par g) hv)).square T) T ω +
      (∫ s, k s * correction g M v s ω ∂timeMeasureT T) =
      localItoMod (hB.filtered 0) ((nice_times hc (nc g.β hv)).square T) T ω +
      localItoMod (hB.filtered 1) ((nice_times hc (nc g.ε hv)).square T) T ω := by
  have hb := nice_times hc (nc g.β hv)
  have hm := nice_times hc (nc M (nd (par g) hv))
  have ha := prob_add (plain_noise g T (hB.filtered 0) (hw 0) hb)
    (plain_noise g T (hB.filtered 1) (hw 1) (nice_times hc (nc g.ε hv)))
  have hh := plain_noise g T hY (shifted_cont g M hB hw hv) (nice_times hc (nd (par g) hv))
  have hd (ω : Ω) := (drift_shift (par g) T (hb.cont ω) (hv.cont ω)).add
    (drift_limit (par g) (le_refl T) (hm.cont ω))
  have hunit (f : Proc Ω) : weight (par g) T f = f := by
    funext s ω
    simp [ClassicalSV.weight,kernel,dataOf,par]
  simp only [hunit] at hd
  have hp := pass ha hh hac hd (fun n ω => by
    rw [← add_assoc];exact finite_shift g M ht B v k n ω)
  filter_upwards [hp] with ω h
  have hb' := ((hb.square T).memLp ω).integrable_mul ((hv.square T).memLp ω)
  have hm' := ((hm.square T).memLp ω).integrable one_le_two
  erw [← integral_add hb' hm'] at h
  refine Eq.trans ?_ h
  refine congrArg (_ + ·) (integral_congr_ae ?_)
  filter_upwards with s
  simp only [times,Pi.mul_apply,diff,correction]
  change k s * (v s ω * (g.β * v s ω + g.ϑ * M)) =
    k s * (g.β * v s ω) * v s ω + k s * (M * (g.ϑ * v s ω))
  ring

end General
