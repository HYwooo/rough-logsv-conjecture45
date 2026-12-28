import RoughLogSVContinuity.Criterion.GridIff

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

open Barrier
variable {k : ℝ → ℝ} {p : Model} {δ r a u : ℝ} {h : ℝ≥0}

def normB (p : Model) := Real.sqrt (p.β^2+p.ε^2)
lemma normB_pos (p : Model) : 0 < normB p := by
  have h := p.h2.trans_lt p.hβ
  unfold normB; positivity
def coef (p : Model) (j : Fin 2) := (if j = 0 then p.β else p.ε) / normB p
lemma normalized (p : Model) : ∑ j, coef p j ^ 2 = 1 := by
  have h := (normB_pos p).ne'
  simp only [Fin.sum_univ_two,coef,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,div_pow,← add_div]
  exact (congrArg (fun z => z / normB p ^ 2) (Real.sq_sqrt
    (by positivity : 0 ≤ p.β^2+p.ε^2)).symm).trans (div_self (pow_ne_zero 2 h))
def Wp (p : Model) (B : Fin 2 → Proc Ω) : Proc Ω := fun t ω => ∑ j, coef p j * B j t ω
omit [IsProbabilityMeasure μ] in
lemma wb (p : Model) (hB : IsBrownianFamily B ℱ μ) : IsFilteredPreBrownian (Wp p B) ℱ μ :=
  hB.linearCombination _ (normalized p)
omit mΩ in
lemma wp_cont (p : Model) (hw : ∀ j ω, Continuous fun t => B j t ω) (ω : Ω) :
    Continuous fun t => Wp p B t ω :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (hw j ω))

omit mΩ in
lemma rotate_sum (p : Model) (k : ℝ → ℝ) (B : Fin 2 → Proc Ω)
    (t : ℝ≥0) (v : Proc Ω) (n : ℕ) (ω : Ω) :
    noiseSum t t n (Wp p B) (val k t (fun x => normB p * x) v) ω =
      noiseSum t t n (B 0) (val k t (fun x => p.β*x) v) ω +
      noiseSum t t n (B 1) (val k t (fun x => p.ε*x) v) ω := by
  have h := (normB_pos p).ne'
  simp only [noiseSum,Wp,Fin.sum_univ_two,coef,show (1:Fin 2) ≠ 0 by decide,ite_false,ite_true,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold val
  field_simp
  ring

lemma rotate (hk : LocSq k) (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (hv : Nice ℱ v)
    (he : RegularSV.SignedEquation p hk hB hv) (ht : t ≤ (1:ℝ).toNNReal) :
    ∀ᵐ ω ∂μ, v t ω - p.σ₀ =
      (∫ s, lag hk one_pos t s * dd p (v s ω) ∂timeMeasureT t) +
        localItoMod (wb p hB) (General.sq_times (lagM hk one_pos t) (lagSq hk one_pos ht)
          (nc (normB p) hv)) t ω := by
  have hf := ae_of_all μ fun ω => tab_tracks (hv.cont ω)
  have h1 := noise_prob (wb p hB) (wp_cont p hw) hc hn hk one_pos ht (normB p) (tab_ad hv) hv hf
  have h2 := (noise_prob (hB.filtered 0) (hw 0) hc hn hk one_pos ht p.β (tab_ad hv) hv hf).add
    (noise_prob (hB.filtered 1) (hw 1) hc hn hk one_pos ht p.ε (tab_ad hv) hv hf)
  have heq : (fun n => noiseSum t t n (Wp p B) (val k t (fun x => normB p*x) (readV (tab v) n))) =
      (fun n ω => noiseSum t t n (B 0) (val k t (fun x => p.β*x) (readV (tab v) n)) ω +
        noiseSum t t n (B 1) (val k t (fun x => p.ε*x) (readV (tab v) n)) ω) :=
    funext fun n => funext fun ω => rotate_sum p k B t _ n ω
  rw [heq] at h1
  filter_upwards [he 1 one_pos t ht,tendstoInMeasure_ae_unique h1 h2] with ω h h'
  rw [h']
  exact h

end Criterion
