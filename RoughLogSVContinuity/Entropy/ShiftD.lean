import RoughLogSVContinuity.Criterion.CMResults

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

structure Adm (a : ℝ≥0 → ℝ) : Prop where
  meas : Measurable a
  sq : MemLp a 2 (timeMeasureT 1)

lemma Adm.plus (ha : Adm a) (hb : Adm b) : Adm (a+b) :=
  ⟨ha.meas.add hb.meas,ha.sq.add hb.sq⟩

lemma Adm.det (ha : Adm a) (ℱ : Filtration ℝ≥0 mΩ) :
    PathwiseSquareIntegrable ℱ 1 (fun t _ => a t) :=
  ⟨isStronglyPredictable_of_time _ ha.meas.stronglyMeasurable,fun _ => ha.sq.integrable_sq⟩

def ip (a b : ℝ≥0 → ℝ) := ∫ t, a t * b t ∂timeMeasureT 1
def en (a : ℝ≥0 → ℝ) := ip a a

lemma energy_sq (a : ℝ≥0 → ℝ) : en a = ∫ t, a t^2 ∂timeMeasureT 1 := by
  simp only [en,ip,sq]

lemma ip_right (ha : Adm a) (hb : Adm b) (hc : Adm c) : ip a (b+c) = ip a b + ip a c := by
  simp only [ip,Pi.add_apply,mul_add]
  exact integral_add (ha.sq.integrable_mul hb.sq) (ha.sq.integrable_mul hc.sq)
lemma ip_comm (a b : ℝ≥0 → ℝ) : ip a b = ip b a := by simp only [ip,mul_comm]
lemma ip_left (ha : Adm a) (hb : Adm b) (hc : Adm c) : ip (a+b) c = ip a c + ip b c := by
  rw [ip_comm,ip_right hc ha hb,ip_comm c a,ip_comm c b]
lemma energy_add (ha : Adm a) (hb : Adm b) : en (a+b) = en a + en b + 2*ip a b := by
  rw [en,ip_left ha hb (ha.plus hb),ip_right ha ha hb,ip_right hb ha hb,ip_comm b a]
  unfold en
  ring

def D (hW : IsFilteredPreBrownian W ℱ μ) (ha : Adm a) := expo hW (ha.det ℱ) 1
lemma D_int (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (ha : Adm a) :
    Integrable (D hW ha) μ ∧ ∫ ω, D hW ha ω ∂μ = 1 := by
  obtain ⟨hh,Z,hz,he⟩ := true_dd hW hw h0 (ha.det ℱ)
    (C := en a) (ae_of_all _ fun ω => (energy_sq a).symm.le)
  exact ⟨(hz.integrable 1).congr (he.mono fun _ h => by simpa [D] using h 1),hh⟩

lemma D_prod (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (ha : Adm a) (hb : Adm b) :
    Integrable (fun ω => D hW ha ω * D hW hb ω) μ ∧
    ∫ ω, D hW ha ω * D hW hb ω ∂μ = Real.exp (ip a b) := by
  have he : (fun ω => D hW ha ω * D hW hb ω) =ᵐ[μ]
      fun ω => Real.exp (ip a b) * D hW (ha.plus hb) ω := by
    filter_upwards [localItoMod_add hW hw (ha.det ℱ) (hb.det ℱ) ((ha.plus hb).det ℱ)] with ω h
    simp only [D,expo,exponent,← Real.exp_add]
    have h' : localItoMod hW ((ha.plus hb).det ℱ) 1 ω =
        localItoMod hW (ha.det ℱ) 1 ω + localItoMod hW (hb.det ℱ) 1 ω := h 1 le_rfl
    rw [h']
    have hh (c : ℝ≥0 → ℝ) : qv (fun t (_ : Ω) => c t) 1 ω = en c := (energy_sq _).symm
    rw [hh a,hh b,hh (a+b),energy_add ha hb]
    congr 1
    ring
  obtain ⟨hi,h1⟩ := D_int hW hw h0 (ha.plus hb)
  refine ⟨(hi.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,h1,mul_one]

end Entropy
