import RoughLogSVContinuity.Criterion.LinPeak
import RoughLogSVContinuity.Criterion.LinSysBound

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

open General
open ChangeSign (d)
variable {K J : ℝ≥0 → ℝ} {α γ p : ℝ}

lemma uniform_mp (hB : IsBrownianFamily B ℱ μ) (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hk : IsVolterraKernel K γ) (hj : IsVolterraKernel J α) (hp : 2 ≤ p) (T : ℝ≥0) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {q a : ℝ} {hl : IsVolterraKernel (fun r => K r + a * J r) q},
    0 < a → a ≤ 1 → ∀ (X : Sol hB hk) (Y : Sol hB hl),
    ∀ t ≤ T, mp μ p Y.x t + mp μ p (delta a X.x Y.x) t ≤ M := by
  obtain ⟨C,hC,hc⟩ := est hB hw hk hp T
  obtain ⟨D,hD,hd⟩ := est hB hw hj hp T
  let w := fun r => weight K r + weight J r
  have hwf : ∫⁻ r in Ioc 0 T, w r ∂timeMeasure ≠ ∞ := by
    unfold w
    rw [lintegral_add_left (wm hk)]
    exact ENNReal.add_ne_top.mpr ⟨hk.lintegral_sq_ne_top T,hj.lintegral_sq_ne_top T⟩
  let e := c2 p
  let c := e*e*(C+D)+e*(C+D)
  have hef : e ≠ ∞ := cfin hp
  have hcf : c ≠ ∞ := by unfold c; finiteness
  obtain ⟨R,hR,hr⟩ := RegularSV.convolution_estimate (T := T) ((wm hk).add (wm hj))
    (fun r => by dsimp [weight]; finiteness) hwf hcf
  refine ⟨R * e + e, by finiteness,?_⟩
  intro q a hl ha hb X Y
  let u := fun t => mp μ p Y.x t + mp μ p (delta a X.x Y.x) t
  obtain ⟨M,hM,hm⟩ := Y.mom p hp T
  obtain ⟨N,hN,hn⟩ := dm a X.nice Y.nice X.mom Y.mom p hp T
  have hu (t : ℝ≥0) (ht : t ≤ T) :
      u t ≤ e + c * ∫⁻ s in Ioc 0 t, w (t-s) * u s ∂timeMeasure := by
    let L := ∫⁻ s in Ioc 0 t, w (t-s) * u s ∂timeMeasure
    refine le_trans (sys_bound (hj := hj) (E := C*L) (F := D*L) hw hp ha hb X Y t
      ((hc Y.nice t ht).trans (mul_le_mul' le_rfl (lintegral_mono fun s => mul_le_mul' le_self_add le_self_add)))
      ((hc (dn a X.nice Y.nice) t ht).trans (mul_le_mul' le_rfl (lintegral_mono fun s => mul_le_mul' le_self_add le_add_self)))
      ((hd Y.nice t ht).trans (mul_le_mul' le_rfl (lintegral_mono fun s => mul_le_mul' le_add_self le_self_add)))) ?_
    change e * (1 + e * (C*L+D*L)) + e * (C*L+D*L) ≤ e + c*L
    unfold c
    exact le_of_eq (by ring)
  have huu := hr (u := u) (D := e) (M := M+N) (by finiteness)
    (fun t _ ht => add_le_add (hm _ ht) (hn _ ht)) hu
  intro t ht
  rcases (zero_le (a := t)).eq_or_lt with h|h
  · subst t
    have h' := hu 0 ht
    simpa using h'.trans (show e + c * ∫⁻ s in Ioc 0 (0:ℝ≥0), w (0-s) * u s ∂timeMeasure ≤
      R * e + e by simp)
  exact (huu _ h ht).trans le_self_add

end Criterion
