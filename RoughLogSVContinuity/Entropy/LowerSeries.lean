import RoughLogSVContinuity.Entropy.Dual
import RoughLogSVContinuity.Entropy.ReachSum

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

open Barrier
theorem bands_necessary {hk : LocSq k} (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (he : HasVol p hk hB) : BandsFinite k := by
  obtain ⟨v,hv,he⟩ := he
  let r := p.σ₀/2
  have hr : 0 < r := half_pos p.hσ
  obtain ⟨d,hd,hd1,hp,hy⟩ := alive hk hc hn hw hv he hr
  let A := live (tau p r v) d
  have hτ := stopping p r hv
  have hA : MeasurableSet A := ℱ.le _ _ (live_meas hτ d)
  let c := 1/(2*r)*(normB p*r)
  have hc' : 0 < c := by have := normB_pos p;unfold c;positivity
  let R := 9*(mult p r * E k 1)
  let hW := wb p hB
  have hw' := wp_cont p hw
  refine sum_of_reach hW hw' h0 hA hp (by simpa using hd1) hd hc hn hk
    (R := (5+R/2)/c) ?_
  rintro n x ⟨a,ha,u,hu,ha0,haz,_,hm,hg⟩
  let t := u + rad n
  have ht := hu.trans hd1
  have ht' : t ≤ 1 := by simpa using ht
  have h1 := scl_sq p r hk ht hv
  have h2 := block_sq h1 hτ 0
  have h3 : ∀ ω, qv (block (tau p r v) 0 (Criterion.scaled p r hk t v)) t ω ≤ R := by
    intro ω
    have hh := (cell_qv hk hv (le_refl r) (show 0 ≤ t from zero_le) ht ω).1
    rw [tsub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (E_le hk ht' le_rfl) (mult_pos _ hr).le) (by norm_num))
  have he' : ∀ᵐ ω ∂μ, ω ∈ A → |localItoMod hW h2 t ω| ≤ 1 := by
    filter_upwards [block_inc hW hw' h1 hτ 0,hy t hu ht,localItoMod_zero_ae hW hw' h1]
      with ω hh hh' hω h
    have he : t < tau p r v ω := hu.trans_lt h
    rw [hh t le_rfl,min_eq_left he.le,min_eq_right zero_le,min_eq_left zero_le,hω,Pi.zero_apply,sub_zero]
    exact hh' he
  have hl := hg t ⟨lt_add_of_pos_right _ (rp _),le_rfl⟩
  rw [le_div_iff₀ hc',mul_comm x]
  refine (mul_le_mul_of_nonneg_left hl hc'.le).trans (dual_bound (hW := hW) hw' h0 ha
    (fun s hs => haz s ((show u ≤ t from le_self_add).trans_lt hs))
    ht' (lag_ok hc hk ht') h2 hA
    (le_trans (le_add_of_nonneg_right (div_nonneg (ep n).le (by norm_num))) hm) h3 he' ?_)
  intro ω hω
  filter_upwards [ae_open t,lag_ae hk ht'] with s hs hlag
  have hu' : s < tau p r v ω := hs.2.trans (hu.trans_lt hω)
  have hbound : v s ω ∈ Ioo (p.σ₀-r) (p.σ₀+r) := mem_of_lt_exitCap hu'
  have hmin : r ≤ v s ω := by unfold r at *;linarith [hbound.1]
  have hks : 0 ≤ lagAt k t s := by
    rw [lagAt,onAxis_pos _ (tsub_pos_of_lt hs.2)]
    exact ((cm_order hc hn).1 _ (NNReal.coe_pos.mpr (tsub_pos_of_lt hs.2))).le
  rw [eval_block,ite_eq_left ⟨hs.1,hu'.le⟩,Criterion.scaled,Criterion.raw,General.times,← hlag]
  have hz := mul_le_mul_of_nonneg_left hmin (mul_nonneg (ha0 s) (mul_nonneg
    (by positivity : 0 ≤ 1/(2*r)) (mul_nonneg hks (normB_pos p).le)))
  unfold c
  linarith only [hz]

end Entropy
