import RoughLogSVContinuity.Volterra.ManyBlocks

open MeasureTheory ProbabilityTheory Set Filter Topology RoughLogSVConjecture45
open MathFinLib MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift ClassicalSV
open scoped NNReal ENNReal
noncomputable section
namespace Barrier
open Paper
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {Z v S W : Proc Ω} {s t : ℝ≥0} {f : Proc Ω} {τ : Ω → ℝ≥0} {S₀ : ℝ}

open General Kernels
variable {g : General.G}

lemma single_noise (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (he : volatilityEq g hB hv)
    (hσ : g.σ₀ = 1) (h1 : g.κ₁ = 0) (h2 : g.κ₂ = 0)
    (hb : g.β = 1) (hε : g.ε = 0) (ht : t ≤ horizon g) :
    ∀ᵐ ω ∂μ, v t ω - 1 =
      localItoMod (hB.filtered 0) (sq_times (lag_meas g t) (lag_sq g ht) hv) t ω := by
  have hz : PathwiseSquareIntegrable ℱ t (fun _ _ => (0:ℝ)) :=
    .ofContinuous (fun _ => stronglyMeasurable_const) (fun _ => continuous_const)
  have ha := localItoMod_congr (hB.filtered 0) (hw 0)
    (sq_times (lag_meas g t) (lag_sq g ht) hv)
    (sq_times (lag_meas g t) (lag_sq g ht) (nc g.β hv))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [times,hb])
  have hc := localItoMod_congr (hB.filtered 1) (hw 1) hz
    (sq_times (lag_meas g t) (lag_sq g ht) (nc g.ε hv))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [times,hε])
  filter_upwards [he _ ht,ha,hc,localItoMod_eq_zero (hB.filtered 1) (hw 1) hz] with ω hh h h' h0
  rw [h _ le_rfl,h' _ le_rfl,h0 _ le_rfl] at hh
  simpa only [hσ,origDrift,h1,h2,zero_mul,add_zero,mul_zero,integral_zero,zero_add] using hh

/-- The contradiction uses only the volatility equation. Even an adapted
continuous signed version starting from one would be impossible. -/
theorem no_vol (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hg : g.K = rough) (hσ : g.σ₀ = 1) (h1 : g.κ₁ = 0) (h2 : g.κ₂ = 0)
    (hb : g.β = 1) (hε : g.ε = 0) (hv : Nice ℱ v) :
    ¬ volatilityEq g hB hv := by
  intro he
  let τ := quit (horizon g) v
  have hτ : IsStop ℱ τ := quit_stop _ hv
  have ht : 0 < horizon g := NNReal.coe_pos.mp ((horizon_eq g).symm ▸ g.hT_pos)
  have hpos : ∀ᵐ ω ∂μ, 0 < τ ω := by
    filter_upwards [initial g hw hv he] with ω h
    refine exitCap_pos isOpen_Ioo (hv.cont ω) ht ?_
    rw [h,hσ];norm_num
  obtain ⟨n,hn,hn',hn''⟩ := ((survival hτ hpos).and
    ((windows.eventually_lt_const ht).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (budget g))))).exists
  refine impossible_grid (μ := μ) (τ := τ) n ?_
  intro i hi
  have hl := node_mono n (Nat.le_succ i)
  have hlast : node n (i+1) ≤ window n := (node_mono n hi).trans_eq (last_node n)
  have hT := hlast.trans hn'.le
  have hp : 1/2 ≤ μ.real (live τ (node n i)) := hn.trans
    (measureReal_mono fun ω hω => (hl.trans hlast).trans_lt hω)
  refine one_interval (hB.filtered 0) (hw 0) h0 hτ hl
    (sq_times (lag_meas g _) (lag_sq g hT) hv) hp n
    (fun ω => (high_energy_bound hv hT _ ω).trans hn'')
    (fun _ hh => low_energy_bound hv hT hg n hl (node_step _ _) hh) ?_
  filter_upwards [single_noise hw hv he hσ h1 h2 hb hε hT] with ω hh hω
  have hv' : v (node n (i+1)) ω ∈ Ioo (1/2:ℝ) 2 := mem_of_lt_exitCap hω
  rw [← hh,abs_le]
  constructor <;> linarith [hv'.1,hv'.2]

def params : Model := ⟨1,0,0,1,1,0,by norm_num,le_rfl,le_rfl,by norm_num,by norm_num,le_rfl⟩

/-- Each finite restriction has the required finite nonnegative first-kind resolvent. -/
theorem problems (U : ℝ) (hU : 0 < U) :
    ∃ g : General.G, g.K = rough ∧ g.T = U ∧ g.σ₀ = 1 ∧ g.θ = 1 ∧
      g.κ₁ = 0 ∧ g.κ₂ = 0 ∧ g.β = 1 ∧ g.ε = 0 ∧ IsFiniteMeasure g.L := by
  obtain ⟨hs,hc,hn⟩ := admissible
  obtain ⟨L,hL,_,hKL⟩ := (hc.decreasing hn hs.localInt).exists_local hU
  exact ⟨⟨1,0,0,1,1,0,U,L,rough,one_pos,le_rfl,le_rfl,zero_le_one,zero_lt_one,hU,
    measure_ne_top _ _,hs _ hU,hKL⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hL⟩

theorem no_general (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hg : g.K = rough) (hσ : g.σ₀ = 1) (h1 : g.κ₁ = 0) (h2 : g.κ₂ = 0)
    (hb : g.β = 1) (hε : g.ε = 0) : ¬ General.Solution g hB S₀ v S :=
  fun h => no_vol hw h0 hg hσ h1 h2 hb hε h.vol h.eqn

theorem no_complete (hw : ∀ j ω, Continuous fun t => B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hK : LocSq rough) :
    ¬ GlobalSolution params hK hB S₀ v S := by
  intro h
  obtain ⟨hs,hc,hn⟩ := admissible
  obtain ⟨L,hL,_,hKL⟩ := (hc.decreasing hn hs.localInt).exists_local zero_lt_one
  let g : General.G := ⟨1,0,0,1,1,0,1,L,rough,one_pos,le_rfl,le_rfl,zero_le_one,
    zero_lt_one,zero_lt_one,measure_ne_top _ _,hs _ zero_lt_one,hKL⟩
  exact no_vol (g := g) (hB := hB) hw h0 rfl rfl rfl rfl rfl rfl h.vol (h.eqn 1 zero_lt_one)

end Barrier
