import RoughLogSVContinuity.Volterra.Nonexistence
import RoughLogSVContinuity.Ito.MFPrice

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
variable {g : G} {X Y : Vol Ω} {v' S' : Proc Ω}

/-- Reuse the coefficient clipping lemmas at unit normalization. All
time dependence in the convolution comes from the given kernel. -/
def coeff (g : G) : Coeff := dataOf (General.par g)
lemma norm_one (g : G) : normC (coeff g) = 1 := by
  norm_num [normC, coeff, dataOf, General.par, Coeff.α, Real.Gamma_one]

def bG (g : G) (_ : ℝ≥0) (x : State) : State :=
  fun _ => (g.κ₁+g.κ₂*x ())*(g.θ-x ())
def aG (g : G) (_ : ℝ≥0) (x : State) : Unit → Fin 2 → ℝ :=
  fun _ j => (if j = 0 then g.β else g.ε) * x ()

lemma bG_eq (g : G) : bG g = ClassicalSV.b (coeff g) := by
  funext s x i
  rw [ClassicalSV.b,norm_one,one_mul]
  rfl
lemma aG_eq (g : G) : aG g = ClassicalSV.a (coeff g) := by
  funext s x i j
  rw [ClassicalSV.a,norm_one,one_mul,mul_comm]
  rfl

def liftV (v : Proc Ω) : Vol Ω := fun s ω _ => v s ω
abbrev GE (g : G) (hB : IsBrownianFamily B ℱ μ) (X : Vol Ω) :=
  IsVolterraSolution hB (convCoeff (General.K g) (bG g))
    (convCoeff (General.K g) (aG g)) (horizon g) (forcing (coeff g)) X

lemma promote (hv : Nice ℱ v) (he : volatilityEq g hB hv) : GE g hB (liftV v) := by
  have ha : StronglyAdapted ℱ (liftV v) := fun s =>
    (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ =>
      continuous_id).comp_stronglyMeasurable (hv.ad s)
  have hc (ω : Ω) : Continuous fun t => liftV v t ω := continuous_pi fun _ => hv.cont ω
  refine ⟨ha,hc,fun t ht _ ω => ?_,fun t ht _ j => ?_,?_⟩
  · exact ((sq_times (lag_meas g t) (lag_sq g ht) (orig_nice g hv)).memLp ω).integrable one_le_two
  · exact sq_times (lag_meas g t) (lag_sq g ht) (nc (if j = 0 then g.β else g.ε) hv)
  intro t ht
  filter_upwards [he t ht] with ω h i
  rw [Fin.sum_univ_two, add_assoc]
  exact sub_eq_iff_eq_add'.mp h

lemma sq_fin (g : G) :
    (∫⁻ r in Ioc 0 (horizon g), ‖General.K g r‖ₑ ^ 2 ∂timeMeasure) ≠ ∞ := by
  have hi := (k_sq g (le_refl (horizon g))).integrable_sq
  have hh := hi.hasFiniteIntegral.lt_top.ne
  simp only [eNorm_pow] at hh
  exact hh

theorem state_unique (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hx : GE g hB X) (hy : GE g hB Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ horizon g, X t ω = Y t ω := by
  let T := horizon g
  let p := coeff g
  let Z := fun t ω => (X t ω, Y t ω, X t ω - Y t ω)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    (hx.adapted t).prodMk ((hy.adapted t).prodMk ((hx.adapted t).sub (hy.adapted t)))
  have hZc (ω : Ω) : Continuous fun t => Z t ω :=
    (hx.continuous ω).prodMk ((hy.continuous ω).prodMk ((hx.continuous ω).sub (hy.continuous ω)))
  obtain ⟨τ,hτ,hT,hb,he⟩ := exists_isStop_norm_le hZa hZc T
  have step (n : ℕ) : ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂μ, t ≤ τ n ω → X t ω - Y t ω = 0 := by
    obtain ⟨L,hL⟩ := (clipped_lipschitz p n).exists_lipschitzWith T
    have hbound (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (hu : s ≤ τ n ω) :
        ‖X s ω‖ ≤ n ∧ ‖Y s ω‖ ≤ n ∧ ‖X s ω - Y s ω‖ ≤ n := by
      simpa only [Z, Prod.norm_def, max_le_iff] using hb n ω s hs hu
    refine IsVolterraSolution.eq_before hw (K_meas g) (sq_fin g) (hτ n) (hT n) n
      (fun ω s hs hu => (hbound ω s hs hu).2.2) L ?_ hx hy
    intro s ω hs hu
    have hh := hL s (hu.trans (hT n ω))
    obtain ⟨h1,h2,_⟩ := hbound ω s hs hu
    rw [bG_eq,aG_eq,← cut_agrees p n s (X s ω) h1, ← cut_agrees p n s (Y s ω) h2]
    exact ⟨enorm_sub_le_of_lipschitzWith hh.1 _ _, enorm_sub_le_of_lipschitzWith hh.2 _ _⟩
  have hp (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂μ, X t ω = Y t ω := by
    rcases (zero_le (a := t)).eq_or_lt with rfl | ht0
    · exact (hx.zero_ae hw).trans (hy.zero_ae hw).symm
    filter_upwards [ae_all_iff.mpr fun n => step n t ht0 ht] with ω h
    obtain ⟨n,hn⟩ := (he ω).exists
    exact sub_eq_zero.mp (h n (ht.trans_eq hn.symm))
  have hh := ae_forall_eq_of_continuousOn (μ := μ) (X := coord X) (Y := coord Y) T
    (ae_of_all _ fun ω => ((continuous_apply ()).comp (hx.continuous ω)).continuousOn)
    (ae_of_all _ fun ω => ((continuous_apply ()).comp (hy.continuous ω)).continuousOn)
    (fun t ht => (hp t ht).mono fun _ h => congrFun h ())
  filter_upwards [hh] with ω h t ht
  exact funext fun i => by cases i; exact h t ht

/-- Finite horizon pathwise uniqueness. Neither the sign nor the
moments of the two solutions are assumed. -/
theorem vol_unique_general (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hv' : Nice ℱ v')
    (hx : volatilityEq g hB hv) (hy : volatilityEq g hB hv') :
    ∀ᵐ ω ∂μ, ∀ t ≤ horizon g, v t ω = v' t ω := by
  filter_upwards [state_unique hw (promote hv hx) (promote hv' hy)] with ω h t ht
  exact congrFun (h t ht) ()

theorem pair_unique (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hv : Nice ℱ v) (hv' : Nice ℱ v')
    (hx : volatilityEq g hB hv) (hy : volatilityEq g hB hv')
    (hs : PEq hB (horizon g) S₀ v S) (hs' : PEq hB (horizon g) S₀ v' S') :
    ∀ᵐ ω ∂μ, ∀ t ≤ horizon g, v t ω = v' t ω ∧ S t ω = S' t ω := by
  have hxy := vol_unique_general hw hv hv' hx hy
  have hsx : PEq hB (horizon g) S₀ v S' := by
    refine ⟨hs'.1, hs'.2.congr (ae_of_all _ fun _ _ _ => rfl)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) ?_⟩
    intro j
    filter_upwards [hxy] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [priceNoise,hω s hs.2]
  filter_upwards [hxy, price_unique hw hv hs hsx] with ω h h' t ht
  exact ⟨h t ht,h' t ht⟩

theorem unique_general (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hx : General.Solution g hB S₀ v S) (hy : General.Solution g hB S₀ v' S') :
    ∀ᵐ ω ∂μ, ∀ t ≤ horizon g, v t ω = v' t ω ∧ S t ω = S' t ω :=
  pair_unique hw hx.vol hy.vol hx.eqn hy.eqn hx.price hy.price

theorem unique_complete {k : ℝ → ℝ} {p : Model} {h : LocSq k} (hc : CM k) (hn : Nonzero k)
    (hw : ∀ j ω, Continuous fun t => B j t ω)
    (hx : GlobalSolution p h hB S₀ v S) (hy : GlobalSolution p h hB S₀ v' S') :
    ∀ᵐ ω ∂μ, ∀ t, v t ω = v' t ω ∧ S t ω = S' t ω := by
  have step (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n:ℝ≥0)+1, v t ω = v' t ω ∧ S t ω = S' t ω := by
    let u := (n:ℝ≥0) + 1
    have hu : 0 < (u:ℝ) := NNReal.coe_pos.mpr (by unfold u; positivity)
    obtain ⟨L,hL,_,he⟩ := (hc.decreasing hn h.localInt).exists_local hu
    let d : G := ⟨p.σ₀,p.κ₁,p.κ₂,p.θ,p.β,p.ε,u,L,k,p.hσ,p.h1,p.h2,p.hθ.le,p.hβ,hu,
      measure_ne_top _ _,h _ hu,he⟩
    have hh := pair_unique (g := d) (hB := hB) hw hx.vol hy.vol
      (hx.eqn _ hu) (hy.eqn _ hu) (hx.price _) (hy.price _)
    rw [show horizon d = u from Real.toNNReal_coe] at hh
    exact hh
  filter_upwards [ae_all_iff.mpr step] with ω hω t
  exact hω ⌈t⌉₊ t ((Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one))

end Barrier
