import RoughLogSVContinuity.Entropy.Reward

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

variable {A : Set Ω}
def Reach (hW : IsFilteredPreBrownian W ℱ μ) (A : Set Ω) (k : ℝ → ℝ)
    (d : ℝ≥0) (n : ℕ) (R : ℝ) :=
  ∃ (a : ℝ≥0 → ℝ) (ha : Adm a) (u : ℝ≥0), u+rad n ≤ d ∧
    (∀ x, 0 ≤ a x) ∧ (∀ x, u < x → a x = 0) ∧ en a ≤ (L (n+1):ℝ) ∧
    1/4 + eps n / 4 ≤ (∫ ω in A, D hW ha ω ∂μ) ∧
    ∀ t ∈ Ioc u (u+rad n), R ≤ ip a (lagAt k t)

lemma Reach.next (hw : ∀ ω, Continuous fun t => W t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hA : MeasurableSet A) (hd : d ≤ 1)
    (hc : CM k) (hn : Nonzero k) (hk : LocSq k) (h : Reach hW A k d n R) :
    Reach hW A k d (n+2) (R + wgt k (n+1)) := by
  obtain ⟨a,ha,u,hu,hpos,hz,he,hm,hg⟩ := h
  let F := fun i => shift k (n+1) (tip u (n+1) i)
  have ht (i) := (tip_right u (n := n) i).trans (hu.trans hd)
  have hf (i) : Adm (F i) := shift_ok hc hk (ht i) _
  have hs (i) : en (F i) ≤ (L (n+1):ℝ) := shift_cost hc hk (ht i) (tip_lo _ _)
  have hb (i) := (add_le_add he (hs i)).trans_eq (two_mul _).symm
  obtain ⟨i,hi⟩ := choose_shift hW hw h0 hA ha (Np _) hf (sep_ip k hz) (sep_pair k u)
    (toll_pos (n+1)) (fun i => (Real.exp_le_exp.mpr (hb i)).trans (cost_room _))
  let z := tip u (n+1) i
  have hz' : rad (n+2) ≤ z := (ranti (Nat.le_succ (n+1))).trans (tip_lo u i)
  have ht' : z-rad (n+2)+rad (n+2) = z := tsub_add_cancel_of_le hz'
  refine ⟨a+F i,ha.plus (hf i),z-rad (n+2),ht'.trans_le ((tip_right u i).trans hu),
    fun x => add_nonneg (hpos _) (shift_pos hc hn _ _ _),?_,?_,?_,?_⟩
  · intro x hx
    have hs' : u ≤ z-rad (n+2) := le_trans (b := z-rad (n+1))
      (by unfold z; rw [tip_sub];exact le_self_add) (tsub_le_tsub_left (ranti (Nat.le_succ _)) _)
    rw [Pi.add_apply,hz x (hs'.trans_lt hx),zero_add]
    exact outside _ (fun h' => hx.not_ge h'.2)
  · rw [energy_add ha (hf i),show ip a (F i) = 0 from sep_ip k hz i,mul_zero,add_zero]
    refine (hb i).trans ?_
    unfold L;push_cast;rw [pow_succ _ (n+2),pow_succ _ (n+1)]
    linarith [show (0:ℝ) ≤ 4^(n+1) by positivity]
  · have hh : toll (n+1) ≤ eps n / 4 - eps (n+2) / 4 := by
      refine le_trans ?_ (toll_step n)
      rw [toll,toll,pow_succ];linarith [show 0 < (1/2:ℝ)^n by positivity]
    linarith
  intro t h
  rw [ht'] at h
  have hs' : u ≤ z-rad (n+2) := le_trans (b := z-rad (n+1))
    (by unfold z;rw [tip_sub];exact le_self_add) (tsub_le_tsub_left (ranti (Nat.le_succ _)) _)
  have hu' := h.2.trans (tip_right u i)
  rw [ip_left ha (hf i) (lag_ok hc hk (hu'.trans (hu.trans hd)))]
  exact add_le_add (hg t ⟨hs'.trans_lt h.1,hu'⟩) (reward hc hn hk (ht i) (tip_lo u i) h)

lemma start (hW : IsFilteredPreBrownian W ℱ μ) (hw : ∀ ω, Continuous fun t => W t ω)
    (hp : 1/2 ≤ μ.real A) (hr : rad n ≤ d) (k : ℝ → ℝ) : Reach hW A k d n 0 := by
  have ha : Adm (fun _ => 0) := ⟨measurable_const,memLp_const 0⟩
  refine ⟨_,ha,0,by simpa,fun _ => le_rfl,fun _ _ => rfl,by simp [en,ip],?_,by simp [ip]⟩
  have he : D hW ha =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [localItoMod_eq_zero hW hw (ha.det ℱ)] with ω h
    simp [D,expo,exponent,h 1 le_rfl,qv,driftPath]
  rw [integral_congr_ae (ae_restrict_of_ae he),setIntegral_const,smul_eq_mul,mul_one]
  have hh : eps n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

end Entropy
