/-
The column of one particle at every site, weighted by the total reward, lies in the cone at weight
one (l.575-582). The column of the weight `e^{-s w}` on the letters is killed by the projections at
that weight, hence is at most zero on the projections at weight one; the column at weight one is
zero there, and the weighted column is the derivative in `s`.
-/
import Hyperuniformity.PenaltyNeg
import Hyperuniformity.ConePi

open MeasureTheory Filter
open scoped Topology ENNReal NNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

private lemma stable_pattern (x : S.V → Bool) : StableOn S.onV (S.liftC (ofPattern x)) := by
  intro k hk
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
  change actives (if x j then none else some 0) = 0
  split_ifs <;> rfl

/-- The column obtained from one particle at every site at weight `e^{-s w}`. -/
private noncomputable def sat (w : ∀ k, S.A k → ℝ≥0) (s : ℝ) (y : S.V → Bool) : ℝ :=
  stab (S.aug (S.ew w s)) S.onV (S.ind y) (S.liftC fun _ => some 1)

/-- The column of weight `e^{-s w}` is killed by the projections at that weight. -/
private lemma sat_kills (wf : WeightFacts) (w : ∀ k, S.A k → ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (i : S.V)
    (g : Conf (Option S.V) → ℝ) :
    S.colF (S.sat w s) (proj (S.aug (S.ew w s)) S.onV S.cem (some i) g) = 0 := by
  have hN := wf.1 S _ (S.ew_le w hs)
  have hn : (none : Option S.V) ∉ S.onV := by simp [onV]
  set q := proj (S.aug (S.ew w s)) S.onV S.cem (some i) g with hq
  have hz : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → q ζ = 0 := by
    intro ζ h
    have hD : none ∈ insert (some i) S.cem := by simp [cem]
    have hW : none ∉ S.onV.erase (some i) := fun c => hn (Finset.mem_of_mem_erase c)
    have hGz : ∀ θ : Conf (Option S.V), θ none ≠ some 0 →
        avoid (S.aug (S.ew w s)) (S.onV.erase (some i)) (insert (some i) S.cem) g θ = 0 :=
      fun θ hθ => avoid_eq_zero hN g hD hW hθ
    rw [hq]
    unfold proj
    split_ifs
    · exact hGz ζ h
    · rw [sendOut_eq_zero hGz (some i) (by rwa [emptyAt_apply_ne _ (Option.some_ne_none i).symm]),
        mul_zero]
    · rfl
  have hsum : S.colF (S.sat w s) q
      = stab (S.aug (S.ew w s)) S.onV q (S.liftC fun _ => some 1) := by
    refine Eq.trans ?_ (S.pchain_split _ hN hz [] (S.liftC fun _ => some 1)).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (S.sat w s x * ·) (stab_of_stable (S.stable_pattern x) q).symm
  have hi : (some i : Option S.V) ∈ S.onV := by simp [onV]
  have hdis : Disjoint S.onV S.cem := by
    unfold cem
    exact Finset.disjoint_singleton_right.2 hn
  rw [hsum, hq, congrFun (stab_proj hN hi hdis g)]
  exact proj_of_active g (by change 0 < 1; norm_num)

private lemma sat_nonpos (wf : WeightFacts) (w : ∀ k, S.A k → ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (i : S.V)
    {g : Conf (Option S.V) → ℝ} (hg : NonnegOn S.onV g) :
    S.colF (S.sat w s) (proj (S.aug fun _ _ => 1) S.onV S.cem (some i) g) ≤ 0 := by
  have hr : ∀ i a, S.ew w s i a ≤ 1 := S.ew_le w hs
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (S.sat_kills wf w hs i g).le
  exact mul_le_mul_of_nonneg_left (S.proj_weight_le wf.1 hr i hg (S.stable_pattern x))
    (S.pchain_nonneg _ (wf.1 S _ hr) (S.pchain_ind_nonneg _) _)

private lemma sat_zero (wf : WeightFacts) (w : ∀ k, S.A k → ℝ≥0) (i : S.V)
    (g : Conf (Option S.V) → ℝ) :
    S.colF (S.sat w 0) (proj (S.aug fun _ _ => 1) S.onV S.cem (some i) g) = 0 := by
  have := S.sat_kills wf w le_rfl i g
  rwa [S.ew_zero] at this

end Sys

open Sys

theorem pN1_holds : pN1 := by
  intro sh rs _ lr wf S w
  have hprob : IsProbabilityMeasure S.law := S.law_prob
  have hJ : Integrable (S.rew w 1) S.law := S.rew_integrable sh rs w 1
  set E : (S.V → Bool) → Set (Env S.A) :=
    fun x => {ω | bits0 ω = fun _ => false} ∩ {ω | S.finalBits 1 ω = x} with hE
  set p : ℝ := S.law.real {ω : Env S.A | bits0 ω = fun _ => false} with hp
  have hsat : ∀ x, S.satCol w x = (∫ ω in E x, S.rew w 1 ω ∂S.law) / p := by
    intro x
    unfold satCol
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => S.rew_nonneg w 1 ω) hJ.1.restrict]
    simp only [S.reward_eq]
    rfl
  refine ⟨fun x => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun i g hg => ?_⟩
  set q := proj (S.aug fun _ _ => 1) S.onV S.cem (some i) g with hq
  rcases eq_or_ne p 0 with h0 | h0
  · refine (Finset.sum_eq_zero fun x _ => ?_).ge
    rw [hsat, h0, div_zero, zero_mul]
  have hstart : S.start (fun _ => false) 1 = fun _ => some 1 := by
    funext k
    simp [start]
  have hint : ∀ s : ℝ, 0 ≤ s → ∀ x,
      ∫ ω in E x, Real.exp (-(s * S.rew w 1 ω)) ∂S.law = p * S.sat w s x := by
    intro s hs x
    have := S.ew_stacks lr wf w hs 1 (fun _ => false) x hJ
    rwa [hstart] at this
  have hlim : ∀ x, Tendsto (fun n => (S.sat w 0 x - S.sat w (eps n) x) / eps n) atTop
      (𝓝 (S.satCol w x)) := by
    intro x
    rw [hsat]
    refine ((slope_int S.law hJ (S.rew_nonneg w 1) (E x)).div_const p).congr fun n => ?_
    have h00 : S.law.real (E x) = p * S.sat w 0 x := by simpa using hint 0 le_rfl x
    rw [h00, hint (eps n) (eps_pos n).le]
    field_simp
  have htot : Tendsto (fun n => S.colF (fun x => (S.sat w 0 x - S.sat w (eps n) x) / eps n) q)
      atTop (𝓝 (S.colF (S.satCol w) q)) :=
    tendsto_finsetSum _ fun x _ => (hlim x).mul_const _
  refine ge_of_tendsto' htot fun n => ?_
  have e : S.colF (fun x => (S.sat w 0 x - S.sat w (eps n) x) / eps n) q
      = (S.colF (S.sat w 0) q - S.colF (S.sat w (eps n)) q) / eps n := by
    unfold colF
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, hq, S.sat_zero wf w i g, zero_sub]
  exact div_nonneg (neg_nonneg.2 (S.sat_nonpos wf w (eps_pos n).le i hg)) (eps_pos n).le

end ArwLower
