/-
The column obtained from one particle at every site lies in the cone at weight `r ≤ 1`, and at
weight one this cone is the cone of `ArwMonotonicity` (l.402).

The projection at weight `r` is at least the projection at weight one on stable states, since a
weight only lowers the term which is subtracted; the projection at weight one vanishes where every
site has an active particle.
-/
import Hyperuniformity.Weight

open Filter
open scoped ENNReal Topology

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### The entries of `aug` -/

private lemma wP_nonneg (r : ∀ i, S.A i → ℝ≥0∞) (i j : S.V) : 0 ≤ S.wP r i j := by
  unfold wP
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma wSink_nonneg (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) : 0 ≤ S.wSink r i := by
  unfold wSink
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma weight_toReal_le {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1) (i : S.V)
    (a : S.A i) : (S.net.p i a * r i a).toReal ≤ (S.net.p i a * 1).toReal := by
  rw [mul_one]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (mul_le_of_le_one_right' (hr i a))

private lemma wP_le_one {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1) (i j : S.V) :
    S.wP r i j ≤ S.wP (fun _ _ => 1) i j := by
  unfold wP
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  exacts [S.weight_toReal_le hr i a, le_rfl]

private lemma wSink_le_one {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1) (i : S.V) :
    S.wSink r i ≤ S.wSink (fun _ _ => 1) i := by
  unfold wSink
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  exacts [S.weight_toReal_le hr i a, le_rfl]

private lemma row_at_one (i : S.V) :
    ∑ j, S.wP (fun _ _ => 1) i j + S.wSink (fun _ _ => 1) i = 1 := by
  unfold wP wSink
  simp only [mul_one]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have h : ∀ a, (∑ j, if S.net.head i a = some j then (S.net.p i a).toReal else 0)
      + (if S.net.head i a = none then (S.net.p i a).toReal else 0) = (S.net.p i a).toReal := by
    intro a
    cases S.net.head i a <;> simp
  simp only [h]
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _,
    ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]

private lemma loss_at_one (i : S.V) : (S.aug fun _ _ => 1).P (some i) none = 0 := by
  change 1 - ∑ j, S.wP (fun _ _ => 1) i j - S.wSink (fun _ _ => 1) i = 0
  have := S.row_at_one i
  linarith

/-- A step of the network from a site of `S`, split into the jumps to the sites of `S`, the jump
to the held site and the sink. -/
private lemma aug_sum (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (F : Option S.V → ℝ) (c : ℝ) :
    ∑ x, (S.aug r).P (some i) x * F x + (1 - ∑ x, (S.aug r).P (some i) x) * c
      = (S.aug r).P (some i) none * F none + ∑ j, S.wP r i j * F (some j) + S.wSink r i * c := by
  have h : 1 - ∑ x, (S.aug r).P (some i) x = S.wSink r i := by
    rw [Fintype.sum_option]
    change 1 - ((1 - ∑ j, S.wP r i j - S.wSink r i) + ∑ j, S.wP r i j) = S.wSink r i
    ring
  rw [h, Fintype.sum_option]
  rfl

private lemma none_notMem_onV : (none : Option S.V) ∉ S.onV := by simp [onV]

private lemma exists_of_mem_onV {k : Option S.V} (hk : k ∈ S.onV) : ∃ j, k = some j := by
  cases k with
  | none => exact absurd hk S.none_notMem_onV
  | some j => exact ⟨j, rfl⟩

/-! ### Comparison of two weights -/

/-- A stabilization which avoids the held site is at most the one at weight one. -/
private lemma avoid_weight_le (hA : AugAdmissible) {r : ∀ i, S.A i → ℝ≥0∞}
    (hr : ∀ i a, r i a ≤ 1) {W D : Finset (Option S.V)} (hW : W ⊆ S.onV) (hD : none ∈ D)
    {g : Conf (Option S.V) → ℝ}
    (hg : ∀ ζ, StableOn W ζ → (∀ d ∈ D, ζ d = some 0) → 0 ≤ g ζ) (η : Conf (Option S.V)) :
    avoid (S.aug r) W D g η ≤ avoid (S.aug fun _ _ => 1) W D g η := by
  have hNr := hA S r hr
  have hN1 := hA S (fun _ _ => 1) fun _ _ => le_rfl
  have hWn : none ∉ W := fun h => S.none_notMem_onV (hW h)
  set H := avoid (S.aug fun _ _ => 1) W D g with hH
  have hH0 : ∀ ζ, 0 ≤ H ζ := fun ζ => by
    rw [hH]
    refine stab_nonneg hN1 (fun θ hθ => ?_) ζ
    split_ifs with c
    exacts [hg θ hθ c, le_rfl]
  have hHz : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → H ζ = 0 := fun ζ h =>
    avoid_eq_zero hN1 g hD hWn h
  have hsup : ∀ ζ, ∀ k ∈ W, 0 < actives (ζ k) → topple (S.aug r) k H ζ ≤ H ζ := by
    intro ζ k hk ha
    have h1 : topple (S.aug fun _ _ => 1) k H ζ = H ζ := harmonic_avoid hN1 g ζ k hk ha
    refine le_of_le_of_eq ?_ h1
    obtain ⟨i, rfl⟩ := S.exists_of_mem_onV (hW hk)
    have hz : H (jump ζ (some i) none) = 0 := hHz _ (by
      unfold jump
      rw [Function.update_self]
      exact arrive_ne_empty _)
    unfold topple
    rw [S.aug_sum, S.aug_sum, hz, mul_zero, mul_zero]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
      (sub_nonneg.2 (sleepProb_lt_one hNr _).le)) _
    · refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
      exact mul_le_mul_of_nonneg_right (S.wP_le_one hr i j) (hH0 _)
    · exact mul_le_mul_of_nonneg_right (S.wSink_le_one hr i) (hH0 _)
  unfold avoid at hH ⊢
  refine le_of_tendsto' (tendsto_stab hNr _ η) fun n => ?_
  induction n generalizing η with
  | zero =>
    change onStable W _ η ≤ H η
    unfold onStable
    split_ifs with hs
    · exact le_of_eq (by rw [hH, stab_of_stable hs])
    · exact hH0 η
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hs : StableOn W η
    · rw [ostep_of_stable hs]
      exact ih η
    obtain ⟨k, hk, ha, e⟩ := ostep_choice (N := S.aug r) hs
    rw [e]
    exact (topple_mono hNr k ih η).trans (hsup η k hk ha)

/-! ### `π_V` -/

/-- The column `π_V` applied to a test which vanishes off the empty held site. -/
private lemma colF_piCol (hA : AugAdmissible) {h : Conf (Option S.V) → ℝ}
    (hh : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → h ζ = 0) :
    S.colF S.piCol h
      = stab (S.aug fun _ _ => 1) S.onV h (S.liftC fun _ => some 1) := by
  have hN1 := hA S (fun _ _ => 1) fun _ _ => le_rfl
  have e : ∀ x, S.piCol x * h (S.liftC (ofPattern x))
      = stab (S.aug fun _ _ => 1) S.onV (fun ζ => h (S.liftC (ofPattern x)) * S.ind x ζ)
          (S.liftC fun _ => some 1) := fun x => by
    rw [stab_smul hN1, mul_comm]
    rfl
  unfold colF
  rw [Finset.sum_congr rfl fun x _ => e x, ← stab_sum hN1]
  refine stab_congr (fun ζ hζ => ?_) _
  by_cases c : ζ none = some 0
  · have hz : S.liftC (ofPattern (pattern fun i => ζ (some i))) = ζ := by
      funext k
      cases k with
      | none => exact c.symm
      | some i =>
        have hi : actives (ζ (some i)) = 0 := hζ (some i) (by simp [onV])
        change (if (ζ (some i)).isNone then none else some 0) = ζ (some i)
        cases hk : ζ (some i) with
        | none => rfl
        | some m =>
          rw [hk] at hi
          change m = 0 at hi
          simp [hi]
    rw [Finset.sum_eq_single (pattern fun i => ζ (some i))]
    · rw [hz, ind, ite_eq_left ⟨c, rfl⟩, mul_one]
    · intro x _ hx
      rw [ind, ite_eq_right fun d => hx d.2.symm, mul_zero]
    · exact fun d => absurd (Finset.mem_univ _) d
  · rw [hh ζ c]
    exact Finset.sum_eq_zero fun x _ => by rw [ind, ite_eq_right fun d => c d.1, mul_zero]

/-- On stable states the projection at weight `r` is at least the one at weight one. -/
lemma proj_weight_le (hA : AugAdmissible) {r : ∀ i, S.A i → ℝ≥0∞}
    (hr : ∀ i a, r i a ≤ 1) (i : S.V) {g : Conf (Option S.V) → ℝ} (hg : NonnegOn S.onV g)
    {ζ : Conf (Option S.V)} (hζ : StableOn S.onV ζ) :
    proj (S.aug fun _ _ => 1) S.onV S.cem (some i) g ζ
      ≤ proj (S.aug r) S.onV S.cem (some i) g ζ := by
  have hNr := hA S r hr
  have hN1 := hA S (fun _ _ => 1) fun _ _ => le_rfl
  set W := S.onV.erase (some i) with hWd
  set D := insert (some i) S.cem with hDd
  have hW : W ⊆ S.onV := Finset.erase_subset _ _
  have hD : none ∈ D := by simp [hDd, cem]
  have hgW : ∀ θ, StableOn W θ → (∀ d ∈ D, θ d = some 0) → 0 ≤ g θ := by
    intro θ hθ c
    refine hg θ fun k hk => ?_
    by_cases e : k = some i
    · rw [e, c _ (Finset.mem_insert_self _ _)]
      rfl
    · exact hθ k (Finset.mem_erase.2 ⟨e, hk⟩)
  have hsW : StableOn W ζ := fun k hk => hζ k (hW hk)
  unfold proj
  rw [← hWd, ← hDd]
  split_ifs with h0 h1
  · unfold avoid
    rw [stab_of_stable hsW, stab_of_stable hsW]
  · have hsend : sendOut (S.aug r) (some i) (avoid (S.aug r) W D g) (emptyAt (some i) ζ)
        ≤ sendOut (S.aug fun _ _ => 1) (some i) (avoid (S.aug fun _ _ => 1) W D g)
            (emptyAt (some i) ζ) := by
      have hG0 : ∀ θ, 0 ≤ avoid (S.aug r) W D g θ := fun θ => by
        refine stab_nonneg hNr (fun κ hκ => ?_) θ
        split_ifs with c
        exacts [hgW κ hκ c, le_rfl]
      have hGz : ∀ (r' : ∀ i, S.A i → ℝ≥0∞), Admissible (S.aug r') →
          ∀ ξ : Conf (Option S.V), avoid (S.aug r') W D g (addParticle ξ none) = 0 :=
        fun r' hN ξ => avoid_eq_zero hN g hD (fun h => S.none_notMem_onV (hW h)) (by
          rw [addParticle_apply_self]
          exact arrive_ne_empty _)
      unfold sendOut
      rw [S.aug_sum, S.aug_sum, hGz r hNr, hGz _ hN1, mul_zero, mul_zero, zero_add, zero_add]
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
      · exact mul_le_mul (S.wP_le_one hr i j) (S.avoid_weight_le hA hr hW hD hgW _) (hG0 _)
          (S.wP_nonneg _ _ _)
      · exact mul_le_mul (S.wSink_le_one hr i) (S.avoid_weight_le hA hr hW hD hgW _) (hG0 _)
          (S.wSink_nonneg _ _)
    have hs : sleepProb (S.aug fun _ _ => 1) (some i) = sleepProb (S.aug r) (some i) := rfl
    rw [hs, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hsend
      (div_nonneg (sub_nonneg.2 (sleepProb_lt_one hNr _).le) (sleepProb_pos hNr _).le)
  · exact le_rfl

private lemma piCol_mem (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞) (hr : ∀ i a, r i a ≤ 1) :
    S.Kz r S.piCol := by
  have hNr := hA S r hr
  have hN1 := hA S (fun _ _ => 1) fun _ _ => le_rfl
  refine ⟨fun x => ?_, fun i g hg => ?_⟩
  · refine stab_nonneg hN1 (fun ζ _ => ?_) _
    unfold ind
    split_ifs <;> norm_num
  have hz : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 →
      proj (S.aug r) S.onV S.cem (some i) g ζ = 0 := by
    intro ζ h
    have hD : none ∈ insert (some i) S.cem := by simp [cem]
    have hW : none ∉ S.onV.erase (some i) := fun c => S.none_notMem_onV (Finset.mem_of_mem_erase c)
    have hGz : ∀ θ : Conf (Option S.V), θ none ≠ some 0 →
        avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) g θ = 0 :=
      fun θ hθ => avoid_eq_zero hNr g hD hW hθ
    unfold proj
    split_ifs
    · exact hGz ζ h
    · rw [sendOut_eq_zero hGz (some i) (by rwa [emptyAt_apply_ne _ (Option.some_ne_none i).symm]),
        mul_zero]
    · rfl
  rw [S.colF_piCol hA hz]
  have hi : (some i : Option S.V) ∈ S.onV := by simp [onV]
  have hdis : Disjoint S.onV S.cem := by
    unfold cem
    exact Finset.disjoint_singleton_right.2 S.none_notMem_onV
  have h0 : proj (S.aug fun _ _ => 1) S.onV S.cem (some i) g (S.liftC fun _ => some 1) = 0 :=
    proj_of_active g (by change 0 < 1; norm_num)
  rw [← h0, ← congrFun (stab_proj hN1 hi hdis g) (S.liftC fun _ => some 1)]
  exact stab_mono hN1 (fun ζ hζ => S.proj_weight_le hA hr i hg hζ) _

/-! ### The cone at weight one -/

/-- At weight one nothing reaches the held site, so the tests need only agree where it is
empty. -/
private lemma stab_congr_empty (hA : AugAdmissible) {W : Finset (Option S.V)} (hW : W ⊆ S.onV)
    {f g : Conf (Option S.V) → ℝ}
    (h : ∀ ζ : Conf (Option S.V), ζ none = some 0 → StableOn W ζ → f ζ = g ζ)
    {η : Conf (Option S.V)} (hη : η none = some 0) :
    stab (S.aug fun _ _ => 1) W f η = stab (S.aug fun _ _ => 1) W g η := by
  have hN1 := hA S (fun _ _ => 1) fun _ _ => le_rfl
  refine tendsto_nhds_unique (tendsto_stab hN1 f η) ((tendsto_stab hN1 g η).congr fun n => ?_)
  induction n generalizing η with
  | zero =>
    change onStable W g η = onStable W f η
    unfold onStable
    split_ifs with hs
    exacts [(h η hη hs).symm, rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases hs : StableOn W η
    · rw [ostep_of_stable hs, ostep_of_stable hs]
      exact ih hη
    obtain ⟨k, hk, _, e⟩ := ostep_choice (N := S.aug fun _ _ => 1) hs
    obtain ⟨i, rfl⟩ := S.exists_of_mem_onV (hW hk)
    have hne : (none : Option S.V) ≠ some i := (Option.some_ne_none i).symm
    have ha : attempt η (some i) none = some 0 := by
      unfold attempt; rwa [Function.update_of_ne hne]
    have hl : leave η (some i) none = some 0 := by
      unfold leave; rwa [Function.update_of_ne hne]
    have hj : ∀ j, jump η (some i) (some j) none = some 0 := fun j => by
      unfold jump; rwa [Function.update_of_ne (Option.some_ne_none j).symm]
    rw [e, e]
    unfold topple
    rw [S.aug_sum, S.aug_sum, S.loss_at_one, zero_mul, zero_mul, ih ha, ih hl]
    simp only [fun j => ih (hj j)]

private lemma cone_at_one (hA : AugAdmissible) (μ : (S.V → Bool) → ℝ)
    (hμ : S.Kz (fun _ _ => 1) μ) : InCone (S.aug fun _ _ => 1) S.onV (S.colF μ) := by
  refine ⟨⟨fun f g => ?_, fun c f => ?_⟩, fun g hg => ?_, fun k hk g _ hg => ?_⟩
  · unfold colF
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · unfold colF
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  · refine Finset.sum_nonneg fun x _ => mul_nonneg (hμ.nonneg x) (hg _ fun k hk => ?_)
    obtain ⟨j, rfl⟩ := S.exists_of_mem_onV hk
    change actives (if x j then none else some 0) = 0
    split_ifs <;> rfl
  obtain ⟨i, rfl⟩ := S.exists_of_mem_onV hk
  refine (hμ.proj i g hg).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  congr 1
  set W := S.onV.erase (some i) with hWd
  have hG : ∀ η : Conf (Option S.V), η none = some 0 →
      avoid (S.aug fun _ _ => 1) W (insert (some i) S.cem) g η
        = avoid (S.aug fun _ _ => 1) W (insert (some i) ∅) g η := by
    intro η hη
    refine S.stab_congr_empty hA (Finset.erase_subset _ _) (fun ζ hz _ => ?_) hη
    have e : (∀ d ∈ insert (some i) S.cem, ζ d = some 0)
        ↔ (∀ d ∈ insert (some i) (∅ : Finset (Option S.V)), ζ d = some 0) := by
      simp [cem, hz]
    by_cases c : ∀ d ∈ insert (some i) S.cem, ζ d = some 0
    · rw [ite_eq_left c, ite_eq_left (e.1 c)]
    · rw [ite_eq_right c, ite_eq_right (mt e.2 c)]
  have hx : S.liftC (ofPattern x) none = some 0 := rfl
  unfold proj
  rw [← hWd]
  split_ifs
  · exact hG _ hx
  · have hx' : emptyAt (some i) (S.liftC (ofPattern x)) none = some 0 := by
      rwa [emptyAt_apply_ne _ (Option.some_ne_none i).symm]
    have hadd : ∀ j, addParticle (emptyAt (some i) (S.liftC (ofPattern x))) (some j) none
        = some 0 := fun j => by
      rwa [addParticle_apply_ne _ (Option.some_ne_none j).symm]
    unfold sendOut
    rw [S.aug_sum, S.aug_sum, S.loss_at_one, zero_mul, zero_mul, hG _ hx']
    simp only [fun j => hG _ (hadd j)]
  · rfl

end Sys

open Sys

/-- `π_V` lies in the cone at every weight, and at weight one the cone is that of the library. -/
theorem PieceConePi_holds : PieceConePi := by
  intro hA _
  exact ⟨fun S r hr => S.piCol_mem hA r hr, fun S μ hμ => S.cone_at_one hA μ hμ⟩

end ArwLower
