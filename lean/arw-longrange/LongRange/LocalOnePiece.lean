/-
A trial of a box of level one reads only the marks of its box, and a successful trial hands up
distinct long jumps of that box, none of them a sleep.
-/
import LongRange.BoxTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace LocalOneProof

variable {d : ℕ} {sc : Scale} {ξ ξ' : Marks d}

private lemma emit_fst {x : Site d} {γ : Bool} {p : Site d × ℕ} (h : p ∈ emit ξ x γ) :
    p.1 = x := by
  unfold emit at h
  dsimp only at h
  split_ifs at h <;> simp at h
  all_goals first
    | (rw [h])
    | (rcases h with rfl | rfl <;> rfl)

/-- With good marks no jump which is made is a sleep. -/
private lemma emit_sigma (hg : Good d sc ξ) {x : Site d} {γ : Bool} {p : Site d × ℕ}
    (h : p ∈ emit ξ x γ) : sigma ξ p.1 p.2 = false := by
  have hτ : sigma ξ x (sInf {j : ℕ | sigma ξ x j = false}) = false := Nat.sInf_mem (hg x).1
  unfold emit at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · rw [List.mem_singleton.1 h]
    exact hτ
  · rcases List.mem_cons.1 h with rfl | h
    · exact hτ
    · rw [List.mem_singleton.1 h]
      exact Bool.eq_false_iff.2 h2
  · simp at h
  · rw [List.mem_singleton.1 h]
    exact Bool.eq_false_iff.2 h3

private lemma emit_nodup (x : Site d) (γ : Bool) : (emit ξ x γ).Nodup := by
  unfold emit
  dsimp only
  split_ifs <;> simp

private lemma emit_congr {x : Site d} (h : ∀ j, sigma ξ' x j = sigma ξ x j) (γ : Bool) :
    emit ξ' x γ = emit ξ x γ := by
  unfold emit
  simp only [h]

/-- The two families of marks agree in everything of level one which is attached to `x`. -/
private def SameAt (ξ ξ' : Marks d) (x : Site d) : Prop :=
  ξ'.1 x = ξ.1 x ∧ ∀ j, sigma ξ' x j = sigma ξ x j ∧ cat ξ' 1 (x, j) = cat ξ 1 (x, j) ∧
    vv ξ' 1 (x, j) = vv ξ 1 (x, j)

private lemma filter_emit {x : Site d} (h : SameAt ξ ξ' x) (γ : Bool) :
    (emit ξ x γ).filter (fun p => decide (cat ξ' 1 p = 0)) =
      (emit ξ x γ).filter (fun p => decide (cat ξ 1 p = 0)) := by
  refine List.filter_congr fun p hp => ?_
  obtain ⟨y, j⟩ := p
  obtain rfl : y = x := emit_fst hp
  rw [(h.2 j).2.1]

/-- What holds along the exploration: jumps leave processed sites, once each. -/
private structure Inv (ξ : Marks d) (s : State1 d) : Prop where
  queued : ∀ q ∈ s.queue, q.1 ∈ s.done
  made : ∀ p ∈ s.out, p.1 ∈ s.done ∧ sigma ξ p.1 p.2 = false
  nodup : s.out.Nodup

private noncomputable def start (ξ : Marks d) (e : Site d) : State1 d :=
  ⟨[e], (emit ξ e false).filter (fun p => decide (cat ξ 1 p = 0)), emit ξ e false⟩

private lemma inv_start (hg : Good d sc ξ) (e : Site d) : Inv ξ (start ξ e) := by
  unfold start
  refine ⟨fun q hq => ?_, fun p hp => ?_, emit_nodup e false⟩
  · change q ∈ (emit ξ e false).filter _ at hq
    exact List.mem_singleton.2 (emit_fst (List.mem_of_mem_filter hq))
  · change p ∈ emit ξ e false at hp
    exact ⟨List.mem_singleton.2 (emit_fst hp), emit_sigma hg hp⟩

private lemma inv_step (hg : Good d sc ξ) {s : State1 d} (h : Inv ξ s) :
    Inv ξ (step1 sc ξ s) := by
  unfold step1
  split_ifs
  · split
    · exact h
    · rename_i q rest hq
      have hrest : ∀ p ∈ rest, p.1 ∈ s.done := fun p hp =>
        h.queued p (by rw [hq]; exact List.mem_cons_of_mem _ hp)
      dsimp only
      split_ifs with hx
      · exact ⟨hrest, h.made, h.nodup⟩
      · refine ⟨fun p hp => ?_, fun p hp => ?_, h.nodup.append (emit_nodup _ _) ?_⟩
        · rcases List.mem_append.1 hp with hp | hp
          · exact List.mem_cons_of_mem _ (hrest p hp)
          · rw [emit_fst (List.mem_of_mem_filter hp)]
            exact List.mem_cons_self
        · rcases List.mem_append.1 hp with hp | hp
          · exact ⟨List.mem_cons_of_mem _ (h.made p hp).1, (h.made p hp).2⟩
          · refine ⟨?_, emit_sigma hg hp⟩
            rw [emit_fst hp]
            exact List.mem_cons_self
        · intro p hp hp'
          exact hx (emit_fst hp' ▸ (h.made p hp).1)
  · exact h

private lemma inv_iter (hg : Good d sc ξ) (e : Site d) (k : ℕ) :
    Inv ξ ((step1 sc ξ)^[k] (start ξ e)) := by
  induction k with
  | zero => exact inv_start hg e
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step hg ih

/-- One step reads only the marks of the sites which are processed after it. -/
private lemma step_eq {s : State1 d} (hq : ∀ q ∈ s.queue, q.1 ∈ s.done)
    (h : ∀ x ∈ (step1 sc ξ s).done, SameAt ξ ξ' x) : step1 sc ξ' s = step1 sc ξ s := by
  have hdone : ∀ x ∈ s.done, SameAt ξ ξ' x := fun x hx =>
    h x (BoxTools.step1_done_subset sc ξ s hx)
  by_cases hK : s.done.length < sc.K
  swap
  · simp only [step1, ite_eq_right hK]
  cases hs : s.queue with
  | nil => simp only [step1, hs]
  | cons q rest =>
    have hv : vv ξ' 1 q = vv ξ 1 q :=
      ((hdone q.1 (hq q (by rw [hs]; exact List.mem_cons_self))).2 q.2).2.2
    by_cases hx : q.1 + vv ξ 1 q ∈ s.done
    · simp only [step1, hs, hv, ite_eq_left hK, ite_eq_left hx]
    have hxs : SameAt ξ ξ' (q.1 + vv ξ 1 q) :=
      h _ (by simp only [step1, hs, ite_eq_left hK, ite_eq_right hx, List.mem_cons_self])
    have he := emit_congr (fun j => (hxs.2 j).1) (ξ.1 (q.1 + vv ξ 1 q))
    simp only [step1, hs, hv, ite_eq_left hK, ite_eq_right hx, hxs.1, he, filter_emit hxs]

private lemma run_eq (hg : Good d sc ξ) {e : Site d} (he : SameAt ξ ξ' e)
    (h : ∀ x ∈ (run1 sc ξ e).done, SameAt ξ ξ' x) : run1 sc ξ' e = run1 sc ξ e := by
  have h0 : start ξ' e = start ξ e := by
    unfold start
    rw [emit_congr (fun j => (he.2 j).1), filter_emit he]
  have hk : ∀ k ≤ 2 * sc.K + 1,
      (step1 sc ξ')^[k] (start ξ e) = (step1 sc ξ)^[k] (start ξ e) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      refine step_eq (inv_iter hg e k).queued fun x hx => h x ?_
      refine BoxTools.step1_iterate_done_subset sc ξ _ hk ?_
      rwa [Function.iterate_succ_apply']
  show (step1 sc ξ')^[2 * sc.K + 1] (start ξ' e) = (step1 sc ξ)^[2 * sc.K + 1] (start ξ e)
  rw [h0]
  exact hk _ le_rfl

end LocalOneProof

open LocalOneProof in
theorem LocalOnePiece_holds : LocalOnePiece := by
  intro hconf d lam c₀ C₀ α hset e he ξ hg
  have hbox := hconf d lam c₀ C₀ α hset e he ξ hg
  generalize scaleOf d lam c₀ α = sc at he hg hbox ⊢
  have hinv : Inv ξ (run1 sc ξ e) := inv_iter hg e _
  refine ⟨fun ξ' hag => ?_, fun out hout => ?_⟩
  · have hA : ∀ x, boxAt d sc 1 x = boxAt d sc 1 e → SameAt ξ ξ' x := fun x hx =>
      ⟨(hag x hx).1, fun j => ⟨((hag x hx).2 j).1, (((hag x hx).2 j).2 1 le_rfl le_rfl).1,
        (((hag x hx).2 j).2 1 le_rfl le_rfl).2.1⟩⟩
    have hrun := run_eq hg (hA e rfl) fun x hx => hA x (hbox x hx).1
    have hlong : long1 sc ξ' (run1 sc ξ e) = long1 sc ξ (run1 sc ξ e) := by
      refine List.filter_congr fun p hp => ?_
      have hp' := (hinv.made p (List.mem_of_mem_take hp)).1
      rw [((hA p.1 (hbox _ hp').1).2 p.2).2.1]
    change trial1 sc ξ' e = trial1 sc ξ e
    unfold trial1
    simp only [hrun, hlong]
  · change trial1 sc ξ e = some out at hout
    unfold trial1 at hout
    dsimp only at hout
    split_ifs at hout with h
    obtain rfl := Option.some.inj hout
    have hsub : ((long1 sc ξ (run1 sc ξ e)).take (mOut d sc 1)).Sublist (run1 sc ξ e).out :=
      (List.take_sublist _ _).trans (List.filter_sublist.trans (List.take_sublist _ _))
    refine ⟨List.length_take_of_le h.2, hinv.nodup.sublist hsub, fun q hq => ?_⟩
    have hm := hinv.made q (hsub.subset hq)
    have hl : q ∈ long1 sc ξ (run1 sc ξ e) := List.mem_of_mem_take hq
    refine ⟨hm.2, (hbox _ hm.1).1, fun i h1 h2 => ?_⟩
    obtain rfl : i = 1 := le_antisymm h2 h1
    exact ⟨of_decide_eq_true (List.mem_filter.1 hl).2, (hbox _ hm.1).2⟩

end Short
end ArwLongrange
