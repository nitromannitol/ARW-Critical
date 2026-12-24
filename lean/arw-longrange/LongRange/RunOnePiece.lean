/-
A trial of a box of level one is carried out by legal topplings in its box: each processed site is
one which has received a particle and has not been toppled.
-/
import LongRange.BoxTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Short
namespace RunOneProof

variable {d : ℕ} {sc : Scale} {ξ : Marks d} {N : ℕ}

private lemma ins_some {x : Site d} {j : ℕ} (h : sigma ξ x j = false) :
    (envOf d sc N ξ).2 x j = some (jumpVec d sc ξ N (x, j)) := by
  simp [envOf, h]

private lemma ins_eq {x y : Site d} {j : ℕ} (h : (envOf d sc N ξ).2 x j = some y) :
    y = jumpVec d sc ξ N (x, j) := by
  cases hs : sigma ξ x j
  · rw [ins_some hs] at h
    exact (Option.some.inj h).symm
  · simp [envOf, hs] at h

private lemma ins_ne_none (x : Site d) (j : ℕ) :
    (envOf d sc N ξ).2 x j ≠ none ↔ sigma ξ x j = false := by
  cases hs : sigma ξ x j <;> simp [envOf, hs]

/-- Processing one site: the topplings of one arrival, and the jumps which `emit` lists. -/
private lemma process (harr : ArrivalPiece) (hg : Good d sc ξ) (l : List (Site d)) (x : Site d)
    (γ : Bool) (hL : Legal (seedInit ξ.1) (envOf d sc N ξ).2 l)
    (hact : 0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 l).1 x)) (h0 : l.count x = 0)
    (hγ : γ = true → x ≠ 0 ∧ ξ.1 x = true) :
    ∃ t, 1 ≤ t ∧ Legal (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ List.replicate t x) ∧
      (∀ q ∈ emit ξ x γ, q.1 = x ∧ q.2 < t ∧ sigma ξ q.1 q.2 = false ∧
        0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ List.replicate t x)).1
          (q.1 + jumpVec d sc ξ N q))) ∧
      ∀ z, z ≠ x → 0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 l).1 z) →
        0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ List.replicate t x)).1 z) := by
  have hset : {j : ℕ | (envOf d sc N ξ).2 x j ≠ none} = {j : ℕ | sigma ξ x j = false} :=
    Set.ext fun j => ins_ne_none x j
  have h := harr d ξ.1 (envOf d sc N ξ).2 l x γ
    (fun j y hy => by
      rw [ins_eq hy]
      exact ((hg x).2 j).1 N)
    hL hact h0 hγ
    (fun _ => by
      obtain ⟨j, hj⟩ := (hg x).1
      exact ⟨j, (ins_ne_none x j).2 hj⟩)
  rw [hset] at h
  obtain ⟨hleg, htar, hkeep⟩ := h
  set t := if γ then sInf {j : ℕ | sigma ξ x j = false} + 2 else 1 with ht
  have hτ : sigma ξ x (sInf {j : ℕ | sigma ξ x j = false}) = false := Nat.sInf_mem (hg x).1
  have hmem : ∀ q ∈ emit ξ x γ, q.1 = x ∧ q.2 < t ∧ sigma ξ q.1 q.2 = false := by
    intro q hq
    unfold emit at hq
    cases γ
    · have ht1 : t = 1 := by simp [ht]
      cases hs : sigma ξ x 0
      · simp [hs] at hq
        subst hq
        exact ⟨rfl, show 0 < t by omega, hs⟩
      · simp [hs] at hq
    · have ht2 : t = sInf {j : ℕ | sigma ξ x j = false} + 2 := by simp [ht]
      simp only [ite_true, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨rfl, show sInf {j : ℕ | sigma ξ x j = false} < t by omega, hτ⟩
      · cases hs : sigma ξ x (sInf {j : ℕ | sigma ξ x j = false} + 1)
        · simp [hs] at hq
          subst hq
          exact ⟨rfl, show sInf {j : ℕ | sigma ξ x j = false} + 1 < t by omega, hs⟩
        · simp [hs] at hq
  refine ⟨t, ?_, hleg, fun q hq => ?_, hkeep⟩
  · rw [ht]
    split_ifs <;> omega
  · obtain ⟨h1, h2, h3⟩ := hmem q hq
    refine ⟨h1, h2, h3, ?_⟩
    have h4 := htar q.2 h2 (jumpVec d sc ξ N q) (by
      rw [h1] at h3
      rw [ins_some h3, ← h1])
    rwa [h1]

/-- What holds between the state of the exploration and the topplings `l'` added after `l`. -/
private structure Inv (sc : Scale) (ξ : Marks d) (N : ℕ) (e : Site d) (l : List (Site d))
    (s : State1 d) (l' : List (Site d)) : Prop where
  legal : Legal (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ l')
  nodup : s.done.Nodup
  sub : ∀ x ∈ l', x ∈ s.done
  sup : ∀ x ∈ s.done, x ∈ l'
  start : e ∈ s.done
  made : ∀ q ∈ s.out, q.2 < l'.count q.1
  active : ∀ q ∈ s.out, q.1 + jumpVec d sc ξ N q ∉ s.done →
    0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ l')).1
      (q.1 + jumpVec d sc ξ N q))
  queued : ∀ q ∈ s.queue, q ∈ s.out ∧ cat ξ 1 q = 0

private lemma step_inv (harr : ArrivalPiece) (hland : LandPiece) (hg : Good d sc ξ) (hN : 1 ≤ N)
    {e : Site d} {l : List (Site d)}
    (hz : boxAt d sc 1 0 = boxAt d sc 1 e → e = 0)
    (hno : ∀ x, boxAt d sc 1 x = boxAt d sc 1 e → l.count x = 0)
    {s : State1 d} {l' : List (Site d)} (hi : Inv sc ξ N e l s l')
    (hbox : ∀ x ∈ (step1 sc ξ s).done, boxAt d sc 1 x = boxAt d sc 1 e) :
    ∃ m, Inv sc ξ N e l (step1 sc ξ s) (l' ++ m) := by
  have same : ∃ m, Inv sc ξ N e l s (l' ++ m) := ⟨[], by rwa [List.append_nil]⟩
  by_cases hK : s.done.length < sc.K
  swap
  · have hs : step1 sc ξ s = s := by
      unfold step1
      rw [ite_eq_right hK]
    rwa [hs]
  cases hq : s.queue with
  | nil =>
    have hs : step1 sc ξ s = s := by
      unfold step1
      rw [ite_eq_left hK, hq]
    rwa [hs]
  | cons q rest =>
    by_cases hx : q.1 + vv ξ 1 q ∈ s.done
    · have hs : step1 sc ξ s = ⟨s.done, rest, s.out⟩ := by
        unfold step1
        rw [ite_eq_left hK, hq]
        exact ite_eq_left hx
      rw [hs]
      refine ⟨[], ?_⟩
      rw [List.append_nil]
      exact ⟨hi.legal, hi.nodup, hi.sub, hi.sup, hi.start, hi.made, hi.active,
        fun p hp => hi.queued p (by rw [hq]; exact List.mem_cons_of_mem _ hp)⟩
    set x := q.1 + vv ξ 1 q with hxdef
    have hs : step1 sc ξ s = ⟨x :: s.done,
        rest ++ (emit ξ x (ξ.1 x)).filter (fun p => decide (cat ξ 1 p = 0)),
        s.out ++ emit ξ x (ξ.1 x)⟩ := by
      unfold step1
      rw [ite_eq_left hK, hq]
      exact ite_eq_right hx
    rw [hs] at hbox ⊢
    have hxbox : boxAt d sc 1 x = boxAt d sc 1 e := hbox x List.mem_cons_self
    obtain ⟨hqo, hqc⟩ := hi.queued q (by rw [hq]; exact List.mem_cons_self)
    have htar : q.1 + jumpVec d sc ξ N q = x :=
      (hland d sc ξ N q 1 le_rfl hN (fun i h1 h2 => by omega) hqc (fun i h1 h2 => by omega)).1
    have hact := hi.active q hqo (by rw [htar]; exact hx)
    rw [htar] at hact
    have h0 : (l ++ l').count x = 0 := by
      rw [List.count_append, hno x hxbox, List.count_eq_zero.2 fun h => hx (hi.sub x h)]
    have hx0 : x ≠ 0 := by
      intro h
      have he : e = 0 := hz (by rw [← h]; exact hxbox)
      exact hx (by rw [h, ← he]; exact hi.start)
    obtain ⟨t, ht1, hleg, hnew, hkeep⟩ :=
      process harr hg (l ++ l') x (ξ.1 x) hi.legal hact h0 (fun h => ⟨hx0, h⟩)
    have hself : x ∈ List.replicate t x := List.mem_replicate.2 ⟨by omega, rfl⟩
    refine ⟨List.replicate t x, ⟨by rwa [← List.append_assoc],
      List.nodup_cons.2 ⟨hx, hi.nodup⟩, ?_, ?_, List.mem_cons_of_mem _ hi.start, ?_, ?_, ?_⟩⟩
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact List.mem_cons_of_mem _ (hi.sub y h)
      · rw [(List.mem_replicate.1 h).2]
        exact List.mem_cons_self
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | h
      · exact List.mem_append_right _ hself
      · exact List.mem_append_left _ (hi.sup y h)
    · intro p hp
      rw [List.count_append]
      rcases List.mem_append.1 hp with h | h
      · exact (hi.made p h).trans_le (Nat.le_add_right _ _)
      · obtain ⟨h1, h2, -, -⟩ := hnew p h
        rw [h1, List.count_replicate_self]
        omega
    · intro p hp hnot
      rw [← List.append_assoc]
      rcases List.mem_append.1 hp with h | h
      · have h1 : p.1 + jumpVec d sc ξ N p ≠ x := fun e' =>
          hnot (by rw [e']; exact List.mem_cons_self)
        exact hkeep _ h1 (hi.active p h fun h2 => hnot (List.mem_cons_of_mem _ h2))
      · exact (hnew p h).2.2.2
    · intro p hp
      rcases List.mem_append.1 hp with h | h
      · obtain ⟨h1, h2⟩ := hi.queued p (by rw [hq]; exact List.mem_cons_of_mem _ h)
        exact ⟨List.mem_append_left _ h1, h2⟩
      · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
        exact ⟨List.mem_append_right _ h1, of_decide_eq_true h2⟩

end RunOneProof

open RunOneProof in
theorem RunOnePiece_holds : RunOnePiece := by
  intro harr hland _ hconf d lam c₀ C₀ α hs N hN ξ hg e hc hz l hl hact hno
  set sc := scaleOf d lam c₀ α with hsc
  have h0 : l.count e = 0 := hno e rfl
  obtain ⟨t, ht1, hleg, hnew, -⟩ :=
    process (N := N) harr hg l e false hl hact h0 (fun h => by simp at h)
  set s0 : State1 d :=
    ⟨[e], (emit ξ e false).filter (fun p => decide (cat ξ 1 p = 0)), emit ξ e false⟩ with hs0
  have hrun : run1 sc ξ e = (step1 sc ξ)^[2 * sc.K + 1] s0 := rfl
  have hbox : ∀ x ∈ (run1 sc ξ e).done, boxAt d sc 1 x = boxAt d sc 1 e := fun x hx =>
    (hconf d lam c₀ C₀ α hs e hc ξ hg x hx).1
  have hi0 : Inv sc ξ N e l s0 (List.replicate t e) := by
    refine ⟨hleg, List.nodup_singleton e, ?_, ?_, List.mem_singleton_self e, ?_,
      fun q hq _ => (hnew q hq).2.2.2, ?_⟩
    · intro x hx
      exact List.mem_singleton.2 (List.mem_replicate.1 hx).2
    · intro x hx
      exact List.mem_replicate.2 ⟨by omega, List.mem_singleton.1 hx⟩
    · intro q hq
      obtain ⟨h1, h2, -, -⟩ := hnew q hq
      rw [h1, List.count_replicate_self]
      exact h2
    · intro q hq
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
      exact ⟨h1, of_decide_eq_true h2⟩
  have hiter : ∀ k ≤ 2 * sc.K + 1, ∃ l', Inv sc ξ N e l ((step1 sc ξ)^[k] s0) l' := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨_, hi0⟩
    | succ k ih =>
      intro hk
      obtain ⟨l', hl'⟩ := ih (by omega)
      have hsub := BoxTools.step1_iterate_done_subset sc ξ s0 hk
      rw [Function.iterate_succ_apply'] at hsub ⊢
      obtain ⟨m, hm⟩ := step_inv harr hland hg hN hz hno hl'
        (fun x hx => hbox x (hsub hx))
      exact ⟨_, hm⟩
  obtain ⟨l', hi⟩ := hiter _ le_rfl
  rw [← hrun] at hi
  refine ⟨l', hi.legal, fun x hx => hbox x (hi.sub x hx), fun out hout => ?_⟩
  have htr : trial d sc ξ 1 e = trial1 sc ξ e := rfl
  rw [htr] at hout
  unfold trial1 at hout
  dsimp only at hout
  split_ifs at hout with hcond
  obtain rfl := Option.some.inj hout
  refine ⟨fun q hq => hi.made q ?_, ?_⟩
  · have h1 := List.mem_of_mem_take hq
    unfold long1 at h1
    exact List.mem_of_mem_take (List.mem_filter.1 h1).1
  · have hid : boxAt d sc (1 - 1) = id := rfl
    have hkn : kn sc 1 = sc.K := by simp [kn]
    rw [hid, List.map_id, hkn, ← hcond.1, ← List.toFinset_card_of_nodup hi.nodup]
    refine Finset.card_le_card fun x hx => ?_
    exact List.mem_toFinset.2 (hi.sup x (List.mem_toFinset.1 hx))

end Short
end ArwLongrange
