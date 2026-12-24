/-
The accepted delivery. Turning a pending delivery changes a jump which leads to no record, so no
record sees it. After the turn the accepted delivery adds one record. It is seen by a complete
record only if it is at relative depth `H` below it, and then it is the node which the walk on
`ℤ^d` adds at the first pending place of the potential.
-/
import HighDimSeeded.Lower.Proofs.ChildAcceptStmt
import HighDimSeeded.Lower.Proofs.Shared.HeapStep

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (RForest ADraw wt rexp radd rpos rpending rnode emb)

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildRun

open ChildPot EpochInv HeapStep

variable {d n : ℕ}
variable {P : Exp d n × List (Rec d n)} {A : List (Ent d n) × List ℕ}

/-! ## The turned state and its accepted delivery -/

private lemma exists_snd {α β : Type*} {l l' : List (α × β)}
    (h : l.map Prod.snd = l'.map Prod.snd) {f : β → Prop} (hx : ∃ x ∈ l, f x.2) :
    ∃ x ∈ l', f x.2 := by
  obtain ⟨x, hx, hf⟩ := hx
  obtain ⟨x', hx', e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := Prod.snd) hx)
  exact ⟨x', hx', e.symm ▸ hf⟩

variable {y : Torus d n} {w : Vtx} {rest : List (Torus d n × Vtx)}

/-- A turn maps the records and changes nothing else but the sites of the queue. -/
private lemma turn_data (hnew : ∀ c ∈ P.2, c.2.1 ≠ w) (hw : (y, w) ∈ P.1.queue)
    (e : Fin d × Bool) :
    (turn w e P).2 = P.2.map (turnRec w e) ∧ ∃ Q, (turn w e P).1 = { P.1 with queue := Q } ∧
      Q.map Prod.snd = P.1.queue.map Prod.snd := by
  by_cases h : Pend w P
  · rw [turn, ite_eq_left h]
    refine ⟨rfl, _, rfl, ?_⟩
    rw [List.map_map]
    exact List.map_congr_left fun x _ => turnQ_name w e P.2 x
  · rw [turn_of_not w e P h]
    have h0 : w.2 = [] := by
      by_contra h0
      exact h ⟨h0, (y, w), hw, rfl⟩
    refine ⟨?_, P.1.queue, rfl, rfl⟩
    conv_lhs => rw [← List.map_id P.2]
    refine List.map_congr_left fun c hc => ?_
    have h1 : ¬ c.2.1 = parW w := fun h1 =>
      hnew c hc (h1.trans (Prod.ext rfl (by simp [parW, h0])))
    unfold turnRec
    rw [ite_eq_right h1]
    rfl

/-- The first part of the statement. -/
private lemma turn_pot {H : ℕ} (lam r p : ℝ) (V : State H → ℝ) (hnew : ∀ c ∈ P.2, c.2.1 ≠ w)
    (hw : (y, w) ∈ P.1.queue) (e : Fin d × Bool) {q : Rec d n} (hq : q ∈ P.2) :
    pot lam r p H V (turn w e P) (turnRec w e q) = pot lam r p H V P q := by
  obtain ⟨h2, Q, h1, hQ⟩ := turn_data hnew hw e
  have hG : realF H (turn w e P).2 (turnRec w e q) = realF H P.2 q := by
    rw [h2]
    funext k
    exact (turn_sees _ w e hnew q hq H k).2
  have hpd : pend H (turn w e P) (turnRec w e q) = pend H P q := by
    unfold pend
    refine List.filter_congr fun k _ => ?_
    rw [h1, h2]
    simp only [(turn_sees _ w e hnew q hq H k).1]
    exact decide_eq_decide.2 ⟨exists_snd hQ (f := fun b => nameAt P.2 q k = some b),
      exists_snd hQ.symm (f := fun b => nameAt P.2 q k = some b)⟩
  unfold pot
  rw [hG, hpd, ← rcanon_realF H (turn w e P).2, hG, rcanon_realF]

open scoped Classical in
/-- The accepted delivery in the turned state: one record and its retained jumps. -/
private lemma acc_step {H : ℕ} (hnew : ∀ c ∈ P.2, c.2.1 ≠ w) (hf : P.1.forest = true)
    (hQ : P.1.queue = (y, w) :: rest) (e : Fin d × Bool) (D : Drw d) {y' : Torus d n}
    (hh : (turn w e P).1.queue.head? = some (y', w)) (ha : (turn w e P).1.accepts H y' w) :
    let o := outOf (if P.1.used y' then decide (P.1.conf y' = none) else D.1) D
    P.1.accepts H y' w ∧ ∃ rest' : List (Torus d n × Vtx),
      rest'.map Prod.snd = rest.map Prod.snd ∧
      (dstep (fun _ => D) H (turn w e P)).2 = P.2.map (turnRec w e) ++ [(y', w, o)] ∧
      (dstep (fun _ => D) H (turn w e P)).1.queue
        = rest' ++ (targets y' o).mapIdx fun i z => (z, (w.1, w.2 ++ [i])) := by
  intro o
  have hmem : (y, w) ∈ P.1.queue := by rw [hQ]; exact List.mem_cons_self ..
  obtain ⟨h2, Q, h1, hQQ⟩ := turn_data hnew hmem e
  have ha' : P.1.accepts H y' w := by
    rw [h1] at ha
    exact ha
  have hcons : Q = (y', w) :: Q.tail := by
    rw [h1] at hh
    exact List.eq_cons_of_mem_head? hh
  have hq' : (turn w e P).1.queue = (y', w) :: Q.tail := by
    rw [h1]
    exact hcons
  have hf' : (turn w e P).1.forest = true := by
    rw [h1]
    exact hf
  have ho : dout (fun _ => D) (turn w e P).1 y' = o := by
    rw [h1]
    rfl
  obtain ⟨s2, s3, -, -⟩ := step_accept (fun _ => D) H (turn w e P) hq' hf' ha
  rw [ho] at s2 s3
  refine ⟨ha', Q.tail, ?_, by rw [s2, h2], s3⟩
  rw [hcons, hQ, List.map_cons, List.map_cons, List.cons.injEq] at hQQ
  exact hQQ.2

/-! ## The pending deliveries -/

private lemma ne_zero_of_gen {H k : ℕ} (hH : 1 ≤ H) (hk : gen k = H) : k ≠ 0 := by
  rintro rfl
  have h0 : gen 0 = 0 := by simp [gen]
  omega

/-- After the accepted delivery the pending places are the former ones but its own. -/
private lemma pend_step {H : ℕ} (hH : 1 ≤ H) (hnew : ∀ c ∈ P.2, c.2.1 ≠ w) (hqu : QueueInv P)
    {q : Rec d n} (hq : q ∈ P.2) (hc : Complete H P q) (hf : P.1.forest = true)
    (hQ : P.1.queue = (y, w) :: rest) (e : Fin d × Bool) {c : Rec d n}
    {rest' new : List (Torus d n × Vtx)} (hrest : rest'.map Prod.snd = rest.map Prod.snd)
    (hkid : ∀ x ∈ new, ∃ i, x.2 = (w.1, w.2 ++ [i])) {P' : Exp d n × List (Rec d n)}
    (h2 : P'.2 = P.2.map (turnRec w e) ++ [c]) (h3 : P'.1.queue = rest' ++ new) {k₀ : ℕ}
    (hO : Only H (P.2.map (turnRec w e)) (turnRec w e q) c k₀) :
    pend H P' (turnRec w e q) = (pend H P q).filter fun k => decide (nameAt P.2 q k ≠ some w) := by
  unfold pend
  rw [List.filter_filter]
  refine List.filter_congr fun k hk => ?_
  have hg := gen_of_mem H k hk
  have hk0 := ne_zero_of_gen hH hg
  have hn : nameAt P'.2 (turnRec w e q) k = nameAt P.2 q k := by
    rw [h2, app_name hO k hk0 hg.le, (turn_sees _ w e hnew q hq H k).1]
  rw [← Bool.decide_and]
  refine decide_eq_decide.2 ?_
  rw [hn, h3]
  constructor
  · rintro ⟨x, hx, h⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨x', hx', h'⟩ :=
        exists_snd hrest (f := fun b => nameAt P.2 q k = some b) ⟨x, hx, h⟩
      refine ⟨fun hw => ?_, x', by rw [hQ]; exact List.mem_cons_of_mem _ hx', h'⟩
      have e' : w = x'.2 := Option.some.inj (hw.symm.trans h')
      have hlen := (nameAt_spec _ _ _ hk0 w hw).2.2
      have hw0 : w.2 ≠ [] := fun h0 => by
        rw [h0, List.length_nil] at hlen
        omega
      have hnd := hqu.nodup
      rw [hQ, List.map_cons, List.filter_cons_of_pos (by simpa using hw0),
        List.nodup_cons] at hnd
      exact hnd.1 (List.mem_filter.2 ⟨List.mem_map.2 ⟨x', hx', e'.symm⟩, by simpa using hw0⟩)
    · obtain ⟨i, hi⟩ := hkid x hx
      rw [hi] at h
      obtain ⟨h1, hpre, hlen⟩ := nameAt_spec _ _ _ hk0 _ h
      simp only [List.length_append, List.length_singleton] at hlen
      have hpre' : q.2.1.2 <+: w.2 :=
        List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) (by omega)
      have := hc hf (y, w) (by rw [hQ]; exact List.mem_cons_self ..) ⟨h1, hpre'⟩
      dsimp only at this
      omega
  · rintro ⟨hw, x, hx, h⟩
    rw [hQ] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd h hw
    · obtain ⟨x', hx', h'⟩ :=
        exists_snd hrest.symm (f := fun b => nameAt P.2 q k = some b) ⟨x, hx, h⟩
      exact ⟨x', List.mem_append_left _ hx', h'⟩

private lemma cons_min {l : List ℕ} (h : l.Pairwise (· < ·)) {a : ℕ} (ha : a ∈ l)
    (hm : ∀ b ∈ l, a ≤ b) : l = a :: l.filter fun b => decide (b ≠ a) := by
  rcases l with _ | ⟨b, l⟩
  · simp at ha
  rw [List.pairwise_cons] at h
  have hab : a = b := by
    rcases List.mem_cons.1 ha with e | e
    · exact e
    · have h1 := h.1 a e
      have h2 := hm b (List.mem_cons_self ..)
      omega
  subst hab
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2]
  exact fun c hc => decide_eq_true (h.1 c hc).ne'

/-- The delivery at the head of the queue is the first pending one of the record. -/
private lemma pend_cons {H : ℕ} (hH : 1 ≤ H) (I : EpochInv.Inv P A)
    (hN : (P.2.map fun q => q.2.1).Nodup) {q : Rec d n} (hq : q ∈ P.2)
    (hf : P.1.forest = true) (hQ : P.1.queue = (y, w) :: rest) {k₀ : ℕ} (hg : gen k₀ = H)
    (hn₀ : nameAt P.2 q k₀ = some w) :
    pend H P q = k₀ :: (pend H P q).filter fun k => decide (nameAt P.2 q k ≠ some w) := by
  obtain ⟨eq, heq, rfl⟩ := ent_of_rec I hq
  have hne : ∀ k, gen k = H → k ≠ 0 := fun k => ne_zero_of_gen hH
  have hpos : ∀ k, gen k = H → ∀ u, nameAt P.2 eq.1 k = some u →
      qpos A.1 u = VStep.sub eq.2.1 k := fun k hk u h => name_pos I hN heq (hne k hk) h
  have huniq : ∀ k ∈ pend H P eq.1, nameAt P.2 eq.1 k = some w → k = k₀ := fun k hk h =>
    (sub_mono' _).injective
      ((hpos k (gen_of_mem H k (List.mem_filter.1 hk).1) w h).symm.trans (hpos k₀ hg w hn₀))
  have hmem : k₀ ∈ pend H P eq.1 :=
    List.mem_filter.2 ⟨mem_range_of_gen H k₀ hg,
      decide_eq_true ⟨(y, w), by rw [hQ]; exact List.mem_cons_self .., hn₀⟩⟩
  have hmin : ∀ k ∈ pend H P eq.1, k₀ ≤ k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
    obtain ⟨x, hx, h⟩ := of_decide_eq_true hk2
    have hgk := gen_of_mem H k hk1
    rw [hQ] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (huniq k hk h).ge
    · have htr : w.1 = x.2.1 := (nameAt_spec _ _ _ (hne k₀ hg) w hn₀).1.trans
        (nameAt_spec _ _ _ (hne k hgk) _ h).1.symm
      have := (bfs_head I hf hQ hx htr).1
      rw [hpos k₀ hg w hn₀, hpos k hgk _ h] at this
      exact ((sub_mono' _).lt_iff_lt.1 this).le
  have hs : (pend H P eq.1).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range'
  conv_lhs => rw [cons_min hs hmem hmin]
  congr 1
  refine List.filter_congr fun k hk => decide_eq_decide.2 (not_congr ⟨fun h => ?_, huniq k hk⟩)
  rw [h]
  exact hn₀

/-! ## The new node -/

/-- The parent of a delivery at relative depth `H` below `q`, in the heap below `q`. -/
private lemma parent_place {H : ℕ} (hH : 1 ≤ H) (I : EpochInv.Inv P A)
    (hN : (P.2.map fun q => q.2.1).Nodup) {q : Rec d n} (hq : q ∈ P.2) (hf : P.1.forest = true)
    (hQ : P.1.queue = (y, w) :: rest) (htree : w.1 = q.2.1.1) (hpre : q.2.1.2 <+: w.2)
    (hlen : w.2.length = q.2.1.2.length + H) :
    ∃ v x kp s j, heapR P.2 q kp = some (v, x) ∧ v ∈ P.2 ∧ gen kp = H - 1 ∧ s < 2 ∧
      v.2.2.2.2[s]? = some j ∧ j.2 = true ∧ childName v s = w := by
  have hmem : (y, w) ∈ P.1.queue := by rw [hQ]; exact List.mem_cons_self ..
  rcases I.que hf (y, w) hmem with ⟨h0, -⟩ | ⟨pa, hpa, s, j, hs, hj, -, hw, -⟩
  · dsimp only at h0
    rw [h0, List.length_nil] at hlen
    omega
  dsimp only at hw
  have hv := rec_of_ent I hpa
  have hs2 : s < 2 := by
    have := I.len pa hpa
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hs
    omega
  have hw2 : w.2 = pa.1.2.1.2 ++ [rankO pa.1.2.2 s] := congrArg Prod.snd hw
  have hl : pa.1.2.1.2.length + 1 = q.2.1.2.length + H := by
    rw [← hlen, hw2, List.length_append, List.length_singleton]
  obtain ⟨t, ht⟩ : q.2.1.2 <+: pa.1.2.1.2 :=
    List.prefix_of_prefix_length_le hpre (hw2 ▸ List.prefix_append _ _) (by omega)
  have htr : pa.1.2.1.1 = q.2.1.1 := (congrArg Prod.fst hw).symm.trans htree
  obtain ⟨kp, x, hkp, hg⟩ := heap_surj I hN hq t pa.1 hv (Prod.ext htr ht.symm)
  have htl : t.length = H - 1 := by
    rw [← ht, List.length_append] at hl
    omega
  exact ⟨pa.1, x, kp, s, j, hkp, hv, by omega, hs2, hs, hj, hw.symm⟩

private lemma parW_childName {v : Rec d n} {s : ℕ} (hw : childName v s = w) : v.2.1 = parW w := by
  rw [← hw]
  exact (parW_append _ _ _).symm

/-- The turned head of the queue is the neighbour of the parent in the new direction. -/
private lemma head_turn (hN : (P.2.map fun q => q.2.1).Nodup) (hQ : P.1.queue = (y, w) :: rest)
    (hw0 : w.2 ≠ []) {v : Rec d n} (hv : v ∈ P.2) (hp : v.2.1 = parW w) (e : Fin d × Bool)
    {y' : Torus d n} (hh : (turn w e P).1.queue.head? = some (y', w)) : y' = tstep v.1 e := by
  have hP : Pend w P := ⟨hw0, (y, w), by rw [hQ]; exact List.mem_cons_self .., rfl⟩
  have hfd : (P.2.find? fun z => decide (z.2.1 = parW w)) = some v := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨v, hv, decide_eq_true hp⟩ :
        (P.2.find? fun z : Rec d n => decide (z.2.1 = parW w)).isSome)
    have h1 := of_decide_eq_true
      (List.find?_some (p := fun z : Rec d n => decide (z.2.1 = parW w)) hu)
    rw [hu, rec_inj hN (List.mem_of_find?_eq_some hu) hv (h1.trans hp.symm)]
  rw [turn, ite_eq_left hP] at hh
  change (P.1.queue.map (turnQ w e P.2)).head? = _ at hh
  rw [hQ, List.map_cons, List.head?_cons, Option.some.injEq] at hh
  unfold turnQ at hh
  rw [ite_eq_left (show (y, w).2 = w from rfl), hfd] at hh
  exact (congrArg Prod.fst hh).symm

/-- At its own place the heap has the new record, reached by the new direction. -/
private lemma new_heap {H : ℕ} (hH : 1 ≤ H) (hN : (P.2.map fun q => q.2.1).Nodup)
    (hnew : ∀ c ∈ P.2, c.2.1 ≠ w) {q : Rec d n} (hq : q ∈ P.2) {v : Rec d n}
    {x : Option (Fin d × Bool)} {kp s : ℕ} {j : (Fin d × Bool) × Bool}
    (hkp : heapR P.2 q kp = some (v, x)) (hg : gen kp = H - 1) (hs : s < 2)
    (hj : v.2.2.2.2[s]? = some j) (hj2 : j.2 = true) (hw : childName v s = w)
    (e : Fin d × Bool) {c : Rec d n} (hc : c.2.1 = w) {k₀ : ℕ}
    (hO : Only H (P.2.map (turnRec w e)) (turnRec w e q) c k₀) :
    heapR (P.2.map (turnRec w e) ++ [c]) (turnRec w e q) (2 * kp + 1 + s) = some (c, some e) := by
  have hgk : gen kp < H := by omega
  rw [heapR_child _ _ _ _ hs, app_heap hO kp hgk.le (hO.away hgk), turn_heap P.2 w e hnew q hq,
    hkp]
  simp only [Option.map_some, Option.bind_some]
  have hkept : keptO (turnRec w e v).2.2 s = true := by
    rw [(turn_kid P.2 w e v s).2]
    exact (keptO_iff _ _).2 ⟨j, hj, hj2⟩
  have hN' : ((P.2.map (turnRec w e) ++ [c]).map fun z => z.2.1).Nodup := by
    have h1 : (P.2.map (turnRec w e)).map (fun z => z.2.1) = P.2.map fun z => z.2.1 := by
      rw [List.map_map]
      exact List.map_congr_left fun z _ => turnRec_name w e z
    rw [List.map_append, h1, List.map_singleton, hc]
    refine List.Nodup.append hN (List.nodup_singleton _) (List.disjoint_singleton.2 fun h => ?_)
    obtain ⟨z, hz, e'⟩ := List.mem_map.1 h
    exact hnew z hz e'
  have hchild : childR (P.2.map (turnRec w e) ++ [c]) (turnRec w e v) s = some c :=
    childR_of hN' hkept (List.mem_append_right _ (List.mem_singleton_self _))
      (by rw [turn_child, hw, hc])
  have hjump : (turnRec w e v).2.2.2.2[s]? = some (e, true) := by
    have hi : idxW w = rankO v.2.2 s := by
      rw [← hw]
      exact idxW_append _ _ _
    unfold turnRec
    rw [ite_eq_left (parW_childName hw), hi]
    exact turnJ_get_self e _ s (by rw [hj]; simpa using hj2)
  rw [hchild, hjump]
  rfl

private lemma kept_outOf (old : Bool) (D : Drw d) :
    keptO (outOf old D) 0 = ((D.2.2 0).2 && !(D.2.1 && !old)) ∧
      keptO (outOf old D) 1 = ((D.2.2 1).2 && (old && !D.2.1)) := by
  obtain ⟨b, s, f⟩ := D
  cases old <;> cases s <;> simp [keptO, outOf, List.finRange_succ]

open scoped Classical in
/-- The new record is the first one at its site exactly if the site has not been used. -/
private lemma new_first (hnew : ∀ c ∈ P.2, c.2.1 ≠ w)
    (hacc : P.1.acc = P.2.map fun q => (q.1, q.2.1)) (e : Fin d × Bool) (c : Rec d n)
    (hc : c.2.1 = w) :
    isFirstR (P.2.map (turnRec w e) ++ [c]) c = !decide (P.1.used c.1) := by
  unfold isFirstR
  rw [List.find?_append]
  by_cases hu : P.1.used c.1
  · obtain ⟨w', hw'⟩ := id hu
    rw [hacc] at hw'
    obtain ⟨z, hz, e'⟩ := List.mem_map.1 hw'
    obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨turnRec w e z, List.mem_map_of_mem hz,
        decide_eq_true ((turnRec_site w e z).trans (Prod.mk.inj e').1)⟩ :
        ((P.2.map (turnRec w e)).find? fun y : Rec d n => decide (y.1 = c.1)).isSome)
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hu')
    have hne : ¬ (turnRec w e u0).2.1 = c.2.1 := by
      rw [turnRec_name, hc]
      exact hnew u0 hu0
    rw [hu', Option.some_or, Option.map_some]
    simp [hu, hne]
  · have h0 : ((P.2.map (turnRec w e)).find? fun y : Rec d n => decide (y.1 = c.1)) = none := by
      refine List.find?_eq_none.2 fun z hz h => hu ?_
      obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
      rw [decide_eq_true_eq, turnRec_site] at h
      exact ⟨z0.2.1, by rw [hacc, ← h]; exact List.mem_map.2 ⟨z0, hz0, rfl⟩⟩
    rw [h0, Option.none_or]
    simp [hu]

/-! ## The old bit -/

/-- The places before `k₀` at which the walk on `ℤ^d` has been at the new place are the earlier
records at the site of the delivery, and the last of them carries the stored bit. -/
private lemma old_bit {H : ℕ} (hn : H ≤ n) (I : EpochInv.Inv P A)
    (hN : (P.2.map fun q => q.2.1).Nodup) (hacc : P.1.acc = P.2.map fun q => (q.1, q.2.1))
    {q : Rec d n} (hq : q ∈ P.2) (hf : P.1.forest = true) (hQ : P.1.queue = (y, w) :: rest)
    (htree : w.1 = q.2.1.1) (hanc : w.2.take (w.2.length - H) = q.2.1.2)
    (hlen : w.2.length = q.2.1.2.length + H) {y' : Torus d n} [Decidable (P.1.used y')]
    (ha : P.1.accepts H y' w)
    {k₀ : ℕ} (hk0 : k₀ ≠ 0) (hn₀ : nameAt P.2 q k₀ = some w) {z : Site d}
    (hz : ∀ i, |z i| ≤ H) (hy : y' = q.1 + Ideal.castT z) (b : Bool) :
    let G := realF H P.2 q
    let prior := (Finset.range k₀).filter fun j => (G j).isSome = true ∧ rpos G j = z
    (if hp : prior.Nonempty then (G (prior.max' hp)).elim false (fun m => m.2.2.1) else b)
        = (if P.1.used y' then decide (P.1.conf y' = none) else b) ∧
      (prior.Nonempty ↔ P.1.used y') := by
  intro G prior
  obtain ⟨eq, heq, rfl⟩ := ent_of_rec I hq
  have hmem : (y, w) ∈ P.1.queue := by rw [hQ]; exact List.mem_cons_self ..
  have hrec : ∀ j, (G j).isSome = true → ∃ v x, heapR P.2 eq.1 j = some (v, x) ∧ v ∈ P.2 ∧
      (rpos G j = z ↔ v.1 = y') ∧ (G j).elim false (fun m => m.2.2.1) = v.2.2.2.1 := by
    intro j hj
    have hlt : j < 2 ^ (H + 1) - 1 := by
      by_contra h
      simp [G, realF, h] at hj
    obtain ⟨⟨v, x⟩, hv⟩ : ∃ u, heapR P.2 eq.1 j = some u := by
      refine Option.isSome_iff_exists.1 ?_
      simpa only [G, realF, ite_eq_left hlt, Option.isSome_map] using hj
    have hgj := (gen_top H j).1 hlt
    have hvm : v ∈ P.2 := by
      rcases heapR_mem _ _ hv with e | e
      · exact (show v = eq.1 from e) ▸ hq
      · exact e
    obtain ⟨hs, hb⟩ := heap_site I hN hq (H := H) j v x hv hgj
    refine ⟨v, x, hv, hvm, ?_, ?_⟩
    · rw [hy, hs]
      refine ⟨fun h => by rw [← h], fun h => ?_⟩
      exact cast_inj' hn (fun i => (hb i).trans (by exact_mod_cast hgj)) hz (add_left_cancel h)
    · simp only [G, realF, ite_eq_left hlt, hv, Option.map_some, Option.elim_some]
  have hall : ∀ c ∈ P.2, c.1 = y' → c.2.1.1 = w.1 ∧
      ∃ j x, heapR P.2 eq.1 j = some (c, x) ∧ j ∈ prior := by
    intro c hc hcy
    obtain ⟨h1, h2⟩ := ha c.2.1 (by rw [hacc, ← hcy]; exact List.mem_map.2 ⟨c, hc, rfl⟩)
    refine ⟨h1, ?_⟩
    rw [hanc] at h2
    obtain ⟨t, ht⟩ := h2
    obtain ⟨ec, hec, rfl⟩ := ent_of_rec I hc
    have hb := bfs_rec I hf hec (x := (y, w)) hmem h1
    obtain ⟨j, x, hj, hgj⟩ :=
      heap_surj I hN hq t ec.1 hc (Prod.ext (h1.trans htree) ht.symm)
    have htl : t.length ≤ H := by
      have := hb.2
      rw [← ht, List.length_append] at this
      dsimp only at this
      omega
    have hjk : j < k₀ := by
      have h3 := hb.1
      rw [← pos_ent I hN hec, heap_pos I hN heq hj, name_pos I hN heq hk0 hn₀] at h3
      exact (sub_mono' _).lt_iff_lt.1 h3
    have hG : (G j).isSome = true := by
      simp only [G, realF, ite_eq_left ((gen_top H j).2 (hgj ▸ htl)), hj, Option.map_some,
        Option.isSome_some]
    refine ⟨j, x, hj, Finset.mem_filter.2 ⟨Finset.mem_range.2 hjk, hG, ?_⟩⟩
    obtain ⟨v, x', hv, -, hsite, -⟩ := hrec j hG
    rw [hj, Option.some.injEq, Prod.mk.injEq] at hv
    exact hsite.2 (hv.1 ▸ hcy)
  have hiff : prior.Nonempty ↔ P.1.used y' := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.1 hj
      obtain ⟨v, x, -, hvm, hsite, -⟩ := hrec j hj1
      refine ⟨v.2.1, ?_⟩
      rw [hacc, ← hsite.1 hj2]
      exact List.mem_map.2 ⟨v, hvm, rfl⟩
    · rintro ⟨w', hw'⟩
      rw [hacc] at hw'
      obtain ⟨c, hc, e⟩ := List.mem_map.1 hw'
      obtain ⟨-, j, -, -, hj⟩ := hall c hc (congrArg Prod.fst e)
      exact ⟨j, hj⟩
  refine ⟨?_, hiff⟩
  by_cases hu : P.1.used y'
  swap
  · rw [dite_eq_right (fun h => hu (hiff.1 h)), ite_eq_right hu]
  have hp := hiff.2 hu
  rw [dite_eq_left hp, ite_eq_left hu]
  obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.1 (prior.max'_mem hp)
  obtain ⟨v, x, hv, hvm, hsite, hbit⟩ := hrec _ hj1
  have hvy := hsite.1 hj2
  have hlast := lastNew_max I hN heq (y := y') (i := w.1) (fun c hc h => (hall c hc h).1) hv hvm
    hvy (fun c hc h => by
      obtain ⟨-, k, x', hk, hkp⟩ := hall c hc h
      exact ⟨k, x', hk, prior.le_max' _ hkp⟩)
  have hconf := I.conf hf (y, w) hmem v hvm (hall v hvm hvy).1
  rw [hvy, hlast] at hconf
  rw [hbit]
  exact Option.some.inj hconf

/-! ## The statement -/

private lemma anc_of {H : ℕ} {q : Rec d n} (h1 : w.1 = q.2.1.1) (hpre : q.2.1.2 <+: w.2)
    (hl : w.2.length = q.2.1.2.length + H) : q.2.1 = ChildPot.anc H w := by
  refine Prod.ext h1.symm ?_
  show q.2.1.2 = w.2.take (w.2.length - H)
  rw [hl, Nat.add_sub_cancel]
  exact List.prefix_iff_eq_take.1 hpre

theorem PotAcceptStmt_holds : PotAcceptStmt := by
  classical
  intro d n H hH hd hn lam r p hlam hr hp V B hB hV P hSt y w rest hQ hf q hq hc
  obtain ⟨A, I⟩ := hSt.inv
  have hN := hSt.nodup
  have hnew := head_new I hN hf hQ
  have hmem : (y, w) ∈ P.1.queue := by rw [hQ]; exact List.mem_cons_self ..
  have hq' : ∀ e, turnRec w e q ∈ P.2.map (turnRec w e) := fun e => List.mem_map_of_mem hq
  have hkid : ∀ (y' : Torus d n) (o : Out d),
      ∀ x ∈ (targets y' o).mapIdx (fun i z => (z, (w.1, w.2 ++ [i]))),
        ∃ i, x.2 = (w.1, w.2 ++ [i]) := fun y' o x hx => by
    obtain ⟨i, _, e⟩ := List.mem_mapIdx.1 hx
    exact ⟨i, by rw [← e]⟩
  have hsees : ∀ e, realF H (P.2.map (turnRec w e)) (turnRec w e q) = realF H P.2 q :=
    fun e => funext fun k => (turn_sees _ w e hnew q hq H k).2
  refine ⟨fun e => turn_pot lam r p V hnew hmem e hq, fun hne e D y' hh ha => ?_, fun he => ?_⟩
  · obtain ⟨-, rest', hrest, h2, h3⟩ := acc_step hnew hf hQ e D hh ha
    set o := outOf (if P.1.used y' then decide (P.1.conf y' = none) else D.1) D
    have hO : Only H (P.2.map (turnRec w e)) (turnRec w e q) (y', w, o) 0 := by
      refine ⟨Or.inr rfl, fun j v t _ hgj hv _ hname => absurd ?_ hne⟩
      obtain ⟨h1, hpre, hl⟩ := heapR_name _ _ _ v hv
      rw [turnRec_name] at h1 hpre hl
      change childName v.1 t = w at hname
      have hw1 : w.1 = q.2.1.1 := by rw [← hname]; exact h1
      have hw2 : w.2 = v.1.2.1.2 ++ [rankO v.1.2.2 t] := by rw [← hname]; rfl
      have hpre' : q.2.1.2 <+: w.2 := hw2 ▸ hpre.trans (List.prefix_append _ _)
      have hlen := hc hf (y, w) hmem ⟨hw1, hpre'⟩
      refine anc_of hw1 hpre' ?_
      dsimp only at hlen
      rw [hw2, List.length_append, List.length_singleton] at hlen ⊢
      omega
    have hpd := pend_step hH hnew hSt.que hq hc hf hQ e hrest (hkid y' o) h2 h3 hO
    have hid : ((pend H P q).filter fun k => decide (nameAt P.2 q k ≠ some w)) = pend H P q :=
      List.filter_eq_self.2 fun k hk => decide_eq_true fun h =>
        hne (name_anc H hH P.2 q k (List.mem_filter.1 hk).1 w h)
    rw [hid] at hpd
    have hG : realF H (dstep (fun _ => D) H (turn w e P)).2 (turnRec w e q) = realF H P.2 q := by
      rw [h2, ← hsees e]
      exact funext fun k => app_realF hO (hq' e) k id
    unfold pot
    rw [hpd, hG, ← rcanon_realF H (dstep (fun _ => D) H (turn w e P)).2, hG, rcanon_realF]
  · have hw1 : w.1 = q.2.1.1 := (congrArg Prod.fst he).symm
    have hanc : w.2.take (w.2.length - H) = q.2.1.2 := (congrArg Prod.snd he).symm
    have hpre : q.2.1.2 <+: w.2 := hanc ▸ List.take_prefix _ _
    have hlen : w.2.length = q.2.1.2.length + H := by
      have h1 := hc hf (y, w) hmem ⟨hw1, hpre⟩
      have h2 : q.2.1.2.length = min (w.2.length - H) w.2.length := by
        rw [← hanc, List.length_take]
      dsimp only at h1
      omega
    obtain ⟨v, x, kp, s, j, hkp, hv, hg, hs, hj, hj2, hw⟩ :=
      parent_place hH I hN hq hf hQ hw1 hpre hlen
    set k₀ := 2 * kp + 1 + s with hk₀
    have hg₀ : gen k₀ = H := by
      rw [hk₀, VStep.gen_child kp s hs]
      omega
    have hk0 : k₀ ≠ 0 := by omega
    have hpar : parent k₀ = kp ∧ childNo k₀ = s := by
      have := two_parent hk0
      omega
    have hkept : keptO v.2.2 s = true := (keptO_iff _ _).2 ⟨j, hj, hj2⟩
    have hn₀ : nameAt P.2 q k₀ = some w := by
      unfold nameAt
      rw [hpar.1, hpar.2, hkp, Option.bind_some, ite_eq_left hkept, ← hw]
      rfl
    have hpd := pend_cons hH I hN hq hf hQ hg₀ hn₀
    set ks := (pend H P q).filter fun k => decide (nameAt P.2 q k ≠ some w) with hks
    have hrp : rpending (realF H P.2 q) k₀ = true := by
      have h1 : ¬ gen kp + 1 < H := by omega
      have h2 : kp < 2 ^ (H + 1) - 1 := (gen_top H kp).2 (by omega)
      simp only [rpending, hpar.1, hpar.2, realF, ite_eq_left h2, hkp, Option.map_some,
        ite_eq_right h1, Option.elim_some]
      split_ifs with h
      · rw [← h]
        exact hkept
      · rw [show (1 : ℕ) = s by omega]
        exact hkept
    set M := vR ((matAt lam H r p (tauOf d)).mulVec V) (stateR H P.2 q) with hM
    set f : ADraw d → ℝ := fun a =>
      rexp (sOf lam) r p (kidV H V) ks (radd (realF H P.2 q) k₀ (emb a)) - M with hfdef
    have hd0 : 0 < d := by
      have := Nat.one_le_two_pow (n := H + 1)
      omega
    have hpot : pot lam r p H V P q = (∑ a, wt (sOf lam) r p a *
        rexp (sOf lam) r p (kidV H V) ks (radd (realF H P.2 q) k₀ (emb a))) - M := by
      unfold pot
      rw [hpd, rexp, ite_eq_left hrp, hM]
    refine ⟨f, fun a => ?_, ?_, fun e D y' hh ha => ?_⟩
    · have b := fun l G => rexp_abs_le hd0 (sOf_unit hlam) hr hp (kidV H V) (2 * B)
        (kidV_abs_le V B hB hV) l G
      have e1 : f a - pot lam r p H V P q
          = rexp (sOf lam) r p (kidV H V) ks (radd (realF H P.2 q) k₀ (emb a))
            - rexp (sOf lam) r p (kidV H V) (pend H P q) (realF H P.2 q) := by
        simp only [hfdef, hM, pot]
        ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      linarith [b ks (radd (realF H P.2 q) k₀ (emb a)), b (pend H P q) (realF H P.2 q)]
    · rw [hpot]
      simp only [hfdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Init.sum_wt hd0,
        one_mul]
    · obtain ⟨ha', rest', hrest, h2, h3⟩ := acc_step hnew hf hQ e D hh ha
      set o := outOf (if P.1.used y' then decide (P.1.conf y' = none) else D.1) D with ho
      have hO : Only H (P.2.map (turnRec w e)) (turnRec w e q) (y', w, o) k₀ := by
        refine ⟨Or.inl hg₀, fun i u t ht hgi hu hk hname => ?_⟩
        rw [turn_heap P.2 w e hnew q hq] at hu
        obtain ⟨⟨u0, x0⟩, hu0, rfl⟩ := Option.map_eq_some_iff.1 hu
        have hk' : keptO u0.2.2 t = true := by rwa [(turn_kid P.2 w e u0 t).2] at hk
        have hn' : childName u0 t = childName v s := by
          rw [hw, ← turn_child w e u0 t]
          exact hname
        have hum : u0 ∈ P.2 := by
          rcases heapR_mem _ _ hu0 with e0 | e0
          · exact (show u0 = q from e0) ▸ hq
          · exact e0
        unfold childName at hn'
        rw [Prod.mk.injEq] at hn'
        obtain ⟨e1, e2⟩ := List.append_inj' hn'.2 rfl
        have huv : u0 = v := rec_inj hN hum hv (Prod.ext hn'.1 e1)
        rw [huv] at hu0 hk' e2
        have hts : t = s := rank_inj v.2.2 ht hs hk' hkept (by simpa using e2)
        have hik : i = kp := by
          obtain ⟨eq, heq, rfl⟩ := ent_of_rec I hq
          have h4 := heap_pos I hN heq hu0
          have h5 := heap_pos I hN heq hkp
          exact (sub_mono' _).injective (h4.symm.trans h5)
        omega
      have hpd' := pend_step hH hnew hSt.que hq hc hf hQ e hrest (hkid y' o) h2 h3 hO
      rw [← hks] at hpd'
      have hS : stateR H (dstep (fun _ => D) H (turn w e P)).2 (turnRec w e q)
          = stateR H P.2 q := by
        rw [h2, app_state hO (hq' e), ← rcanon_realF, hsees e, rcanon_realF]
      have hw0 : w.2 ≠ [] := fun h0 => by
        rw [h0, List.length_nil] at hlen
        omega
      obtain ⟨hsite, hbound⟩ := heap_site I hN hq (H := H) kp v x hkp (by omega)
      have hy : y' = q.1 + Ideal.castT (rpos (realF H P.2 q) kp + nbr (0 : Site d) e) := by
        rw [head_turn hN hQ hw0 hv (parW_childName hw) e hh,
          hsite, tstep_eq_add, add_assoc, ← tstep_eq_add,
          Ideal.tstep_castT]
      have hz : ∀ i, |(rpos (realF H P.2 q) kp + nbr (0 : Site d) e) i| ≤ H := fun i => by
        have h1 : |nbr (0 : Site d) e i| ≤ 1 := by
          simp only [nbr, Function.update_apply, Pi.zero_apply]
          split_ifs <;> simp
        have h2 := hbound i
        rw [Pi.add_apply]
        exact (abs_add_le _ _).trans (by omega)
      obtain ⟨hold, hiff⟩ := old_bit hn I hN hSt.acc hq hf hQ hw1 hanc hlen ha' hk0 hn₀ hz hy
        D.1
      have hG : realF H (dstep (fun _ => D) H (turn w e P)).2 (turnRec w e q)
          = radd (realF H P.2 q) k₀ (emb (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2)) := by
        rw [h2]
        funext k
        simp only [radd]
        rcases eq_or_ne k k₀ with rfl | hk
        swap
        · rw [Function.update_of_ne hk, app_realF hO (hq' e) k (fun h => absurd h hk), hsees e]
        have h1 : ¬ gen k₀ + 1 < H := by omega
        rw [Function.update_self, hpar.1]
        have hy1 : (emb (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2)).1 = nbr (0 : Site d) e := rfl
        have hy2 : (emb (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2)).2.2.1 = D.1 := rfl
        simp only [hy1, hy2]
        rw [hold, realF,
          ite_eq_left ((gen_top H k₀).2 hg₀.le), hk₀,
          new_heap hH hN hnew hq hkp hg hs hj hj2 hw e rfl hO, ← hk₀]
        simp only [Option.map_some, Option.elim_some, ite_eq_right h1, rnode]
        rw [new_first hnew hSt.acc e (y', w, o) rfl, ho, (kept_outOf _ D).1, (kept_outOf _ D).2,
          decide_eq_decide.2 hiff]
        rfl
      unfold pot
      rw [hpd', hG, hS]

end ChildRun
end ArwHighDim.Seeded.Lower.LowerCut
