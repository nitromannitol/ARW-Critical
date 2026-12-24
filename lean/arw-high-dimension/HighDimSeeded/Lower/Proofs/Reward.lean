/-
The sets whose first vertices are close are counted once (o.447-453): at the last common ancestor
of their first vertices, where the state gives their positions up to an automorphism of the torus.
-/
import HighDimSeeded.Lower.Proofs.Record
import HighDimSeeded.Lower.Proofs.Shared.Distg
import HighDimSeeded.Lower.Proofs.Shared.AutT

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped Classical

namespace ArwHighDim.Seeded.Lower.LowerCut

open Distg

variable {d n : ℕ}

/-! ## The site of a child -/

/-- `u` is the child of a recorded vertex, one retained jump from its site. -/
private def Kid (R : List (Rec d n)) (u : Torus d n × Vtx) : Prop :=
  ∃ v ∈ R, ∃ i, u.2 = (v.2.1.1, v.2.1.2 ++ [i]) ∧ (targets v.1 v.2.2)[i]? = some u.1

private structure KInv (P : Exp d n × List (Rec d n)) : Prop where
  rec_kid : ∀ c ∈ P.2, c.2.1.2 ≠ [] → Kid P.2 (c.1, c.2.1)
  queue_kid : P.1.forest = true → ∀ u ∈ P.1.queue, u.2.2 ≠ [] → Kid P.2 u
  short : ∀ c ∈ P.2, c.2.2.2.2.length ≤ 2

private lemma kinv_step (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (I : KInv P) :
    KInv (dstep g H P) := by
  obtain ⟨E, R⟩ := P
  have mono : ∀ (x : Rec d n) u, Kid R u → Kid (R ++ [x]) u := fun x u ⟨v, hv, h⟩ =>
    ⟨v, List.mem_append_left _ hv, h⟩
  unfold dstep
  dsimp only
  split
  · rename_i y w rest hq
    by_cases hf : E.forest = true
    · rw [ite_eq_left hf]
      have old : ∀ u ∈ (y, w) :: rest, u.2.2 ≠ [] → Kid R u := fun u hu =>
        I.queue_kid hf u (show u ∈ E.queue by rw [hq]; exact hu)
      by_cases ha : E.accepts H y w
      · rw [ite_eq_left ha]
        refine ⟨fun c hc hne => ?_, fun _ u hu hne => ?_, fun c hc => ?_⟩
        · rcases List.mem_append.1 hc with hc | hc
          · exact mono _ _ (I.rec_kid c hc hne)
          · rw [List.mem_singleton] at hc
            subst hc
            exact mono _ _ (old (y, w) List.mem_cons_self hne)
        · rcases List.mem_append.1 hu with hu | hu
          · exact mono _ _ (old u (List.mem_cons_of_mem _ hu) hne)
          · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu
            exact ⟨(y, w, dout g E y), List.mem_append_right _ (List.mem_singleton.2 rfl), i, rfl,
              List.getElem?_eq_getElem hi⟩
        · rcases List.mem_append.1 hc with hc | hc
          · exact I.short c hc
          · rw [List.mem_singleton] at hc
            subst hc
            unfold dout
            dsimp only
            rw [List.length_map]
            exact (List.length_take_le' _ _).trans (by simp)
      · rw [ite_eq_right ha]
        exact ⟨I.rec_kid, fun _ u hu => old u (List.mem_cons_of_mem _ hu), I.short⟩
    · rw [ite_eq_right hf]
      exact ⟨I.rec_kid, fun h => absurd h hf, I.short⟩
  · split_ifs
    · exact ⟨I.rec_kid, fun h => absurd h Bool.false_ne_true, I.short⟩
    · exact I
    · refine ⟨I.rec_kid, fun _ u hu hne => ?_, I.short⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu
      exact absurd rfl hne

private lemma kinv_run (α : Torus d n →₀ ℕ) (g : ℕ → Drw d) (H k : ℕ) :
    KInv ((dstep g H)^[k] (dstart α)) := by
  induction k with
  | zero =>
    exact ⟨fun c hc => absurd hc List.not_mem_nil, fun h => absurd h Bool.false_ne_true,
      fun c hc => absurd hc List.not_mem_nil⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact kinv_step g H _ ih

/-! ## Ranks among the retained jumps, common prefixes, the heap -/

private lemma getElem?_filter_rank {α : Type} (p : α → Bool) (l : List α) (k : ℕ) (a : α)
    (h : l[k]? = some a) (ha : p a = true) :
    (l.filter p)[((l.take k).filter p).length]? = some a := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have e : l.filter p = (l.take k).filter p ++ (l[k] :: (l.drop (k + 1)).filter p) := by
    conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
    rw [List.filter_append, List.filter_cons_of_pos ha]
  rw [e, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private lemma exists_rank {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (a : α)
    (h : (l.filter p)[i]? = some a) :
    ∃ k, l[k]? = some a ∧ p a = true ∧ ((l.take k).filter p).length = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : p b = true
    · rw [List.filter_cons_of_pos hb] at h
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨0, by simp [h], h ▸ hb, by simp⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨k, h1, h2, h3⟩ := ih i h
        exact ⟨k + 1, by simpa using h1, h2, by simp [hb, h3]⟩
    · rw [List.filter_cons_of_neg hb] at h
      obtain ⟨k, h1, h2, h3⟩ := ih i h
      exact ⟨k + 1, by simpa using h1, h2, by simp [hb, h3]⟩

private lemma rank_lt {α : Type} (p : α → Bool) (l : List α) (j k : ℕ) (a : α)
    (hj : l[j]? = some a) (ha : p a = true) (hjk : j < k) :
    ((l.take j).filter p).length < ((l.take k).filter p).length := by
  have h1 : (l.take (j + 1)).filter p = (l.take j).filter p ++ [a] := by
    rw [List.take_add_one, hj, List.filter_append]
    simp [ha]
  have e : l.take (j + 1) = (l.take k).take (j + 1) := by
    rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hjk)]
  have h2 : ((l.take (j + 1)).filter p).length ≤ ((l.take k).filter p).length := by
    rw [e]
    exact ((List.take_sublist _ _).filter p).length_le
  rw [h1, List.length_append, List.length_singleton] at h2
  omega

private lemma take_eq_iff : ∀ (a b : List ℕ) (m : ℕ), m ≤ a.length → m ≤ b.length →
    (a.take m = b.take m ↔ m ≤ cpl a b)
  | _, _, 0, _, _ => by simp
  | [], _, _ + 1, h, _ => by simp at h
  | _ :: _, [], _ + 1, _, h => by simp at h
  | x :: a, y :: b, m + 1, ha, hb => by
    have ih := take_eq_iff a b m (by simpa using ha) (by simpa using hb)
    by_cases h : x = y
    · simp [cpl, h, ih]
    · simp [cpl, h]

private lemma cpl_le : ∀ a b : List ℕ, cpl a b ≤ a.length
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]
  | x :: a, y :: b => by
    have := cpl_le a b
    simp only [cpl, List.length_cons]
    split_ifs <;> omega

private lemma cpl_ultra : ∀ a b c : List ℕ, min (cpl a b) (cpl b c) ≤ cpl a c
  | [], _, _ => by simp [cpl]
  | _ :: _, [], _ => by simp [cpl]
  | _ :: _, _ :: _, [] => by simp [cpl]
  | x :: a, y :: b, z :: c => by
    by_cases h1 : x = y
    · by_cases h2 : y = z
      · have := cpl_ultra a b c
        simp only [cpl, h1, h2, ite_true]
        omega
      · simp [cpl, h2]
    · simp [cpl, h1]

private lemma heap_eq (m : ℕ) : m + 1 = 2 * parent (m + 1) + 1 + childNo (m + 1) := by
  unfold parent childNo
  omega

private lemma parent_lt (m : ℕ) : parent (m + 1) < m + 1 := by
  unfold parent
  omega

private lemma gen_zero : gen 0 = 0 := by simp [gen, Nat.log2_def]

private lemma gen_succ (m : ℕ) : gen (m + 1) = gen (parent (m + 1)) + 1 := by
  have e : parent (m + 1) + 1 = (m + 1 + 1) / 2 := by unfold parent; omega
  unfold gen
  rw [e]
  conv_lhs => rw [Nat.log2_def]
  rw [ite_eq_left (by omega)]

private lemma gen_lt_iff (H k : ℕ) : gen k < H ↔ k < 2 ^ H - 1 := by
  have h : gen k < H ↔ k + 1 < 2 ^ H := Nat.log2_lt (by omega)
  omega

/-! ## The records below a record -/

private lemma heapR_zero (l : List (Rec d n)) (q : Rec d n) : heapR l q 0 = some (q, none) := by
  rw [heapR]

private lemma heapR_succ (l : List (Rec d n)) (q : Rec d n) (m : ℕ) (v : Rec d n)
    (e : Option (Fin d × Bool)) (h : heapR l q (m + 1) = some (v, e)) :
    ∃ vp ep j, heapR l q (parent (m + 1)) = some (vp, ep) ∧
      vp.2.2.2.2[childNo (m + 1)]? = some j ∧ j.2 = true ∧ v ∈ l ∧
      v.2.1 = (vp.2.1.1, vp.2.1.2 ++ [rankO vp.2.2 (childNo (m + 1))]) ∧ e = some j.1 := by
  rw [heapR, Option.bind_eq_some_iff] at h
  obtain ⟨⟨vp, ep⟩, hp, h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨c, hc, he⟩ := h
  rw [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  dsimp only at hc he
  unfold childR at hc
  split_ifs at hc with hk
  unfold keptO at hk
  cases hj : vp.2.2.2.2[childNo (m + 1)]? with
  | none => simp [hj] at hk
  | some j =>
    rw [hj] at hk he
    have haddr := List.find?_some hc
    exact ⟨vp, ep, j, hp, hj, by simpa using hk, List.mem_of_find?_eq_some hc,
      of_decide_eq_true haddr, he.symm⟩

private lemma heapR_mem {l : List (Rec d n)} {q : Rec d n} (hq : q ∈ l) {k : ℕ} {v : Rec d n}
    {e : Option (Fin d × Bool)} (h : heapR l q k = some (v, e)) : v ∈ l := by
  cases k with
  | zero =>
    rw [heapR_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hq
  | succ m =>
    obtain ⟨_, _, _, _, _, _, hv, _⟩ := heapR_succ l q m v e h
    exact hv

private lemma heapR_addr (l : List (Rec d n)) (q : Rec d n) (k : ℕ) (v : Rec d n)
    (e : Option (Fin d × Bool)) (h : heapR l q k = some (v, e)) :
    v.2.1.1 = q.2.1.1 ∧ v.2.1.2.length = q.2.1.2.length + gen k ∧ q.2.1.2 <+: v.2.1.2 := by
  induction k using Nat.strong_induction_on generalizing v e with
  | _ k ih =>
    cases k with
    | zero =>
      rw [heapR_zero, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, gen_zero]
      exact ⟨rfl, rfl, List.prefix_refl _⟩
    | succ m =>
      obtain ⟨vp, ep, j, hp, _, _, _, ha, _⟩ := heapR_succ l q m v e h
      obtain ⟨h1, h2, h3⟩ := ih _ (parent_lt m) vp ep hp
      rw [ha, gen_succ]
      refine ⟨h1, ?_, h3.trans (List.prefix_append _ _)⟩
      rw [List.length_append, List.length_singleton, h2, Nat.add_assoc]

private lemma heapR_inj (l : List (Rec d n)) (q : Rec d n) (k k' : ℕ) (v v' : Rec d n)
    (e e' : Option (Fin d × Bool)) (h : heapR l q k = some (v, e))
    (h' : heapR l q k' = some (v', e')) (ha : v.2.1 = v'.2.1) : k = k' := by
  induction k using Nat.strong_induction_on generalizing k' v v' e e' with
  | _ k ih =>
    have hg : gen k = gen k' := by
      have h1 := (heapR_addr l q k v e h).2.1
      have h2 := (heapR_addr l q k' v' e' h').2.1
      rw [ha] at h1
      omega
    cases k with
    | zero =>
      rw [gen_zero] at hg
      have := (gen_lt_iff 1 k').1 (by omega)
      omega
    | succ m =>
      cases k' with
      | zero =>
        rw [gen_zero, gen_succ] at hg
        omega
      | succ m' =>
        obtain ⟨vp, ep, j, hp, hj, hj2, _, hv, _⟩ := heapR_succ l q m v e h
        obtain ⟨vp', ep', j', hp', hj', hj2', _, hv', _⟩ := heapR_succ l q m' v' e' h'
        rw [hv, hv', Prod.mk.injEq] at ha
        obtain ⟨hw, hr⟩ := List.append_inj' ha.2 rfl
        have hpar := ih _ (parent_lt m) _ vp vp' ep ep' hp hp' (Prod.ext ha.1 hw)
        rw [← hpar, hp, Option.some.injEq, Prod.mk.injEq] at hp'
        rw [← hp'.1] at hj' hr
        rw [List.cons.injEq] at hr
        have hr1 : ((vp.2.2.2.2.take (childNo (m + 1))).filter fun j => j.2).length
            = ((vp.2.2.2.2.take (childNo (m' + 1))).filter fun j => j.2).length := hr.1
        have hc : childNo (m + 1) = childNo (m' + 1) := by
          rcases lt_trichotomy (childNo (m + 1)) (childNo (m' + 1)) with hl | he | hl
          · exact absurd hr1 (rank_lt (fun j => j.2) _ _ _ j hj hj2 hl).ne
          · exact he
          · exact absurd hr1 (rank_lt (fun j => j.2) _ _ _ j' hj' hj2' hl).ne'
        have h1 := heap_eq m
        have h2 := heap_eq m'
        omega

/-- What the records of an exploration satisfy. -/
private structure Good (l : List (Rec d n)) : Prop where
  nodup : (l.map fun q => q.2.1).Nodup
  kid : ∀ c ∈ l, c.2.1.2 ≠ [] → Kid l (c.1, c.2.1)
  short : ∀ c ∈ l, c.2.2.2.2.length ≤ 2

private lemma Good.inj {l : List (Rec d n)} (G : Good l) {a b : Rec d n} (ha : a ∈ l) (hb : b ∈ l)
    (h : a.2.1 = b.2.1) : a = b :=
  List.inj_on_of_nodup_map G.nodup ha hb h

/-- Every record close below `q` is found in the heap below `q`. -/
private lemma heapR_surj {l : List (Rec d n)} (G : Good l) {q : Rec d n} (hq : q ∈ l)
    (s : List ℕ) (v : Rec d n) (hv : v ∈ l) (ha : v.2.1 = (q.2.1.1, q.2.1.2 ++ s)) :
    ∃ k e, heapR l q k = some (v, e) ∧ gen k = s.length := by
  induction s using List.reverseRecOn generalizing v with
  | nil =>
    rw [List.append_nil] at ha
    have : v = q := G.inj hv hq ha
    exact ⟨0, none, this ▸ heapR_zero l q, gen_zero⟩
  | append_singleton s i ih =>
    have hne : v.2.1.2 ≠ [] := by simp [ha]
    obtain ⟨vp, hvp, i', hi', ht⟩ := G.kid v hv hne
    dsimp only at hi' ht
    rw [ha, Prod.mk.injEq, ← List.append_assoc] at hi'
    obtain ⟨hw, hr⟩ := List.append_inj' hi'.2 rfl
    rw [List.cons.injEq] at hr
    obtain ⟨p, ep, hp, hg⟩ := ih vp hvp (Prod.ext hi'.1.symm hw.symm)
    unfold targets at ht
    rw [List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨j, hj, _⟩ := ht
    obtain ⟨c, hc, hc2, hrank⟩ := exists_rank (fun j => j.2) _ _ j hj
    have hc1 : c < 2 := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hc).1 (G.short vp hvp)
    have hpar : parent (2 * p + c + 1) = p := by unfold parent; omega
    have hch : childNo (2 * p + c + 1) = c := by unfold childNo; omega
    have hchild : childR l vp c = some v := by
      have hk : keptO vp.2.2 c = true := by
        unfold keptO
        rw [hc]
        exact hc2
      have haddr : v.2.1 = (vp.2.1.1, vp.2.1.2 ++ [rankO vp.2.2 c]) := by
        have hrank' : rankO vp.2.2 c = i' := hrank
        rw [ha, hrank', ← hr.1, ← hi'.1, ← hw, List.append_assoc]
      unfold childR
      rw [ite_eq_left hk]
      have hsome : (l.find? fun x => decide
          (x.2.1 = (vp.2.1.1, vp.2.1.2 ++ [rankO vp.2.2 c]))).isSome :=
        List.find?_isSome.2 ⟨v, hv, decide_eq_true haddr⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
      have hx1 := List.find?_some hx
      rw [hx, G.inj (List.mem_of_find?_eq_some hx) hv
        ((of_decide_eq_true hx1).trans haddr.symm)]
    refine ⟨2 * p + c + 1, (vp.2.2.2.2[c]?).map Prod.fst, ?_, ?_⟩
    · rw [heapR, hpar, hp, hch, Option.bind_some]
      dsimp only
      rw [hchild, Option.map_some]
    · rw [gen_succ, hpar, hg, List.length_append, List.length_singleton]

private lemma heapR_anc (l : List (Rec d n)) (q : Rec d n) (k : ℕ) (v : Rec d n)
    (e : Option (Fin d × Bool)) (h : heapR l q k = some (v, e)) (t : ℕ) (ht : t ≤ gen k) :
    ∃ u f, heapR l q (parent^[t] k) = some (u, f) ∧ u.2.1.1 = v.2.1.1 ∧
      u.2.1.2 = v.2.1.2.take (v.2.1.2.length - t) ∧ gen (parent^[t] k) = gen k - t := by
  induction t with
  | zero => exact ⟨v, e, h, rfl, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨u, f, hu, h1, h2, h3⟩ := ih (by omega)
    have hlen := (heapR_addr l q k v e h).2.1
    rw [Function.iterate_succ_apply']
    obtain ⟨m, hm⟩ : ∃ m, parent^[t] k = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      rw [h0, gen_zero] at h3
      omega
    rw [hm] at hu h3 ⊢
    obtain ⟨vp, ep, j, hp, _, _, _, ha, _⟩ := heapR_succ l q m u f hu
    have hg := gen_succ m
    have hw : u.2.1.2 = vp.2.1.2 ++ [rankO vp.2.2 (childNo (m + 1))] := by rw [ha]
    have hvp : vp.2.1.2.length = v.2.1.2.length - (t + 1) := by
      have := (heapR_addr l q _ vp ep hp).2.1
      omega
    refine ⟨vp, ep, hp, ?_, ?_, by omega⟩
    · rw [← h1, ha]
    · have : vp.2.1.2 = u.2.1.2.take vp.2.1.2.length := by
        rw [hw, List.take_left' rfl]
      rw [this, h2, List.take_take, hvp, Nat.min_eq_left (by omega)]

/-- The distance and the last common ancestor, in the heap and in the addresses. -/
private lemma heapR_dist (l : List (Rec d n)) (q : Rec d n) (j k : ℕ) (v w : Rec d n)
    (e f : Option (Fin d × Bool)) (hj : heapR l q j = some (v, e))
    (hk : heapR l q k = some (w, f)) :
    distg v.2.1 w.2.1 = (hdist j k : ℕ∞) ∧ lcaGen j k = cpl v.2.1.2 w.2.1.2 - q.2.1.2.length := by
  obtain ⟨t1, l1, p1⟩ := heapR_addr l q j v e hj
  obtain ⟨t2, l2, p2⟩ := heapR_addr l q k w f hk
  have htree : v.2.1.1 = w.2.1.1 := by rw [t1, t2]
  have hq : q.2.1.2.length ≤ cpl v.2.1.2 w.2.1.2 :=
    (take_eq_iff _ _ _ p1.length_le p2.length_le).1
      ((List.prefix_iff_eq_take.1 p1).symm.trans (List.prefix_iff_eq_take.1 p2))
  have hc1 := cpl_le v.2.1.2 w.2.1.2
  have hc2 := cpl_le w.2.1.2 v.2.1.2
  rw [cpl_comm] at hc2
  have key : ∀ g ≤ min (gen j) (gen k),
      (anc j g = anc k g ↔ g ≤ cpl v.2.1.2 w.2.1.2 - q.2.1.2.length) := by
    intro g hg
    obtain ⟨u1, f1, a1, b1, c1, _⟩ := heapR_anc l q j v e hj (gen j - g) (by omega)
    obtain ⟨u2, f2, a2, b2, c2, _⟩ := heapR_anc l q k w f hk (gen k - g) (by omega)
    have e1 : v.2.1.2.length - (gen j - g) = q.2.1.2.length + g := by omega
    have e2 : w.2.1.2.length - (gen k - g) = q.2.1.2.length + g := by omega
    rw [e1] at c1
    rw [e2] at c2
    have iff : v.2.1.2.take (q.2.1.2.length + g) = w.2.1.2.take (q.2.1.2.length + g)
        ↔ q.2.1.2.length + g ≤ cpl v.2.1.2 w.2.1.2 :=
      take_eq_iff _ _ _ (by omega) (by omega)
    have : anc j g = anc k g ↔
        v.2.1.2.take (q.2.1.2.length + g) = w.2.1.2.take (q.2.1.2.length + g) := by
      unfold anc
      constructor
      · intro h
        rw [h, a2, Option.some.injEq, Prod.mk.injEq] at a1
        rw [← c1, ← c2, a1.1]
      · intro h
        exact heapR_inj l q _ _ u1 u2 f1 f2 a1 a2
          (Prod.ext (by rw [b1, b2, htree]) (by rw [c1, c2, h]))
    rw [this, iff]
    omega
  have hlca : lcaGen j k = cpl v.2.1.2 w.2.1.2 - q.2.1.2.length := by
    unfold lcaGen
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun _ => (key _ (by omega)).2 le_rfl, fun g h1 h2 h => ?_⟩
    have := (key g h2).1 h
    omega
  refine ⟨?_, hlca⟩
  rw [distg_of_eq htree]
  unfold hdist
  rw [hlca]
  congr 1
  omega

/-! ## The automorphism of the torus -/

/-- The positions of the state of `q` are the sites of the records below `q`. -/
private lemma exists_iso (H : ℕ) {l : List (Rec d n)} (G : Good l) {q : Rec d n} (hq : q ∈ l) :
    ∃ σ : Equiv.Perm (Fin d), ∃ ε : Fin d → Bool, ∀ k v e, heapR l q k = some (v, e) →
      k < 2 ^ H - 1 → autT σ ε q.1 (posH H (stateR H l q) k) = v.1 := by
  set ax : ℕ → Option (Fin d × Bool) := fun i => (heapR l q i).bind Prod.snd with hax
  set A := axesR l q H with hA
  have hsome : ∀ i, i ≠ 0 → ∀ u f, heapR l q i = some (u, f) → ∃ a, f = some a := by
    intro i hi u f h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨_, _, j, _, _, _, _, _, he⟩ := heapR_succ l q m u f h
    exact ⟨_, he⟩
  have memA : ∀ i < 2 ^ H - 1, ∀ a, ax i = some a → a.1 ∈ A := by
    intro i hi a h
    rw [hA]
    unfold axesR
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
    rw [show ((heapR l q i).bind fun v => v.2) = some a from h]
    exact Finset.mem_singleton_self _
  have cardA : A.card ≤ 2 ^ H - 1 := by
    rw [hA]
    unfold axesR
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun k _ => ?_).trans (by simp)
    cases (heapR l q k).bind fun v => v.2 <;> simp
  have h2H : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ, Nat.mul_comm]
  -- the first vertex which uses the axis `a`, and the number of axes used before it
  set occ : Fin d → Finset ℕ := fun a =>
    (Finset.range (2 ^ H - 1)).filter fun i => i ≠ 0 ∧ (ax i).map Prod.fst = some a with hocc
  set i0 : Fin d → ℕ := fun a => if h : (occ a).Nonempty then (occ a).min' h else 0 with hi0
  set before : ℕ → Finset (Fin d) := fun i => ((Finset.range i).filter fun i => i ≠ 0).biUnion
    fun i => (ax i).elim ∅ (fun a => {a.1}) with hbefore
  have mem_before : ∀ i a, a ∈ before i ↔
      ∃ j < i, j ≠ 0 ∧ (ax j).map Prod.fst = some a := by
    intro i a
    simp only [hbefore, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, and_assoc]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases ax j <;> simp [eq_comm]
  have occ_ne : ∀ a ∈ A, (occ a).Nonempty := by
    intro a ha
    rw [hA] at ha
    unfold axesR at ha
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 ha
    have h' : (ax i).map Prod.fst = some a := by
      change a ∈ (ax i).elim ∅ (fun a => {a.1}) at h
      cases hx : ax i with
      | none => simp [hx] at h
      | some b =>
        rw [hx] at h
        simp [Finset.mem_singleton.1 h]
    have h0 : i ≠ 0 := by
      rintro rfl
      simp [hax, heapR_zero] at h'
    exact ⟨i, Finset.mem_filter.2 ⟨hi, h0, h'⟩⟩
  have i0_mem : ∀ a ∈ A, i0 a ∈ occ a := by
    intro a ha
    simp only [hi0, dite_eq_left (occ_ne a ha)]
    exact Finset.min'_mem _ _
  have i0_le : ∀ a, ∀ i ∈ occ a, i0 a ≤ i := by
    intro a i hi
    simp only [hi0]
    split_ifs with h
    · exact Finset.min'_le _ _ hi
    · exact absurd ⟨i, hi⟩ h
  have not_before : ∀ a ∈ A, a ∉ before (i0 a) := by
    intro a ha h
    obtain ⟨j, hj, hj0, hja⟩ := (mem_before _ _).1 h
    have h1 := (Finset.mem_filter.1 (i0_mem a ha)).1
    rw [Finset.mem_range] at h1
    have := i0_le a j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj0, hja⟩)
    omega
  have before_sub : ∀ a ∈ A, before (i0 a) ⊆ A := by
    intro a ha b hb
    obtain ⟨j, hj, hj0, hjb⟩ := (mem_before _ _).1 hb
    have h1 := (Finset.mem_filter.1 (i0_mem a ha)).1
    rw [Finset.mem_range] at h1
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hjb
    exact memA j (by omega) c hc
  have mlt : ∀ a ∈ A, (before (i0 a)).card < A.card := fun a ha =>
    Finset.card_lt_card ⟨before_sub a ha, fun h => not_before a ha (h ha)⟩
  have hAd : A.card ≤ d := (Finset.card_le_univ _).trans (by simp)
  have mmono : ∀ a ∈ A, ∀ b ∈ A, i0 a < i0 b → (before (i0 a)).card < (before (i0 b)).card := by
    intro a ha b _ hlt
    have hsub : before (i0 a) ⊆ before (i0 b) := by
      intro x hx
      obtain ⟨j, hj, h⟩ := (mem_before _ _).1 hx
      exact (mem_before _ _).2 ⟨j, hj.trans hlt, h⟩
    have h1 := (Finset.mem_filter.1 (i0_mem a ha)).2
    exact Finset.card_lt_card ⟨hsub, fun h => not_before a ha (h ((mem_before _ _).2
      ⟨i0 a, hlt, h1⟩))⟩
  set f : Fin d → Fin d := fun a => if h : (before (i0 a)).card < d then ⟨_, h⟩ else a with hf
  have fval : ∀ a ∈ A, (f a).val = (before (i0 a)).card := fun a ha => by
    simp only [hf, dite_eq_left ((mlt a ha).trans_le hAd)]
  have finj : Set.InjOn f A := by
    intro a ha b hb h
    have hab : (before (i0 a)).card = (before (i0 b)).card := by
      rw [← fval a ha, ← fval b hb, h]
    rcases lt_trichotomy (i0 a) (i0 b) with hl | he | hl
    · exact absurd hab (mmono a ha b hb hl).ne
    · have h1 := (Finset.mem_filter.1 (i0_mem a ha)).2.2
      have h2 := (Finset.mem_filter.1 (i0_mem b hb)).2.2
      rw [he, h2, Option.some.injEq] at h1
      exact h1.symm
    · exact absurd hab (mmono b hb a ha hl).ne'
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin d)
    (t := (Finset.univ : Finset (Fin d))) (by simp) (s := A) (f := f) (Finset.subset_univ _) finj
  set σ : Equiv.Perm (Fin d) := g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ) with hσ
  have σval : ∀ a ∈ A, (σ a).val = (before (i0 a)).card := fun a ha => by
    rw [← fval a ha, ← hg a ha]
    rfl
  set ε : Fin d → Bool := fun a => ((ax (i0 a)).map Prod.snd).getD true with hε
  -- the step of a vertex of the state
  set S : Fin d → Fin (2 ^ (H + 1)) := fun a => Fin.ofNat _ (A.filter (· < a)).card with hS
  have Sinj : Set.InjOn S A := by
    intro a ha b hb h
    have lt : ∀ c, (A.filter (· < c)).card < 2 ^ (H + 1) := fun c => by
      have h1 := Finset.card_filter_le A (· < c)
      have h2 : 0 < 2 ^ H := by positivity
      omega
    have h' := congrArg Fin.val h
    simp only [hS, Fin.val_ofNat, Nat.mod_eq_of_lt (lt _)] at h'
    have mono : ∀ a ∈ A, ∀ b : Fin d, a < b →
        (A.filter (· < a)).card < (A.filter (· < b)).card := by
      intro a ha b hab
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hab⟩
      · have := hsub (Finset.mem_filter.2 ⟨ha, hab⟩)
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
    rcases lt_trichotomy a b with hl | he | hl
    · exact absurd h' (mono a ha b hl).ne
    · exact he
    · exact absurd h' (mono b hb a hl).ne'
  have step : ∀ k, k ≠ 0 → k < 2 ^ H - 1 → ∀ u a, heapR l q k = some (u, some a) →
      (ofState (stateR H l q) k).map Node.step
        = some (Fin.ofNat _ (before (i0 a.1)).card, decide (ε a.1 = a.2)) := by
    intro k hk0 hk u a hu
    have haxk : ax k = some a := by simp [hax, hu]
    have haA : a.1 ∈ A := memA k hk a haxk
    set F := forestR H l q with hF
    have Fi : ∀ i < 2 ^ H - 1, (F i).map Node.step
        = (heapR l q i).map fun v => stepR H A v.2 := by
      intro i hi
      simp only [hF, forestR, ite_eq_left hi, Option.map_map]
      rfl
    have Fsome : ∀ i < 2 ^ H - 1, i ≠ 0 → ∀ b, ax i = some b →
        ∃ m, F i = some m ∧ m.step = (S b.1, b.2) := by
      intro i hi _ b hb
      obtain ⟨⟨u, f⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
      have := Fi i hi
      rw [h1, Option.map_some, Option.map_eq_some_iff] at this
      obtain ⟨m, hm, e⟩ := this
      exact ⟨m, hm, by rw [e, h2]; rfl⟩
    have Fnone : ∀ i < 2 ^ H - 1, i ≠ 0 → ax i = none → F i = none := by
      intro i hi h0 hn
      cases hh : heapR l q i with
      | none => simp [hF, forestR, hh]
      | some x =>
        obtain ⟨b, hb⟩ := hsome i h0 x.1 x.2 hh
        simp [hax, hh, hb] at hn
    obtain ⟨m, hm, hmstep⟩ := Fsome k hk hk0 a haxk
    have hkocc : k ∈ occ a.1 :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hk0, by rw [haxk]; rfl⟩
    have hik := i0_le _ _ hkocc
    obtain ⟨_, hi00, hi0a⟩ := Finset.mem_filter.1 (i0_mem _ haA)
    obtain ⟨b0, hb0, hb0a⟩ := Option.map_eq_some_iff.1 hi0a
    obtain ⟨m0, hm0, hm0step⟩ := Fsome (i0 a.1) (by omega) hi00 b0 hb0
    have hof : ofState (stateR H l q) k = canon F id ⟨k, hk⟩ := by
      unfold ofState stateR
      rw [dite_eq_left hk]
    set same := (Finset.range (k + 1)).filter fun i =>
      i ≠ 0 ∧ (F i).elim false (fun x => decide (x.step.1 = m.step.1)) = true with hsame
    have mem_same : ∀ i ≤ k, i ≠ 0 → (i ∈ same ↔ i ∈ occ a.1) := by
      intro i hi h0
      have hi' : i < 2 ^ H - 1 := by omega
      simp only [hsame, hocc, Finset.mem_filter, Finset.mem_range, hi', Nat.lt_succ_of_le hi, h0,
        ne_eq, not_false_eq_true, true_and]
      cases hb : ax i with
      | none => simp [Fnone i hi' h0 hb]
      | some b =>
        obtain ⟨x, hx, hxs⟩ := Fsome i hi' h0 b hb
        rw [hx, Option.elim_some, decide_eq_true_eq, hxs, hmstep, Option.map_some,
          Option.some.injEq]
        exact ⟨fun h => Sinj (memA i hi' b hb) haA h, fun h => by rw [h]⟩
    have hsne : same.Nonempty :=
      ⟨k, (mem_same k le_rfl hk0).2 hkocc⟩
    have hmin : same.min' hsne = i0 a.1 := by
      refine le_antisymm (Finset.min'_le _ _ ((mem_same _ hik hi00).2 (i0_mem _ haA)))
        (Finset.le_min' _ _ _ fun i hi => ?_)
      have h := (Finset.mem_filter.1 hi)
      rw [Finset.mem_range] at h
      exact i0_le _ _ ((mem_same i (by omega) h.2.1).1 hi)
    have hused : (((Finset.range (i0 a.1)).filter fun i => i ≠ 0).biUnion fun i =>
        (F i).elim ∅ (fun x => {x.step.1})) = (before (i0 a.1)).image S := by
      simp only [hbefore, Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hi' : i < 2 ^ H - 1 := by omega
      cases hb : ax i with
      | none => simp [Fnone i hi' hi.2 hb]
      | some b =>
        obtain ⟨x, hx, hxs⟩ := Fsome i hi' hi.2 b hb
        simp [hx, hxs]
    have hcard : ((before (i0 a.1)).image S).card = (before (i0 a.1)).card :=
      Finset.card_image_of_injOn (Sinj.mono (Finset.coe_subset.2 (before_sub _ haA)))
    have hsign : (F (i0 a.1)).elim true (fun x => x.step.2) = ε a.1 := by
      rw [hm0, Option.elim_some, hm0step]
      simp [hε, hb0]
    rw [hof]
    unfold canon
    simp only [id_eq, hm, Option.map_some, ite_eq_right hk0]
    rw [dite_eq_left hsne, hmin, hused, hcard, hsign, hmstep]
    rfl
  refine ⟨σ, ε, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v e hv hk
    cases k with
    | zero =>
      rw [heapR_zero, Option.some.injEq, Prod.mk.injEq] at hv
      funext a
      simp [autT, posH, fpos, hv.1]
    | succ m =>
      obtain ⟨vp, ep, j, hp, hj, hj2, hvl, haddr, he⟩ := heapR_succ l q m v e hv
      have hpar := ih _ (parent_lt m) vp ep hp (lt_trans (parent_lt m) hk)
      have hsite : v.1 = tstep vp.1 j.1 := by
        have hne : v.2.1.2 ≠ [] := by simp [haddr]
        obtain ⟨v', hv', i, hi, ht⟩ := G.kid v hvl hne
        dsimp only at hi ht
        rw [haddr, Prod.mk.injEq] at hi
        obtain ⟨hw, hr⟩ := List.append_inj' hi.2 rfl
        rw [List.cons.injEq] at hr
        have hvpl : vp ∈ l := heapR_mem hq hp
        have hvv : v' = vp := G.inj hv' hvpl (Prod.ext hi.1.symm hw.symm)
        rw [hvv, ← hr.1] at ht
        have hf := getElem?_filter_rank (fun j => j.2) _ _ j hj hj2
        unfold targets rankO at ht
        rw [List.getElem?_map, hf, Option.map_some, Option.some.injEq] at ht
        exact ht.symm
      have hst := step (m + 1) (Nat.succ_ne_zero m) hk v j.1 (he ▸ hv)
      have hpos : ∀ a : Fin d, posH (n := n) H (stateR H l q) (m + 1) a
          = posH H (stateR H l q) (parent (m + 1)) a
            + if (a : ℕ) = (before (i0 j.1.1)).card then
                (if ε j.1.1 = j.1.2 then 1 else -1) else 0 := by
        intro a
        have hm : (before (i0 j.1.1)).card < 2 ^ (H + 1) := by
          have h1 := mlt _ (memA (m + 1) hk j.1 (by simp [hax, hv, he]))
          have h2 : 0 < 2 ^ H := by positivity
          omega
        unfold posH
        by_cases h : a.val < 2 ^ (H + 1)
        · rw [dite_eq_left h, dite_eq_left h, fpos, Pi.add_apply, Int.cast_add]
          congr 1
          obtain ⟨x, hx, hxs⟩ := Option.map_eq_some_iff.1 hst
          rw [hx, Option.elim_some, hxs]
          unfold unit
          rw [Pi.single_apply]
          have : ((⟨a.val, h⟩ : Fin (2 ^ (H + 1))) = Fin.ofNat _ (before (i0 j.1.1)).card)
              ↔ (a : ℕ) = (before (i0 j.1.1)).card := by
            rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hm]
          simp only [this, decide_eq_true_eq]
          split_ifs <;> simp
        · rw [dite_eq_right h, dite_eq_right h, ite_eq_right (by omega), add_zero]
      have hjA : j.1.1 ∈ A := memA (m + 1) hk j.1 (by simp [hax, hv, he])
      rw [hsite, ← hpar]
      funext a
      unfold tstep
      rw [Function.update_apply]
      by_cases ha : a = j.1.1
      · subst ha
        rw [ite_eq_left rfl]
        unfold autT
        rw [hpos, ite_eq_left (σval _ hjA)]
        cases ε j.1.1 <;> cases j.1.2 <;> simp <;> ring
      · rw [ite_eq_right ha]
        unfold autT
        have : ¬ (σ a : ℕ) = (before (i0 j.1.1)).card := fun h =>
          ha (σ.injective (Fin.ext (h.trans (σval _ hjA).symm)))
        rw [hpos, ite_eq_right this, add_zero]

/-! ## Counting the close sets -/

/-- The first record at the site `x`. -/
private noncomputable def firstR (l : List (Rec d n)) (x : Torus d n) : Option (Rec d n) :=
  l.find? fun c => decide (c.1 = x)

private lemma firstR_some {l : List (Rec d n)} {x : Torus d n} {v : Rec d n}
    (h : firstR l x = some v) : v ∈ l ∧ v.1 = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- `v` stands in the heap below `q` at the number `k`, through relative depth `H - 1`. -/
private def At (H : ℕ) (l : List (Rec d n)) (q : Rec d n) (k : ℕ) (v : Rec d n) : Prop :=
  k < 2 ^ H - 1 ∧ ∃ e, heapR l q k = some (v, e)

/-- `nearH`, read on the records. -/
private def NearQ (H L : ℕ) (l : List (Rec d n)) (q : Rec d n) (B : Finset (Torus d n)) : Prop :=
  (∀ x ∈ B, ∃ k v, At H l q k v ∧ firstR l x = some v) ∧
  (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ j v, At H l q j v → firstR l x = some v →
    ∀ k w, At H l q k w → firstR l y = some w → hdist j k ≤ L) ∧
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ∃ j v, At H l q j v ∧ firstR l x = some v ∧
    ∃ k w, At H l q k w ∧ firstR l y = some w ∧ lcaGen j k = 0

private lemma nearH_iff (H L : ℕ) {l : List (Rec d n)} (G : Good l) {q : Rec d n} (hq : q ∈ l)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (hσ : ∀ k v e, heapR l q k = some (v, e) → k < 2 ^ H - 1 →
      autT σ ε q.1 (posH H (stateR H l q) k) = v.1) (A : Finset (Torus d n)) :
    nearH H L (stateR H l q) A ↔ NearQ H L l q (A.image (autT σ ε q.1)) := by
  have first : ∀ k, k ∈ firstSet H (stateR H l q) ↔
      ∃ v, At H l q k v ∧ isFirstR l v = true := by
    intro k
    unfold firstSet At
    rw [Finset.mem_filter, Finset.mem_range]
    by_cases hk : k < 2 ^ H - 1
    swap
    · simp [hk]
    have h := stateR_snd H l q ⟨k, hk⟩
    dsimp only at h
    rw [show ofState (stateR H l q) k = stateR H l q ⟨k, hk⟩ from dite_eq_left hk]
    simp only [hk, true_and]
    cases hs : stateR H l q ⟨k, hk⟩ with
    | none =>
      rw [hs, Option.map_none, eq_comm, Option.map_eq_none_iff] at h
      simp [h]
    | some m =>
      rw [hs, Option.map_some, eq_comm, Option.map_eq_some_iff] at h
      obtain ⟨⟨v, e⟩, hv, he⟩ := h
      have hfirst : Node.first m = isFirstR l v := by
        unfold Node.first
        rw [← he]
      rw [Option.elim_some, hfirst]
      constructor
      · exact fun h => ⟨v, ⟨e, hv⟩, h⟩
      · rintro ⟨w, ⟨f, hw⟩, h⟩
        rw [hv, Option.some.injEq, Prod.mk.injEq] at hw
        rwa [hw.1]
  have isFirst : ∀ v ∈ l, (isFirstR l v = true ↔ firstR l v.1 = some v) := by
    intro v hv
    unfold isFirstR firstR
    rw [decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 h
      rw [hc, G.inj (List.mem_of_find?_eq_some hc) hv e]
    · intro h
      rw [h]
      rfl
  have key : ∀ x k, (k ∈ firstSet H (stateR H l q) ∧ posH H (stateR H l q) k = x) ↔
      ∃ v, At H l q k v ∧ firstR l (autT σ ε q.1 x) = some v := by
    intro x k
    rw [first]
    constructor
    · rintro ⟨⟨v, ⟨hk, e, hv⟩, hf⟩, rfl⟩
      refine ⟨v, ⟨hk, e, hv⟩, ?_⟩
      rw [hσ k v e hv hk]
      exact (isFirst v (heapR_mem hq hv)).1 hf
    · rintro ⟨v, ⟨hk, e, hv⟩, hf⟩
      have hvl := heapR_mem hq hv
      have hx := (firstR_some hf).2
      refine ⟨⟨v, ⟨hk, e, hv⟩, (isFirst v hvl).2 (hx ▸ hf)⟩, ?_⟩
      exact autT_inj σ ε q.1 ((hσ k v e hv hk).trans hx)
  have inj := autT_inj σ ε q.1
  unfold nearH NearQ
  simp only [Finset.forall_mem_image, Finset.exists_mem_image]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun x _ => exists_congr fun k => ?_
    exact key x k
  · refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
    rw [inj.ne_iff]
    refine imp_congr_right fun _ => ⟨fun h j v hj hv k w hk hw => ?_,
      fun h j hj hjx k hk hky => ?_⟩
    · have a := (key x j).2 ⟨v, hj, hv⟩
      have b := (key y k).2 ⟨w, hk, hw⟩
      exact h j a.1 a.2 k b.1 b.2
    · obtain ⟨v, a, av⟩ := (key x j).1 ⟨hj, hjx⟩
      obtain ⟨w, b, bw⟩ := (key y k).1 ⟨hk, hky⟩
      exact h j v a av k w b bw
  · refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
      and_congr_right fun _ => ?_
    rw [inj.ne_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨j, hj, hjx, k, hk, hky, h⟩
      obtain ⟨v, a, av⟩ := (key x j).1 ⟨hj, hjx⟩
      obtain ⟨w, b, bw⟩ := (key y k).1 ⟨hk, hky⟩
      exact ⟨j, v, a, av, k, w, b, bw, h⟩
    · rintro ⟨j, v, a, av, k, w, b, bw, h⟩
      have c := (key x j).2 ⟨v, a, av⟩
      have e := (key y k).2 ⟨w, b, bw⟩
      exact ⟨j, c.1, c.2, k, e.1, e.2, h⟩

/-- The close sets of the exploration, on the records. -/
private lemma near_iff {l : List (Rec d n)} {E : Exp d n}
    (hacc : E.acc = l.map fun q => (q.1, q.2.1)) (L : ℕ) (B : Finset (Torus d n)) :
    E.near L B ↔ (∀ x ∈ B, ∃ v, firstR l x = some v) ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ v w, firstR l x = some v → firstR l y = some w →
        distg v.2.1 w.2.1 ≤ (L : ℕ∞) := by
  have hfirst : ∀ x, E.first x = (firstR l x).map fun q => q.2.1 := by
    intro x
    unfold Exp.first firstR
    rw [hacc, List.find?_map, Option.map_map]
    rfl
  have hused : ∀ x, E.used x ↔ ∃ v, firstR l x = some v := by
    intro x
    unfold Exp.used firstR
    rw [hacc, ← Option.isSome_iff_exists, List.find?_isSome]
    constructor
    · rintro ⟨w, h⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      rw [Prod.mk.injEq] at e
      exact ⟨q, hq, decide_eq_true e.1⟩
    · rintro ⟨q, hq, e⟩
      exact ⟨q.2.1, List.mem_map.2 ⟨q, hq, by rw [of_decide_eq_true e]⟩⟩
  unfold Exp.near
  refine and_congr (forall₂_congr fun x _ => hused x) (forall₂_congr fun x _ =>
    forall₂_congr fun y _ => ?_)
  unfold Exp.far
  constructor
  · intro h hxy v w hv hw
    by_contra hc
    exact h ⟨hxy, v.2.1, w.2.1, by rw [hfirst, hv]; rfl, by rw [hfirst, hw]; rfl, not_le.1 hc⟩
  · rintro h ⟨hxy, a, b, ha, hb, hlt⟩
    rw [hfirst, Option.map_eq_some_iff] at ha hb
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    exact absurd hlt (not_lt.2 (h hxy v w hv hw))

/-- A close set with two points is counted at exactly one record. -/
private lemma sum_nearQ {l : List (Rec d n)} (G : Good l) {E : Exp d n}
    (hacc : E.acc = l.map fun q => (q.1, q.2.1)) (H L : ℕ) (hLH : L < H)
    (B : Finset (Torus d n)) (two : ∃ a ∈ B, ∃ b ∈ B, a ≠ b) :
    (∑ q ∈ l.toFinset, if NearQ H L l q B then (1 : ℝ) else 0)
      = if E.near L B then 1 else 0 := by
  have dist : ∀ q j v k w, At H l q j v → At H l q k w →
      distg v.2.1 w.2.1 = (hdist j k : ℕ∞) ∧
        lcaGen j k = cpl v.2.1.2 w.2.1.2 - q.2.1.2.length := by
    rintro q j v k w ⟨_, e, hj⟩ ⟨_, f, hk⟩
    exact heapR_dist l q j k v w e f hj hk
  have below : ∀ q k v, At H l q k v → v.2.1.1 = q.2.1.1 ∧ q.2.1.2 <+: v.2.1.2 := by
    rintro q k v ⟨_, e, h⟩
    have := heapR_addr l q k v e h
    exact ⟨this.1, this.2.2⟩
  have le_of : ∀ q q', NearQ H L l q B → NearQ H L l q' B →
      q'.2.1.1 = q.2.1.1 ∧ q'.2.1.2.length ≤ q.2.1.2.length ∧
        ∃ u : List ℕ, q.2.1.2 <+: u ∧ q'.2.1.2 <+: u := by
    intro q q' h h'
    obtain ⟨x, hx, y, hy, _, j, v, hj, hv, k, w, hk, hw, h0⟩ := h.2.2
    obtain ⟨j', v', hj', hv'⟩ := h'.1 x hx
    obtain ⟨k', w', hk', hw'⟩ := h'.1 y hy
    rw [hv, Option.some.injEq] at hv'
    rw [hw, Option.some.injEq] at hw'
    subst hv' hw'
    have a := below q j v hj
    have b := below q' j' v hj'
    have c := below q' k' w hk'
    have hcpl : q'.2.1.2.length ≤ cpl v.2.1.2 w.2.1.2 :=
      (take_eq_iff _ _ _ b.2.length_le c.2.length_le).1
        ((List.prefix_iff_eq_take.1 b.2).symm.trans (List.prefix_iff_eq_take.1 c.2))
    rw [(dist q j v k w hj hk).2] at h0
    exact ⟨b.1.symm.trans a.1, by omega, v.2.1.2, a.2, b.2⟩
  have uniq : ∀ q ∈ l, ∀ q' ∈ l, NearQ H L l q B → NearQ H L l q' B → q = q' := by
    intro q hq q' hq' h h'
    obtain ⟨h1, h2, u, h3, h4⟩ := le_of q q' h h'
    have h5 := (le_of q' q h' h).2.1
    refine G.inj hq hq' (Prod.ext h1.symm ?_)
    rw [List.prefix_iff_eq_take.1 h3, List.prefix_iff_eq_take.1 h4,
      show q.2.1.2.length = q'.2.1.2.length by omega]
  have sound : ∀ q, NearQ H L l q B → E.near L B := by
    intro q h
    rw [near_iff hacc]
    refine ⟨fun x hx => ?_, fun x hx y hy hxy v w hv hw => ?_⟩
    · obtain ⟨_, v, _, hv⟩ := h.1 x hx
      exact ⟨v, hv⟩
    · obtain ⟨j, v', hj, hv'⟩ := h.1 x hx
      obtain ⟨k, w', hk, hw'⟩ := h.1 y hy
      rw [hv, Option.some.injEq] at hv'
      rw [hw, Option.some.injEq] at hw'
      subst hv' hw'
      rw [(dist q j v k w hj hk).1, Nat.cast_le]
      exact h.2.1 x hx y hy hxy j v hj hv k w hk hw
  have complete : E.near L B → ∃ q ∈ l, NearQ H L l q B := by
    intro h
    rw [near_iff hacc] at h
    obtain ⟨used, close⟩ := h
    choose! V hV using used
    have hne : B.offDiag.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := two
      exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
    obtain ⟨⟨x0, y0⟩, h0, hmin⟩ := Finset.exists_min_image B.offDiag
      (fun z => cpl (V z.1).2.1.2 (V z.2).2.1.2) hne
    rw [Finset.mem_offDiag] at h0
    obtain ⟨hx0, hy0, hxy⟩ := h0
    dsimp only at hx0 hy0 hxy hmin
    set N := cpl (V x0).2.1.2 (V y0).2.1.2 with hN
    have tree : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' → (V z).2.1.1 = (V z').2.1.1 := by
      intro z hz z' hz' h
      have := close z hz z' hz' h _ _ (hV z hz) (hV z' hz')
      by_contra hc
      unfold distg at this
      rw [ite_eq_right hc, top_le_iff] at this
      exact ENat.natCast_ne_top _ this
    have len : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' →
        ((V z).2.1.2.length - cpl (V z).2.1.2 (V z').2.1.2)
          + ((V z').2.1.2.length - cpl (V z).2.1.2 (V z').2.1.2) ≤ L := by
      intro z hz z' hz' h
      have := close z hz z' hz' h _ _ (hV z hz) (hV z' hz')
      rwa [distg_of_eq (tree z hz z' hz' h), Nat.cast_le] at this
    have hNle : ∀ z ∈ B, N ≤ cpl (V x0).2.1.2 (V z).2.1.2 := by
      intro z hz
      by_cases h : x0 = z
      · subst h
        have h1 : N ≤ (V x0).2.1.2.length := cpl_le _ _
        exact (take_eq_iff _ _ _ h1 h1).1 rfl
      · exact hmin (x0, z) (Finset.mem_offDiag.2 ⟨hx0, hz, h⟩)
    have hpre : ∀ z ∈ B, (V x0).2.1.2.take N <+: (V z).2.1.2 := by
      intro z hz
      have h1 : N ≤ (V x0).2.1.2.length := cpl_le _ _
      have h2 : N ≤ (V z).2.1.2.length := by
        refine (hNle z hz).trans ?_
        rw [cpl_comm]
        exact cpl_le _ _
      rw [(take_eq_iff _ _ _ h1 h2).2 (hNle z hz)]
      exact List.take_prefix _ _
    have depth : ∀ z ∈ B, (V z).2.1.2.length - N ≤ L := by
      intro z hz
      by_cases hzx : z = x0
      · have := len x0 hx0 y0 hy0 hxy
        rw [hzx]
        omega
      by_cases hzy : z = y0
      · have := len x0 hx0 y0 hy0 hxy
        rw [hzy]
        omega
      have a := len z hz x0 hx0 hzx
      have b := len z hz y0 hy0 hzy
      have u := cpl_ultra (V x0).2.1.2 (V z).2.1.2 (V y0).2.1.2
      have c := hNle z hz
      have e := hmin (z, y0) (Finset.mem_offDiag.2 ⟨hz, hy0, hzy⟩)
      dsimp only at e
      rw [← hN] at u
      rw [cpl_comm (V z).2.1.2 (V x0).2.1.2] at a
      omega
    -- the prefixes of a recorded address are recorded
    have anc : ∀ (s t : List ℕ) (v : Rec d n), v ∈ l → v.2.1.2 = t ++ s →
        ∃ u ∈ l, u.2.1 = (v.2.1.1, t) := by
      intro s
      induction s using List.reverseRecOn with
      | nil =>
        intro t v hv h
        rw [List.append_nil] at h
        exact ⟨v, hv, by rw [← h]⟩
      | append_singleton s i ih =>
        intro t v hv h
        have hne : v.2.1.2 ≠ [] := by simp [h]
        obtain ⟨u, hu, i', hi, _⟩ := G.kid v hv hne
        dsimp only at hi
        rw [hi] at h
        dsimp only at h
        rw [← List.append_assoc] at h
        obtain ⟨w, hw, e⟩ := ih t u hu (List.append_inj' h rfl).1
        exact ⟨w, hw, by rw [e, hi]⟩
    have hV0 := (firstR_some (hV x0 hx0)).1
    obtain ⟨q, hq, hqa⟩ := anc ((V x0).2.1.2.drop N) ((V x0).2.1.2.take N) (V x0) hV0
      (List.take_append_drop _ _).symm
    have hqlen : q.2.1.2.length = N := by
      rw [hqa]
      exact List.length_take_of_le (cpl_le _ _)
    have at_ : ∀ z ∈ B, ∃ k, At H l q k (V z) := by
      intro z hz
      obtain ⟨s, hs⟩ := hpre z hz
      have htree : (V z).2.1.1 = (V x0).2.1.1 := by
        by_cases h : z = x0
        · rw [h]
        · exact tree z hz x0 hx0 h
      have haddr : (V z).2.1 = (q.2.1.1, q.2.1.2 ++ s) := by
        rw [hqa]
        exact Prod.ext htree hs.symm
      obtain ⟨k, e, hk, hg⟩ := heapR_surj G hq s (V z) (firstR_some (hV z hz)).1 haddr
      refine ⟨k, (gen_lt_iff H k).1 ?_, e, hk⟩
      have h1 := depth z hz
      have h2 : (V z).2.1.2.length = N + s.length := by
        rw [haddr]
        simp [hqlen]
      omega
    refine ⟨q, hq, fun z hz => ?_, fun x hx y hy hne j v hj hv k w hk hw => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := at_ z hz
      exact ⟨k, V z, hk, hV z hz⟩
    · have := close x hx y hy hne v w hv hw
      rwa [(dist q j v k w hj hk).1, Nat.cast_le] at this
    · obtain ⟨j, hj⟩ := at_ x0 hx0
      obtain ⟨k, hk⟩ := at_ y0 hy0
      refine ⟨x0, hx0, y0, hy0, hxy, j, V x0, hj, hV x0 hx0, k, V y0, hk, hV y0 hy0, ?_⟩
      rw [(dist q j _ k _ hj hk).2, ← hN, hqlen, Nat.sub_self]
  by_cases h : E.near L B
  · rw [ite_eq_left h]
    obtain ⟨q, hq, hn⟩ := complete h
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left hn]
    · intro q' hq' hne
      rw [ite_eq_right]
      exact fun hn' => hne (uniq q' (List.mem_toFinset.1 hq') q hq hn' hn)
    · exact fun h' => absurd (List.mem_toFinset.2 hq) h'
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hn => h (sound q hn)

/-- A family of sets which the automorphisms of the torus permute. -/
private lemma count_sets {l : List (Rec d n)} (G : Good l) {E : Exp d n}
    (hacc : E.acc = l.map fun q => (q.1, q.2.1)) (H L : ℕ) (hLH : L < H) {ι : Type} [Fintype ι]
    (S : ι → Finset (Torus d n)) (two : ∀ x, ∃ a ∈ S x, ∃ b ∈ S x, a ≠ b)
    (sym : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (c : Torus d n),
      ∃ Φ : ι → ι, Function.Injective Φ ∧ ∀ x, (S x).image (autT σ ε c) = S (Φ x)) :
    (l.map fun q => ((Finset.univ.filter fun x => nearH H L (stateR H l q) (S x)).card : ℝ)).sum
      = ∑ x, if E.near L (S x) then (1 : ℝ) else 0 := by
  have hl : l.Nodup := List.Nodup.of_map _ G.nodup
  rw [← List.sum_toFinset _ hl]
  have one : ∀ q ∈ l.toFinset,
      ((Finset.univ.filter fun x => nearH H L (stateR H l q) (S x)).card : ℝ)
        = ∑ y, if NearQ H L l q (S y) then (1 : ℝ) else 0 := by
    intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨σ, ε, hσ⟩ := exists_iso H G hq
    obtain ⟨Φ, hΦ, h⟩ := sym σ ε q.1
    rw [Finset.natCast_card_filter]
    refine Fintype.sum_bijective Φ (Finite.injective_iff_bijective.1 hΦ) _ _ fun x => ?_
    refine if_congr ?_ rfl rfl
    rw [nearH_iff H L G hq σ ε hσ, h]
  rw [Finset.sum_congr rfl one, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => sum_nearQ G hacc H L hLH (S y) (two y)

/-! ## Adjacent pairs and patterns -/

private lemma pair_sym (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (c : Torus d n) :
    ∃ Φ : Torus d n × (Fin d × Bool) → Torus d n × (Fin d × Bool), Function.Injective Φ ∧
      ∀ x, ({x.1, tstep x.1 x.2} : Finset (Torus d n)).image (autT σ ε c)
        = {(Φ x).1, tstep (Φ x).1 (Φ x).2} := by
  refine ⟨fun x => (autT σ ε c x.1, (σ.symm x.2.1, x.2.2 == ε (σ.symm x.2.1))), ?_, fun x => ?_⟩
  · rintro ⟨z, a, s⟩ ⟨z', a', s'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have ha := σ.symm.injective h2
    subst ha
    refine ⟨autT_inj σ ε c h1, rfl, ?_⟩
    revert h3
    cases s <;> cases s' <;> cases ε (σ.symm a) <;> simp
  · rw [Finset.image_insert, Finset.image_singleton, autT_tstep]

private lemma img_sym (P : Pattern) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (c : Torus d n) :
    ∃ Φ : Place P d n → Place P d n, Function.Injective Φ ∧
      ∀ e, (P.img e).image (autT σ ε c) = P.img (Φ e) := by
  refine ⟨fun e => (e.1.trans σ.symm.toEmbedding, fun k => e.2.1 k == ε (σ.symm (e.1 k)),
    autT σ ε c e.2.2), ?_, fun e => ?_⟩
  · rintro ⟨f, s, z⟩ ⟨f', s', z'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have hf : f = f' := by
      ext1 k
      exact σ.symm.injective (DFunLike.congr_fun h1 k)
    subst hf
    refine ⟨rfl, funext fun k => ?_, autT_inj σ ε c h3⟩
    have := congrFun h2 k
    revert this
    cases s k <;> cases s' k <;> cases ε (σ.symm (f k)) <;> simp
  · unfold Pattern.img
    rw [Finset.image_image]
    refine Finset.image_congr fun v _ => ?_
    funext a
    simp only [Function.comp_apply, autT, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    have key : ∀ k, (if σ.symm (e.1 k) = a then
          ((if (e.2.1 k == ε (σ.symm (e.1 k))) then v k else -v k : ℤ) : ZMod (2 * n + 2)) else 0)
        = if ε a then (if e.1 k = σ a then
              ((if e.2.1 k then v k else -v k : ℤ) : ZMod (2 * n + 2)) else 0)
          else -(if e.1 k = σ a then
              ((if e.2.1 k then v k else -v k : ℤ) : ZMod (2 * n + 2)) else 0) := by
      intro k
      by_cases h : e.1 k = σ a
      · rw [h, σ.symm_apply_apply, ite_eq_left rfl, ite_eq_left rfl]
        cases ε a <;> cases e.2.1 k <;> simp
      · have : σ.symm (e.1 k) ≠ a := fun h' => h (by rw [← h', σ.apply_symm_apply])
        rw [ite_eq_right this, ite_eq_right h]
        simp
    simp only [key]
    cases ε a
    · simp only [Bool.false_eq_true, ite_false, Finset.sum_neg_distrib]
      ring
    · simp only [ite_true]
      ring

private lemma img_two (P : Pattern) (hn : ∀ v ∈ P.pts, ∀ k, (v k).natAbs ≤ n)
    (e : Place P d n) : ∃ a ∈ P.img e, ∃ b ∈ P.img e, a ≠ b := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 P.two
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hvw
  refine ⟨_, Finset.mem_image_of_mem _ hv, _, Finset.mem_image_of_mem _ hw, fun h => ?_⟩
  have hsum : ∀ u : Fin P.m → ℤ, (∑ j, if e.1 j = e.1 k then
        (((if e.2.1 j then u j else -u j) : ℤ) : ZMod (2 * n + 2)) else 0)
      = (((if e.2.1 k then u k else -u k) : ℤ) : ZMod (2 * n + 2)) := by
    intro u
    simp only [e.1.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h' := congrFun h (e.1 k)
  rw [hsum, hsum] at h'
  have h'' := add_left_cancel h'
  have h0 : ((v k - w k : ℤ) : ZMod (2 * n + 2)) = 0 := by
    cases hs : e.2.1 k <;> rw [hs] at h'' <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_neg, neg_inj] at h'' <;>
      rw [Int.cast_sub, h'', sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h1 := hn v hv k
  have h2 := hn w hw k
  have := Int.eq_zero_of_abs_lt_dvd h0 (by rw [abs_lt]; omega)
  omega

theorem RewardStmt_holds : RewardStmt := by
  intro hRec H L Ps hLH
  refine ⟨0, fun d _ => ⟨(Ps.map fun P =>
    P.1.pts.sup fun v => Finset.univ.sup fun k => (v k).natAbs).sum, fun n hn => ?_⟩⟩
  intro α g k b r p τ P
  obtain ⟨hacc, -, hnd, -⟩ := hRec d n α H (by omega) g k
  have I : KInv P := kinv_run α g H k
  have G : Good P.2 := ⟨hnd, I.rec_kid, I.short⟩
  have pairs := count_sets G hacc H L hLH
    (fun x : Torus d n × (Fin d × Bool) => {x.1, tstep x.1 x.2})
    (fun x => by
      have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
      refine ⟨x.1, Finset.mem_insert_self _ _, _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun h => ?_⟩
      have h' := congrFun h x.2.1
      unfold tstep at h'
      rw [Function.update_self, left_eq_add] at h'
      split_ifs at h'
      · exact one_ne_zero h'
      · exact neg_ne_zero.2 one_ne_zero h')
    pair_sym
  have pats : ∀ Q ∈ Ps, (P.2.map fun q => ((Finset.univ.filter fun e : Place Q.1 d n =>
      nearH H L (stateR H P.2 q) (Q.1.img e)).card : ℝ)).sum
        = ∑ e : Place Q.1 d n, if P.1.near L (Q.1.img e) then (1 : ℝ) else 0 := by
    intro Q hQ
    refine count_sets G hacc H L hLH _ (img_two Q.1 fun v hv k => ?_) (img_sym Q.1)
    refine le_trans ?_ ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨Q, hQ, rfl⟩)).trans hn)
    exact le_trans (Finset.le_sup (f := fun k => (v k).natAbs) (Finset.mem_univ k))
      (Finset.le_sup (f := fun v => Finset.univ.sup fun k => (v k).natAbs) hv)
  have swap : ∀ (f : Pattern × MvPolynomial (Fin 3) ℝ → Rec d n → ℝ)
      (Qs : List (Pattern × MvPolynomial (Fin 3) ℝ)),
      (P.2.map fun q => (Qs.map fun Q => f Q q).sum).sum
        = (Qs.map fun Q => (P.2.map (f Q)).sum).sum := by
    intro f Qs
    induction Qs with
    | nil => simp
    | cons Q Qs ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]
  unfold fR
  rw [List.sum_map_add, List.sum_map_mul_left, swap, pairs]
  unfold nearInd
  rw [Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ (congrArg List.sum (List.map_congr_left fun Q hQ => ?_))
  · refine congrArg (b * ·) (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_)
    exact if_congr Iff.rfl rfl rfl
  · rw [List.sum_map_mul_left, pats Q hQ]

end ArwHighDim.Seeded.Lower.LowerCut
