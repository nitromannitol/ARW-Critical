/-
The number of deferred tree deliveries. A delivery is deferred only if it is the child of a recorded
vertex. Either the first vertex of its site is, when the child is emitted, already far from the
parent, and averaging over the direction of the jump counts a far pair of adjacent sites; or two
revealed paths from a common ancestor, of total length more than the lookback depth, end at
one site, which has probability `O(τ^q)`.
-/
import HighDimSeeded.Lower.Proofs.Shared.AccLaw
import HighDimSeeded.Lower.Proofs.Rows
import HighDimSeeded.Lower.Proofs.LazyStmt
import HighDimSeeded.Lower.Proofs.Record

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-! ## The tree distance -/

private lemma le_of_fork {p a w₁ w₂ : List ℕ} (h : Fork w₁ w₂) (h₁ : p <+: a ++ w₁)
    (h₂ : p <+: a ++ w₂) : p <+: a := by
  rcases List.prefix_or_prefix_of_prefix h₁ (List.prefix_append a w₁) with hc | ⟨q, rfl⟩
  · exact hc
  · rw [List.prefix_append_right_inj] at h₁ h₂
    cases q with
    | nil => simp
    | cons i q =>
      obtain ⟨s₁, rfl⟩ := h₁
      obtain ⟨s₂, rfl⟩ := h₂
      exact absurd rfl (h i (by simp) i (by simp))

private lemma distg_fork (t : ℕ) {a w₁ w₂ : List ℕ} (h : Fork w₁ w₂) :
    distg (t, a ++ w₁) (t, a ++ w₂) = ((w₁.length + w₂.length : ℕ) : ℕ∞) := by
  obtain ⟨b, v₁, v₂, e₁, e₂, hF, hc⟩ := lcp (a ++ w₁) (a ++ w₂)
  have hab : a = b := by
    have h1 : a <+: b := le_of_fork hF (e₁ ▸ List.prefix_append _ _)
      (e₂ ▸ List.prefix_append _ _)
    have h2 : b <+: a := le_of_fork h (e₁ ▸ List.prefix_append _ _)
      (e₂ ▸ List.prefix_append _ _)
    exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
  subst hab
  rw [distg, ite_eq_left rfl]
  simp only [hc]
  congr 1
  simp only [List.length_append]
  omega

private lemma distg_triangle (a b c : Vtx) : distg a c ≤ distg a b + distg b c := by
  by_cases h₁ : a.1 = b.1
  swap
  · rw [show distg a b = ⊤ from ite_eq_right h₁, top_add]
    exact le_top
  by_cases h₂ : b.1 = c.1
  swap
  · rw [show distg b c = ⊤ from ite_eq_right h₂, add_top]
    exact le_top
  obtain ⟨t, u⟩ := a
  obtain ⟨t', v⟩ := b
  obtain ⟨t'', w⟩ := c
  dsimp only at h₁ h₂
  subst h₁ h₂
  obtain ⟨p, u₁, v₁, e₁, e₂, F₁, _⟩ := lcp u v
  obtain ⟨q, v₂, w₂, e₃, e₄, F₂, _⟩ := lcp v w
  obtain ⟨r, u₃, w₃, e₅, e₆, F₃, _⟩ := lcp u w
  have d₁ : distg (t, u) (t, v) = ((u₁.length + v₁.length : ℕ) : ℕ∞) := by
    rw [e₁, e₂]
    exact distg_fork t F₁
  have d₂ : distg (t, v) (t, w) = ((v₂.length + w₂.length : ℕ) : ℕ∞) := by
    rw [e₃, e₄]
    exact distg_fork t F₂
  have d₃ : distg (t, u) (t, w) = ((u₃.length + w₃.length : ℕ) : ℕ∞) := by
    rw [e₅, e₆]
    exact distg_fork t F₃
  have hm : p.length ≤ r.length ∨ q.length ≤ r.length := by
    rcases List.prefix_or_prefix_of_prefix (l₃ := v) (e₂ ▸ List.prefix_append p v₁)
      (e₃ ▸ List.prefix_append q v₂) with h | h
    · refine Or.inl (le_of_fork F₃ (e₅ ▸ e₁ ▸ List.prefix_append p u₁) ?_).length_le
      exact e₆ ▸ h.trans (e₄ ▸ List.prefix_append q w₂)
    · refine Or.inr (le_of_fork F₃ ?_ (e₆ ▸ e₄ ▸ List.prefix_append q w₂)).length_le
      exact e₅ ▸ h.trans (e₁ ▸ List.prefix_append p u₁)
  rw [d₁, d₂, d₃, ← Nat.cast_add, Nat.cast_le]
  have l₁ := congrArg List.length e₁
  have l₂ := congrArg List.length e₂
  have l₃ := congrArg List.length e₃
  have l₄ := congrArg List.length e₄
  have l₅ := congrArg List.length e₅
  have l₆ := congrArg List.length e₆
  simp only [List.length_append] at l₁ l₂ l₃ l₄ l₅ l₆
  omega

private lemma distg_self (v : Vtx) : distg v v = 0 := by
  have := distg_fork v.1 (a := v.2) (w₁ := []) (w₂ := []) fun _ h => by simp at h
  simpa using this

private lemma distg_child (w : Vtx) (i : ℕ) : distg w (w.1, w.2 ++ [i]) = 1 := by
  have := distg_fork w.1 (a := w.2) (w₁ := []) (w₂ := [i]) fun _ h => by simp at h
  simpa using this

/-! ## The moves -/

/-- The children of `w`, at the sites `T`. -/
private def kids (w : Vtx) (T : List (Torus d n)) : List (Torus d n × Vtx) :=
  T.mapIdx fun i z => (z, (w.1, w.2 ++ [i]))

/-- The roots of a new forest. -/
private def roots (k : ℕ) (l : List (Torus d n)) : List (Torus d n × Vtx) :=
  l.mapIdx fun i y => (y, (k + i, []))

private lemma mem_kids {w : Vtx} {T : List (Torus d n)} {q : Torus d n × Vtx}
    (h : q ∈ kids w T) : ∃ i, T[i]? = some q.1 ∧ q.2 = (w.1, w.2 ++ [i]) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
  exact ⟨i, List.getElem?_eq_getElem hi, rfl⟩

private lemma fst_kids (w : Vtx) (T : List (Torus d n)) : (kids w T).map Prod.fst = T :=
  List.ext_getElem (by simp [kids]) fun i _ _ => by simp [kids]

private lemma nodup_kids (w : Vtx) (T : List (Torus d n)) : ((kids w T).map Prod.snd).Nodup := by
  have : (kids w T).map Prod.snd = (List.range T.length).map fun i => (w.1, w.2 ++ [i]) :=
    List.ext_getElem (by simp [kids]) fun i _ _ => by simp [kids]
  rw [this]
  exact List.nodup_range.map fun i j h => by simpa using h

private lemma mem_roots {k : ℕ} {l : List (Torus d n)} {q : Torus d n × Vtx}
    (h : q ∈ roots k l) : ∃ i, l[i]? = some q.1 ∧ q.2 = (k + i, []) ∧ i < l.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
  exact ⟨i, List.getElem?_eq_getElem hi, rfl, hi⟩

private lemma nodup_roots (k : ℕ) (l : List (Torus d n)) : ((roots k l).map Prod.snd).Nodup := by
  have : (roots k l).map Prod.snd = (List.range l.length).map fun i => (k + i, ([] : List ℕ)) :=
    List.ext_getElem (by simp [roots]) fun i _ _ => by simp [roots]
  rw [this]
  exact List.nodup_range.map fun i j h => by simpa using h

section Moves

variable {g : ℕ → Drw d} {H : ℕ} {P : Exp d n × List (Rec d n)} {y : Torus d n} {w : Vtx}
  {rest : List (Torus d n × Vtx)}

open scoped Classical in
private lemma dstep_acc (hq : P.1.queue = (y, w) :: rest) (hf : P.1.forest = true)
    (ha : P.1.accepts H y w) : dstep g H P =
    ({ P.1 with
        conf := Function.update P.1.conf y (if (dout g P.1 y).2.1 then none else some 0)
        cnt := Function.update P.1.cnt y (P.1.cnt y + 1)
        queue := rest ++ kids w (LowerCut.targets y (dout g P.1 y))
        acc := P.1.acc ++ [(y, w)] }, P.2 ++ [(y, w, dout g P.1 y)]) := by
  simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, kids]

private lemma dstep_rej (hq : P.1.queue = (y, w) :: rest) (hf : P.1.forest = true)
    (ha : ¬P.1.accepts H y w) : dstep g H P =
    ({ P.1 with queue := rest, dfr := P.1.dfr ++ [y], defer := P.1.defer + 1 }, P.2) := by
  classical
  simp only [dstep, hq, ite_eq_left hf, ite_eq_right ha]

open scoped Classical in
private lemma dstep_def (hq : P.1.queue = (y, w) :: rest) (hf : ¬P.1.forest = true) :
    ∃ conf cnt queue more, dstep g H P
      = ({ P.1 with conf := conf, cnt := cnt, queue := queue, bdry := P.1.bdry ++ more }, P.2)
      ∧ ∀ z ∈ more, ¬P.1.used z := by
  refine ⟨_, _, _, (LowerCut.targets y (dout g P.1 y)).filter fun z => !decide (P.1.used z),
    by simp only [dstep, hq, ite_eq_right hf]; rfl, fun z hz => ?_⟩
  simpa using (List.mem_filter.1 hz).2

private lemma dstep_end (hq : P.1.queue = []) (hf : P.1.forest = true) : dstep g H P =
    ({ P.1 with forest := false, queue := P.1.dfr.map fun y => (y, (0, [])), dfr := [] },
      P.2) := by
  classical
  simp only [dstep, hq, ite_eq_left hf]

private lemma dstep_new (hq : P.1.queue = []) (hf : ¬P.1.forest = true) (hb : P.1.bdry ≠ []) :
    dstep g H P = ({ P.1 with
      forest := true
      queue := roots P.1.trees P.1.bdry.dedup
      dfr := P.1.bdry.diff P.1.bdry.dedup
      bdry := []
      trees := P.1.trees + P.1.bdry.dedup.length }, P.2) := by
  classical
  simp only [dstep, hq, ite_eq_right hf, ite_eq_right hb, roots]

private lemma dstep_stuck (hq : P.1.queue = []) (hf : ¬P.1.forest = true) (hb : P.1.bdry = []) :
    dstep g H P = P := by
  classical
  simp only [dstep, hq, ite_eq_right hf, ite_eq_left hb]

end Moves

/-! ## The first vertex of a site, with the pending deliveries of the forest -/

private def fstL (P : Exp d n × List (Rec d n)) : List (Torus d n × Vtx) :=
  P.1.acc ++ if P.1.forest then P.1.queue else []

private def fstP (P : Exp d n × List (Rec d n)) (x : Torus d n) : Option Vtx :=
  ((fstL P).find? fun q => decide (q.1 = x)).map Prod.snd

private lemma fst_append {l k : List (Torus d n × Vtx)} {x : Torus d n} {v : Vtx}
    (h : (l.find? fun q => decide (q.1 = x)).map Prod.snd = some v) :
    ((l ++ k).find? fun q => decide (q.1 = x)).map Prod.snd = some v := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [List.find?_append, hq, Option.some_or, Option.map_some]

private lemma fst_some {l : List (Torus d n × Vtx)} {x : Torus d n} {v : Vtx} (h : (x, v) ∈ l) :
    ∃ u, (l.find? fun q => decide (q.1 = x)).map Prod.snd = some u := by
  cases hc : l.find? fun q => decide (q.1 = x) with
  | none => simpa using List.find?_eq_none.1 hc _ h
  | some q => exact ⟨q.2, rfl⟩

/-- The first vertex of a site does not change. -/
private lemma fst_dstep (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (x : Torus d n)
    (v : Vtx) (h : fstP P x = some v) : fstP (dstep g H P) x = some v := by
  classical
  unfold fstP fstL at h ⊢
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · rw [dstep_end hq hf]
      simpa [hf, hq] using h
    · by_cases hb : P.1.bdry = []
      · rwa [dstep_stuck hq hf hb]
      · rw [dstep_new hq hf hb]
        rw [ite_eq_right hf, List.append_nil] at h
        simpa using fst_append h
  · by_cases hf : P.1.forest = true
    · rw [ite_eq_left hf, hq] at h
      by_cases ha : P.1.accepts H y w
      · rw [dstep_acc hq hf ha]
        have := fst_append (k := kids w (LowerCut.targets y (dout g P.1 y))) h
        simpa [hf, List.append_assoc] using this
      · rw [dstep_rej hq hf ha]
        simp only [hf, ite_true]
        rw [List.find?_append] at h ⊢
        by_cases hx : y = x
        · have : ∃ w', (y, w') ∈ P.1.acc := by
            by_contra hc
            exact ha fun w' hw' => absurd ⟨w', hw'⟩ hc
          obtain ⟨w', hw'⟩ := this
          obtain ⟨u, hu⟩ := fst_some (hx ▸ hw')
          obtain ⟨q, hq', _⟩ := Option.map_eq_some_iff.1 hu
          rw [hq', Option.some_or] at h ⊢
          exact h
        · rwa [List.find?_cons_of_neg (by simpa using hx)] at h
    · obtain ⟨conf, cnt, queue, more, e, _⟩ := dstep_def (g := g) (H := H) hq hf
      rw [e]
      simpa [hf] using h

/-! ## The invariant -/

private structure Inv (P : Exp d n × List (Rec d n)) : Prop where
  bf : P.1.forest = true → P.1.bdry = []
  bu : ∀ z ∈ P.1.bdry, ∀ w, (z, w) ∉ P.1.acc
  root : P.1.forest = true → ∀ z t, (z, (t, [])) ∈ P.1.queue → fstP P z = some (t, [])
  qtree : P.1.forest = true → ∀ q ∈ P.1.queue, q.2.1 < P.1.trees
  rtree : ∀ c ∈ P.2, c.2.1.1 < P.1.trees
  qrec : P.1.forest = true → ∀ q ∈ P.1.queue, ∀ c ∈ P.2, c.2.1 ≠ q.2
  qnd : P.1.forest = true → (P.1.queue.map Prod.snd).Nodup
  tg : ∀ c ∈ P.2, ∀ z ∈ LowerCut.targets c.1 c.2.2, ∃ v, fstP P z = some v

/-- The children of the head are new. -/
private lemma kid_new {P : Exp d n × List (Rec d n)} (hL : Linked P) (hC : LowerCut.Closed P.2)
    (hf : P.1.forest = true) {y : Torus d n} {w : Vtx} {rest : List (Torus d n × Vtx)}
    (hq : P.1.queue = (y, w) :: rest) (hI : Inv P) (i : ℕ) :
    (∀ c ∈ P.2, c.2.1 ≠ (w.1, w.2 ++ [i])) ∧ ∀ q ∈ rest, q.2 ≠ (w.1, w.2 ++ [i]) := by
  have hhead : (y, w) ∈ P.1.queue := hq ▸ List.mem_cons_self
  refine ⟨fun c hc e => ?_, fun q hm e => ?_⟩
  · obtain ⟨c', hc', e'⟩ := hC c hc w.2 i (by rw [e])
    exact hI.qrec hf _ hhead c' hc' (by rw [e', e])
  · have : (q.1, (w.1, w.2 ++ [i])) ∈ P.1.queue := by
      rw [← e, hq]
      exact List.mem_cons_of_mem _ hm
    obtain ⟨c, hc, e', _⟩ := hL.queue hf _ _ _ _ this
    exact hI.qrec hf _ hhead c hc e'

private lemma inv_dstep (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (hL : Linked P)
    (hC : LowerCut.Closed P.2) (hI : Inv P) : Inv (dstep g H P) := by
  classical
  have hst := fst_dstep g H P
  have htg : ∀ c ∈ P.2, ∀ z ∈ LowerCut.targets c.1 c.2.2, ∃ v, fstP (dstep g H P) z = some v :=
    fun c hc z hz => (hI.tg c hc z hz).imp fun v hv => hst z v hv
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · rw [dstep_end hq hf] at htg ⊢
      exact ⟨fun h => by simp at h, hI.bu, fun h => by simp at h, fun h => by simp at h,
        hI.rtree, fun h => by simp at h, fun h => by simp at h, htg⟩
    · by_cases hb : P.1.bdry = []
      · rwa [dstep_stuck hq hf hb]
      · rw [dstep_new hq hf hb] at htg ⊢
        refine ⟨fun _ => rfl, by simp, fun _ z t h => ?_, fun _ q h => ?_,
          fun c hc => (hI.rtree c hc).trans_le (Nat.le_add_right _ _), fun _ q h c hc e => ?_,
          fun _ => nodup_roots _ _, htg⟩
        · change (z, (t, ([] : List ℕ))) ∈ roots P.1.trees P.1.bdry.dedup at h
          obtain ⟨i, hi, e, hil⟩ := mem_roots h
          have hz : z ∈ P.1.bdry := List.mem_dedup.1 (List.mem_of_getElem? hi)
          have h0 : P.1.acc.find? (fun q => decide (q.1 = z)) = none :=
            List.find?_eq_none.2 fun q hm e' =>
              hI.bu z hz q.2 (by rw [decide_eq_true_eq] at e'; rwa [← e'])
          change ((P.1.acc ++ roots P.1.trees P.1.bdry.dedup).find?
            fun q => decide (q.1 = z)).map Prod.snd = _
          rw [List.find?_append, h0, Option.none_or]
          obtain ⟨u, hu⟩ := fst_some h
          obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hu
          obtain ⟨j, hj, ej, hjl⟩ := mem_roots (List.mem_of_find?_eq_some hq')
          have hqz : q.1 = z := by simpa using List.find?_some hq'
          rw [hqz] at hj
          obtain rfl : i = j := ((P.1.bdry.nodup_dedup).getElem?_inj hil).1 (hi.trans hj.symm)
          rw [hq', Option.map_some, ej]
          exact congrArg some e.symm
        · change q ∈ roots P.1.trees P.1.bdry.dedup at h
          obtain ⟨i, _, e, hil⟩ := mem_roots h
          rw [e]
          exact Nat.add_lt_add_left hil _
        · change q ∈ roots P.1.trees P.1.bdry.dedup at h
          obtain ⟨i, _, e', _⟩ := mem_roots h
          have := hI.rtree c hc
          rw [e, e'] at this
          exact absurd this (not_lt.2 (Nat.le_add_right _ _))
  · have hhead : (y, w) ∈ P.1.queue := hq ▸ List.mem_cons_self
    have hrest : ∀ q ∈ rest, q ∈ P.1.queue := fun q h => hq ▸ List.mem_cons_of_mem _ h
    by_cases hf : P.1.forest = true
    · have hnd := hI.qnd hf
      rw [hq, List.map_cons, List.nodup_cons] at hnd
      by_cases ha : P.1.accepts H y w
      · have hroot : ∀ z t, (z, (t, [])) ∈ rest → fstP (dstep g H P) z = some (t, []) :=
          fun z t h => hst _ _ (hI.root hf z t (hrest _ h))
        rw [dstep_acc hq hf ha] at htg hroot ⊢
        have hkid : ∀ q ∈ kids w (LowerCut.targets y (dout g P.1 y)),
            ∃ i, (LowerCut.targets y (dout g P.1 y))[i]? = some q.1 ∧ q.2 = (w.1, w.2 ++ [i]) :=
          fun q h => mem_kids h
        refine ⟨hI.bf, fun z h => ?_, fun _ z t h => ?_, fun _ q h => ?_, fun c h => ?_,
          fun _ q h c hc e => ?_, fun _ => ?_, fun c h z hz => ?_⟩
        · rw [show P.1.bdry = [] from hI.bf hf] at h
          simp at h
        · rcases List.mem_append.1 h with h | h
          · exact hroot z t h
          · obtain ⟨i, _, e⟩ := hkid _ h
            simp at e
        · rcases List.mem_append.1 h with h | h
          · exact hI.qtree hf q (hrest q h)
          · obtain ⟨i, _, e⟩ := hkid _ h
            rw [e]
            exact hI.qtree hf _ hhead
        · rcases List.mem_append.1 h with h | h
          · exact hI.rtree c h
          · rw [List.mem_singleton.1 h]
            exact hI.qtree hf _ hhead
        · rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 hc with hc | hc
          · exact hI.qrec hf q (hrest q h) c hc e
          · rw [List.mem_singleton.1 hc] at e
            exact hnd.1 (List.mem_map.2 ⟨q, h, e.symm⟩)
          · obtain ⟨i, _, e'⟩ := hkid _ h
            exact (kid_new hL hC hf hq hI i).1 c hc (e.trans e')
          · obtain ⟨i, _, e'⟩ := hkid _ h
            rw [List.mem_singleton.1 hc, e'] at e
            simpa using congrArg (fun u : Vtx => u.2.length) e
        · change ((rest ++ kids w (LowerCut.targets y (dout g P.1 y))).map Prod.snd).Nodup
          rw [List.map_append]
          refine List.Nodup.append hnd.2 (nodup_kids _ _) fun u h₁ h₂ => ?_
          obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 h₁
          obtain ⟨q₂, hq₂, e⟩ := List.mem_map.1 h₂
          obtain ⟨i, _, e'⟩ := hkid _ hq₂
          exact (kid_new hL hC hf hq hI i).2 q₁ hq₁ (e.symm.trans e')
        · rcases List.mem_append.1 h with h | h
          · exact htg c h z hz
          · rw [List.mem_singleton.1 h] at hz
            change z ∈ LowerCut.targets y (dout g P.1 y) at hz
            rw [← fst_kids w (LowerCut.targets y (dout g P.1 y))] at hz
            obtain ⟨q, hm, rfl⟩ := List.mem_map.1 hz
            refine fst_some (v := q.2) ?_
            change (q.1, q.2) ∈ (P.1.acc ++ [(y, w)]) ++ (if P.1.forest then
              rest ++ kids w (LowerCut.targets y (dout g P.1 y)) else [])
            rw [ite_eq_left hf]
            exact List.mem_append_right _ (List.mem_append_right _ hm)
      · have hroot : ∀ z t, (z, (t, [])) ∈ rest → fstP (dstep g H P) z = some (t, []) :=
          fun z t h => hst _ _ (hI.root hf z t (hrest _ h))
        rw [dstep_rej hq hf ha] at htg hroot ⊢
        exact ⟨hI.bf, hI.bu, fun _ => hroot, fun _ q h => hI.qtree hf q (hrest q h), hI.rtree,
          fun _ q h => hI.qrec hf q (hrest q h), fun _ => hnd.2, htg⟩
    · obtain ⟨conf, cnt, queue, more, e, hm⟩ := dstep_def (g := g) (H := H) hq hf
      rw [e] at htg ⊢
      refine ⟨fun h => absurd h hf, fun z h w' h' => ?_, fun h => absurd h hf,
        fun h => absurd h hf, hI.rtree, fun h => absurd h hf, fun h => absurd h hf, htg⟩
      rcases List.mem_append.1 h with h | h
      · exact hI.bu z h w' h'
      · exact hm z h ⟨w', h'⟩

private lemma inv_stateN (hR : RecordStmt) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (g : ℕ → Drw d) (N : ℕ) : Inv (stateN α H N g) := by
  induction N with
  | zero =>
    refine ⟨fun h => by simp [stateN, dstart, Exp.start] at h,
      fun z _ w h => by simp [stateN, dstart, Exp.start] at h,
      fun h => by simp [stateN, dstart, Exp.start] at h,
      fun h => by simp [stateN, dstart, Exp.start] at h,
      fun c h => by simp [stateN, dstart] at h,
      fun h => by simp [stateN, dstart, Exp.start] at h,
      fun h => by simp [stateN, dstart, Exp.start] at h,
      fun c h => by simp [stateN, dstart] at h⟩
  | succ N ih =>
    rw [stateN_succ]
    exact inv_dstep g H _ (linked_stateN α H N g) (closed_of_record hR α H hH g N).1 ih

/-! ## Far vertices -/

/-- The first vertex of `z` is further than `L` from `w`. -/
private def Far (L : ℕ) (P : Exp d n × List (Rec d n)) (w : Vtx) (z : Torus d n) : Prop :=
  ∃ v, fstP P z = some v ∧ (L : ℕ∞) < distg w v

/-- The number of children which are far when they are emitted. -/
private noncomputable def farG (L : ℕ) (P : Exp d n × List (Rec d n)) : ℕ := by
  classical
  exact (P.2.map fun c => (LowerCut.targets c.1 c.2.2).countP fun z => decide (Far L P c.2.1 z)).sum

/-- The pending children which are far. -/
private noncomputable def farQ (L : ℕ) (P : Exp d n × List (Rec d n))
    (l : List (Torus d n × Vtx)) : ℕ := by
  classical
  exact l.countP fun q => decide (q.2.2 ≠ [] ∧ Far L P (q.2.1, q.2.2.dropLast) q.1)

private noncomputable def farM (L : ℕ) (P : Exp d n × List (Rec d n)) : ℕ :=
  if P.1.forest then farQ L P P.1.queue else 0

/-- A far vertex stays far, and no other becomes far once the first vertex is there. -/
private lemma far_dstep {L : ℕ} {g : ℕ → Drw d} {H : ℕ} {P : Exp d n × List (Rec d n)}
    {w : Vtx} {z : Torus d n} (h : ∃ v, fstP P z = some v) :
    Far L (dstep g H P) w z ↔ Far L P w z := by
  obtain ⟨v, hv⟩ := h
  have hv' := fst_dstep g H P z v hv
  constructor
  · rintro ⟨u, hu, hl⟩
    exact ⟨v, hv, by rwa [Option.some.inj (hv'.symm.trans hu)]⟩
  · rintro ⟨u, hu, hl⟩
    exact ⟨v, hv', by rwa [Option.some.inj (hv.symm.trans hu)]⟩

private lemma farQ_dstep {L : ℕ} {g : ℕ → Drw d} {H : ℕ} {P : Exp d n × List (Rec d n)}
    {l : List (Torus d n × Vtx)} (h : ∀ q ∈ l, ∃ v, fstP P q.1 = some v) :
    farQ L (dstep g H P) l = farQ L P l := by
  classical
  unfold farQ
  refine List.countP_congr fun q hq => ?_
  simp only [decide_eq_true_eq, far_dstep (h q hq)]

private lemma farG_dstep_le {L : ℕ} {g : ℕ → Drw d} {H : ℕ} {P : Exp d n × List (Rec d n)}
    (hI : Inv P) (h₂ : (dstep g H P).2 = P.2) : farG L P ≤ farG L (dstep g H P) := by
  classical
  unfold farG
  rw [h₂]
  refine List.sum_le_sum fun c hc => (List.countP_congr fun z hz => ?_).le
  simp only [decide_eq_true_eq, far_dstep (hI.tg c hc z hz)]

private lemma pending {P : Exp d n × List (Rec d n)} (hf : P.1.forest = true)
    {q : Torus d n × Vtx} (h : q ∈ P.1.queue) : ∃ v, fstP P q.1 = some v := by
  refine fst_some (v := q.2) ?_
  rw [fstL, ite_eq_left hf]
  exact List.mem_append_right _ h

/-! ## The deferred children which are not far -/

/-- Two paths below the record `c` which the records reveal completely and which end at one
site. -/
private def Hit (l : List (Rec d n)) (c : Rec d n) (s : List ℕ × List ℕ) : Prop :=
  (reveal l c.2.1.1 c.2.1.2 s.1 c.1).1 = s.1.length
    ∧ (reveal l c.2.1.1 c.2.1.2 s.2 c.1).1 = s.2.length
    ∧ (reveal l c.2.1.1 c.2.1.2 s.2 c.1).2 = (reveal l c.2.1.1 c.2.1.2 s.1 c.1).2

private lemma reveal_mono (l : List (Rec d n)) (x : Rec d n) (t : ℕ) (w : List ℕ) :
    ∀ a y, (reveal l t a w y).1 = w.length → reveal (l ++ [x]) t a w y = reveal l t a w y := by
  induction w with
  | nil => simp [reveal]
  | cons i w ih =>
    intro a y h
    rw [reveal] at h
    cases hb : (rec? l (t, a)).bind fun c => (LowerCut.targets c.1 c.2.2)[i]? with
    | none => simp [hb] at h
    | some z =>
      rw [hb] at h
      simp only [Option.elim_some, List.length_cons, Nat.add_right_cancel_iff] at h
      have hb' : ((rec? (l ++ [x]) (t, a)).bind fun c => (LowerCut.targets c.1 c.2.2)[i]?)
          = some z := by
        obtain ⟨c, hc, hz⟩ := Option.bind_eq_some_iff.1 hb
        rw [rec?_snoc, hc, Option.some_or, Option.bind_some, hz]
      rw [reveal, reveal, hb, hb', Option.elim_some, Option.elim_some, ih _ _ h]

private lemma reveal_concat (l : List (Rec d n)) (t i : ℕ) (w : List ℕ) (c : Rec d n)
    (z : Torus d n) (hz : (LowerCut.targets c.1 c.2.2)[i]? = some z) :
    ∀ a y, (reveal l t a w y).1 = w.length → rec? l (t, a ++ w) = some c →
      reveal l t a (w ++ [i]) y = (w.length + 1, z) := by
  induction w with
  | nil =>
    intro a y _ hc
    rw [List.append_nil] at hc
    simp [reveal, hc, hz]
  | cons j w ih =>
    intro a y h hc
    rw [reveal] at h
    cases hb : (rec? l (t, a)).bind fun c => (LowerCut.targets c.1 c.2.2)[j]? with
    | none => simp [hb] at h
    | some z' =>
      rw [hb] at h
      simp only [Option.elim_some, List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.cons_append, reveal, hb, Option.elim_some, ih _ _ h (by simpa using hc)]
      rfl

/-- What is known of the address of a deferred child which is not far. -/
private def Held (H R : ℕ) (P : Exp d n × List (Rec d n)) (v : Vtx) : Prop :=
  v.2 ≠ [] ∧ (∃ c ∈ P.2, c.2.1 = (v.1, v.2.dropLast))
    ∧ (∃ c ∈ P.2, ∃ s ∈ pairs H R, c.2.1.1 = v.1 ∧ v.2 = c.2.1.2 ++ s.2 ∧ Hit P.2 c s)
    ∧ (P.1.forest = true → ∀ q ∈ P.1.queue, q.2 ≠ v)

private lemma held_mono {H R : ℕ} {l : List (Rec d n)} {P P' : Exp d n × List (Rec d n)}
    (x : Rec d n) (hP : P.2 = l) (hP' : P'.2 = l ++ [x]) {v : Vtx} (h : Held H R P v)
    (hq : P'.1.forest = true → ∀ q ∈ P'.1.queue, q.2 ≠ v) : Held H R P' v := by
  obtain ⟨h1, ⟨c, hc, e⟩, ⟨c₀, hc₀, s, hs, e1, e2, hit⟩, _⟩ := h
  rw [hP] at hc hc₀ hit
  obtain ⟨r1, r2, r3⟩ := hit
  refine ⟨h1, ⟨c, hP' ▸ List.mem_append_left _ hc, e⟩,
    ⟨c₀, hP' ▸ List.mem_append_left _ hc₀, s, hs, e1, e2, ?_⟩, hq⟩
  unfold Hit
  rw [hP', reveal_mono _ x _ _ _ _ r1, reveal_mono _ x _ _ _ _ r2]
  exact ⟨r1, r2, r3⟩

/-- A deferred child which is not far has two paths from a common ancestor to its site. -/
private lemma held_new {P : Exp d n × List (Rec d n)} {H L : ℕ} (hL : Linked P)
    (hC : LowerCut.Closed P.2) (hn : (P.2.map fun q => q.2.1).Nodup)
    (ha : P.1.acc = P.2.map fun q => (q.1, q.2.1)) (hI : Inv P) (hf : P.1.forest = true)
    {y : Torus d n} {t : ℕ} {b : List ℕ} {rest : List (Torus d n × Vtx)}
    (hq : P.1.queue = (y, (t, b)) :: rest) (hrej : ¬P.1.accepts H y (t, b))
    (hfar : ¬(b ≠ [] ∧ Far L P (t, b.dropLast) y))
    (hW : ∀ v w', fstP P y = some v → (y, w') ∈ P.1.acc → distg v w' ≤ (2 * H : ℕ)) :
    ∃ c ∈ P.2, c.2.1 = (t, b.dropLast) ∧ b ≠ [] ∧ ∃ c₀ ∈ P.2, ∃ s ∈ pairs H (L + 2 * H + 1),
      c₀.2.1.1 = t ∧ b = c₀.2.1.2 ++ s.2 ∧ Hit P.2 c₀ s := by
  classical
  have hhead : (y, (t, b)) ∈ P.1.queue := hq ▸ List.mem_cons_self
  obtain ⟨w', hw'⟩ := not_forall.1 hrej
  obtain ⟨hmem, hbad⟩ := Classical.not_imp.1 hw'
  obtain ⟨v, hv⟩ := pending hf hhead
  have hvw := hW v w' hv hmem
  have htree : v.1 = w'.1 := by
    by_contra hc
    rw [distg, ite_eq_right hc, top_le_iff] at hvw
    exact ENat.natCast_ne_top _ hvw
  have hb : b ≠ [] := by
    rintro rfl
    have hr := hI.root hf y t hhead
    obtain rfl : v = (t, []) := Option.some.inj (hv.symm.trans hr)
    exact hbad ⟨htree.symm, by simp⟩
  have hnear : distg (t, b.dropLast) v ≤ (L : ℕ∞) :=
    not_lt.1 fun hc => hfar ⟨hb, v, hv, hc⟩
  have hvt : t = v.1 := by
    by_contra hc
    rw [distg, ite_eq_right hc, top_le_iff] at hnear
    exact ENat.natCast_ne_top _ hnear
  have hw't : w'.1 = t := htree.symm.trans hvt.symm
  obtain ⟨t', s'⟩ := w'
  dsimp only at hw't htree hbad
  subst hw't
  obtain ⟨c', hc', e'⟩ : ∃ c ∈ P.2, (c.1, c.2.1) = (y, (t', s')) := by
    rw [ha] at hmem
    exact List.mem_map.1 hmem
  obtain ⟨e'1, e'2⟩ := Prod.mk.inj e'
  have hbs : ¬b <+: s' := by
    rintro ⟨r, hr⟩
    have hno : ∀ c ∈ P.2, c.2.1 ≠ (t', b) := fun c hc => hI.qrec hf _ hhead c hc
    exact not_below hC hno r c' hc' (by rw [e'2, hr])
  obtain ⟨p, w₂, w₁, eb, es, hF, _⟩ := lcp b s'
  have hlong : H < w₂.length := by
    by_contra hc
    refine hbad ⟨rfl, ?_⟩
    have : b.take (b.length - H) <+: p := by
      refine List.prefix_of_prefix_length_le (List.take_prefix _ _) ⟨w₂, eb.symm⟩ ?_
      have := congrArg List.length eb
      rw [List.length_append] at this
      rw [List.length_take]
      omega
    exact this.trans ⟨w₁, es.symm⟩
  obtain ⟨s, i, rfl⟩ : ∃ s i, w₂ = s ++ [i] := by
    rcases List.eq_nil_or_concat' w₂ with h | h
    · simp [h] at hlong
    · exact h
  have ebs : b = (p ++ s) ++ [i] := by rw [eb, List.append_assoc]
  have hdrop : b.dropLast = p ++ s := by rw [ebs, List.dropLast_concat]
  have hF' : Fork s w₁ := by
    intro i₁ h₁ i₂ h₂
    refine hF i₁ ?_ i₂ h₂
    cases s with
    | nil => simp at h₁
    | cons j s => simpa using h₁
  have hlen : s.length + w₁.length ≤ L + 2 * H := by
    have h := (distg_triangle (t', b.dropLast) v (t', s')).trans (add_le_add hnear hvw)
    rw [hdrop, es, distg_fork t' hF', ← Nat.cast_add, Nat.cast_le] at h
    exact h
  have hqueue : (y, (t', (p ++ s) ++ [i])) ∈ P.1.queue := ebs ▸ hhead
  obtain ⟨cu, hcu, ecu, hzu⟩ := hL.queue hf _ _ _ _ hqueue
  obtain ⟨c₀, hc₀, e₀⟩ : ∃ c ∈ P.2, c.2.1 = (t', p) := by
    by_contra h
    push Not at h
    exact not_below hC h w₁ c' hc' (by rw [e'2, es])
  refine ⟨cu, hcu, by rw [hdrop, ecu], hb, c₀, hc₀, (w₁, s ++ [i]), ?_, by rw [e₀],
    by rw [e₀]; exact eb, ?_⟩
  · have m₁ : ∀ j ∈ w₁, j < 2 := fun j hj =>
      hL.slotR c' hc' j (by rw [e'2, es]; exact List.mem_append_right _ hj)
    have m₂ : ∀ j ∈ s ++ [i], j < 2 := fun j hj =>
      hL.slotQ _ hhead j (by
        change j ∈ b
        rw [eb]
        exact List.mem_append_right _ hj)
    have l₂ : (s ++ [i]).length = s.length + 1 := by simp
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_words (show w₁.length ≤ _ by omega) m₁,
      mem_words (show (s ++ [i]).length ≤ _ by omega) m₂⟩, ?_, ?_, ?_⟩
    · exact fun i₁ h₁ i₂ h₂ e => hF i₂ h₂ i₁ h₁ e.symm
    · change H < w₁.length + (s ++ [i]).length
      omega
    · change w₁.length + (s ++ [i]).length ≤ _
      omega
  · have r₁ := reveal_full (P := P) hL hC hn t' w₁ p c₀ c' hc₀ e₀ hc' (by rw [e'2, es])
    have r₂ := reveal_full (P := P) hL hC hn t' s p c₀ cu hc₀ e₀ hcu ecu
    have r₃ := reveal_concat P.2 t' i s cu y hzu p c₀.1 (by rw [r₂])
      (ecu ▸ rec?_of_mem hn hcu)
    have e₁ : c₀.2.1.1 = t' := by rw [e₀]
    have e₂ : c₀.2.1.2 = p := by rw [e₀]
    unfold Hit
    simp only [e₁, e₂]
    rw [r₁, r₃]
    exact ⟨rfl, by simp, e'1.symm⟩

/-- Deferrals are paid by far children and by addresses with two paths. -/
private def Paid (H L : ℕ) (P : Exp d n × List (Rec d n)) : Prop :=
  ∃ S : Finset Vtx, P.1.defer + farM L P ≤ farG L P + S.card
    ∧ ∀ v ∈ S, Held H (L + 2 * H + 1) P v

private lemma paid_dstep {H L : ℕ} (g : ℕ → Drw d)
    (P : Exp d n × List (Rec d n)) (hLk : Linked P) (hC : LowerCut.Closed P.2)
    (hn : (P.2.map fun q => q.2.1).Nodup) (ha : P.1.acc = P.2.map fun q => (q.1, q.2.1))
    (hI : Inv P)
    (hW : ∀ y v w', fstP P y = some v → (y, w') ∈ P.1.acc → distg v w' ≤ (2 * H : ℕ))
    (h : Paid H L P) : Paid H L (dstep g H P) := by
  classical
  obtain ⟨S, hS, hheld⟩ := h
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · have e := dstep_end (g := g) (H := H) hq hf
      have hG := farG_dstep_le (L := L) (g := g) (H := H) hI (by rw [e])
      refine ⟨S, ?_, fun v hv => ?_⟩
      · have h1 : (dstep g H P).1.defer = P.1.defer := by rw [e]
        have h2 : farM L (dstep g H P) = 0 := by rw [e]; rfl
        omega
      · obtain ⟨h1, h2, h3, _⟩ := hheld v hv
        rw [e]
        exact ⟨h1, h2, h3, fun h => by simp at h⟩
    · by_cases hb : P.1.bdry = []
      · rw [dstep_stuck hq hf hb]
        exact ⟨S, hS, hheld⟩
      · have e := dstep_new (g := g) (H := H) hq hf hb
        have hG := farG_dstep_le (L := L) (g := g) (H := H) hI (by rw [e])
        refine ⟨S, ?_, fun v hv => ?_⟩
        · have h1 : (dstep g H P).1.defer = P.1.defer := by rw [e]
          have h2 : farM L (dstep g H P) = 0 := by
            have hfo : (dstep g H P).1.forest = true := by rw [e]
            have hqu : (dstep g H P).1.queue = roots P.1.trees P.1.bdry.dedup := by rw [e]
            rw [farM, ite_eq_left hfo, hqu, farQ, List.countP_eq_zero]
            intro q hm
            obtain ⟨i, _, e', _⟩ := mem_roots hm
            simp [e']
          omega
        · obtain ⟨h1, h2, h3, _⟩ := hheld v hv
          rw [e]
          refine ⟨h1, h2, h3, fun _ q hm eq => ?_⟩
          change q ∈ roots P.1.trees P.1.bdry.dedup at hm
          obtain ⟨i, _, e', _⟩ := mem_roots hm
          rw [← eq, e'] at h1
          exact h1 rfl
  · have hhead : (y, w) ∈ P.1.queue := hq ▸ List.mem_cons_self
    have hrest : ∀ q ∈ rest, q ∈ P.1.queue := fun q h => hq ▸ List.mem_cons_of_mem _ h
    by_cases hf : P.1.forest = true
    swap
    · obtain ⟨conf, cnt, queue, more, e, _⟩ := dstep_def (g := g) (H := H) hq hf
      have hG := farG_dstep_le (L := L) (g := g) (H := H) hI (by rw [e])
      refine ⟨S, ?_, fun v hv => ?_⟩
      · have h1 : (dstep g H P).1.defer = P.1.defer := by rw [e]
        have h2 : farM L (dstep g H P) = 0 := by rw [e]; exact ite_eq_right hf
        omega
      · obtain ⟨h1, h2, h3, _⟩ := hheld v hv
        rw [e]
        exact ⟨h1, h2, h3, fun h => absurd h hf⟩
    have hrp : ∀ q ∈ rest, ∃ v, fstP P q.1 = some v := fun q h => pending hf (hrest q h)
    have hQ : farQ L P rest ≤ farM L P := by
      rw [farM, ite_eq_left hf, hq, farQ, farQ]
      exact List.Sublist.countP_le (List.sublist_cons_self _ _)
    have hnd := hI.qnd hf
    rw [hq, List.map_cons, List.nodup_cons] at hnd
    by_cases hacc : P.1.accepts H y w
    · have e := dstep_acc (g := g) (H := H) hq hf hacc
      set o := dout g P.1 y with ho
      set T := LowerCut.targets y o with hT
      have hfo : (dstep g H P).1.forest = true := by rw [e]; exact hf
      have hqu : (dstep g H P).1.queue = rest ++ kids w T := by rw [e]
      have h2nd : (dstep g H P).2 = P.2 ++ [(y, w, o)] := by rw [e]
      have hkp : ∀ q ∈ kids w T, q.2.2 ≠ [] ∧ (q.2.1, q.2.2.dropLast) = w := by
        intro q hm
        obtain ⟨i, _, e'⟩ := mem_kids hm
        simp [e']
      have hkids : farQ L (dstep g H P) (kids w T)
          = T.countP fun z => decide (Far L (dstep g H P) w z) := by
        conv_rhs => rw [← fst_kids w T, List.countP_map]
        unfold farQ
        refine List.countP_congr fun q hm => ?_
        obtain ⟨h1, h2⟩ := hkp q hm
        simp only [Function.comp_apply, decide_eq_true_eq, h2, ne_eq, h1, not_false_eq_true,
          true_and]
      have hM : farM L (dstep g H P)
          = farQ L P rest + T.countP fun z => decide (Far L (dstep g H P) w z) := by
        rw [farM, ite_eq_left hfo, hqu, ← hkids, ← farQ_dstep (g := g) (H := H) (L := L) hrp]
        unfold farQ
        rw [List.countP_append]
      have hGe : farG L (dstep g H P)
          = farG L P + T.countP fun z => decide (Far L (dstep g H P) w z) := by
        unfold farG
        rw [h2nd, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        congr 2
        refine List.map_congr_left fun c hc => List.countP_congr fun z hz => ?_
        simp only [decide_eq_true_eq, far_dstep (hI.tg c hc z hz)]
      refine ⟨S, ?_, fun v hv => ?_⟩
      · have h1 : (dstep g H P).1.defer = P.1.defer := by rw [e]
        omega
      · have h0 := hheld v hv
        refine held_mono (y, w, o) rfl h2nd h0 fun _ q hm eq => ?_
        rw [hqu] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact h0.2.2.2 hf q (hrest q hm) eq
        · obtain ⟨i, _, e'⟩ := mem_kids hm
          obtain ⟨_, ⟨c, hc, ec⟩, _⟩ := h0
          rw [← eq, e'] at ec
          exact hI.qrec hf _ hhead c hc (by simpa using ec)
    · have e := dstep_rej (g := g) (H := H) hq hf hacc
      have hG := farG_dstep_le (L := L) (g := g) (H := H) hI (by rw [e])
      have h1 : (dstep g H P).1.defer = P.1.defer + 1 := by rw [e]
      have hfo : (dstep g H P).1.forest = true := by rw [e]; exact hf
      have hqu : (dstep g H P).1.queue = rest := by rw [e]
      have h2nd : (dstep g H P).2 = P.2 := by rw [e]
      have hM : farM L (dstep g H P) = farQ L P rest := by
        rw [farM, ite_eq_left hfo, hqu, farQ_dstep (g := g) (H := H) (L := L) hrp]
      have hsame : ∀ v ∈ S, Held H (L + 2 * H + 1) (dstep g H P) v := by
        intro v hv
        obtain ⟨g1, g2, g3, g4⟩ := hheld v hv
        refine ⟨g1, h2nd ▸ g2, h2nd ▸ g3, fun _ q hm => g4 hf q (hrest q ?_)⟩
        rwa [hqu] at hm
      by_cases hmk : w.2 ≠ [] ∧ Far L P (w.1, w.2.dropLast) y
      · have : farM L P = farQ L P rest + 1 := by
          rw [farM, ite_eq_left hf, hq, farQ, farQ,
            List.countP_cons_of_pos (by simp only [decide_eq_true_eq]; exact hmk)]
        exact ⟨S, by omega, hsame⟩
      · obtain ⟨t, b⟩ := w
        obtain ⟨cu, hcu, ecu, hb, hit⟩ := held_new hLk hC hn ha hI hf hq hacc hmk (hW y)
        have hnew : (t, b) ∉ S := fun h => (hheld _ h).2.2.2 hf _ hhead rfl
        refine ⟨insert (t, b) S, ?_, fun v hv => ?_⟩
        · rw [Finset.card_insert_of_notMem hnew]
          omega
        rcases Finset.mem_insert.1 hv with rfl | hv
        · refine ⟨hb, ⟨cu, h2nd ▸ hcu, ecu⟩, h2nd ▸ hit, fun _ q hm eq => ?_⟩
          rw [hqu] at hm
          exact hnd.1 (List.mem_map.2 ⟨q, hm, eq⟩)
        · exact hsame v hv

/-! ## The mean number of far children -/

/-- The directions in which a jump from `y` leads to a far vertex, as a mean number of the two
jumps of a toppling. -/
private noncomputable def fdir (L : ℕ) (P : Exp d n × List (Rec d n)) (w : Vtx) (y : Torus d n) :
    ℝ≥0∞ := by
  classical
  exact 2 * ((Finset.univ.filter fun e : Fin d × Bool => Far L P w (tstep y e)).card : ℝ≥0∞)
    / (2 * d)

private noncomputable def farK (L : ℕ) (P : Exp d n × List (Rec d n)) : ℝ≥0∞ :=
  (P.2.map fun c => fdir L P c.2.1 c.1).sum

open scoped Classical in
private noncomputable def farB (H L : ℕ) (P : Exp d n × List (Rec d n)) : ℝ≥0∞ :=
  match P.1.queue with
  | (y, w) :: _ => if P.1.forest = true ∧ P.1.accepts H y w then fdir L P w y else 0
  | [] => 0

private lemma count_targets {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (E : Exp d n) (y : Torus d n) (F : Torus d n → Prop)
    [DecidablePred F] :
    ∫⁻ D, ((LowerCut.targets y (dout (fun _ => D) E y)).countP fun z => decide (F z) : ℝ≥0∞)
        ∂drwOne d lam r p
      ≤ 2 * ((Finset.univ.filter fun e : Fin d × Bool => F (tstep y e)).card : ℝ≥0∞)
        / (2 * d) := by
  classical
  set A := (Finset.univ.filter fun e : Fin d × Bool => F (tstep y e)).card with hA
  set ind : Fin d × Bool → ℕ := fun e => if F (tstep y e) then 1 else 0 with hind
  refine lintegral_drwOne_le hd hlam hr _ _ fun b b' ρ => ?_
  have hle : ∀ e : Fin 2 → Fin d × Bool,
      (LowerCut.targets y (dout (fun _ => (b, b', fun s => (e s, ρ s))) E y)).countP
        (fun z => decide (F z)) ≤ ind (e 0) + ind (e 1) := by
    intro e
    have hs : (LowerCut.targets y (dout (fun _ => (b, b', fun s => (e s, ρ s))) E y)).Sublist
        ((((List.finRange 2).map fun s => (e s, ρ s)).filter fun j => j.2).map
          fun j => tstep y j.1) := by
      unfold LowerCut.targets dout
      exact (((List.take_sublist _ _).map _).filter _).map _
    refine hs.countP_le.trans ?_
    have : List.finRange 2 = [0, 1] := rfl
    rw [this]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, hind]
    cases ρ 0 <;> cases ρ 1 <;> simp [List.countP_cons]
    omega
  have hsum : ∑ e : Fin 2 → Fin d × Bool, (ind (e 0) + ind (e 1)) = 2 * (2 * d) * A := by
    have hc : Fintype.card (Fin d × Bool) = 2 * d := by simp [mul_comm]
    have h1 : ∑ x, ind x = A := by rw [hA, Finset.card_filter]
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin d × Bool)).symm,
      Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc,
      smul_eq_mul, ← Finset.mul_sum, h1]
    ring
  refine (Finset.sum_le_sum (g := fun e => ((ind (e 0) + ind (e 1) : ℕ) : ℝ≥0∞))
    fun e _ => Nat.cast_le.2 (hle e)).trans_eq ?_
  rw [← Nat.cast_sum, hsum]
  have h2d : (2 * d : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hd.ne')
  have h2t : (2 * d : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.natCast_ne_top _)
  push_cast
  rw [sq, mul_assoc (2 * d : ℝ≥0∞), ENNReal.mul_div_cancel h2d h2t]
  ring

private lemma farG_step_le {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {H L : ℕ} (hL1 : 1 ≤ L) (P : Exp d n × List (Rec d n))
    (hI : Inv P) :
    ∫⁻ D, (farG L (dstep (fun _ => D) H P) : ℝ≥0∞) ∂drwOne d lam r p
      ≤ farG L P + farB H L P := by
  classical
  have := isProb_drwOne p hd hlam hr
  have hsame : (∀ D : Drw d, (dstep (fun _ => D) H P).2 = P.2) →
      ∫⁻ D, (farG L (dstep (fun _ => D) H P) : ℝ≥0∞) ∂drwOne d lam r p
        ≤ farG L P + farB H L P := by
    intro h
    have : ∀ D, farG L (dstep (fun _ => D) H P) = farG L P := by
      intro D
      unfold farG
      rw [h D]
      congr 1
      refine List.map_congr_left fun c hc => List.countP_congr fun z hz => ?_
      simp only [decide_eq_true_eq, far_dstep (hI.tg c hc z hz)]
    simp only [this, lintegral_const, measure_univ, mul_one]
    exact le_self_add
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · refine hsame fun D => ?_
    by_cases hf : P.1.forest = true
    · rw [dstep_end hq hf]
    · by_cases hb : P.1.bdry = []
      · rw [dstep_stuck hq hf hb]
      · rw [dstep_new hq hf hb]
  by_cases hf : P.1.forest = true
  swap
  · refine hsame fun D => ?_
    obtain ⟨conf, cnt, queue, more, e, _⟩ := dstep_def (g := fun _ => D) (H := H) hq hf
    rw [e]
  by_cases hacc : P.1.accepts H y w
  swap
  · refine hsame fun D => ?_
    rw [dstep_rej hq hf hacc]
  have hle : ∀ D : Drw d, (farG L (dstep (fun _ => D) H P) : ℝ≥0∞) ≤ farG L P
      + ((LowerCut.targets y (dout (fun _ => D) P.1 y)).countP
          fun z => decide (Far L P w z) : ℝ≥0∞) := by
    intro D
    have e := dstep_acc (g := fun _ => D) (H := H) hq hf hacc
    have h2nd : (dstep (fun _ => D) H P).2 = P.2 ++ [(y, w, dout (fun _ => D) P.1 y)] := by
      rw [e]
    rw [← Nat.cast_add, Nat.cast_le]
    unfold farG
    rw [h2nd, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine add_le_add (le_of_eq ?_) (List.countP_mono_left fun z _ hz => ?_)
    · congr 1
      refine List.map_congr_left fun c hc => List.countP_congr fun z hz => ?_
      simp only [decide_eq_true_eq, far_dstep (hI.tg c hc z hz)]
    · rw [decide_eq_true_eq] at hz ⊢
      obtain ⟨v, hv, hl⟩ := hz
      cases hP : fstP P z with
      | some u =>
        exact ⟨u, hP, by rwa [Option.some.inj ((fst_dstep _ H P z u hP).symm.trans hv)]⟩
      | none =>
        exfalso
        have hP' := hP
        unfold fstP fstL at hP' hv
        rw [ite_eq_left hf, hq, Option.map_eq_none_iff] at hP'
        have hfo : (dstep (fun _ => D) H P).1.forest = true := by rw [e]; exact hf
        have hqu : (dstep (fun _ => D) H P).1.queue
            = rest ++ kids w (LowerCut.targets y (dout (fun _ => D) P.1 y)) := by rw [e]
        have hac : (dstep (fun _ => D) H P).1.acc = P.1.acc ++ [(y, w)] := by rw [e]
        rw [ite_eq_left hfo, hqu, hac, List.append_assoc, List.singleton_append,
          ← List.cons_append, ← List.append_assoc, List.find?_append, hP',
          Option.none_or] at hv
        obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hv
        obtain ⟨i, _, e'⟩ := mem_kids (List.mem_of_find?_eq_some hq')
        rw [e', distg_child] at hl
        exact absurd hl (not_lt.2 (by exact_mod_cast hL1))
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine add_le_add le_rfl ((count_targets hd hlam hr P.1 y (Far L P w)).trans_eq ?_)
  unfold farB fdir
  rw [hq]
  exact (ite_eq_left (And.intro hf hacc)).symm

private lemma farK_step (g : ℕ → Drw d) (H L : ℕ) (P : Exp d n × List (Rec d n)) :
    farK L P + farB H L P ≤ farK L (dstep g H P) := by
  classical
  have hmono : ∀ w y, fdir L P w y ≤ fdir L (dstep g H P) w y := by
    intro w y
    unfold fdir
    refine ENNReal.div_le_div_right (mul_le_mul_right (Nat.cast_le.2 (Finset.card_le_card
      fun e he => ?_)) _) _
    rw [Finset.mem_filter] at he ⊢
    obtain ⟨v, hv, hl⟩ := he.2
    exact ⟨he.1, v, fst_dstep g H P _ v hv, hl⟩
  have hold : farK L P ≤ (P.2.map fun c => fdir L (dstep g H P) c.2.1 c.1).sum :=
    List.sum_le_sum fun c _ => hmono _ _
  have hsame : (dstep g H P).2 = P.2 → farB H L P = 0 → farK L P + farB H L P
      ≤ farK L (dstep g H P) := by
    intro h h0
    rw [h0, add_zero, farK.eq_1 L (dstep g H P), h]
    exact hold
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · refine hsame ?_ (by unfold farB; rw [hq])
    by_cases hf : P.1.forest = true
    · rw [dstep_end hq hf]
    · by_cases hb : P.1.bdry = []
      · rw [dstep_stuck hq hf hb]
      · rw [dstep_new hq hf hb]
  by_cases h : P.1.forest = true ∧ P.1.accepts H y w
  · have e := dstep_acc (g := g) (H := H) hq h.1 h.2
    have h2nd : (dstep g H P).2 = P.2 ++ [(y, w, dout g P.1 y)] := by rw [e]
    have hB : farB H L P = fdir L P w y := by
      unfold farB
      rw [hq]
      exact ite_eq_left h
    rw [hB, farK.eq_1 L (dstep g H P), h2nd, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    exact add_le_add hold (hmono _ _)
  · refine hsame ?_ (by unfold farB; rw [hq]; exact ite_eq_right h)
    by_cases hf : P.1.forest = true
    · rw [dstep_rej hq hf fun ha => h ⟨hf, ha⟩]
    · obtain ⟨conf, cnt, queue, more, e, _⟩ := dstep_def (g := g) (H := H) hq hf
      rw [e]

/-- The mean number of far children is at most the mean of the far directions of the records. -/
private lemma farG_mean {lam r p : ℝ} (hR : RecordStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) {H L : ℕ} (hH : 1 ≤ H) (hL1 : 1 ≤ L)
    (N : ℕ) : ∫⁻ g, (farG L (stateN α H N g) : ℝ≥0∞) ∂drwLaw d lam r p
      ≤ ∫⁻ g, farK L (stateN α H N g) ∂drwLaw d lam r p := by
  set μ := drwLaw d lam r p with hμ
  have hG : ∀ N, Measurable fun g => (farG L (stateN α H N g) : ℝ≥0∞) := fun N =>
    measurable_stateN α H N fun P => (farG L P : ℝ≥0∞)
  have hB : ∀ N, Measurable fun g => farB H L (stateN α H N g) := fun N =>
    measurable_stateN α H N fun P => farB H L P
  have hsum : ∀ N, ∫⁻ g, (farG L (stateN α H N g) : ℝ≥0∞) ∂μ
      ≤ ∫⁻ g, ∑ M ∈ Finset.range N, farB H L (stateN α H M g) ∂μ := by
    intro N
    induction N with
    | zero => simp [stateN, dstart, farG]
    | succ N ih =>
      have e : ∫⁻ g, (farG L (stateN α H (N + 1) g) : ℝ≥0∞) ∂μ
          = ∫⁻ g, ∫⁻ D, (farG L (dstep (fun _ => D) H (stateN α H N g)) : ℝ≥0∞)
              ∂drwOne d lam r p ∂μ :=
        lintegral_dstep lam r p hd hlam hr α H N fun P => (farG L P : ℝ≥0∞)
      rw [e]
      simp only [Finset.sum_range_succ]
      rw [lintegral_add_right _ (hB N)]
      refine (lintegral_mono fun g => farG_step_le hd hlam hr hL1 _
        (inv_stateN hR α H hH g N)).trans ?_
      rw [lintegral_add_left (hG N)]
      exact add_le_add ih le_rfl
  refine (hsum N).trans (lintegral_mono fun g => ?_)
  change ∑ M ∈ Finset.range N, farB H L (stateN α H M g) ≤ farK L (stateN α H N g)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, stateN_succ α H N g]
    exact (add_le_add ih le_rfl).trans (farK_step g H L _)

/-! ## The mean number of addresses with two paths -/

/-- Some record at `v` has the two paths `s`. -/
private def HasHit (P : Exp d n × List (Rec d n)) (v : Vtx) (s : List ℕ × List ℕ) : Prop :=
  ∃ c ∈ P.2, c.2.1 = v ∧ Hit P.2 c s

open scoped Classical in
private noncomputable def hits (H R : ℕ) (P : Exp d n × List (Rec d n)) : ℝ≥0∞ :=
  ∑' v : Vtx, ∑ s ∈ pairs H R, if HasHit P v s then 1 else 0

private lemma card_le_hits {H R : ℕ} {P : Exp d n × List (Rec d n)} {S : Finset Vtx}
    (h : ∀ v ∈ S, Held H R P v) : (S.card : ℝ≥0∞) ≤ hits H R P := by
  classical
  have h' : ∀ v ∈ S, ∃ q : Vtx × (List ℕ × List ℕ), q.2 ∈ pairs H R
      ∧ (∃ c ∈ P.2, c.2.1 = q.1 ∧ Hit P.2 c q.2) ∧ v = (q.1.1, q.1.2 ++ q.2.2) := by
    intro v hv
    obtain ⟨_, _, ⟨c, hc, s, hs, e1, e2, hit⟩, _⟩ := h v hv
    exact ⟨(c.2.1, s), hs, ⟨c, hc, rfl, hit⟩, Prod.ext e1.symm e2⟩
  choose! f hf1 hf2 hf3 using h'
  have hinj : Set.InjOn f S := fun a ha b hb e => by
    rw [hf3 a ha, hf3 b hb, e]
  set T := S.image f with hTdef
  have hT : ∀ q ∈ T, q.2 ∈ pairs H R ∧ ∃ c ∈ P.2, c.2.1 = q.1 ∧ Hit P.2 c q.2 := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hf1 v hv, hf2 v hv⟩
  set F : Vtx × (List ℕ × List ℕ) → ℝ≥0∞ := fun q =>
    if q.2 ∈ pairs H R then (if HasHit P q.1 q.2 then 1 else 0) else 0
    with hF
  have e : hits H R P = ∑' q, F q := by
    rw [ENNReal.tsum_prod', hits]
    refine tsum_congr fun v => ?_
    rw [tsum_eq_sum (s := pairs H R) fun s hs => by simp only [hF, ite_eq_right hs]]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [hF, ite_eq_left hs]
  rw [e, ← Finset.card_image_of_injOn hinj, ← hTdef]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum T)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨h1, h2⟩ := hT q hq
  have h3 : HasHit P q.1 q.2 := h2
  simp only [hF, ite_eq_left h1, ite_eq_left h3, Nat.cast_one]

private lemma hits_mean (hR : RecordStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) {H : ℕ} (hH : 1 ≤ H) (R N : ℕ)
    (h₀ A : ℝ≥0∞)
    (hwalk : ∀ s ∈ pairs H R, ENNReal.ofReal
      (hT ({0} : Finset (Torus d n)) (s.1.length + s.2.length) 0) ≤ h₀)
    (hlen : ∫⁻ g, ((stateN α H N g).1.acc.length : ℝ≥0∞) ∂drwLaw d lam r p ≤ A) :
    ∫⁻ g, hits H R (stateN α H N g) ∂drwLaw d lam r p ≤ (pairs H R).card * h₀ * A := by
  classical
  set ν := drwLaw d lam r p with hν
  have hm : ∀ (v : Vtx) (s : List ℕ × List ℕ),
      MeasurableSet {g : ℕ → Drw d | HasHit (stateN α H N g) v s} := fun v s =>
    measurableSet_setOfPred.2 (measurable_stateN α H N fun P => HasHit P v s)
  have hm' : ∀ v : Vtx, MeasurableSet {g : ℕ → Drw d | ∃ y, (y, v) ∈ (stateN α H N g).1.acc} :=
    fun v => measurableSet_setOfPred.2
      (measurable_stateN α H N fun P => ∃ y, (y, v) ∈ P.1.acc)
  have hone : ∀ (P : (ℕ → Drw d) → Prop), MeasurableSet {g | P g} →
      ∫⁻ g, (if P g then (1 : ℝ≥0∞) else 0) ∂ν = ν {g | P g} := by
    intro P hP
    rw [← lintegral_indicator_one hP]
    exact lintegral_congr fun g => by simp [Set.indicator_apply]
  have hmi : ∀ (P : (ℕ → Drw d) → Prop), MeasurableSet {g | P g} →
      Measurable fun g => if P g then (1 : ℝ≥0∞) else 0 := fun P hP =>
    Measurable.ite hP measurable_const measurable_const
  have hpair : ∀ (v : Vtx), ∀ s ∈ pairs H R, ν {g | HasHit (stateN α H N g) v s}
      ≤ h₀ * ν {g | ∃ y, (y, v) ∈ (stateN α H N g).1.acc} := by
    intro v s hs
    have hF : Fork s.1 s.2 := (Finset.mem_filter.1 hs).2.1
    have h := path_bound_reveal hR (p := p) hd hlam hr α H hH {0} v.1 v.2 s.1 s.2 hF N
    have e1 : {g : ℕ → Drw d | HasHit (stateN α H N g) v s}
        = {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (v.1, v.2)
          ∧ (reveal (stateN α H N g).2 v.1 v.2 s.1 c.1).1 = s.1.length
          ∧ (reveal (stateN α H N g).2 v.1 v.2 s.2 c.1).1 = s.2.length
          ∧ (reveal (stateN α H N g).2 v.1 v.2 s.2 c.1).2
              - (reveal (stateN α H N g).2 v.1 v.2 s.1 c.1).2 ∈ ({0} : Finset (Torus d n))} := by
      ext g
      refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun hc => ?_
      simp only [Hit, hc, Finset.mem_singleton, sub_eq_zero]
    have e2 : {g : ℕ → Drw d | ∃ y, (y, v) ∈ (stateN α H N g).1.acc}
        = {g | ∃ c ∈ (stateN α H N g).2, c.2.1 = (v.1, v.2)} := by
      ext g
      have hmem := (good_stateN hR α H hH g N).2
      constructor
      · rintro ⟨y, m⟩
        obtain ⟨c, hc, e⟩ := (hmem _).1 m
        exact ⟨c, hc, (Prod.mk.inj e).2⟩
      · rintro ⟨c, hc, e⟩
        exact ⟨c.1, (hmem _).2 ⟨c, hc, by rw [e]⟩⟩
    rw [e1, e2]
    exact h.trans (mul_le_mul_left (hwalk s hs) _)
  have hlen' : ∑' v : Vtx, ν {g | ∃ y, (y, v) ∈ (stateN α H N g).1.acc} ≤ A := by
    have e : ∑' v : Vtx, ν {g | ∃ y, (y, v) ∈ (stateN α H N g).1.acc}
        = ∫⁻ g, ((stateN α H N g).1.acc.length : ℝ≥0∞) ∂ν := by
      rw [← tsum_congr fun v => hone _ (hm' v),
        ← lintegral_tsum fun v => (hmi _ (hm' v)).aemeasurable]
      refine lintegral_congr fun g => ?_
      convert tsum_rec _ (good_stateN hR α H hH g N).1.1
    exact e ▸ hlen
  unfold hits
  rw [lintegral_tsum fun v =>
    (Finset.measurable_sum (pairs H R) fun s _ => hmi _ (hm v s)).aemeasurable]
  refine le_trans (ENNReal.tsum_le_tsum (g := fun v => (pairs H R).card * h₀
    * ν {g | ∃ y, (y, v) ∈ (stateN α H N g).1.acc}) fun v => ?_) ?_
  · rw [lintegral_finsetSum _ fun s _ => hmi _ (hm v s), mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
    rw [hone _ (hm v s)]
    exact hpair v s hs
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hlen' _

/-! ## Assembly -/

/-- What the exploration on the torus gives about the accepted vertices. -/
private def Bounds (H M : ℕ) (l : List (Torus d n × Vtx)) : Prop :=
  (∀ x v w, (l.find? fun q => decide (q.1 = x)).map Prod.snd = some v → (x, w) ∈ l →
      distg v w ≤ (2 * H : ℕ))
    ∧ ∀ x, (l.filter fun q => decide (q.1 = x)).length ≤ M

private lemma ae_bounds (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (α : Torus d n →₀ ℕ) {H M : ℕ} (hH : 1 ≤ H)
    (hM : ∀ᵐ κ ∂lawT d n lam r p, Bounds H M (explo α H κ).acc) :
    ∀ᵐ g ∂drwLaw d lam r p, Bounds H M (drun α H g).1.acc := by
  classical
  obtain ⟨_, hint, hstab⟩ := explo_acc_law hE hL hR hd hlam hr hp α H hH
  have h0 : ∫⁻ g, (if Bounds H M (drun α H g).1.acc then (0 : ℝ≥0∞) else 1)
      ∂drwLaw d lam r p = 0 := by
    rw [← hint fun l => if Bounds H M l then 0 else 1,
      lintegral_congr_ae (g := fun _ => 0) (hM.mono fun κ hκ => ite_eq_left hκ), lintegral_zero]
  have hm : AEMeasurable (fun g => if Bounds H M (drun α H g).1.acc then (0 : ℝ≥0∞) else 1)
      (drwLaw d lam r p) := by
    refine aemeasurable_of_tendsto_metrizable_ae Filter.atTop
      (f := fun N g => if Bounds H M (stateN α H N g).1.acc then (0 : ℝ≥0∞) else 1)
      (fun N => (measurable_stateN α H N fun P =>
        if Bounds H M P.1.acc then (0 : ℝ≥0∞) else 1).aemeasurable) (hstab.mono fun g hg => ?_)
    exact tendsto_const_nhds.congr' (hg.mono fun N hN => by simp only [hN])
  refine ((lintegral_eq_zero_iff' hm).1 h0).mono fun g hg => ?_
  by_contra hc
  simp [hc] at hg

/-- Along a run which ends with the bounds, every state has its deferrals paid. -/
private lemma paid_stateN (hR : RecordStmt) (α : Torus d n →₀ ℕ) {H L M : ℕ} (hH : 1 ≤ H)
    (g : ℕ → Drw d) (K : ℕ) (hdone : (stateN α H K g).1.done)
    (hb : Bounds H M (stateN α H K g).1.acc) (N : ℕ) : Paid H L (stateN α H N g) := by
  have hstay : ∀ N, K ≤ N → stateN α H N g = stateN α H K g := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N _ ih => rw [stateN_succ, ih, dstep_done g H _ hdone]
  have hlater : ∀ N N', N ≤ N' → (stateN α H N g).1.acc <+: (stateN α H N' g).1.acc
      ∧ ∀ x v, fstP (stateN α H N g) x = some v → fstP (stateN α H N' g) x = some v := by
    intro N N' h
    induction N', h using Nat.le_induction with
    | base => exact ⟨List.prefix_rfl, fun _ _ h => h⟩
    | succ N' _ ih =>
      rw [stateN_succ]
      exact ⟨ih.1.trans (acc_prefix_dstep _ _ _),
        fun x v h => fst_dstep _ _ _ x v (ih.2 x v h)⟩
  have hW : ∀ N y v w', fstP (stateN α H N g) y = some v → (y, w') ∈ (stateN α H N g).1.acc →
      distg v w' ≤ (2 * H : ℕ) := by
    intro N y v w' hv hw
    obtain ⟨ha, hf⟩ := hlater N (max N K) (le_max_left _ _)
    rw [hstay _ (le_max_right _ _)] at ha hf
    have h := hf y v hv
    have : fstL (stateN α H K g) = (stateN α H K g).1.acc := by
      rw [fstL]
      simp [hdone.2.1]
    rw [fstP, this] at h
    exact hb.1 y v w' h (ha.subset hw)
  induction N with
  | zero =>
    refine ⟨∅, ?_, fun v h => by simp at h⟩
    simp [stateN, dstart, Exp.start, farM]
  | succ N ih =>
    obtain ⟨hC, hn, ha⟩ := closed_of_record hR α H hH g N
    rw [stateN_succ]
    exact paid_dstep g _ (linked_stateN α H N g) hC hn ha (inv_stateN hR α H hH g N)
      (hW N) ih

private lemma farK_le {H L M K : ℕ} (hR : RecordStmt) (α : Torus d n →₀ ℕ) (hH : 1 ≤ H)
    (hd : 0 < d) (g : ℕ → Drw d) (hdone : (stateN α H K g).1.done)
    (hb : Bounds H M (stateN α H K g).1.acc) (N : ℕ) (L' : ℕ) (hL' : L + 2 * H ≤ L') :
    farK L' (stateN α H N g)
      ≤ (2 * M : ℕ) * ENNReal.ofReal (farSum 1 L (stateN α H K g).1.acc) := by
  classical
  set F := stateN α H K g with hF
  set P := stateN α H N g with hP
  have hlater : ∀ N', N ≤ N' → P.2 <+: (stateN α H N' g).2
      ∧ ∀ x v, fstP P x = some v → fstP (stateN α H N' g) x = some v := by
    intro N' h
    induction N', h using Nat.le_induction with
    | base => exact ⟨List.prefix_rfl, fun _ _ h => h⟩
    | succ N' _ ih =>
      rw [stateN_succ]
      refine ⟨ih.1.trans ?_, fun x v h => fst_dstep _ _ _ x v (ih.2 x v h)⟩
      rcases hq : (stateN α H N' g).1.queue with _ | ⟨⟨y, w⟩, rest⟩
      · by_cases hf : (stateN α H N' g).1.forest = true
        · rw [dstep_end hq hf]
        · by_cases hbd : (stateN α H N' g).1.bdry = []
          · rw [dstep_stuck hq hf hbd]
          · rw [dstep_new hq hf hbd]
      · by_cases hf : (stateN α H N' g).1.forest = true
        swap
        · obtain ⟨conf, cnt, queue, more, e, _⟩ := dstep_def (g := g) (H := H) hq hf
          rw [e]
        by_cases hacc : (stateN α H N' g).1.accepts H y w
        · rw [dstep_acc hq hf hacc]
          exact List.prefix_append _ _
        · rw [dstep_rej hq hf hacc]
  have hstay : ∀ N', K ≤ N' → stateN α H N' g = F := by
    intro N' h
    induction N', h using Nat.le_induction with
    | base => rfl
    | succ N' _ ih => rw [stateN_succ, ih, dstep_done g H _ hdone]
  obtain ⟨hsub, hfst⟩ := hlater (max N K) (le_max_left _ _)
  rw [hstay _ (le_max_right _ _)] at hsub hfst
  have hfinal : ∀ x, fstP F x = (F.1.acc.find? fun q => decide (q.1 = x)).map Prod.snd := by
    intro x
    have : fstL F = F.1.acc := by
      rw [fstL]
      simp [hdone.2.1]
    rw [fstP, this]
  obtain ⟨_, _, haF⟩ := closed_of_record hR α H hH g K
  rw [← hF] at haF
  set A : Torus d n → ℝ≥0∞ := fun x =>
    ((Finset.univ.filter fun e : Fin d × Bool => farL F.1.acc L x (tstep x e)).card : ℝ≥0∞)
    with hA
  have hone : ∀ c ∈ P.2, fdir L' P c.2.1 c.1 ≤ 2 * A c.1 / (2 * d) := by
    intro c hc
    unfold fdir
    refine ENNReal.div_le_div_right (mul_le_mul_right (Nat.cast_le.2 (Finset.card_le_card
      fun e he => ?_)) _) _
    rw [Finset.mem_filter] at he ⊢
    obtain ⟨v, hv, hl⟩ := he.2
    have hvF := hfst _ _ hv
    rw [hfinal] at hvF
    have hcF : (c.1, c.2.1) ∈ F.1.acc := by
      rw [haF]
      exact List.mem_map.2 ⟨c, hsub.subset hc, rfl⟩
    obtain ⟨u, hu⟩ := fst_some hcF
    have huc := hb.1 _ _ _ hu hcF
    have huv : (L : ℕ∞) < distg u v := by
      by_contra h
      have h1 := distg_triangle c.2.1 u v
      have h2 : distg c.2.1 u ≤ (2 * H : ℕ) := by
        have hsym : ∀ a b : Vtx, distg a b = distg b a := by
          intro a b
          by_cases hab : a.1 = b.1
          · obtain ⟨t, a⟩ := a
            obtain ⟨t', b⟩ := b
            dsimp only at hab
            subst hab
            obtain ⟨q, w₁, w₂, e1, e2, hFk, _⟩ := lcp a b
            have hFk' : Fork w₂ w₁ := fun i₁ h₁ i₂ h₂ e => hFk i₂ h₂ i₁ h₁ e.symm
            rw [e1, e2, distg_fork t hFk, distg_fork t hFk', Nat.add_comm]
          · rw [distg, distg, ite_eq_right hab, ite_eq_right (Ne.symm hab)]
        rw [hsym]
        exact huc
      have h3 := h1.trans (add_le_add h2 (not_lt.1 h))
      rw [← Nat.cast_add] at h3
      exact absurd (hl.trans_le h3) (not_lt.2 (by exact_mod_cast (by omega : 2 * H + L ≤ L')))
    refine ⟨he.1, fun hc' => ?_, u, v, hu, hvF, huv⟩
    rw [← hc'] at hvF
    obtain rfl : u = v := Option.some.inj (hu.symm.trans hvF)
    rw [distg_self] at huv
    exact not_lt_bot huv
  have hcount : ∀ x, (P.2.filter fun c => decide (c.1 = x)).length ≤ M := by
    intro x
    refine le_trans ?_ (hb.2 x)
    rw [haF, List.filter_map, List.length_map]
    exact (hsub.sublist.filter _).length_le
  have hfib : ∀ l : List (Rec d n), (l.map fun c => 2 * A c.1 / (2 * d)).sum
      = ∑ x, ((l.filter fun c => decide (c.1 = x)).length : ℝ≥0∞) * (2 * A x / (2 * d)) := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      have : ∀ x, (((c :: l).filter fun c => decide (c.1 = x)).length : ℝ≥0∞)
          = (if c.1 = x then 1 else 0)
            + ((l.filter fun c => decide (c.1 = x)).length : ℝ≥0∞) := by
        intro x
        by_cases h : c.1 = x
        · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h, List.length_cons,
            Nat.cast_add, Nat.cast_one, add_comm]
        · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, zero_add]
      simp only [List.map_cons, List.sum_cons, ih, this, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hfar : ENNReal.ofReal (farSum 1 L F.1.acc) = ∑ x, A x / (2 * d) := by
    have h2d : (0 : ℝ) < 2 * d := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have e : farSum 1 L F.1.acc = (∑ x : Torus d n, ((Finset.univ.filter
        fun e : Fin d × Bool => farL F.1.acc L x (tstep x e)).card : ℝ)) / (2 * d) := by
      unfold farSum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_one, Finset.card_filter, Nat.cast_sum, Finset.sum_div,
        ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := tstep x)
          (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ =>
        (((if farL F.1.acc L x y then 1 else 0 : ℕ)) : ℝ) / (2 * d))
        fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const, nsmul_eq_mul]
      unfold walkT
      split_ifs <;> simp
      ring
    rw [e, ENNReal.ofReal_div_of_pos h2d, ENNReal.ofReal_sum_of_nonneg
      fun _ _ => Nat.cast_nonneg _,
      show ENNReal.ofReal (2 * d) = 2 * (d : ℝ≥0∞) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]]
    simp only [ENNReal.ofReal_natCast, hA, div_eq_mul_inv, Finset.sum_mul]
  refine (List.sum_le_sum hone).trans ?_
  rw [hfib, hfar, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (mul_le_mul_left (Nat.cast_le.2 (hcount x)) _).trans_eq ?_
  push_cast
  rw [mul_div_assoc]
  ring

private lemma final_arith {d q M₁ M₂ K : ℕ} {C Q T : ℝ} (hd : 0 < d) (hC : 0 < C) (hQ : 0 ≤ Q)
    (hT : 0 ≤ T) : 2 * M₁ * Q + K * (C / (d : ℝ) ^ q) * (M₂ * T)
      ≤ (2 * M₁ + K * C * M₂ * 2 ^ q) * (1 / (2 * d)) * (2 * d * Q)
        + (2 * M₁ + K * C * M₂ * 2 ^ q) * (1 / (2 * d)) ^ q * T := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set τ : ℝ := 1 / (2 * d) with hτ
  set Cf : ℝ := 2 * M₁ + K * C * M₂ * 2 ^ q with hCf
  have hτ0 : 0 ≤ τ := by positivity
  have h2q : C / (d : ℝ) ^ q = C * 2 ^ q * τ ^ q := by
    rw [hτ, mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / (2 * d)) = 1 / d by field_simp,
      div_pow, one_pow, mul_one_div]
  have hτQ : τ * (2 * d * Q) = Q := by
    rw [hτ]
    field_simp
  have h1 : 2 * M₁ * Q ≤ Cf * Q :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hQ
  have h2 : K * (C / (d : ℝ) ^ q) * (M₂ * T) ≤ Cf * τ ^ q * T := by
    have e : (K : ℝ) * (C / (d : ℝ) ^ q) * (M₂ * T) = (K * C * M₂ * 2 ^ q) * τ ^ q * T := by
      rw [h2q]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hτ0 _)) hT
    exact le_add_of_nonneg_left (by positivity)
  rw [mul_assoc Cf τ, hτQ]
  exact add_le_add h1 h2

/-- `ord:eq:block`: the mean number of deferred tree deliveries. -/
theorem deferStmt_of (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) : DeferStmt := by
  intro lam hlam q L₀ hq p₀ hp₀
  classical
  set H := Hsize q L₀ with hHdef
  set L := Lsize q L₀ with hLdef
  have hHL : H = 2 * L + 3 := rfl
  have hH : 1 ≤ H := by omega
  have hqL : 2 * q ≤ L := by
    have h1 : 1 ≤ 2 ^ (L₀ + 1) := Nat.one_le_two_pow
    have h2 : 4 * q + 5 ≤ L := by
      rw [hLdef]
      exact Nat.le_mul_of_pos_left _ h1
    omega
  obtain ⟨M₁, hM₁⟩ := hE H
  obtain ⟨M₂, hM₂⟩ := acc_length_le hE hL hR H hH
  obtain ⟨C, hC, hTle⟩ := hT_le q
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  set L' := L + 2 * H with hL'
  set R := L' + 2 * H + 1 with hRR
  set K : ℕ := (pairs H R).card with hK
  refine ⟨2 * M₁ + K * C * M₂ * 2 ^ q, d₁, fun d hd => ?_⟩
  obtain ⟨hd0, hshift⟩ := h₁ d hd
  refine ⟨R, fun n hn z p hz hp α => ?_⟩
  intro τ r
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hshift z hz)
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  set μ := lawT d n lam r p with hμ
  set ν := drwLaw d lam r p with hν
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL1 : 1 ≤ L' := by omega
  -- the walk
  set h₀ : ℝ := C / (d : ℝ) ^ q with hh₀
  have hh₀0 : 0 ≤ h₀ := by positivity
  have hwalk : ∀ s ∈ pairs H R,
      ENNReal.ofReal (hT ({0} : Finset (Torus d n)) (s.1.length + s.2.length) 0)
        ≤ ENNReal.ofReal h₀ := by
    intro s hs
    obtain ⟨_, _, hlt, hle⟩ := Finset.mem_filter.1 hs
    refine ENNReal.ofReal_le_ofReal ((hTle d n _ hd0 (by omega) (by omega) _ 0).trans_eq ?_)
    rw [Finset.card_singleton, Nat.cast_one, one_mul]
  -- the accepted vertices
  obtain ⟨_, hint, hstab⟩ := explo_acc_law hE hL hR hd0 hlam hr hp' α H hH
  have hbounds : ∀ᵐ κ ∂μ, Bounds H M₁ (explo α H κ).acc := by
    refine (hM₁ d n lam r p hd0 hlam hr hp' α).mono fun κ hκ => ⟨fun x v w h h' => ?_, hκ.2.2.2⟩
    exact hκ.2.2.1 x v w h h'
  have hbg := ae_bounds hE hL hR hd0 hlam hr hp' α hH hbounds
  obtain ⟨obs, hfib, hfin, hae⟩ := hL hE H d n lam r p hd0 hlam hr hp' α
  have hrun : ∀ᵐ g ∂ν, ∃ K, (stateN α H K g).1.done ∧ drun α H g = stateN α H K g
      ∧ Bounds H M₁ (stateN α H K g).1.acc ∧ ∀ᶠ N in Filter.atTop, stateN α H N g = drun α H g := by
    filter_upwards [hfin, hbg, hstab] with g hg hb hs
    have e : drun α H g = stateN α H (Nat.find hg) g := dite_eq_left hg
    exact ⟨_, Nat.find_spec hg, e, e ▸ hb, hs⟩
  -- the deferrals of the driven exploration
  have htransfer : ∫⁻ κ, ((explo α H κ).defer : ℝ≥0∞) ∂μ
      = ∫⁻ g, ((drun α H g).1.defer : ℝ≥0∞) ∂ν := by
    let _ : MeasurableSpace (List (Rec d n) × ℕ) := ⊤
    have mX : Measurable obs := measurable_to_countable' fun c => (hfib c).1
    have mY : Measurable (obsD α H) := measurable_to_countable' fun c => (hfib c).2.1
    have hmap : μ.map obs = ν.map (obsD α H) := by
      refine Measure.ext_of_singleton fun c => ?_
      rw [Measure.map_apply mX (measurableSet_singleton c),
        Measure.map_apply mY (measurableSet_singleton c)]
      exact (hfib c).2.2
    have hG : Measurable fun c : List (Rec d n) × ℕ => (c.2 : ℝ≥0∞) := Measurable.of_discrete
    rw [lintegral_congr_ae (g := fun κ => ((obs κ).2 : ℝ≥0∞))
      (hae.mono fun κ hκ => by simp only [hκ.2]), ← lintegral_map hG mX, hmap,
      lintegral_map hG mY]
    rfl
  set T := Tsum lam r p α with hTs
  have hT0 : 0 ≤ T := Tsum_nonneg lam r p α
  set Fm : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (farSum 1 L (drun α H g).1.acc) ∂ν with hFm
  set B : ℝ≥0∞ := (2 * M₁ : ℕ) * Fm + K * ENNReal.ofReal h₀ * ENNReal.ofReal (M₂ * T) with hB
  have hN : ∀ N, ∫⁻ g, ((stateN α H N g).1.defer : ℝ≥0∞) ∂ν ≤ B := by
    intro N
    have hpt : ∀ᵐ g ∂ν, ((stateN α H N g).1.defer : ℝ≥0∞)
        ≤ farG L' (stateN α H N g) + hits H R (stateN α H N g) := by
      filter_upwards [hrun] with g hg
      obtain ⟨k, hdone, _, hb, _⟩ := hg
      obtain ⟨S, hS, hheld⟩ := paid_stateN hR α hH g k hdone hb N
      refine le_trans ?_ (add_le_add le_rfl (card_le_hits hheld))
      exact_mod_cast (Nat.le_add_right _ _).trans hS
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (measurable_stateN α H N fun P => (farG L' P : ℝ≥0∞))]
    refine add_le_add ?_ ?_
    · refine (farG_mean hR hd0 hlam hr α hH hL1 N).trans ?_
      rw [hFm, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_mono_ae ?_
      filter_upwards [hrun] with g hg
      obtain ⟨k, hdone, e, hb, _⟩ := hg
      rw [e]
      exact farK_le hR α hH hd0 g hdone hb N L' le_rfl
    · exact hits_mean hR hd0 hlam hr α hH R N _ _ hwalk
        ((drive_len_le hE hL hR hd0 hlam hr hp' α H hH N).trans (hM₂ d n lam r p hd0 hlam hr hp' α))
  have hdefer : ∫⁻ κ, ((explo α H κ).defer : ℝ≥0∞) ∂μ ≤ B := by
    rw [htransfer]
    have hlim : ∀ᵐ g ∂ν, ((drun α H g).1.defer : ℝ≥0∞)
        = Filter.liminf (fun N => ((stateN α H N g).1.defer : ℝ≥0∞)) Filter.atTop := by
      refine hstab.mono fun g hg => ?_
      have he : (fun N => ((stateN α H N g).1.defer : ℝ≥0∞))
          =ᶠ[Filter.atTop] fun _ => ((drun α H g).1.defer : ℝ≥0∞) :=
        hg.mono fun N hN => by
          change ((stateN α H N g).1.defer : ℝ≥0∞) = _
          rw [hN]
      rw [Filter.liminf_congr he, Filter.liminf_const]
    rw [lintegral_congr_ae hlim]
    refine (lintegral_liminf_le fun N =>
      measurable_stateN α H N fun P => (P.1.defer : ℝ≥0∞)).trans ?_
    exact Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hN)
  -- the far pairs
  have hFQ : Fm = ENNReal.ofReal (Qfar lam r p α H 1 L) := by
    have hfi := integrable_farSum hE hL hR hd0 hlam hr hp' α H hH 1 L
    rw [Qfar_eq, ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall fun κ => farSum_nonneg _ _ _)]
    exact (hint fun l => ENNReal.ofReal (farSum 1 L l)).symm
  have hQ0 : 0 ≤ Qfar lam r p α H 1 L := by
    rw [Qfar_eq]
    exact integral_nonneg fun κ => farSum_nonneg _ _ _
  change ∫⁻ κ, ((explo α H κ).defer : ℝ≥0∞) ∂μ ≤ _
  refine hdefer.trans ?_
  have hBr : B = ENNReal.ofReal (2 * M₁ * Qfar lam r p α H 1 L + K * h₀ * (M₂ * T)) := by
    rw [hB, hFQ, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * M₁ by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ K * h₀ by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast,
      show (2 : ℝ) * M₁ = ((2 * M₁ : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [hBr]
  exact ENNReal.ofReal_le_ofReal (final_arith hd0 hC hQ0 hT0)

theorem DeferStmt_holds : DeferStmt :=
  deferStmt_of ExploStmt_holds LazyStmt_holds RecordStmt_holds

#print axioms DeferStmt_holds

end ArwHighDim.Seeded.Lower
