/-
The disk lemma, `pair_side` and `pair_noncross`: a path from an interior site of the arc to an interior site of
the arc leaves and returns on the same side, and two such paths on one side do not have interlaced ends.

The path and the piece of the arc between its ends form a simple circuit (`J2Side.faces`).  This gives the
side; and along a second path, which does not cross the circuit, the winding number of the faces next to the
path does not change.
-/
import FinalRotors.J2Side
import FinalRotors.J20

namespace FinalRotors.J2S

open FinalRotors FinalRotors.J2Side AlignedRotor AlignedRotor.Circuit

/-! ### Directions -/

/-- The place of a direction in the expanded list of its site. -/
private def rank (s : Bool) (α k : Fin 4) : ℕ := if s then (α + 1 - k).val else (k - (α + 3)).val

private lemma sector_pairwise : ∀ (s : Bool) (α β : Fin 4),
    (sectorDirs s α β).Pairwise (fun k k' => rank s α k < rank s α k') := by
  unfold rank; decide

private lemma sector_ne : ∀ (s : Bool) (α β k : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β → k ≠ β := by
  decide

private lemma sector_in : ∀ (s : Bool) (α β k : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β →
    ((α + 2 - k).val < (β - k).val ↔ s = true) := by
  decide

private lemma sector_out : ∀ (s : Bool) (α β k : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β →
    ((β - (α + 2)).val < (k - (α + 2)).val ↔ s = true) := by
  decide

private lemma value_first : ∀ (s : Bool) (α β k k' : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β →
    k' ∈ sectorDirs s α β → rank s α k < rank s α k' → ((k' - k).val < (β - k).val ↔ s = false) := by
  unfold rank; decide

private lemma value_mid : ∀ (s : Bool) (α β k : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β →
    ((k - (α + 2)).val < (β - (α + 2)).val ↔ s = false) := by
  decide

private lemma value_last : ∀ (s : Bool) (α β k k' : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β →
    k' ∈ sectorDirs s α β → rank s α k < rank s α k' → ((k - (α + 2)).val < (k' - (α + 2)).val ↔ s = false) := by
  unfold rank; decide

private lemma value_after : ∀ (s : Bool) (α β k k' : Fin 4), β ≠ α + 2 → k ∈ sectorDirs s α β →
    k' ∈ sectorDirs s α β → rank s α k < rank s α k' → ((k' - (α + 2)).val < (k - (α + 2)).val ↔ s = true) := by
  unfold rank; decide

private lemma turns : ∀ x y : Fin 4, y ≠ x → y ≠ x + 2 → y = x + 1 ∨ y = x + 3 := by decide

private lemma across : ∀ x r o : Fin 4, (r = x + 1 ∧ o = x + 3) ∨ (r = x + 3 ∧ o = x + 1) →
    (({x, x + 2} : Finset (Fin 4)) = {0, 2} ∧ ({r, o} : Finset (Fin 4)) = {1, 3}) ∨
      (({r, o} : Finset (Fin 4)) = {0, 2} ∧ ({x, x + 2} : Finset (Fin 4)) = {1, 3}) := by
  decide

/-- The side on which a crossing path leaves is the side on which it returns, and it fixes the values. -/
private lemma side_values {X : DiskData} (hX : X.Good) {π : Walk} {j1 j2 : ℕ} {W : Z2 → Fin 4 → ℤ} {L R : ℤ}
    (h : Cross X π j1 j2) (F : Faces X π j1 j2 W L R) {s1 s2 : Bool}
    (k1 : π.e 0 ∈ sectorDirs s1 (X.d (j1 - 1)) (X.d j1))
    (k2 : π.e (π.len - 1) + 2 ∈ sectorDirs s2 (X.d (j2 - 1)) (X.d j2)) :
    s1 = s2 ∧ (s1 = true → L = 0 ∧ R = 1) ∧ (s1 = false → L = 1 ∧ R = 0) := by
  have hj1 := h.hj1
  have hj12 := h.hj12
  have hj2 := h.hj2
  have r1 := arc_no_reversal hX hj1 (by omega : j1 < X.n)
  have r2 := arc_no_reversal hX (by omega : 0 < j2) hj2
  -- the side at the start
  have a : (if (X.d (j1 - 1) + 2 - π.e 0).val < (X.d j1 - π.e 0).val then L else R) = 0 := by
    rw [← F.start]
    have c := hX.next (j1 - 1) (by omega)
    rw [show j1 - 1 + 1 = j1 by omega] at c
    rw [c, F.back]
    exact F.outer _ (by omega) (Or.inl (by omega)) _
  have b : (if (X.d j2 - (X.d (j2 - 1) + 2)).val
      < (π.e (π.len - 1) + 2 - (X.d (j2 - 1) + 2)).val then L else R) = 0 := by
    rw [← F.stop, ← F.turn]
    rw [← hX.next j2 hj2]
    exact F.outer _ (by omega) (Or.inr (by omega)) _
  have e1 := sector_in s1 _ _ _ r1 k1
  have e2 := sector_out s2 _ _ _ r2 k2
  have key : ∀ (s : Bool) (P : Prop) [Decidable P], (P ↔ s = true) → (if P then L else R) = 0 →
      (s = true → L = 0 ∧ R = 1) ∧ (s = false → L = 1 ∧ R = 0) := by
    intro s P _ hP h0
    have hs := F.sides
    cases s
    · rw [if_neg (fun c => Bool.false_ne_true (hP.1 c))] at h0
      exact ⟨fun c => absurd c Bool.false_ne_true, fun _ => by omega⟩
    · rw [if_pos (hP.2 rfl)] at h0
      exact ⟨fun _ => by omega, fun c => absurd c.symm Bool.false_ne_true⟩
  have x1 := key s1 _ e1 a
  have x2 := key s2 _ e2 b
  refine ⟨?_, x1⟩
  have hs := F.sides
  cases s1 <;> cases s2
  · rfl
  · have := (x1.2 rfl).1; have := (x2.1 rfl).1; omega
  · have := (x1.1 rfl).1; have := (x2.2 rfl).1; omega
  · rfl

/-! ### A path from the arc to the arc, read from its end with the smaller index -/

private def rev (γ : Walk) : Walk := ⟨γ.len, fun i => γ.w (γ.len - i), fun i => γ.e (γ.len - 1 - i) + 2⟩

/-- `γ` runs from `c j` in direction `k` and returns to `c j'` from direction `k'`. -/
private def Ends (X : DiskData) (γ : Walk) (j : ℕ) (k : Fin 4) (j' : ℕ) (k' : Fin 4) : Prop :=
  γ.w 0 = X.c j ∧ γ.e 0 = k ∧ γ.w γ.len = X.c j' ∧ γ.e (γ.len - 1) = k' + 2

private lemma ne_ends {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {ν : PairRule X H t} {γ : Walk} (hγ : Trace ν γ)
    {j j' : ℕ} {k k' : Fin 4} (h : Ends X γ j k j' k') : j ≠ j' := by
  intro e
  have a : γ.w 0 = γ.w γ.len := by rw [h.1, h.2.2.1, e]
  have := hγ.simple (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 le_rfl) a
  have := hγ.pos
  omega

private lemma cross_of_trace {X : DiskData} (hX : X.Good) {H : Z2 → ℤ} {t : ℤ} {ν : PairRule X H t} {γ : Walk}
    (hγ : Trace ν γ) {j1 j2 : ℕ} {k1 k2 : Fin 4} {s1 : Bool} (hj1 : 0 < j1) (hj12 : j1 < j2) (hj2 : j2 < X.n)
    (hk : k1 ∈ sectorDirs s1 (X.d (j1 - 1)) (X.d j1))
    (h : Ends X γ j1 k1 j2 k2 ∨ Ends X γ j2 k2 j1 k1) :
    ∃ π : Walk, Cross X π j1 j2 ∧ π.e 0 = k1 ∧ π.e (π.len - 1) + 2 = k2 ∧
      ∀ i < π.len, ∃ i' < γ.len, edgeOf (π.w i) (π.e i) = edgeOf (γ.w i') (γ.e i') := by
  have hpos := hγ.pos
  have ne : k1 ≠ X.d j1 := sector_ne _ _ _ _ (arc_no_reversal hX hj1 (by omega)) hk
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · refine ⟨γ, ⟨hj1, hj12, hj2, hpos, a, c, fun i hi => (hγ.step i hi).1, hγ.simple,
      fun i h0 hi => ⟨(hγ.through i h0 hi).1, (hγ.through i h0 hi).2.1⟩, b ▸ ne⟩, b, ?_,
      fun i hi => ⟨i, hi, rfl⟩⟩
    rw [d, fin4_add_two_two]
  · have e0 : (rev γ).e 0 = k1 := by
      show γ.e (γ.len - 1 - 0) + 2 = k1
      rw [Nat.sub_zero, d, fin4_add_two_two]
    have back : ∀ i < γ.len, γ.w (γ.len - i) = γ.w (γ.len - 1 - i) + AlignedRotor.step (γ.e (γ.len - 1 - i)) := by
      intro i hi
      rw [← (hγ.step _ (by omega : γ.len - 1 - i < γ.len)).1]
      congr 1; omega
    refine ⟨rev γ, ⟨hj1, hj12, hj2, hpos, ?_, ?_, ?_, ?_, ?_, e0 ▸ ne⟩, e0, ?_, ?_⟩
    · show γ.w (γ.len - 0) = _
      rw [Nat.sub_zero, c]
    · show γ.w (γ.len - γ.len) = _
      rw [Nat.sub_self, a]
    · intro i hi
      change i < γ.len at hi
      show γ.w (γ.len - (i + 1)) = γ.w (γ.len - i) + AlignedRotor.step (γ.e (γ.len - 1 - i) + 2)
      rw [back i hi, step_step_add_two]
      congr 1; omega
    · intro x hx y hy hxy
      change x ≤ γ.len at hx
      change y ≤ γ.len at hy
      have := hγ.simple (Set.mem_Iic.2 (Nat.sub_le _ _)) (Set.mem_Iic.2 (Nat.sub_le _ _)) hxy
      omega
    · intro i h0 hi
      change i < γ.len at hi
      have := hγ.through (γ.len - i) (by omega) (by omega)
      exact ⟨this.1, this.2.1⟩
    · show γ.e (γ.len - 1 - (γ.len - 1)) + 2 + 2 = k2
      rw [fin4_add_two_two, Nat.sub_self, b]
    · intro i hi
      change i < γ.len at hi
      refine ⟨γ.len - 1 - i, by omega, ?_⟩
      show edgeOf (γ.w (γ.len - i)) (γ.e (γ.len - 1 - i) + 2) = _
      rw [back i hi, edgeOf_rev]

/-- No edge of the arc touches a site off the arc. -/
private lemma offArc {X : DiskData} (hX : X.Good) {u : Z2} (hu : ∀ j ≤ X.n, u ≠ X.c j) (f : Fin 4) :
    ¬ OnArc X u f := by
  rintro ⟨j, hj, h⟩
  rcases edgeOf_eq h with ⟨a, -⟩ | ⟨a, -⟩
  · exact hu j hj.le a.symm
  · rw [← hX.next j hj] at a
    exact hu (j + 1) hj a

/-! ### The order of the switches -/

private lemma switches_pairwise (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) :
    (switches X H t s).Pairwise (fun p q => p.1 < q.1 ∨
      (p.1 = q.1 ∧ rank s (X.d (p.1 - 1)) p.2 < rank s (X.d (p.1 - 1)) q.2)) := by
  unfold switches
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((sector_pairwise _ _ _).filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine List.Pairwise.imp (fun {a b} hab => ?_) (List.pairwise_lt_range' (s := 1) (n := X.n - 1))
    intro p hp q hq
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
    exact Or.inl hab

private lemma sw_mem {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a : ℕ} (ha : a < (switches X H t s).length) :
    (0 < (sw X H t s a).1 ∧ (sw X H t s a).1 < X.n) ∧
      (sw X H t s a).2 ∈ sectorDirs s (X.d ((sw X H t s a).1 - 1)) (X.d (sw X H t s a).1) := by
  have m : sw X H t s a ∈ switches X H t s := by
    unfold sw
    rw [List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  have := mem_switches.1 m
  exact ⟨this.1, this.2.1⟩

private lemma sw_lt {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a b : ℕ} (hab : a < b)
    (hb : b < (switches X H t s).length) :
    (sw X H t s a).1 < (sw X H t s b).1 ∨ ((sw X H t s a).1 = (sw X H t s b).1 ∧
      rank s (X.d ((sw X H t s a).1 - 1)) (sw X H t s a).2
        < rank s (X.d ((sw X H t s a).1 - 1)) (sw X H t s b).2) := by
  have ha : a < (switches X H t s).length := by omega
  have := List.pairwise_iff_getElem.1 (switches_pairwise X H t s) a b ha hb hab
  unfold sw
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  exact this

end FinalRotors.J2S

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2Side FinalRotors.J2S

theorem pair_side_holds : pair_side := by
  intro X hX H _ t ν γ hγ s a b ha s' hb hw0 he0 hwl hel
  obtain ⟨⟨a0, an⟩, ak⟩ := sw_mem ha
  obtain ⟨⟨b0, bn⟩, bk⟩ := sw_mem hb
  have E : Ends X γ (sw X H t s a).1 (sw X H t s a).2 (sw X H t s' b).1 (sw X H t s' b).2 :=
    ⟨hw0, he0, hwl, hel⟩
  rcases lt_or_gt_of_ne (ne_ends hγ E) with hlt | hlt
  · obtain ⟨π, hπ, e1, e2, -⟩ := cross_of_trace hX hγ a0 hlt bn ak (Or.inl E)
    obtain ⟨W, L, R, F⟩ := faces disk_crossed_holds disk_boundary_holds hX hπ
    exact (side_values hX hπ F (e1 ▸ ak) (e2 ▸ bk)).1
  · obtain ⟨π, hπ, e1, e2, -⟩ := cross_of_trace hX hγ b0 hlt an bk (Or.inr E)
    obtain ⟨W, L, R, F⟩ := faces disk_crossed_holds disk_boundary_holds hX hπ
    exact (side_values hX hπ F (e1 ▸ bk) (e2 ▸ ak)).1.symm

theorem pair_noncross_holds : pair_noncross := by
  intro X hX H hH t ν γ γ' hγ hγ' s a b c e hab hbc hce he Joins hJ hJ'
  have ha : a < (switches X H t s).length := by omega
  have hb : b < (switches X H t s).length := by omega
  have hc : c < (switches X H t s).length := by omega
  obtain ⟨⟨a0, an⟩, ak⟩ := sw_mem ha
  obtain ⟨⟨b0, bn⟩, bk⟩ := sw_mem hb
  obtain ⟨⟨c0, cn⟩, ck⟩ := sw_mem hc
  obtain ⟨⟨e0, en⟩, ek⟩ := sw_mem he
  have oab := sw_lt hab hb
  have obc := sw_lt hbc hc
  have oce := sw_lt hce he
  -- the first path
  have E : Ends X γ (sw X H t s a).1 (sw X H t s a).2 (sw X H t s c).1 (sw X H t s c).2 ∨
      Ends X γ (sw X H t s c).1 (sw X H t s c).2 (sw X H t s a).1 (sw X H t s a).2 := hJ
  have hac : (sw X H t s a).1 < (sw X H t s c).1 := by
    have ne : (sw X H t s a).1 ≠ (sw X H t s c).1 := by
      rcases E with E | E
      · exact ne_ends hγ E
      · exact (ne_ends hγ E).symm
    omega
  obtain ⟨π, hπ, e1, e2, hsub⟩ := cross_of_trace hX hγ a0 hac cn ak E
  obtain ⟨W, L, R, F⟩ := faces disk_crossed_holds disk_boundary_holds hX hπ
  have V := side_values hX hπ F (s1 := s) (s2 := s) (e1 ▸ ak) (e2 ▸ ck)
  -- the two paths have no common edge
  have E' : Ends X γ' (sw X H t s b).1 (sw X H t s b).2 (sw X H t s e).1 (sw X H t s e).2 ∨
      Ends X γ' (sw X H t s e).1 (sw X H t s e).2 (sw X H t s b).1 (sw X H t s b).2 := hJ'
  have distinct : ∀ p q, p < q → q < (switches X H t s).length →
      ¬ (X.c (sw X H t s p).1 = X.c (sw X H t s q).1 ∧ (sw X H t s p).2 = (sw X H t s q).2) := by
    intro p q hpq hq ⟨h1, h2⟩
    have o := sw_lt hpq hq
    obtain ⟨⟨_, pn⟩, -⟩ := sw_mem (show p < (switches X H t s).length by omega)
    obtain ⟨⟨_, qn⟩, -⟩ := sw_mem hq
    have h1' := hX.inj (Set.mem_Iic.2 pn.le) (Set.mem_Iic.2 qn.le) h1
    rw [h2] at o
    omega
  have noShare : ∀ m < γ'.len, ∀ i < γ.len, edgeOf (γ'.w m) (γ'.e m) ≠ edgeOf (γ.w i) (γ.e i) := by
    intro m hm i hi heq
    obtain ⟨hw, hd⟩ := Sel_edge_eq (hγ'.step m hm).2.1 (hγ.step i hi).2.1 heq
    obtain ⟨hlen, hws, hes⟩ := pair_traceUnique_holds X hX H hH t ν γ γ' hγ hγ' ⟨i, hi, m, hm, hw.symm, hd.symm⟩
    have w0 := hws 0 (Nat.zero_le _)
    have d0 := hes 0 hγ.pos
    have start : ∀ (g : Walk) (p q : ℕ), (Ends X g (sw X H t s p).1 (sw X H t s p).2 (sw X H t s q).1
        (sw X H t s q).2 ∨ Ends X g (sw X H t s q).1 (sw X H t s q).2 (sw X H t s p).1 (sw X H t s p).2) →
        ∃ r, (r = p ∨ r = q) ∧ g.w 0 = X.c (sw X H t s r).1 ∧ g.e 0 = (sw X H t s r).2 := by
      intro g p q h
      rcases h with h | h
      · exact ⟨p, Or.inl rfl, h.1, h.2.1⟩
      · exact ⟨q, Or.inr rfl, h.1, h.2.1⟩
    obtain ⟨r, hr, r1, r2⟩ := start γ a c E
    obtain ⟨r', hr', r1', r2'⟩ := start γ' b e E'
    have x1 : X.c (sw X H t s r).1 = X.c (sw X H t s r').1 := by rw [← r1, ← r1', w0]
    have x2 : (sw X H t s r).2 = (sw X H t s r').2 := by rw [← r2, ← r2', d0]
    have hne : r ≠ r' := by omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact distinct r r' h (by omega) ⟨x1, x2⟩
    · exact distinct r' r h (by omega) ⟨x1.symm, x2.symm⟩
  have free : ∀ u f, (∀ i < γ.len, edgeOf u f ≠ edgeOf (γ.w i) (γ.e i)) → ¬ OnArc X u f →
      W u f = W u (f - 1) := by
    intro u f hf harc
    refine F.edge u f (fun i hi heq => ?_) harc
    obtain ⟨i', hi', h⟩ := hsub i hi
    exact hf i' hi' (heq.trans h)
  have own : ∀ m < γ'.len, W (γ'.w m) (γ'.e m) = W (γ'.w m) (γ'.e m - 1) := fun m hm =>
    free _ _ (noShare m hm) (hγ'.step m hm).2.2.2
  -- the value next to the second path does not change
  have next : ∀ m, m + 1 < γ'.len → W (γ'.w (m + 1)) (γ'.e (m + 1)) = W (γ'.w m) (γ'.e m) := by
    intro m hm
    have hm0 : m < γ'.len := by omega
    obtain ⟨uin, uoff, uout⟩ := hγ'.through (m + 1) (Nat.succ_pos m) hm
    rw [Nat.add_sub_cancel] at uout
    obtain ⟨u, hu⟩ : ∃ u, u = γ'.w (m + 1) := ⟨_, rfl⟩
    rw [← hu] at uin uoff uout ⊢
    have huw : u = γ'.w m + step (γ'.e m) := by rw [hu]; exact (hγ'.step m hm0).1
    obtain ⟨x, hx⟩ : ∃ x, x = γ'.e m + 2 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = γ'.e (m + 1) := ⟨_, rfl⟩
    rw [← hx, ← hy] at uout
    rw [← hy]
    have hxw : W (γ'.w m) (γ'.e m) = W u x := by rw [own m hm0, huw, hx, F.back]
    rw [hxw]
    have noArc : ∀ f, ¬ OnArc X u f := fun f => offArc hX uoff f
    have ux : edgeOf u x = edgeOf (γ'.w m) (γ'.e m) := by rw [huw, hx, edgeOf_rev]
    have fx : W u x = W u (x - 1) := free u x (fun i hi => ux ▸ noShare m hm0 i hi) (noArc x)
    have fy : W u y = W u (y - 1) := by
      refine free u y (fun i hi => ?_) (noArc y)
      rw [hu, hy]
      exact noShare (m + 1) hm i hi
    have selx : Sel H t (u + step x) (x + 2) := by
      have a : u + step x = γ'.w m := by rw [huw, hx, step_step_add_two]
      rw [a, hx, fin4_add_two_two]
      exact (hγ'.step m hm0).2.1
    have sely : Sel H t u y := by rw [hu, hy]; exact (hγ'.step (m + 1) hm).2.1
    have yx : y ≠ x := by
      intro h
      have a := (hγ'.step m hm0).2.1
      rw [h, hx, huw] at sely
      exact Sel_not_rev a sely
    by_cases hyx : y = x + 2
    · have p1 : ∀ f : Fin 4, f + 1 - 1 = f := by decide
      by_cases h1 : ∀ i < γ.len, edgeOf u (x + 1) ≠ edgeOf (γ.w i) (γ.e i)
      · have f1 := free u (x + 1) h1 (noArc _)
        rw [p1] at f1
        have e : y - 1 = x + 1 := by
          have q : ∀ f : Fin 4, f + 2 - 1 = f + 1 := by decide
          rw [hyx, q]
        rw [fy, e, f1]
      by_cases h3 : ∀ i < γ.len, edgeOf u (x + 3) ≠ edgeOf (γ.w i) (γ.e i)
      · have f3 := free u (x + 3) h3 (noArc _)
        have q3 : ∀ f : Fin 4, f + 3 - 1 = f + 2 := by decide
        have q1 : ∀ f : Fin 4, f - 1 = f + 3 := by decide
        rw [q3, ← hyx] at f3
        rw [fx, q1, f3]
      exfalso
      push Not at h1 h3
      -- the first path goes straight across the second
      have thru : ∀ f, (∃ i < γ.len, edgeOf u f = edgeOf (γ.w i) (γ.e i)) →
          ∃ n, 0 < n ∧ n < γ.len ∧ γ.w n = u ∧ (f = γ.e n ∨ f = γ.e (n - 1) + 2) := by
        rintro f ⟨i, hi, h⟩
        have g0 : ∀ v, (∃ j ≤ X.n, v = X.c j) → u ≠ v := fun v ⟨j, hj, hv⟩ h => uoff j hj (h.trans hv)
        have end0 : ∃ j ≤ X.n, γ.w 0 = X.c j := by
          rcases E with E | E
          · exact ⟨_, an.le, E.1⟩
          · exact ⟨_, cn.le, E.1⟩
        have end1 : ∃ j ≤ X.n, γ.w γ.len = X.c j := by
          rcases E with E | E
          · exact ⟨_, cn.le, E.2.2.1⟩
          · exact ⟨_, an.le, E.2.2.1⟩
        rcases edgeOf_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨i, ?_, hi, h1.symm, Or.inl h2⟩
          rcases Nat.eq_zero_or_pos i with rfl | p
          · exact absurd h1 (g0 _ end0)
          · exact p
        · have a : γ.w (i + 1) = u := by
            rw [(hγ.step i hi).1, h1, h2, step_step_add_two]
          refine ⟨i + 1, Nat.succ_pos i, ?_, a, Or.inr ?_⟩
          · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with p | p
            · exact p
            · exact absurd (a.symm.trans (congrArg γ.w p)) (g0 _ end1)
          · rw [Nat.add_sub_cancel, h2, fin4_add_two_two]
      obtain ⟨n, n0, nl, nu, nf⟩ := thru _ h1
      obtain ⟨n', _, n'l, n'u, n'f⟩ := thru _ h3
      have nn : n' = n :=
        hγ.simple (Set.mem_Iic.2 n'l.le) (Set.mem_Iic.2 nl.le) (n'u.trans nu.symm)
      rw [nn] at n'f
      have ne13 : ∀ f : Fin 4, f + 1 ≠ f + 3 := by decide
      have pairs : (γ.e (n - 1) + 2 = x + 1 ∧ γ.e n = x + 3) ∨ (γ.e (n - 1) + 2 = x + 3 ∧ γ.e n = x + 1) := by
        rcases nf with p | p <;> rcases n'f with q | q
        · exact absurd (p.trans q.symm) (ne13 x)
        · exact Or.inr ⟨q.symm, p.symm⟩
        · exact Or.inl ⟨p.symm, q.symm⟩
        · exact absurd (p.trans q.symm) (ne13 x)
      have onext : ν.next u (γ.e (n - 1) + 2) = γ.e n := by
        have := (hγ.through n n0 nl).2.2
        rw [nu] at this
        exact this.symm
      have selr : Sel H t (u + step (γ.e (n - 1) + 2)) (γ.e (n - 1) + 2 + 2) := by
        have s1 := hγ.step (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega, nu] at s1
        have a : u + step (γ.e (n - 1) + 2) = γ.w (n - 1) := by rw [s1.1, step_step_add_two]
        rw [a, fin4_add_two_two]
        exact s1.2.1
      have nx : ν.next u x = x + 2 := by rw [← uout, hyx]
      rcases across x _ _ pairs with ⟨p, q⟩ | ⟨p, q⟩
      · exact ν.noncross u uin uoff ⟨x, _, selx, selr, by rw [nx]; exact p, by rw [onext]; exact q⟩
      · exact ν.noncross u uin uoff ⟨_, x, selr, selx, by rw [onext]; exact p, by rw [nx]; exact q⟩
    · rcases turns x y yx hyx with h | h
      · have q : ∀ f : Fin 4, f + 1 - 1 = f := by decide
        rw [fy, h, q]
      · have q : ∀ f : Fin 4, f - 1 = f + 3 := by decide
        rw [fx, q, h]
  have const : ∀ m < γ'.len, W (γ'.w m) (γ'.e m) = W (γ'.w 0) (γ'.e 0) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun hm => (next m hm).trans (ih (by omega))
  have ends : W (γ'.w 0) (γ'.e 0) = W (γ'.w γ'.len) (γ'.e (γ'.len - 1) + 2) := by
    have p := hγ'.pos
    have l1 : γ'.len - 1 < γ'.len := by omega
    have s1 := (hγ'.step _ l1).1
    rw [show γ'.len - 1 + 1 = γ'.len by omega] at s1
    rw [s1, F.back, ← own _ l1, const _ l1]
  have eq : W (X.c (sw X H t s b).1) (sw X H t s b).2 = W (X.c (sw X H t s e).1) (sw X H t s e).2 := by
    rcases E' with ⟨p, q, r, u⟩ | ⟨p, q, r, u⟩
    · rw [p, q, r, u, fin4_add_two_two] at ends
      exact ends
    · rw [p, q, r, u, fin4_add_two_two] at ends
      exact ends.symm
  -- the values at the two ends of the second path
  have sides := F.sides
  have one : W (X.c (sw X H t s b).1) (sw X H t s b).2 = 1 := by
    have key : ∀ (P : Prop) [Decidable P], (P ↔ s = false) → (if P then L else R) = 1 := by
      intro P _ hP
      rcases Bool.eq_false_or_eq_true s with h | h
      · rw [if_neg (fun p => Bool.false_ne_true ((hP.1 p).symm.trans h))]
        exact (V.2.1 h).2
      · rw [if_pos (hP.2 h)]
        exact (V.2.2 h).1
    by_cases h1 : (sw X H t s b).1 = (sw X H t s a).1
    · rw [h1, F.start, e1]
      refine key _ (value_first s _ _ _ _ (arc_no_reversal hX a0 an) ak (h1 ▸ bk) ?_)
      rcases oab with o | ⟨_, o⟩
      · omega
      · exact o
    by_cases h2 : (sw X H t s b).1 = (sw X H t s c).1
    · rw [h2, F.stop, e2]
      refine key _ (value_last s _ _ _ _ (arc_no_reversal hX c0 cn) (h2 ▸ bk) ck ?_)
      rcases obc with o | ⟨_, o⟩
      · omega
      · rwa [h2] at o
    have m1 : (sw X H t s a).1 < (sw X H t s b).1 := by omega
    have m2 : (sw X H t s b).1 < (sw X H t s c).1 := by omega
    rw [F.mid _ m1 m2]
    exact key _ (value_mid s _ _ _ (arc_no_reversal hX b0 bn) bk)
  have zero : W (X.c (sw X H t s e).1) (sw X H t s e).2 = 0 := by
    by_cases h : (sw X H t s e).1 = (sw X H t s c).1
    · rw [h, F.stop, e2]
      have o : rank s (X.d ((sw X H t s c).1 - 1)) (sw X H t s c).2
          < rank s (X.d ((sw X H t s c).1 - 1)) (sw X H t s e).2 := by
        rcases oce with o | ⟨_, o⟩
        · omega
        · exact o
      have hP := value_after s _ _ _ _ (arc_no_reversal hX c0 cn) ck (h ▸ ek) o
      rcases Bool.eq_false_or_eq_true s with g | g
      · rw [if_pos (hP.2 g)]
        exact (V.2.1 g).1
      · rw [if_neg (fun p => Bool.false_ne_true (g.symm.trans (hP.1 p)))]
        exact (V.2.2 g).2
    · exact F.outer _ en.le (Or.inr (by omega)) _
  rw [one, zero] at eq
  exact one_ne_zero eq

#print axioms pair_side_holds
#print axioms pair_noncross_holds

end FinalRotors
