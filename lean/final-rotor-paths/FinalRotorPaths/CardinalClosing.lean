import FinalRotorPaths.RowsCardinal
import AlignedRotor.Outer

/-! # The closing segment 

A simple path of `P` from `b` to `d` is closed by the horizontal segment from `d` back to `b`,
which meets neither set. A ray from the face next to the segment, on the side away from `s`, misses
the rest of this closed path, so the winding function vanishes there and not across the segment.
Hence it does not vanish at `q`. The set `N` avoids the closed path, so the winding function is
constant on it, and it vanishes at `c`, which lies west of the closed path. -/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

private lemma closing_adj {a b : Z2} (h : |a 0 - b 0| + |a 1 - b 1| = 1) : (zd 2).Adj a b := by
  rw [zd_adj_iff, Fin.sum_univ_two]
  exact h

private lemma closing_symm {a b : Z2} (h : (zd 2).Adj a b) : (zd 2).Adj b a := by
  rw [zd_adj_iff] at h ⊢
  simpa only [abs_sub_comm] using h

/-- Off the closed path the winding function takes the same value at neighbouring sites. -/
private lemma closing_const {S : Set Z2} {W : Z2 → ℤ}
    (hW : ∀ v, v ∉ S → ∀ q : Fin 4, W (Loop.face v q) = W v) {v v' : Z2} (hv : v ∉ S)
    (hv' : v' ∉ S) (h : (zd 2).Adj v v') : W v' = W v := by
  obtain ⟨e, rfl⟩ := AlignedRotor.Outer.exists_step_of_adj h
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases e
  · have h1 := hW _ hv' 1
    rw [Loop.face_one] at h1
    simpa using h1.symm
  · have h1 := hW _ hv' 3
    rw [Loop.face_three] at h1
    simpa using h1.symm
  · have h1 := hW _ hv 1
    rw [Loop.face_one] at h1
    simpa [s2, ← sub_eq_add_neg] using h1
  · have h1 := hW _ hv 3
    rw [Loop.face_three] at h1
    simpa [s3, ← sub_eq_add_neg] using h1

/-- A simple nearest-neighbour path inside a connected set. -/
private lemma closing_path {P : Set Z2} (hP : NNConnected P) {b d : Z2} (hb : b ∈ P) (hd : d ∈ P) :
    ∃ (L : ℕ) (v : ℕ → Z2), v 0 = b ∧ v L = d ∧ (∀ i ≤ L, v i ∈ P) ∧
      (∀ i < L, (zd 2).Adj (v i) (v (i + 1))) ∧ ∀ i ≤ L, ∀ j ≤ L, v i = v j → i = j := by
  set G : SimpleGraph Z2 := SimpleGraph.fromRel fun a c => a ∈ P ∧ c ∈ P ∧ (zd 2).Adj a c with hG
  have hGadj : ∀ a c, G.Adj a c → a ∈ P ∧ c ∈ P ∧ (zd 2).Adj a c := by
    intro a c h
    rw [hG, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h' | h'
    · exact h'
    · exact ⟨h'.2.1, h'.1, closing_symm h'.2.2⟩
  have key : ∀ y, Relation.ReflTransGen (fun a c => c ∈ P ∧ (zd 2).Adj a c) b y →
      y ∈ P ∧ G.Reachable b y := by
    intro y hy
    induction hy with
    | refl => exact ⟨hb, SimpleGraph.Reachable.refl _⟩
    | tail _ h ih =>
      refine ⟨h.1, ih.2.trans (SimpleGraph.Adj.reachable ?_)⟩
      rw [hG, SimpleGraph.fromRel_adj]
      refine ⟨fun e => ?_, Or.inl ⟨ih.1, h.1, h.2⟩⟩
      have h1 := h.2
      rw [e, zd_adj_iff] at h1
      simp at h1
  have hreach := key d (hP b hb d hd)
  obtain ⟨w, hw⟩ := hreach.2.exists_isPath
  refine ⟨w.length, w.getVert, w.getVert_zero, w.getVert_length, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => rw [w.getVert_zero]; exact hb
    | succ i => exact (hGadj _ _ (w.adj_getVert_succ (i := i) (by omega))).2.1
  · intro i hi
    exact (hGadj _ _ (w.adj_getVert_succ hi)).2.2
  · intro i hi j hj h
    exact hw.getVert_injOn hi hj h

/-- **T2.** The closing segment. -/
theorem rowT2_of (hT1 : rowT1) : rowT2 := by
  intro P N hP hN hPN b d q c s hs hb hd hrow hgap hopen _ hbelow hq hqN hcN hwest
  obtain ⟨L, v, hv0, hvL, hvP, hvadj, hvinj⟩ := closing_path hP hb hd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d 0 - b 0 = n := ⟨(d 0 - b 0).toNat, by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, hv0] at hvL
      rw [hvL] at hn
      omega
    · exact h
  set m := L + n with hm
  have : NeZero m := ⟨by omega⟩
  -- the closed path: the path of `P`, then the segment westwards
  set r : ℕ → Z2 := fun i => if i ≤ L then v i else d - (i - L) • step 0 with hr
  have hr1 : ∀ i ≤ L, r i = v i := fun i hi => if_pos hi
  have hr2 : ∀ i, L < i → r i = d - (i - L) • step 0 := fun i hi => if_neg (by omega)
  have hc0 : ∀ j : ℕ, (d - j • step 0) 0 = d 0 - j := fun j => by simp [step]
  have hc1 : ∀ j : ℕ, (d - j • step 0) 1 = d 1 := fun j => by simp [step]
  have hseg : ∀ i, L < i → i < m → r i 1 = d 1 ∧ b 0 < r i 0 ∧ r i 0 < d 0 := by
    intro i hi him
    rw [hr2 i hi, hc0, hc1]
    exact ⟨rfl, by omega, by omega⟩
  have hoff : ∀ i < m, ∀ z ∈ P ∪ N, r i = z → i ≤ L := by
    intro i him z hz h
    by_contra hi
    obtain ⟨h1, h2, h3⟩ := hseg i (by omega) him
    rw [h] at h1 h2 h3
    exact hopen z hz h1 ⟨h2, h3⟩
  set p : ZMod m → Z2 := fun k => r k.val with hp
  have hinj : Function.Injective p := by
    intro k k' h
    apply ZMod.val_injective m
    have hk := ZMod.val_lt k
    have hk' := ZMod.val_lt k'
    change r k.val = r k'.val at h
    by_cases h1 : k.val ≤ L
    · have h2 : k'.val ≤ L := by
        refine hoff _ hk' (r k.val) (Or.inl ?_) h.symm
        rw [hr1 _ h1]
        exact hvP _ h1
      rw [hr1 _ h1, hr1 _ h2] at h
      exact hvinj _ h1 _ h2 h
    · have h2 : ¬ k'.val ≤ L := by
        intro h2
        refine h1 (hoff _ hk (r k'.val) (Or.inl ?_) h)
        rw [hr1 _ h2]
        exact hvP _ h2
      rw [hr2 _ (by omega), hr2 _ (by omega)] at h
      have := congrFun h 0
      rw [hc0, hc0] at this
      omega
  have hval : ∀ k : ZMod m, (k + 1).val = (k.val + 1) % m := by
    intro k
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hadj : ∀ k, (zd 2).Adj (p k) (p (k + 1)) := by
    intro k
    have hk := ZMod.val_lt k
    change (zd 2).Adj (r k.val) (r (k + 1).val)
    rw [hval]
    rcases Nat.lt_or_ge (k.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]
      rcases lt_trichotomy k.val L with h1 | h1 | h1
      · rw [hr1 _ h1.le, hr1 _ h1]
        exact hvadj _ h1
      · rw [h1, hr1 L le_rfl, hr2 (L + 1) (by omega), hvL, Nat.add_sub_cancel_left]
        refine closing_adj ?_
        rw [hc0, hc1]
        simp
      · rw [hr2 _ h1, hr2 _ (by omega)]
        refine closing_adj ?_
        rw [hc0, hc1, hc0, hc1, sub_self, abs_zero, add_zero,
          show d 0 - ((k.val - L : ℕ) : ℤ) - (d 0 - ((k.val + 1 - L : ℕ) : ℤ)) = 1 by omega]
        simp
    · have h1 : k.val + 1 = m := by omega
      rw [h1, Nat.mod_self, hr1 0 (Nat.zero_le _), hv0, hr2 _ (by omega)]
      refine closing_adj ?_
      rw [hc0, hc1, ← hrow, sub_self, abs_zero, add_zero,
        show d 0 - ((k.val - L : ℕ) : ℤ) - b 0 = 1 by omega]
      simp
  obtain ⟨W, hWoff, -, hW1, -, hWwest, hWup, hWdown⟩ := hT1 m p (by omega) hinj hadj
  have hNp : ∀ z ∈ N, z ∉ Set.range p := by
    rintro z hz ⟨k, hk⟩
    change r k.val = z at hk
    have h1 := hoff _ (ZMod.val_lt k) z (Or.inr hz) hk
    rw [hr1 _ h1] at hk
    exact Set.disjoint_left.1 hPN (hk ▸ hvP _ h1) hz
  -- the segment edge next to `d` is used
  have hedge : PathEdge p (d - step 0) d := by
    have hLm : ((L : ZMod m)).val = L := ZMod.val_cast_of_lt (by omega)
    refine ⟨(L : ZMod m), Or.inr ⟨?_, ?_⟩⟩
    · change r ((L : ZMod m)).val = d
      rw [hLm, hr1 L le_rfl, hvL]
    · change r ((L : ZMod m) + 1).val = d - step 0
      rw [hval, hLm, Nat.mod_eq_of_lt (by omega), hr2 (L + 1) (by omega),
        Nat.add_sub_cancel_left, one_smul]
  -- sites of the column of `d` on the side away from `s` are not on the closed path
  have hfree : ∀ h : ℕ, 0 < h → ∀ k, p k ≠ d - h • ![0, s] := by
    intro h hh k hk
    change r k.val = d - h • ![0, s] at hk
    by_cases h1 : k.val ≤ L
    · rw [hr1 _ h1] at hk
      exact hbelow h hh (hk ▸ hvP _ h1)
    · have h2 := (hseg _ (by omega) (ZMod.val_lt k)).1
      rw [hk] at h2
      have h3 : (h : ℤ) * s = 0 := by simpa using h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · omega
      · omega
  have hcross : ∀ g : Z2, (∀ k, p k ≠ g + step 1 + step 0) → W (g + step 1) = W g := by
    intro g hg
    by_contra h
    obtain ⟨k, h' | h'⟩ := (hW1 g).1 h
    · exact hg (k + 1) h'.2
    · exact hg k h'.1
  have hqW : W q ≠ 0 := by
    have hqp := hNp q hqN
    rcases hs with rfl | rfl
    · set o : Z2 := ![d 0 - 1, d 1 - 1] with ho
      have hray : ∀ j : ℕ, W (o - j • step 1) = W o := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have e : o - (j + 1) • step 1 + step 1 = o - j • step 1 := by
            rw [succ_nsmul]; abel
          have h1 := hcross (o - (j + 1) • step 1) fun k hk => by
            refine hfree (j + 1) (Nat.succ_pos _) k (hk.trans ?_)
            rw [e]
            funext i
            fin_cases i
            · simp [ho, step]
            · simp [ho, step]
              ring
          rw [e] at h1
          rw [← h1, ih]
      have ho0 : W o = 0 := by
        obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k => p k 1)
          Finset.univ_nonempty
        set j := (d 1 - p k₀ 1).toNat with hj
        rw [← hray j]
        refine hWdown _ fun k => ?_
        have h1 := hk₀ k (Finset.mem_univ _)
        have h2 : (o - j • step 1) 1 = d 1 - 1 - j := by simp [ho, step]
        omega
      have e1 : o + step 1 = d - step 0 := by
        funext i
        fin_cases i <;> simp [ho, step]
      have hin : W (o + step 1) ≠ W o := by
        refine (hW1 o).2 ?_
        rw [e1, sub_add_cancel]
        exact hedge
      have h3 := hWoff q hqp 3
      have e3 : Loop.face q 3 = o + step 1 := by
        rw [Loop.face_three, e1, hq]
        funext i
        fin_cases i <;> simp [step, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
      rw [e3] at h3
      rwa [h3, ho0] at hin
    · set o : Z2 := ![d 0 - 1, d 1] with ho
      have hray : ∀ j : ℕ, W (o + j • step 1) = W o := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have e : o + j • step 1 + step 1 = o + (j + 1) • step 1 := by
            rw [succ_nsmul]; abel
          have h1 := hcross (o + j • step 1) fun k hk => by
            refine hfree (j + 1) (Nat.succ_pos _) k (hk.trans ?_)
            rw [e]
            funext i
            fin_cases i
            · simp [ho, step]
            · simp [ho, step]
              ring
          rw [e] at h1
          rw [h1, ih]
      have ho0 : W o = 0 := by
        obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => p k 1)
          Finset.univ_nonempty
        set j := (p k₀ 1 - d 1).toNat with hj
        rw [← hray j]
        refine hWup _ fun k => ?_
        have h1 := hk₀ k (Finset.mem_univ _)
        have h2 : (o + j • step 1) 1 = d 1 + j := by simp [ho, step]
        omega
      have e1 : q + step 1 = d - step 0 := by
        rw [hq]
        funext i
        fin_cases i <;> simp [step, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
      have e2 : q + step 1 = o := by
        rw [e1]
        funext i
        fin_cases i <;> simp [ho, step]
      have hin : W (q + step 1) ≠ W q := by
        refine (hW1 q).2 ?_
        rw [e1, sub_add_cancel]
        exact hedge
      rw [e2, ho0] at hin
      exact hin.symm
  -- the site `c` lies west of the closed path
  have hcW : W c = 0 := by
    refine hWwest c fun k => ?_
    change c 0 < r k.val 0
    by_cases h1 : k.val ≤ L
    · rw [hr1 _ h1]
      exact hwest _ (hvP _ h1)
    · have h2 := (hseg _ (by omega) (ZMod.val_lt k)).2.1
      exact (hwest b hb).trans h2
  have key : ∀ y, Relation.ReflTransGen (fun a e => e ∈ N ∧ (zd 2).Adj a e) q y →
      y ∈ N ∧ W y = W q := by
    intro y hy
    induction hy with
    | refl => exact ⟨hqN, rfl⟩
    | tail _ h ih =>
      exact ⟨h.1, (closing_const hWoff (hNp _ ih.1) (hNp _ h.1) h.2).trans ih.2⟩
  have hconst := key c (hN q hqN c hcN)
  exact hqW (hconst.2.symm.trans hcW)

end FinalRotors

#print axioms FinalRotors.rowT2_of
