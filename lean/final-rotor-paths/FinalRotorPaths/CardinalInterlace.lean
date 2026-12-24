/-
Two disjoint connected sets of the square lattice cannot interlace among column tops : `rowT3`.

A simple path in `P` from `b` to `d` is closed by the two verticals above `b` and `d` and a horizontal line above
everything. The winding function of this closed path is 0 at `a`, whose column goes up without meeting it, and not 0
at `c`, whose column meets it exactly once, in the horizontal line. A path in `N` from `c` to `a` keeps it constant.
-/
import FinalRotorPaths.RowsCardinal
import AlignedRotor.Outer
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-- Adjacency by coordinates. -/
private theorem ci_adj (x y : Z2) : (zd 2).Adj x y ↔ |x 0 - y 0| + |x 1 - y 1| = 1 := by
  rw [zd_adj_iff, Fin.sum_univ_two]

private theorem ci_ext {x y : Z2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- One nearest-neighbour step inside `S`. -/
private def CiStep (S : Set Z2) (x y : Z2) : Prop := x ∈ S ∧ y ∈ S ∧ (zd 2).Adj x y

private theorem ci_symm (S : Set Z2) {x y : Z2} (h : CiStep S x y) : CiStep S y x :=
  ⟨h.2.1, h.1, by have := h.2.2; rw [ci_adj] at this ⊢; rw [abs_sub_comm (y 0), abs_sub_comm (y 1)]; exact this⟩

private theorem ci_reverse (S : Set Z2) {x y : Z2} (h : Relation.ReflTransGen (CiStep S) x y) :
    Relation.ReflTransGen (CiStep S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (ci_symm S hs) ih

/-- A path uses only sites below some height. -/
private theorem ci_bounded {S : Set Z2} {x y : Z2} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun a b => b ∈ S ∧ (zd 2).Adj a b) x y) :
    ∃ L0 : ℤ, ∀ L, L0 ≤ L → Relation.ReflTransGen (CiStep {z | z ∈ S ∧ z 1 < L}) x y := by
  suffices H : y ∈ S ∧ ∃ L0 : ℤ, ∀ L, L0 ≤ L → Relation.ReflTransGen (CiStep {z | z ∈ S ∧ z 1 < L}) x y from H.2
  induction h with
  | refl => exact ⟨hx, 0, fun L _ => Relation.ReflTransGen.refl⟩
  | @tail u v _ huv ih =>
    obtain ⟨hu, L0, h0⟩ := ih
    refine ⟨huv.1, max L0 (max (u 1 + 1) (v 1 + 1)), fun L hL => ?_⟩
    have l0 : L0 ≤ L := (le_max_left _ _).trans hL
    have l1 : u 1 + 1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    have l2 : v 1 + 1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    exact (h0 L l0).tail ⟨⟨hu, by omega⟩, ⟨huv.1, by omega⟩, huv.2⟩

/-- A column segment in `Q` is a path in `Q`. -/
private theorem ci_column {Q : Set Z2} (z : Z2) (n : ℕ) (h : ∀ k : ℕ, k ≤ n → (![z 0, z 1 + k] : Z2) ∈ Q) :
    Relation.ReflTransGen (CiStep Q) z ![z 0, z 1 + n] := by
  induction n with
  | zero =>
    have e : (![z 0, z 1 + ((0 : ℕ) : ℤ)] : Z2) = z := ci_ext (by simp) (by simp)
    rw [e]
  | succ n ih =>
    refine (ih fun k hk => h k (by omega)).tail ⟨h n (by omega), h (n + 1) le_rfl, ?_⟩
    rw [ci_adj]
    simp

/-- A path in `Q` gives a simple path in `Q`. -/
private theorem ci_simple {Q : Set Z2} {x y : Z2} (hx : x ∈ Q) (h : Relation.ReflTransGen (CiStep Q) x y) :
    ∃ (l : ℕ) (v : ℕ → Z2), v 0 = x ∧ v l = y ∧ (∀ i ≤ l, v i ∈ Q) ∧ (∀ i ≤ l, ∀ j ≤ l, v i = v j → i = j) ∧
      ∀ i < l, (zd 2).Adj (v i) (v (i + 1)) := by
  classical
  let G : SimpleGraph Z2 := SimpleGraph.fromRel (CiStep Q)
  have hG : ∀ a b, G.Adj a b → CiStep Q a b := fun a b hab => by
    rcases ((SimpleGraph.fromRel_adj _ a b).1 hab).2 with h | h
    · exact h
    · exact ci_symm Q h
  have hr : G.Reachable x y := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine Relation.ReflTransGen.mono (fun a b hab => (SimpleGraph.fromRel_adj _ a b).2 ⟨?_, Or.inl hab⟩) _ _ h
    rintro rfl
    have := (ci_adj a a).1 hab.2.2
    simp at this
  obtain ⟨w⟩ := hr
  have hp : (w.toPath : G.Walk x y).IsPath := w.toPath.2
  set p : G.Walk x y := (w.toPath : G.Walk x y)
  refine ⟨p.length, p.getVert, p.getVert_zero, p.getVert_length, fun i hi => ?_, fun i hi j hj hij => ?_,
    fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [p.getVert_zero]
      exact hx
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hG _ _ (p.adj_getVert_succ (by omega : j < p.length))).2.1
  · exact hp.getVert_injOn hi hj hij
  · exact (hG _ _ (p.adj_getVert_succ hi)).2.2

/-- What is used of the winding function, for a closed path given on `0, ..., m`. -/
private theorem ci_winding (h1 : rowT1) (m : ℕ) (g : ℕ → Z2) (hm : 3 ≤ m)
    (inj : ∀ i < m, ∀ j < m, g i = g j → i = j) (adj : ∀ i < m, (zd 2).Adj (g i) (g (i + 1))) (hc : g m = g 0) :
    ∃ W : Z2 → ℤ, (∀ v, (∀ i < m, g i ≠ v) → ∀ q : Fin 4, W (Loop.face v q) = W v) ∧
      (∀ f, ∀ i < m, g i = f + step 1 + step 0 → g (i + 1) = f + step 1 → W (f + step 1) ≠ W f) ∧
      ∀ f : Z2, (∀ i < m, g i 1 ≤ f 1) → W f = 0 := by
  haveI : NeZero m := ⟨by omega⟩
  have hs : ∀ k : ZMod m, g ((k + 1).val) = g (k.val + 1) := fun k => by
    have hk := ZMod.val_lt k
    have h1' : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
    rw [ZMod.val_add, h1']
    rcases Nat.lt_or_ge (k.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have e : k.val + 1 = m := by omega
      rw [e, Nat.mod_self, hc]
  obtain ⟨W, w0, -, w2, -, -, w5, -⟩ := h1 m (fun k => g k.val) hm
    (fun k l h => ZMod.val_injective m (inj _ (ZMod.val_lt k) _ (ZMod.val_lt l) h))
    (fun k => by
      show (zd 2).Adj (g k.val) (g ((k + 1).val))
      rw [hs k]
      exact adj _ (ZMod.val_lt k))
  refine ⟨W, fun v hv q => w0 v ?_ q, fun f i hi e1 e2 => (w2 f).2 ⟨(i : ZMod m), Or.inr ⟨?_, ?_⟩⟩, fun f hf => w5 f ?_⟩
  · rintro ⟨k, hk⟩
    exact hv _ (ZMod.val_lt k) hk
  · show g ((i : ZMod m).val) = _
    rw [ZMod.val_natCast_of_lt hi, e1]
  · show g (((i : ZMod m) + 1).val) = _
    rw [hs, ZMod.val_natCast_of_lt hi, e2]
  · exact fun k => hf _ (ZMod.val_lt k)

/-- Going up in a column off the path does not change the winding function. -/
private theorem ci_up {W : Z2 → ℤ} {O : Z2 → Prop} (hW : ∀ v, O v → ∀ q : Fin 4, W (Loop.face v q) = W v) (z : Z2)
    (n : ℕ) (h : ∀ k : ℕ, 0 < k → k ≤ n → O ![z 0, z 1 + k]) : W ![z 0, z 1 + n] = W z := by
  induction n with
  | zero =>
    have e : (![z 0, z 1 + ((0 : ℕ) : ℤ)] : Z2) = z := ci_ext (by simp) (by simp)
    rw [e]
  | succ n ih =>
    have e : Loop.face (![z 0, z 1 + ((n + 1 : ℕ) : ℤ)] : Z2) 3 = ![z 0, z 1 + n] :=
      ci_ext (by simp [Loop.face]) (by simp [Loop.face]; ring)
    rw [← hW _ (h (n + 1) (by omega) le_rfl) 3, e]
    exact ih fun k h0 hk => h k h0 (by omega)

/-- **T3.** Two disjoint connected sets cannot interlace among column tops. -/
theorem rowT3_of (h1 : rowT1) : rowT3 := by
  intro P N hP hN hdis a b c d hab hbc hcd ha hb hc hd top
  have hPN : ∀ z, z ∈ P → z ∈ N → False := fun z h h' => Set.disjoint_left.1 hdis h h'
  have topb : ∀ z : Z2, z 0 = b 0 → b 1 < z 1 → z ∉ P ∪ N := fun z h0 h => by
    have := top b (by simp) (z 1) h
    rwa [show (![b 0, z 1] : Z2) = z from ci_ext h0.symm rfl] at this
  have topd : ∀ z : Z2, z 0 = d 0 → d 1 < z 1 → z ∉ P ∪ N := fun z h0 h => by
    have := top d (by simp) (z 1) h
    rwa [show (![d 0, z 1] : Z2) = z from ci_ext h0.symm rfl] at this
  obtain ⟨Lp, hLp⟩ := ci_bounded hb (hP b hb d hd)
  obtain ⟨Ln, hLn⟩ := ci_bounded hc (hN c hc a ha)
  obtain ⟨L, l1, l2, la, lb, lc, ld⟩ : ∃ L : ℤ, Lp ≤ L ∧ Ln ≤ L ∧ a 1 < L ∧ b 1 < L ∧ c 1 < L ∧ d 1 < L := by
    refine ⟨|Lp| + |Ln| + |a 1| + |b 1| + |c 1| + |d 1| + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [le_abs_self Lp, le_abs_self Ln, le_abs_self (a 1), le_abs_self (b 1), le_abs_self (c 1),
      le_abs_self (d 1), abs_nonneg Lp, abs_nonneg Ln, abs_nonneg (a 1), abs_nonneg (b 1), abs_nonneg (c 1),
      abs_nonneg (d 1)]
  let Q : Set Z2 := {z | (z ∈ P ∧ z 1 < L) ∨ (z 0 = b 0 ∧ b 1 ≤ z 1 ∧ z 1 ≤ L) ∨ (z 0 = d 0 ∧ d 1 ≤ z 1 ∧ z 1 ≤ L)}
  -- the simple path from above `b` to above `d`
  have column : ∀ z : Z2, z 1 < L → (∀ t : ℤ, z 1 ≤ t → t ≤ L → (![z 0, t] : Z2) ∈ Q) →
      Relation.ReflTransGen (CiStep Q) z ![z 0, L] := fun z hz h => by
    have := ci_column z (L - z 1).toNat fun k hk => h (z 1 + k) (by omega) (by omega)
    rwa [show z 1 + ((L - z 1).toNat : ℤ) = L by omega] at this
  have rb := column b lb fun t h h' => Or.inr (Or.inl ⟨rfl, h, h'⟩)
  have rd := column d ld fun t h h' => Or.inr (Or.inr ⟨rfl, h, h'⟩)
  have rp : Relation.ReflTransGen (CiStep Q) b d :=
    Relation.ReflTransGen.mono (fun x y h => ⟨Or.inl h.1, Or.inl h.2.1, h.2.2⟩) _ _ (hLp L l1)
  have hB : (![b 0, L] : Z2) ∈ Q := Or.inr (Or.inl ⟨rfl, lb.le, le_rfl⟩)
  obtain ⟨l, v, v0, vl, vQ, vinj, vadj⟩ :=
    ci_simple hB (((ci_reverse Q rb).trans rp).trans rd)
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · have := congrFun (v0.symm.trans vl) 0
      simp at this
      omega
    · exact h
  -- the closed path
  let g : ℕ → Z2 := fun i => if i ≤ l then v i else ![d 0 - ((i : ℤ) - l), L]
  have g1 : ∀ i ≤ l, g i = v i := fun i hi => if_pos hi
  have g2 : ∀ i, l ≤ i → g i = ![d 0 - ((i : ℤ) - l), L] := fun i hi => by
    rcases hi.eq_or_lt with rfl | h
    · rw [g1 _ le_rfl, vl, sub_self, sub_zero]
    · exact if_neg (by omega)
  have g20 : ∀ i, l ≤ i → g i 0 = d 0 - ((i : ℤ) - l) := fun i hi => by rw [g2 i hi]; rfl
  have g21 : ∀ i, l ≤ i → g i 1 = L := fun i hi => by rw [g2 i hi]; rfl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = l + (d 0 - b 0) := ⟨(l + (d 0 - b 0)).toNat, by omega⟩
  have hQL : ∀ z ∈ Q, z 1 ≤ L ∧ (z 1 = L → z 0 = b 0 ∨ z 0 = d 0) := by
    rintro z (⟨-, h⟩ | ⟨h, -, h'⟩ | ⟨h, -, h'⟩)
    · exact ⟨h.le, fun e => absurd e h.ne⟩
    · exact ⟨h', fun _ => Or.inl h⟩
    · exact ⟨h', fun _ => Or.inr h⟩
  have gQ : ∀ i < m, (i ≤ l ∧ g i ∈ Q) ∨ (l < i ∧ g i 1 = L ∧ b 0 < g i 0 ∧ g i 0 < d 0) := fun i hi => by
    rcases Nat.lt_or_ge l i with h | h
    · refine Or.inr ⟨h, g21 i h.le, ?_, ?_⟩ <;> rw [g20 i h.le] <;> omega
    · exact Or.inl ⟨h, by rw [g1 i h]; exact vQ i h⟩
  have inj : ∀ i < m, ∀ j < m, g i = g j → i = j := by
    intro i hi j hj e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    rcases gQ i hi with ⟨h, q⟩ | ⟨h, k1, k2, k3⟩ <;> rcases gQ j hj with ⟨h', q'⟩ | ⟨h', k1', k2', k3'⟩
    · rw [g1 i h, g1 j h'] at e
      exact vinj i h j h' e
    · rcases (hQL _ q).2 (e1.trans k1') with h0 | h0 <;> omega
    · rcases (hQL _ q').2 (e1.symm.trans k1) with h0 | h0 <;> omega
    · rw [g20 i h.le, g20 j h'.le] at e0
      omega
  have adj : ∀ i < m, (zd 2).Adj (g i) (g (i + 1)) := by
    intro i hi
    rcases Nat.lt_or_ge i l with h | h
    · rw [g1 i h.le, g1 (i + 1) h]
      exact vadj i h
    · rw [ci_adj, g20 i h, g20 (i + 1) (by omega), g21 i h, g21 (i + 1) (by omega), sub_self, abs_zero, add_zero,
        show d 0 - ((i : ℤ) - l) - (d 0 - (((i + 1 : ℕ) : ℤ) - l)) = 1 by push_cast; ring, abs_one]
  have closed : g m = g 0 := by
    rw [g2 m (by omega), g1 0 (by omega), v0, show d 0 - ((m : ℤ) - l) = b 0 by omega]
  obtain ⟨W, w0, w1, w2⟩ := ci_winding h1 m g (by omega) inj adj closed
  have off : ∀ z : Z2, z ∉ Q → ¬ (z 1 = L ∧ b 0 < z 0 ∧ z 0 < d 0) → ∀ i < m, g i ≠ z := by
    rintro z hz hz' i hi rfl
    rcases gQ i hi with ⟨-, q⟩ | ⟨-, q⟩
    · exact hz q
    · exact hz' q
  have high : ∀ f : Z2, f 1 = L → W f = 0 := fun f hf => w2 f fun i hi => by
    rcases gQ i hi with ⟨-, q⟩ | ⟨-, q, -⟩
    · exact (hQL _ q).1.trans hf.ge
    · exact (q.trans hf.symm).le
  -- the path in `N` keeps the winding function
  have hNQ : ∀ z ∈ N, z ∉ Q := by
    rintro z hz (⟨h, -⟩ | ⟨h, h', -⟩ | ⟨h, h', -⟩)
    · exact hPN z h hz
    · rcases h'.eq_or_lt with e | e
      · exact hPN z (by rwa [show z = b from ci_ext h e.symm]) hz
      · exact topb z h e (Or.inr hz)
    · rcases h'.eq_or_lt with e | e
      · exact hPN z (by rwa [show z = d from ci_ext h e.symm]) hz
      · exact topd z h e (Or.inr hz)
  have hca : W a = W c := by
    have key : ∀ y, Relation.ReflTransGen (CiStep {z | z ∈ N ∧ z 1 < L}) c y → W y = W c := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail x y _ hxy ih =>
        obtain ⟨hx, hy, hadj⟩ := hxy
        obtain ⟨q, rfl⟩ := Outer.exists_step_of_adj hadj
        have ox := w0 x (off x (hNQ x hx.1) fun h => absurd h.1 hx.2.ne) q
        have oy := w0 _ (off _ (hNQ _ hy.1) fun h => absurd h.1 hy.2.ne) (q + 1)
        rw [Loop.face_step] at oy
        rw [← ih, ← ox, ← oy]
    exact key a (hLn L l2)
  -- the column above `a` does not meet the closed path
  have colQ : ∀ z ∈ ({a, b, c, d} : Set Z2), z 0 ≠ b 0 → z 0 ≠ d 0 → ∀ t : ℤ, z 1 < t → (![z 0, t] : Z2) ∉ Q := by
    rintro z hz hzb hzd t ht (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact top z hz t ht (Or.inl h)
    · exact hzb h
    · exact hzd h
  have hWa : W a = 0 := by
    rw [← ci_up (O := fun z => ∀ i < m, g i ≠ z) w0 a (L - a 1).toNat fun k h0 hk =>
      off _ (colQ a (by simp) (by omega) (by omega) _ (by omega)) fun h => by
        have h2 : b 0 < a 0 := h.2.1
        omega]
    exact high _ (show a 1 + ((L - a 1).toNat : ℤ) = L by omega)
  -- the column above `c` meets it in the horizontal line only
  have hWc : W ![c 0, L - 1] = W c := by
    have := ci_up (O := fun z => ∀ i < m, g i ≠ z) w0 c (L - 1 - c 1).toNat fun k h0 hk =>
      off _ (colQ c (by simp) (by omega) (by omega) _ (by omega)) fun h => by
        have h2 : c 1 + (k : ℤ) = L := h.1
        omega
    rwa [show c 1 + ((L - 1 - c 1).toNat : ℤ) = L - 1 by omega] at this
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = l + (d 0 - c 0 - 1) := ⟨(l + (d 0 - c 0 - 1)).toNat, by omega⟩
  have e0 : (![c 0, L - 1] : Z2) + step 1 = ![c 0, L] := ci_ext (by simp [step]) (by simp [step])
  refine w1 ![c 0, L - 1] i (by omega) ?_ ?_ ?_
  · rw [e0, g2 i (by omega)]
    refine ci_ext ?_ (by simp [step])
    show d 0 - ((i : ℤ) - l) = c 0 + 1
    omega
  · rw [e0, g2 (i + 1) (by omega)]
    refine ci_ext ?_ rfl
    show d 0 - (((i + 1 : ℕ) : ℤ) - l) = c 0
    push_cast
    omega
  · rw [e0, high _ rfl, hWc, ← hca, hWa]

end FinalRotors

#print axioms FinalRotors.rowT3_of
