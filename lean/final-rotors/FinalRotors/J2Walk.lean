/-
Helpers for the chords and circulations of the disk lemma: steps and edges, closed walks and their orientation,
and the list of switches.
-/
import FinalRotors.J2P

namespace FinalRotors.J2W

open AlignedRotor AlignedRotor.Circuit

/-! ### Steps and edges -/

/-- The orientation of the step `d` on its edge. -/
def sg (d : Fin 4) : ℤ := if d = 0 ∨ d = 1 then 1 else -1

lemma flowZ_eq (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) :
    flowZ F x d = sg d * F (edgeOf x d).2 (edgeOf x d).1 := by
  fin_cases d <;> simp [flowZ, edgeOf, sg]

lemma stepVal_eq (F : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal F x d = (sg d : ℝ) * F (edgeOf x d).2 (edgeOf x d).1 := by
  fin_cases d <;> simp [stepVal, edgeOf, sg]

lemma sg_mul_self (d : Fin 4) : sg d * sg d = 1 := by revert d; decide

lemma sg_add_two (d : Fin 4) : sg (d + 2) = -sg d := by revert d; decide

lemma sg_abs (d : Fin 4) : sg d = 1 ∨ sg d = -1 := by revert d; decide

lemma step_injective4 (d e : Fin 4) : step d = step e → d = e := by revert d e; decide

lemma edgeOf_form (x : Z2) (d : Fin 4) :
    edgeOf x d = (if d = 0 ∨ d = 1 then x else x + step d, if d = 0 ∨ d = 2 then 0 else 1) := by
  have h2 : x + step 2 = x - unitStep 0 := by
    rw [show step 2 = -unitStep 0 by decide]; abel
  have h3 : x + step 3 = x - unitStep 1 := by
    rw [show step 3 = -unitStep 1 by decide]; abel
  fin_cases d <;> simp [edgeOf, h2, h3]

/-! ### The arc -/

lemma arc_inside {X : DiskData} (G : X.Good) {j : ℕ} (h0 : 0 < j) (h1 : j < X.n) : X.c j ∈ X.inside :=
  G.ends.2.2 j h0 h1

lemma arc_ne {X : DiskData} (G : X.Good) {i j : ℕ} (hi : i ≤ X.n) (hj : j ≤ X.n) (h : X.c i = X.c j) :
    i = j :=
  G.inj (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj) h

lemma arc_no_reversal {X : DiskData} (G : X.Good) {j : ℕ} (h0 : 0 < j) (h1 : j < X.n) :
    X.d j ≠ X.d (j - 1) + 2 := by
  intro h
  have a := G.next (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at a
  have b := G.next j h1
  rw [h, a, step_step_add_two] at b
  have := arc_ne G (i := j + 1) (j := j - 1) (by omega) (by omega) b
  omega

lemma arc_edge_inj {X : DiskData} (G : X.Good) {i j : ℕ} (hi : i < X.n) (hj : j < X.n)
    (h : edgeOf (X.c i) (X.d i) = edgeOf (X.c j) (X.d j)) : i = j := by
  rcases edgeOf_eq h with ⟨a, -⟩ | ⟨a, b⟩
  · exact arc_ne G (by omega) (by omega) a
  · rw [← G.next i hi] at a
    have e := arc_ne G (i := j) (j := i + 1) (by omega) (by omega) a
    have c := G.next j hj
    rw [b, a, G.next i hi, step_step_add_two] at c
    have := arc_ne G (i := j + 1) (j := i) (by omega) (by omega) c
    omega

lemma C_arc {X : DiskData} (G : X.Good) {j : ℕ} (hj : j < X.n) :
    X.C (edgeOf (X.c j) (X.d j)).2 (edgeOf (X.c j) (X.d j)).1 = sg (X.d j) := by
  unfold DiskData.C
  rw [Finset.sum_eq_single j]
  · rw [if_pos (by rfl)]; rfl
  · intro i hi hij
    rw [if_neg]
    intro h
    exact hij (arc_edge_inj G (Finset.mem_range.1 hi) hj (h.trans rfl))
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

lemma C_off {X : DiskData} {x : Z2} {d : Fin 4} (h : ∀ j < X.n, edgeOf (X.c j) (X.d j) ≠ edgeOf x d) :
    X.C (edgeOf x d).2 (edgeOf x d).1 = 0 := by
  unfold DiskData.C
  refine Finset.sum_eq_zero fun j hj => if_neg fun e => ?_
  exact h j (Finset.mem_range.1 hj) (e.trans rfl)

/-! ### Closed walks -/

/-- A simple closed walk or its reverse is a `Loop`, after a rotation. -/
theorem loop_of_closed {m : ℕ} [NeZero m] (h3 : 3 ≤ m) (x : ZMod m → Z2) (d : ZMod m → Fin 4)
    (inj : Function.Injective x) (next : ∀ k, x (k + 1) = x k + step (d k)) :
    ∃ k0 : ZMod m,
      (∃ l : Loop m, (∀ k, l.x k = x (k + k0)) ∧ ∀ k, l.d k = d (k + k0)) ∨
      (∃ l : Loop m, (∀ k, l.x k = x (k0 - k)) ∧ ∀ k, l.d k = d (k0 - k - 1) + 2) := by
  classical
  obtain ⟨k1, -, h1⟩ := Finset.exists_min_image Finset.univ (fun k => x k 1) Finset.univ_nonempty
  obtain ⟨k0, hk0, h0⟩ := Finset.exists_min_image (Finset.univ.filter fun k => x k 1 = x k1 1)
    (fun k => x k 0) ⟨k1, by simp⟩
  have e1 : x k0 1 = x k1 1 := (Finset.mem_filter.1 hk0).2
  have low : ∀ k, x k0 1 ≤ x k 1 := fun k => e1 ▸ h1 k (Finset.mem_univ _)
  have left : ∀ k, x k 1 = x k0 1 → x k0 0 ≤ x k 0 := fun k hk =>
    h0 k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.trans e1⟩)
  have s0 : step 0 0 = 1 ∧ step 0 1 = 0 ∧ step 1 0 = 0 ∧ step 1 1 = 1 ∧ step 2 0 = -1 ∧ step 2 1 = 0 ∧
      step 3 0 = 0 ∧ step 3 1 = -1 := by decide
  obtain ⟨a00, a01, a10, a11, a20, a21, a30, a31⟩ := s0
  have four : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have two : (2 : ZMod m) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod m) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd two_pos this
    omega
  have out : d k0 = 0 ∨ d k0 = 1 := by
    have n := next k0
    rcases four (d k0) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at n
      have n0 := congrFun n 0
      have n1 := congrFun n 1
      rw [Pi.add_apply, a20] at n0
      rw [Pi.add_apply, a21, add_zero] at n1
      have := left _ n1
      omega
    · rw [h] at n
      have n1 := congrFun n 1
      rw [Pi.add_apply, a31] at n1
      have := low (k0 + 1)
      omega
  refine ⟨k0, ?_⟩
  rcases out with h | h
  · refine Or.inl ⟨⟨h3, fun k => x (k + k0), fun k => d (k + k0), ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · exact fun a b e => add_right_cancel (inj e)
    · intro k
      rw [show k + 1 + k0 = k + k0 + 1 by ring, next]
    · intro k
      simp only [zero_add]
      exact low _
    · intro k hk
      simp only [zero_add] at hk ⊢
      exact left _ hk
    · simp only [zero_add]; exact h
  · have back : d (k0 - 1) = 2 := by
      have n := next (k0 - 1)
      rw [sub_add_cancel] at n
      rcases four (d (k0 - 1)) with c | c | c | c
      · rw [c] at n
        have n0 := congrFun n 0
        have n1 := congrFun n 1
        rw [Pi.add_apply, a00] at n0
        rw [Pi.add_apply, a01, add_zero] at n1
        have := left _ n1.symm
        omega
      · rw [c] at n
        have n1 := congrFun n 1
        rw [Pi.add_apply, a11] at n1
        have := low (k0 - 1)
        omega
      · exact c
      · exfalso
        rw [c] at n
        have n' := next k0
        rw [h] at n'
        have : x (k0 + 1) = x (k0 - 1) := by
          rw [n', n, add_assoc, show step 3 + step 1 = 0 by decide, add_zero]
        have := inj this
        exact two (by linear_combination this)
    refine Or.inr ⟨⟨h3, fun k => x (k0 - k), fun k => d (k0 - k - 1) + 2, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · exact fun a b e => sub_right_injective (inj e)
    · intro k
      have n := next (k0 - k - 1)
      rw [sub_add_cancel] at n
      rw [show k0 - (k + 1) = k0 - k - 1 by ring, n, step_step_add_two]
    · intro k
      simp only [sub_zero]
      exact low _
    · intro k hk
      simp only [sub_zero] at hk ⊢
      exact left _ hk
    · simp only [sub_zero]
      rw [back]; decide

/-- Two paths that meet only at their ends give a closed walk. -/
theorem closed_glue (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (P Q : ℕ → Z2) (e f : ℕ → Fin 4)
    (hP : ∀ i < p, P (i + 1) = P i + step (e i)) (hQ : ∀ i < q, Q (i + 1) = Q i + step (f i))
    (h1 : P p = Q 0) (h2 : Q q = P 0) (hPi : Set.InjOn P (Set.Iio p)) (hQi : Set.InjOn Q (Set.Iio q))
    (hPQ : ∀ i < p, ∀ j < q, P i ≠ Q j) :
    ∃ (x : ZMod (p + q) → Z2) (d : ZMod (p + q) → Fin 4), Function.Injective x ∧
      (∀ k, x (k + 1) = x k + step (d k)) ∧
      (∀ k, (∃ i < p, x k = P i ∧ d k = e i) ∨ (∃ i < q, x k = Q i ∧ d k = f i)) ∧
      (x 0 = P 0 ∧ d 0 = e 0 ∧ d (-1) = f (q - 1)) ∧
      (x (p : ZMod (p + q)) = Q 0 ∧ d (p : ZMod (p + q)) = f 0 ∧ d ((p : ZMod (p + q)) - 1) = e (p - 1)) := by
  have : NeZero (p + q) := ⟨by omega⟩
  have : Fact (1 < p + q) := ⟨by omega⟩
  set x : ZMod (p + q) → Z2 := fun k => if k.val < p then P k.val else Q (k.val - p) with hx
  set d : ZMod (p + q) → Fin 4 := fun k => if k.val < p then e k.val else f (k.val - p) with hd
  have vlt : ∀ k : ZMod (p + q), k.val < p + q := fun k => ZMod.val_lt k
  have vp : ((p : ℕ) : ZMod (p + q)).val = p := ZMod.val_natCast_of_lt (by omega)
  have vm : (-1 : ZMod (p + q)).val = p + q - 1 := by
    have h : ((p + q - 1 : ℕ) : ZMod (p + q)) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    rw [← h, ZMod.val_natCast_of_lt (by omega)]
  have vpm : ((p : ZMod (p + q)) - 1).val = p - 1 := by
    have h : ((p - 1 : ℕ) : ZMod (p + q)) = (p : ZMod (p + q)) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← h, ZMod.val_natCast_of_lt (by omega)]
  refine ⟨x, d, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    apply ZMod.val_injective
    simp only [hx] at h
    have ha := vlt a
    have hb := vlt b
    split_ifs at h with c1 c2 c2
    · exact hPi c1 c2 h
    · exact absurd h (hPQ _ c1 _ (by omega))
    · exact absurd h.symm (hPQ _ c2 _ (by omega))
    · have := hQi (show a.val - p ∈ Set.Iio q by rw [Set.mem_Iio]; omega)
        (show b.val - p ∈ Set.Iio q by rw [Set.mem_Iio]; omega) h
      omega
  · intro k
    have hk := vlt k
    have v1 : (k + 1).val = if k.val + 1 < p + q then k.val + 1 else 0 := by
      rw [ZMod.val_add, ZMod.val_one]
      split_ifs with c
      · exact Nat.mod_eq_of_lt c
      · rw [show k.val + 1 = p + q by omega, Nat.mod_self]
    simp only [hx, hd, v1]
    by_cases c : k.val + 1 < p + q
    · simp only [if_pos c]
      by_cases c1 : k.val < p
      · by_cases c2 : k.val + 1 < p
        · rw [if_pos c2, if_pos c1, if_pos c1, hP _ c1]
        · rw [if_neg c2, if_pos c1, if_pos c1, ← hP _ c1, show k.val + 1 - p = 0 by omega,
            show k.val + 1 = p by omega, h1]
      · rw [if_neg (by omega), if_neg c1, if_neg c1, show k.val + 1 - p = k.val - p + 1 by omega,
          hQ _ (by omega)]
    · simp only [if_neg c, if_pos hp]
      have c1 : ¬ k.val < p := by omega
      rw [if_neg c1, if_neg c1, ← hQ _ (by omega), show k.val - p + 1 = q by omega, h2]
  · intro k
    have hk := vlt k
    by_cases c : k.val < p
    · exact Or.inl ⟨k.val, c, by simp [hx, c], by simp [hd, c]⟩
    · exact Or.inr ⟨k.val - p, by omega, by simp [hx, c], by simp [hd, c]⟩
  · refine ⟨by simp [hx, hp], by simp [hd, hp], ?_⟩
    simp only [hd, vm]
    rw [if_neg (by omega)]
    congr 1
    omega
  · refine ⟨by simp [hx, vp], by simp [hd, vp], ?_⟩
    simp only [hd, vpm]
    rw [if_pos (by omega)]

/-! ### The switches -/

lemma sector_ne : ∀ (s : Bool) (dp f o : Fin 4), o ∈ sectorDirs s dp f → o ≠ f ∧ o ≠ dp + 2 := by decide

lemma switches_mem {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a : ℕ}
    (ha : a < (switches X H t s).length) :
    0 < (sw X H t s a).1 ∧ (sw X H t s a).1 ≤ X.n - 1 ∧
      (sw X H t s a).2 ∈ sectorDirs s (X.d ((sw X H t s a).1 - 1)) (X.d (sw X H t s a).1) := by
  have h : sw X H t s a ∈ switches X H t s := by
    unfold sw
    rw [← List.getElem_eq_getD (h := ha)]
    exact List.getElem_mem ha
  unfold switches at h
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
  obtain ⟨k, hk, e⟩ := List.mem_map.1 h
  have hj' := List.mem_range'_1.1 hj
  rw [← e]
  refine ⟨by dsimp only; omega, by dsimp only; omega, (List.mem_filter.1 hk).1⟩

lemma switches_sorted (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) :
    (switches X H t s).Pairwise fun u v => u.1 ≤ v.1 := by
  unfold switches
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => le_rfl
  · refine (List.pairwise_lt_range' (s := 1) (n := X.n - 1)).imp ?_
    intro a b hab u hu v hv
    obtain ⟨_, _, e1⟩ := List.mem_map.1 hu
    obtain ⟨_, _, e2⟩ := List.mem_map.1 hv
    rw [← e1, ← e2]
    exact hab.le

lemma sw_mono {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a b : ℕ} (hab : a ≤ b)
    (hb : b < (switches X H t s).length) : (sw X H t s a).1 ≤ (sw X H t s b).1 := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · unfold sw
    rw [← List.getElem_eq_getD (h := h.trans hb), ← List.getElem_eq_getD (h := hb)]
    exact List.pairwise_iff_getElem.1 (switches_sorted X H t s) a b (h.trans hb) hb h

/-! ### Chords -/

/-- What every chord gives, for any level: its steps start inside and use no edge of the arc. -/
structure ChordFacts (X : DiskData) (γ : Walk) : Prop where
  inside : ∀ i < γ.len, γ.w i ∈ X.inside
  off : ∀ i < γ.len, ∀ j < X.n, edgeOf (X.c j) (X.d j) ≠ edgeOf (γ.w i) (γ.e i)

lemma chord_facts {X : DiskData} (G : X.Good) {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a b : ℕ} {γ : Walk}
    (h : IsChord X H t s a b γ) (ha : a < (switches X H t s).length) : ChordFacts X γ := by
  obtain ⟨j0, j1, jm⟩ := switches_mem ha
  have jn : (sw X H t s a).1 < X.n := by have := G.two; omega
  have hne := sector_ne _ _ _ _ jm
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, h.start.1]; exact arc_inside G j0 jn
    · exact (h.off i h0 hi).1
  · rcases edgeOf_eq e with ⟨c, d⟩ | ⟨c, d⟩
    · replace c := c.symm
      replace d := d.symm
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, h.start.1] at c
        rw [h0, h.start.2] at d
        have := arc_ne G (by omega) (by omega) c
        rw [← this] at d
        exact hne.1 d
      · exact (h.off i h0 hi).2 j hj.le c
    · rw [← G.next j hj] at c
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, h.start.1] at c
        rw [h0, h.start.2] at d
        have := arc_ne G (by omega) (by omega) c
        rw [this] at hne
        exact hne.2 (by rw [show j + 1 - 1 = j by omega]; exact d)
      · exact (h.off i h0 hi).2 (j + 1) (by omega) c

end FinalRotors.J2W
