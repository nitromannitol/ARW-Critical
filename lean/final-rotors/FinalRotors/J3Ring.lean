/-
Symmetry in final rotors: four paths of faces, each ending where the next begins, are
one closed path, and a closed path of faces can be taken as a counterclockwise circuit.
-/
import FinalRotors.J3
import FinalRotors.J2Walk

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

/-- Two paths that meet only where the first ends and the second begins, as one. -/
private lemma two_paths (A B : FPath) (h : A.x A.n = B.x 0) (hAB : A.faces ∩ B.faces ⊆ {B.x 0}) :
    ∃ (P : ℕ → Z2) (e : ℕ → Fin 4),
      (∀ i < A.n + B.n, P (i + 1) = P i + step (e i)) ∧ Set.InjOn P (Set.Iio (A.n + B.n)) ∧
      P 0 = A.x 0 ∧ P (A.n + B.n) = B.x B.n ∧
      (∀ i < A.n + B.n,
        (∃ t < A.n, P i = A.x t ∧ e i = A.d t) ∨ (∃ t < B.n, P i = B.x t ∧ e i = B.d t)) ∧
      (∀ t < A.n, ∃ i < A.n + B.n, P i = A.x t ∧ e i = A.d t) ∧
      (∀ t < B.n, ∃ i < A.n + B.n, P i = B.x t ∧ e i = B.d t) := by
  set P : ℕ → Z2 := fun i => if i < A.n then A.x i else B.x (i - A.n) with hP
  set e : ℕ → Fin 4 := fun i => if i < A.n then A.d i else B.d (i - A.n) with he
  have P1 : ∀ i < A.n, P i = A.x i ∧ e i = A.d i := fun i hi => ⟨if_pos hi, if_pos hi⟩
  have P2 : ∀ t, P (A.n + t) = B.x t ∧ e (A.n + t) = B.d t := by
    intro t
    have h1 : ¬ A.n + t < A.n := by omega
    simp only [hP, he, if_neg h1, Nat.add_sub_cancel_left, and_self]
  have split : ∀ i, i < A.n ∨ ∃ t, i = A.n + t := by
    intro i
    rcases lt_or_ge i A.n with hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨i - A.n, by omega⟩
  have cross : ∀ i < A.n, ∀ t < B.n, A.x i ≠ B.x t := by
    intro i hi t _ hit
    have m : A.x i ∈ A.faces ∩ B.faces :=
      ⟨⟨i, Set.mem_Iic.2 hi.le, rfl⟩, ⟨t, Set.mem_Iic.2 (by omega), hit.symm⟩⟩
    have h1 : A.x i = A.x A.n := (hAB m).trans h.symm
    have := A.inj (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 le_rfl) h1
    omega
  refine ⟨P, e, ?_, ?_, (P1 0 A.pos).1, (P2 B.n).1, ?_, ?_, ?_⟩
  · intro i hi
    rcases split i with h1 | ⟨t, rfl⟩
    · have nxt : P (i + 1) = A.x (i + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt h1) with h2 | h2
        · exact (P1 _ h2).1
        · have h3 : i + 1 = A.n := h2
          rw [h3, h]
          exact (P2 0).1
      rw [nxt, (P1 i h1).1, (P1 i h1).2, A.next i h1]
    · rw [add_assoc, (P2 (t + 1)).1, (P2 t).1, (P2 t).2, B.next t (by omega)]
  · intro i hi j hj hij
    rw [Set.mem_Iio] at hi hj
    rcases split i with h1 | ⟨s, rfl⟩ <;> rcases split j with h2 | ⟨t, rfl⟩
    · rw [(P1 i h1).1, (P1 j h2).1] at hij
      exact A.inj (Set.mem_Iic.2 h1.le) (Set.mem_Iic.2 h2.le) hij
    · rw [(P1 i h1).1, (P2 t).1] at hij
      exact absurd hij (cross i h1 t (by omega))
    · rw [(P2 s).1, (P1 j h2).1] at hij
      exact absurd hij.symm (cross j h2 s (by omega))
    · rw [(P2 s).1, (P2 t).1] at hij
      rw [B.inj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hij]
  · intro i hi
    rcases split i with h1 | ⟨t, rfl⟩
    · exact Or.inl ⟨i, h1, P1 i h1⟩
    · exact Or.inr ⟨t, by omega, P2 t⟩
  · intro t ht
    exact ⟨t, by omega, P1 t ht⟩
  · intro t ht
    exact ⟨A.n + t, by omega, P2 t⟩

/-- A closed path that starts along a path, and leaves its sites only by its steps, follows it. -/
private lemma follows {N : ℕ} (x : ZMod N → Z2) (d : ZMod N → Fin 4)
    (next : ∀ k, x (k + 1) = x k + step (d k)) (o : ZMod N) (P : ℕ → Z2) (e : ℕ → Fin 4) (len : ℕ)
    (hP : ∀ i < len, P (i + 1) = P i + step (e i)) (h0 : x o = P 0 ∧ d o = e 0)
    (hd : ∀ k, ∀ i < len, x k = P i → d k = e i) :
    ∀ i < len, x (o + i) = P i ∧ d (o + i) = e i := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa using h0
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : x (o + (i + 1 : ℕ)) = P (i + 1) := by
      rw [Nat.cast_add_one, ← add_assoc, next, h1, h2, hP i (by omega)]
    exact ⟨h3, hd _ _ hi h3⟩

/-- Four paths, each ending where the next begins and otherwise disjoint, are one closed path. -/
theorem ringJoin_holds : ringJoin := by
  intro A B C D hab hbc hcd hda hAC hBD hAB hBC hCD hDA
  obtain ⟨P, e, Pn, Pi, P0, Pe, Pof, PA, PB⟩ := two_paths A B hab hAB
  obtain ⟨Q, f, Qn, Qi, Q0, Qe, Qof, QC, QD⟩ := two_paths C D hcd hCD
  have hA := A.pos
  have hB := B.pos
  have hC := C.pos
  have hD := D.pos
  have mem : ∀ (Z : FPath), ∀ t < Z.n, Z.x t ∈ Z.faces :=
    fun Z t ht => ⟨t, Set.mem_Iic.2 ht.le, rfl⟩
  have PQ : ∀ i < A.n + B.n, ∀ j < C.n + D.n, P i ≠ Q j := by
    intro i hi j hj hij
    rcases Pof i hi with ⟨t, ht, a, -⟩ | ⟨t, ht, a, -⟩ <;>
      rcases Qof j hj with ⟨s, hs, b, -⟩ | ⟨s, hs, b, -⟩ <;> rw [a, b] at hij
    · exact Set.disjoint_left.1 hAC (mem A t ht) (hij ▸ mem C s hs)
    · have h1 : D.x s = A.x 0 := hDA ⟨mem D s hs, hij ▸ mem A t ht⟩
      have := D.inj (Set.mem_Iic.2 hs.le) (Set.mem_Iic.2 le_rfl) (h1.trans hda.symm)
      omega
    · have h1 : B.x t = C.x 0 := hBC ⟨mem B t ht, hij ▸ mem C s hs⟩
      have := B.inj (Set.mem_Iic.2 ht.le) (Set.mem_Iic.2 le_rfl) (h1.trans hbc.symm)
      omega
    · exact Set.disjoint_left.1 hBD (mem B t ht) (hij ▸ mem D s hs)
  obtain ⟨x, d, inj, next, of, ⟨x0, d0, -⟩, ⟨xp, dp, -⟩⟩ :=
    J2W.closed_glue (A.n + B.n) (C.n + D.n) (by omega) (by omega) P Q e f Pn Qn
      (Pe.trans (hbc.trans Q0.symm)) (Qe.trans (hda.trans P0.symm)) Pi Qi PQ
  have : NeZero (A.n + B.n + (C.n + D.n)) := ⟨by omega⟩
  have fP := follows x d next 0 P e (A.n + B.n) Pn ⟨x0, d0⟩ (fun k i hi hk => by
    rcases of k with ⟨i', hi', a, b⟩ | ⟨j, hj, a, -⟩
    · rw [b, Pi (Set.mem_Iio.2 hi') (Set.mem_Iio.2 hi) (a.symm.trans hk)]
    · exact absurd (hk.symm.trans a) (PQ i hi j hj))
  have fQ := follows x d next ((A.n + B.n : ℕ) : ZMod (A.n + B.n + (C.n + D.n))) Q f (C.n + D.n)
    Qn ⟨xp, dp⟩ (fun k j hj hk => by
    rcases of k with ⟨i, hi, a, -⟩ | ⟨j', hj', a, b⟩
    · exact absurd (a.symm.trans hk) (PQ i hi j hj)
    · rw [b, Qi (Set.mem_Iio.2 hj') (Set.mem_Iio.2 hj) (a.symm.trans hk)])
  refine ⟨_, ⟨by omega, x, d, inj, next⟩, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨k, rfl⟩
      show crossedBy (x k) (d k) ∈ _
      rcases of k with ⟨i, hi, a, b⟩ | ⟨j, hj, a, b⟩
      · rcases Pof i hi with ⟨t, ht, a', b'⟩ | ⟨t, ht, a', b'⟩ <;> rw [a, b, a', b']
        · exact Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
      · rcases Qof j hj with ⟨t, ht, a', b'⟩ | ⟨t, ht, a', b'⟩ <;> rw [a, b, a', b']
        · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
        · exact Or.inr ⟨t, ht, rfl⟩
    · show _ ⊆ Set.range fun k => crossedBy (x k) (d k)
      have onP : ∀ i < A.n + B.n, crossedBy (P i) (e i) ∈
          Set.range fun k => crossedBy (x k) (d k) := by
        intro i hi
        refine ⟨0 + (i : ZMod (A.n + B.n + (C.n + D.n))), ?_⟩
        simp only [(fP i hi).1, (fP i hi).2]
      have onQ : ∀ j < C.n + D.n, crossedBy (Q j) (f j) ∈
          Set.range fun k => crossedBy (x k) (d k) := by
        intro j hj
        refine ⟨((A.n + B.n : ℕ) : ZMod (A.n + B.n + (C.n + D.n))) + j, ?_⟩
        simp only [(fQ j hj).1, (fQ j hj).2]
      rintro z (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · obtain ⟨i, hi, a, b⟩ := PA t ht
        simpa only [a, b] using onP i hi
      · obtain ⟨i, hi, a, b⟩ := PB t ht
        simpa only [a, b] using onP i hi
      · obtain ⟨i, hi, a, b⟩ := QC t ht
        simpa only [a, b] using onQ i hi
      · obtain ⟨i, hi, a, b⟩ := QD t ht
        simpa only [a, b] using onQ i hi
  · rintro _ ⟨k, rfl⟩
    show x k ∈ _
    rcases of k with ⟨i, hi, a, -⟩ | ⟨j, hj, a, -⟩
    · rcases Pof i hi with ⟨t, ht, a', -⟩ | ⟨t, ht, a', -⟩ <;> rw [a, a']
      · exact Or.inl (Or.inl (Or.inl (mem A t ht)))
      · exact Or.inl (Or.inl (Or.inr (mem B t ht)))
    · rcases Qof j hj with ⟨t, ht, a', -⟩ | ⟨t, ht, a', -⟩ <;> rw [a, a']
      · exact Or.inl (Or.inr (mem C t ht))
      · exact Or.inr (mem D t ht)

/-- A step and its reverse cross the same bond. -/
private lemma crossedBy_back (f : Z2) (d : Fin 4) :
    crossedBy (f + step d) (d + 2) = crossedBy f d := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp (decide := true) [crossedBy, s0, s1, s2, s3]

/-- A closed path can be started at its lowest, leftmost face and turned counterclockwise. -/
theorem ringLoop_holds : ringLoop := by
  intro n R
  have : NeZero n := ⟨by have := R.three; omega⟩
  obtain ⟨k0, ⟨l, hx, hd⟩ | ⟨l, hx, hd⟩⟩ := J2W.loop_of_closed R.three R.x R.d R.inj R.next
  · refine ⟨n, this, l, ?_, ?_⟩
    · have e : (fun i => crossedBy (l.x i) (l.d i))
          = (fun i => crossedBy (R.x i) (R.d i)) ∘ Equiv.addRight k0 := by
        funext i
        simp [hx, hd]
      unfold loopCrossed FaceRing.crossed
      rw [e, (Equiv.addRight k0).surjective.range_comp]
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, (hx k).symm⟩
  · refine ⟨n, this, l, ?_, ?_⟩
    · have e : (fun i => crossedBy (l.x i) (l.d i))
          = (fun i => crossedBy (R.x i) (R.d i)) ∘ Equiv.subLeft (k0 - 1) := by
        funext i
        have h1 : R.x (k0 - i) = R.x (k0 - i - 1) + step (R.d (k0 - i - 1)) := by
          rw [← R.next, sub_add_cancel]
        rw [hx, hd, h1, crossedBy_back, sub_right_comm]
        rfl
      unfold loopCrossed FaceRing.crossed
      rw [e, (Equiv.subLeft (k0 - 1)).surjective.range_comp]
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, (hx k).symm⟩

end FinalRotors

#print axioms FinalRotors.ringJoin_holds
#print axioms FinalRotors.ringLoop_holds
