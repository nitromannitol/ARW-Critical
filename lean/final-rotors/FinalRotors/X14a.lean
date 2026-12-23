/-
Symmetry in final rotors: a simple closed walk of the plane turns once.
Started at its lowest leftmost site and run in the sense whose first step goes east, it is a circuit of the kind
for which the sum of the turns is known. The walk of length two is checked by itself.
-/
import FinalRotors.F

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X14a

private lemma range_zmod {L : ℕ} [NeZero L] (F : ZMod L → ℤ) :
    ∑ i ∈ Finset.range L, F i = ∑ k : ZMod L, F k := by
  obtain ⟨p, rfl⟩ : ∃ p, L = p + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  change _ = ∑ k : Fin (p + 1), F k
  rw [← Fin.sum_univ_eq_sum_range (fun i => F (i : ZMod (p + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg F (ZMod.natCast_zmod_val (n := p + 1) k)

/-- A sum of a periodic function over one period, taken in another order. -/
private lemma reindex {L : ℕ} [NeZero L] (t : ℕ → ℤ) (pt : Function.Periodic t L) (σ : ZMod L ≃ ZMod L)
    (f : ℕ → ℕ) (hf : ∀ i : ℕ, (f i : ZMod L) = σ i) :
    ∑ i ∈ Finset.range L, t (f i) = ∑ i ∈ Finset.range L, t i := by
  have vt : ∀ n : ℕ, t (n : ZMod L).val = t n := fun n => by rw [ZMod.val_natCast, pt.map_mod_nat]
  calc ∑ i ∈ Finset.range L, t (f i) = ∑ i ∈ Finset.range L, t (σ (i : ZMod L)).val :=
        Finset.sum_congr rfl fun i _ => by rw [← hf, vt]
    _ = ∑ k : ZMod L, t (σ k).val := range_zmod (fun k => t (σ k).val)
    _ = ∑ k : ZMod L, t k.val := Equiv.sum_comp σ (fun k => t k.val)
    _ = ∑ i ∈ Finset.range L, t (i : ZMod L).val := (range_zmod (fun k => t k.val)).symm
    _ = ∑ i ∈ Finset.range L, t i := Finset.sum_congr rfl fun i _ => vt i

/-- The circuit case: the first site is the lowest leftmost one and the first step goes east. -/
private lemma loop_sum {L : ℕ} (hL : 3 ≤ L) (y : ℕ → Z2) (e : ℕ → Fin 4) (py : Function.Periodic y L)
    (pe : Function.Periodic e L) (next : ∀ n, y (n + 1) = y n + step (e n))
    (inj : ∀ n k, n < L → k < L → y n = y k → n = k) (low : ∀ n, y 0 1 ≤ y n 1)
    (left : ∀ n, y n 1 = y 0 1 → y 0 0 ≤ y n 0) (east : e 0 = 0) :
    ∑ i ∈ Finset.range L, turn (e i) (e (i + 1)) = 4 := by
  haveI : NeZero L := ⟨by omega⟩
  have vy : ∀ n : ℕ, y (n : ZMod L).val = y n := fun n => by rw [ZMod.val_natCast, py.map_mod_nat]
  have ve : ∀ n : ℕ, e (n : ZMod L).val = e n := fun n => by rw [ZMod.val_natCast, pe.map_mod_nat]
  have succ : ∀ k : ZMod L, ((k.val + 1 : ℕ) : ZMod L) = k + 1 := fun k => by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  let l : Loop L :=
    { three := hL
      x := fun k => y k.val
      d := fun k => e k.val
      inj := fun a b h => ZMod.val_injective L (inj _ _ (ZMod.val_lt a) (ZMod.val_lt b) h)
      next := fun k => by
        show y (k + 1).val = y k.val + step (e k.val)
        rw [← succ k, vy, next]
      low := fun k => by
        show y (0 : ZMod L).val 1 ≤ y k.val 1
        rw [ZMod.val_zero]; exact low _
      left := fun k h => by
        change y k.val 1 = y (0 : ZMod L).val 1 at h
        show y (0 : ZMod L).val 0 ≤ y k.val 0
        rw [ZMod.val_zero] at h ⊢; exact left _ h
      east := by
        show e (0 : ZMod L).val = 0
        rw [ZMod.val_zero, east] }
  have h := l.sum_turn
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun k => turn (l.d (k - 1)) (l.d k))] at h
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  rw [← h, ← range_zmod (fun k => turn (l.d k) (l.d (k + 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  show turn (e i) (e (i + 1)) = turn (e (i : ZMod L).val) (e ((i : ZMod L) + 1).val)
  have : (i : ZMod L) + 1 = ((i + 1 : ℕ) : ZMod L) := by push_cast; ring
  rw [this, ve, ve]

end X14a

open X14a in
theorem latticeLoopTurn_holds : latticeLoopTurn := by
  intro c
  obtain ⟨L, hLpos, x, d, next, dper, winding, simple⟩ := c
  dsimp only
  have z : ∀ h : Z2, mulG 0 h = 0 := fun h => by
    funext i; fin_cases i <;> simp [mulG]
  have py : Function.Periodic x L := fun n => by rw [winding, z, add_zero]
  have pd : Function.Periodic d L := dper
  have inj : ∀ n k, n < L → k < L → x n = x k → n = k := fun n k hn hk h =>
    simple n k hn hk ⟨0, by rw [z, add_zero]; exact h⟩
  have sa : ∀ a : Fin 4, step (a + 2) = -step a := by decide
  have sinj : ∀ a b : Fin 4, step a = step b → a = b := by decide
  have s_ne : ∀ a : Fin 4, step a ≠ 0 := by decide
  rcases (show L = 1 ∨ L = 2 ∨ 3 ≤ L by omega) with h1 | h2 | hL
  · have h := next 0
    rw [show x (0 + 1) = x 0 by rw [← h1]; exact py 0] at h
    exact absurd (left_eq_add.1 h) (s_ne _)
  · have h0 : x (0 + 2) = x 0 := by rw [← h2]; exact py 0
    have h : x 0 + (step (d 0) + step (d 1)) = x 0 := by
      rw [← add_assoc, ← next 0, ← next 1]; exact h0
    have hd1 : d 1 = d 0 + 2 := by
      apply sinj
      rw [sa]
      exact eq_neg_of_add_eq_zero_right (add_eq_left.1 h)
    have hd2 : d 2 = d 0 := by
      have := pd 0
      rwa [h2] at this
    left
    rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
    show turn (d 0) (d 1) + turn (d 1) (d 2) = 4
    rw [hd1, hd2]
    have key : ∀ a : Fin 4, turn a (a + 2) + turn (a + 2) a = 4 := by decide
    exact key _
  · haveI : NeZero L := ⟨by omega⟩
    have modinj : ∀ a b : ℕ, x a = x b → (a : ZMod L) = b := fun a b h =>
      (ZMod.natCast_eq_natCast_iff' a b L).2
        (inj _ _ (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) (by rw [py.map_mod_nat, py.map_mod_nat]; exact h))
    have two0 : (2 : ZMod L) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd two_pos this
      omega
    have cm : ((L - 1 : ℕ) : ZMod L) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have nr : ∀ n, d (n + 1) ≠ d n + 2 := by
      intro n h
      have h2 : x (n + 2) = x n := by
        rw [next (n + 1), next n, h, sa, add_neg_cancel_right]
      have := modinj _ _ h2
      rw [Nat.cast_add] at this
      exact two0 (by exact_mod_cast add_eq_left.1 this)
    set t : ℕ → ℤ := fun n => turn (d n) (d (n + 1)) with ht
    have pt : Function.Periodic t L := fun n => by
      simp only [ht]
      rw [pd, show n + L + 1 = n + 1 + L by ring, pd]
    show (∑ k ∈ Finset.range L, t k) = 4 ∨ (∑ k ∈ Finset.range L, t k) = -4
    -- the lowest leftmost site
    obtain ⟨n0, -, hmin⟩ := Finset.exists_min_image (Finset.range L) (fun n => toLex (x n 1, x n 0))
      (Finset.nonempty_range_iff.2 (by omega))
    have hlex : ∀ n, x n0 1 < x n 1 ∨ x n0 1 = x n 1 ∧ x n0 0 ≤ x n 0 := by
      intro n
      have h := hmin (n % L) (Finset.mem_range.2 (Nat.mod_lt _ hLpos))
      rw [py.map_mod_nat] at h
      exact Prod.Lex.toLex_le_toLex.1 h
    have low : ∀ n, x n0 1 ≤ x n 1 := fun n => by
      rcases hlex n with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    have left : ∀ n, x n 1 = x n0 1 → x n0 0 ≤ x n 0 := fun n hn => by
      rcases hlex n with h | ⟨-, h⟩
      · omega
      · exact h
    have s0 : step 0 0 = 1 ∧ step 0 1 = 0 := by decide
    have s1 : step 1 0 = 0 ∧ step 1 1 = 1 := by decide
    have s2 : step 2 0 = -1 ∧ step 2 1 = 0 := by decide
    have s3 : step 3 0 = 0 ∧ step 3 1 = -1 := by decide
    have four : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    -- the first step goes east or north
    have first : d n0 = 0 ∨ d n0 = 1 := by
      have e0 := congrFun (next n0) 0
      have e1 := congrFun (next n0) 1
      rw [Pi.add_apply] at e0 e1
      rcases four (d n0) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h, s2.1] at e0
        rw [h, s2.2, add_zero] at e1
        have := left _ e1
        omega
      · rw [h, s3.2] at e1
        have := low (n0 + 1)
        omega
    rcases first with hd | hd
    · left
      have h := loop_sum hL (fun n => x (n0 + n)) (fun n => d (n0 + n))
        (fun n => by show x (n0 + (n + L)) = x (n0 + n); rw [← add_assoc, py])
        (fun n => by show d (n0 + (n + L)) = d (n0 + n); rw [← add_assoc, pd])
        (fun n => next (n0 + n))
        (fun n k hn hk h => by
          have h' := modinj _ _ h
          rw [Nat.cast_add, Nat.cast_add, add_right_inj, ZMod.natCast_eq_natCast_iff'] at h'
          rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at h')
        (fun n => low _) (fun n h => left _ h) hd
      rw [← h]
      exact (reindex t pt (Equiv.addLeft (n0 : ZMod L)) (fun i => n0 + i)
        (fun i => by simp)).symm
    · right
      -- the step into the first site goes west
      set m : ℕ := n0 + (L - 1) with hm
      have hxm : x n0 = x m + step (d m) := by
        rw [← next, ← py n0]
        congr 1
        omega
      have back : d m = 2 := by
        have e0 := congrFun hxm 0
        have e1 := congrFun hxm 1
        rw [Pi.add_apply] at e0 e1
        rcases four (d m) with h | h | h | h
        · rw [h, s0.1] at e0
          rw [h, s0.2, add_zero] at e1
          have := left m e1.symm
          omega
        · rw [h, s1.2] at e1
          have := low m
          omega
        · exact h
        · have h31 : step 3 = -step 1 := by decide
          have : x m = x (n0 + 1) := by
            rw [next n0, hd, hxm, h, h31, neg_add_cancel_right]
          have := modinj _ _ this
          rw [hm, Nat.cast_add, Nat.cast_add, cm, Nat.cast_one, add_right_inj] at this
          exact absurd (show (2 : ZMod L) = 0 by linear_combination -this) two0
      have h := loop_sum hL (fun n => x (n0 + n * (L - 1))) (fun n => d (n0 + n * (L - 1) + (L - 1)) + 2)
        (fun n => by
          show x (n0 + (n + L) * (L - 1)) = x (n0 + n * (L - 1))
          rw [show n0 + (n + L) * (L - 1) = n0 + n * (L - 1) + (L - 1) * L by ring]
          exact py.nat_mul (L - 1) _)
        (fun n => by
          show d (n0 + (n + L) * (L - 1) + (L - 1)) + 2 = d (n0 + n * (L - 1) + (L - 1)) + 2
          rw [show n0 + (n + L) * (L - 1) + (L - 1) = n0 + n * (L - 1) + (L - 1) + (L - 1) * L by ring]
          exact congrArg (· + 2) (pd.nat_mul (L - 1) _))
        (fun n => by
          show x (n0 + (n + 1) * (L - 1)) = x (n0 + n * (L - 1)) + step (d (n0 + n * (L - 1) + (L - 1)) + 2)
          rw [show n0 + (n + 1) * (L - 1) = n0 + n * (L - 1) + (L - 1) by ring]
          have h1 : x (n0 + n * (L - 1))
              = x (n0 + n * (L - 1) + (L - 1)) + step (d (n0 + n * (L - 1) + (L - 1))) := by
            rw [← next, ← py (n0 + n * (L - 1))]
            congr 1
            omega
          rw [h1, sa, add_neg_cancel_right])
        (fun n k hn hk h => by
          have h' := modinj _ _ h
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cm, add_right_inj, mul_neg_one,
            mul_neg_one, neg_inj, ZMod.natCast_eq_natCast_iff'] at h'
          rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at h')
        (fun n => by simp only [zero_mul, add_zero]; exact low _)
        (fun n h => by
          simp only [zero_mul, add_zero] at h ⊢
          exact left _ h)
        (by
          simp only [zero_mul, add_zero, ← hm, back]
          decide)
      have turn2 : ∀ a b : Fin 4, turn (a + 2) (b + 2) = turn a b := by decide
      have anti : ∀ a b : Fin 4, b ≠ a + 2 → turn b a = -turn a b := by decide
      have each : ∀ i, turn (d (n0 + i * (L - 1) + (L - 1)) + 2) (d (n0 + (i + 1) * (L - 1) + (L - 1)) + 2)
          = -t (n0 + (i + 2) * (L - 1)) := by
        intro i
        have h2 : n0 + (i + 1) * (L - 1) + (L - 1) = n0 + (i + 2) * (L - 1) := by ring
        have h1 : d (n0 + i * (L - 1) + (L - 1)) = d (n0 + (i + 2) * (L - 1) + 1) := by
          have h3 : (i + 2) * (L - 1) = i * (L - 1) + (L - 1) + (L - 1) := by ring
          rw [show n0 + (i + 2) * (L - 1) + 1 = n0 + i * (L - 1) + (L - 1) + L by omega, pd]
        rw [h1, h2, turn2, anti _ _ (nr _)]
      rw [Finset.sum_congr rfl fun i _ => each i, Finset.sum_neg_distrib,
        reindex t pt (Equiv.subLeft ((n0 : ZMod L) - 2)) (fun i => n0 + (i + 2) * (L - 1))
          (fun i => by
            rw [Nat.cast_add, Nat.cast_mul, cm, Equiv.subLeft_apply, Nat.cast_add, Nat.cast_two]
            ring)] at h
      omega

end FinalRotors

#print axioms FinalRotors.latticeLoopTurn_holds
