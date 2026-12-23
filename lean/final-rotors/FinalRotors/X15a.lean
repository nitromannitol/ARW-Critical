/-
Symmetry in final rotors: along a simple essential cycle on which `η` is `±1/2`,
followed in the sense of `η`, with the clockwise arcs between successive steps, runs a medial walk of cost zero.

The arcs around the site reached by the step `n` go from the midpoint of that step to the midpoint of the next
one, so each step of the cycle is one block of arcs. The switches are the steps of the cycle, where `η` is `1/2`,
and a block turns right once less than it has arcs, so the walk turns as often as the cycle does, which is not at
all.
-/
import FinalRotors.F
import FinalRotors.X24a

namespace FinalRotors

namespace X15a

open AlignedRotor AlignedRotor.Circuit Complex

private def e (i : ℕ) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩

private lemma e_succ (i : ℕ) : e (i + 1) = e i + 1 := by
  apply Fin.ext
  simp only [e, Fin.val_add, Fin.val_one]
  omega

private lemma mpos_back (y : Z2) (d : Fin 4) : mpos (y + step d) (d + 2) = mpos y d := by
  have s : ∀ d : Fin 4, step (d + 2) = -step d := by decide
  apply Subtype.ext
  show 2 • (y + step d) + step (d + 2) = 2 • y + step d
  rw [s]
  module

private lemma val_back (F : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) :
    stepVal F (v + step d) (d + 2) = -stepVal F v d := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d <;> simp [stepVal, u0, u1, s2, s3, sub_eq_add_neg]

/-- The forward case: `η` is `1/2` along the cycle. -/
theorem forward {q m h : Z2} (hq : q ≠ 0) (hh : h ≠ 0) (turning : essentialTurning) (formula : medialFormula)
    (T : TorusFields q m) (k ℓ : Z2) (hc : Compatible k ℓ) (c : TorusCycle q h)
    (hη : ∀ n, stepVal (etaK T k ℓ) (c.x n) (c.d n) = 1 / 2) :
    ∃ w : MWalk q h, w.cost T k ℓ = 0 ∧ ∀ n, ∃ i, mpos (w.x i) (w.d i) = mpos (c.x n) (c.d n) := by
  set L := c.len with hL
  have L0 : 0 < L := c.pos
  have qh : mulG q h ≠ 0 := X24a.mulG_ne_zero hq hh
  have xper : ∀ n t, c.x (n + t * L) = c.x n + t • mulG q h := by
    intro n t
    induction t with
    | zero => simp
    | succ t ih => rw [add_one_mul, ← add_assoc, hL, c.winding, ← hL, ih, succ_nsmul, add_assoc]
  have dper : ∀ n, c.d (n + L) = c.d n := c.dper
  -- the cycle does not turn back
  have norev : ∀ n, c.d (n + 1) ≠ c.d n + 2 := by
    intro n hr
    have back : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
    have h2 : c.x (n + 2) = c.x n := by
      rw [show n + 2 = n + 1 + 1 from rfl, c.next, c.next, hr, add_assoc, back, add_zero]
    by_cases hdvd : L ∣ 2
    · obtain ⟨t, ht⟩ := hdvd
      have h3 := xper n t
      rw [mul_comm, ← ht, h2] at h3
      have h4 : t • mulG q h = 0 := add_left_cancel (h3.symm.trans (add_zero _).symm)
      rcases smul_eq_zero.1 h4 with h5 | h5
      · rw [h5] at ht
        omega
      · exact qh h5
    · have split : ∀ j, c.x j = c.x (j % L) + mulG q (((j / L : ℕ) : ℤ) • h) := by
        intro j
        rw [X24a.mulG_zsmul, natCast_zsmul, ← xper, mul_comm, Nat.mod_add_div]
      have same : (n + 2) % L = n % L := by
        refine c.simple _ _ (Nat.mod_lt _ L0) (Nat.mod_lt _ L0)
          ⟨(((n / L : ℕ) : ℤ) - (((n + 2) / L : ℕ) : ℤ)) • h, ?_⟩
        rw [split (n + 2), split n] at h2
        rw [sub_smul, sub_eq_add_neg, mulG_add, ← add_assoc]
        rw [show mulG q (-((((n + 2) / L : ℕ) : ℤ) • h)) = -mulG q ((((n + 2) / L : ℕ) : ℤ) • h) from
          X24a.mulG_neg _ _, ← h2, add_neg_cancel_right]
      have : L ∣ 2 := by
        have h6 := (Nat.modEq_iff_dvd' (Nat.le_add_right n 2)).1 (Nat.ModEq.symm same)
        rwa [Nat.add_sub_cancel_left] at h6
      exact hdvd this
  -- the number of arcs of a block
  set a : ℕ → ℕ := fun n => (c.d n + 2 - c.d (n + 1)).val with ha
  have a0 : ∀ n, 0 < a n := by
    intro n
    have : ∀ d d' : Fin 4, d' ≠ d + 2 → 0 < (d + 2 - d').val := by decide
    exact this _ _ (norev n)
  have a3 : ∀ n, a n < 4 := fun n => Fin.isLt _
  have aper : ∀ n, a (n + L) = a n := by
    intro n
    simp only [ha, add_right_comm n L 1, dper]
  set S : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, a i with hS
  have S_succ : ∀ n, S (n + 1) = S n + a n := fun n => Finset.sum_range_succ a n
  have Sper : ∀ n, S (n + L) = S n + S L := by
    intro n
    induction n with
    | zero => simp [hS]
    | succ n ih =>
      rw [add_right_comm, S_succ, S_succ, ih, aper]
      omega
  -- the block and the place in the block of the arc number `j`
  set st : ℕ → ℕ × ℕ := fun j => Nat.rec (0, 0)
    (fun _ (p : ℕ × ℕ) => if p.2 + 1 < a p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)) j with hst
  have st_succ : ∀ j, st (j + 1)
      = if (st j).2 + 1 < a (st j).1 then ((st j).1, (st j).2 + 1) else ((st j).1 + 1, 0) := fun _ => rfl
  have st_block : ∀ n i, i < a n → st (S n + i) = (n, i) := by
    have inside : ∀ n, st (S n) = (n, 0) → ∀ i, i < a n → st (S n + i) = (n, i) := by
      intro n h0 i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih =>
        intro hi
        rw [← add_assoc, st_succ, ih (by omega)]
        exact if_pos hi
    have first : ∀ n, st (S n) = (n, 0) := by
      intro n
      induction n with
      | zero =>
        show st (∑ i ∈ Finset.range 0, a i) = (0, 0)
        rw [Finset.sum_range_zero]
        rfl
      | succ n ih =>
        have h0 := a0 n
        have last := inside n ih (a n - 1) (by omega)
        have hn : ¬ a n - 1 + 1 < a n := by omega
        rw [S_succ, show S n + a n = S n + (a n - 1) + 1 by omega, st_succ, last]
        exact if_neg hn
    exact fun n => inside n (first n)
  have st_inv : ∀ j, (st j).2 < a (st j).1 ∧ j = S (st j).1 + (st j).2 := by
    intro j
    induction j with
    | zero =>
      refine ⟨a0 0, ?_⟩
      show 0 = ∑ i ∈ Finset.range 0, a i + 0
      simp
    | succ j ih =>
      rw [st_succ]
      split_ifs with hlt
      · exact ⟨hlt, by dsimp only; omega⟩
      · refine ⟨a0 _, ?_⟩
        dsimp only
        rw [S_succ]
        omega
  have st_per : ∀ j, st (j + S L) = ((st j).1 + L, (st j).2) := by
    intro j
    obtain ⟨h1, h2⟩ := st_inv j
    have : j + S L = S ((st j).1 + L) + (st j).2 := by
      rw [Sper]
      omega
    rw [this]
    exact st_block _ _ (by rwa [aper])
  set wx : ℕ → Z2 := fun j => c.x ((st j).1 + 1) with hwx
  set wd : ℕ → Fin 4 := fun j => c.d (st j).1 + 2 - e (st j).2 with hwd
  have last_d : ∀ n, c.d n + 2 - e (a n - 1) = c.d (n + 1) + 1 := by
    intro n
    have : ∀ d d' : Fin 4, d' ≠ d + 2 → d + 2 - e ((d + 2 - d').val - 1) = d' + 1 := by
      unfold e
      decide
    exact this _ _ (norev n)
  -- the two kinds of arcs
  have step_in : ∀ j, (st j).2 + 1 < a (st j).1 → wx (j + 1) = wx j ∧ wd (j + 1) = wd j - 1 := by
    intro j hj
    have hs := st_succ j
    rw [if_pos hj] at hs
    refine ⟨by simp only [hwx, hs], ?_⟩
    simp only [hwd, hs]
    rw [e_succ, sub_add_eq_sub_sub]
  have step_out : ∀ j, ¬ (st j).2 + 1 < a (st j).1 →
      wx j = c.x ((st j).1 + 1) ∧ wd j - 1 = c.d ((st j).1 + 1)
        ∧ wx (j + 1) = c.x ((st j).1 + 1) + step (c.d ((st j).1 + 1))
        ∧ wd (j + 1) = c.d ((st j).1 + 1) + 2 := by
    intro j hj
    have hs := st_succ j
    rw [if_neg hj] at hs
    have h1 := (st_inv j).1
    have h2 : (st j).2 = a (st j).1 - 1 := by omega
    have e0 : ∀ d : Fin 4, d - e 0 = d := by
      unfold e
      decide
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [hwd, h2, last_d, add_sub_cancel_right]
    · simp only [hwx, hs]
      rw [c.next]
    · simp only [hwd, hs, e0]
  have SL : 0 < S L := by
    have h1 := S_succ 0
    have h2 := a0 0
    have h3 : S 1 ≤ S L := Finset.sum_le_sum_of_subset (Finset.range_mono L0)
    have h4 : S (0 + 1) = S 1 := rfl
    omega
  let w : MWalk q h :=
    { len := S L
      pos := SL
      x := wx
      d := wd
      next := fun j => by
        by_cases hj : (st j).2 + 1 < a (st j).1
        · obtain ⟨hx, hd⟩ := step_in j hj
          rw [hx, hd]
        · obtain ⟨hx, hd, hx', hd'⟩ := step_out j hj
          rw [hx', hd', hx, hd, mpos_back]
      dper := fun j => by
        show c.d (st (j + S L)).1 + 2 - e (st (j + S L)).2 = c.d (st j).1 + 2 - e (st j).2
        rw [st_per]
        dsimp only
        rw [dper]
      winding := fun j => by
        show c.x ((st (j + S L)).1 + 1) = c.x ((st j).1 + 1) + mulG q h
        rw [st_per]
        exact (congrArg c.x (add_right_comm _ _ _)).trans (c.winding _) }
  -- the walk turns as the cycle does
  have turn0 : w.turning = 0 := by
    have blocks : ∀ n, ∑ j ∈ Finset.range (S n), turn (wd j) (wd (j + 1))
        = ∑ i ∈ Finset.range n, turn (c.d i) (c.d (i + 1)) := by
      intro n
      induction n with
      | zero => simp [hS]
      | succ n ih =>
        rw [S_succ, Finset.sum_range_add, ih, Finset.sum_range_succ _ n]
        congr 1
        obtain ⟨b, hb⟩ : ∃ b, a n = b + 1 := ⟨a n - 1, by have := a0 n; omega⟩
        have right : ∀ d : Fin 4, turn d (d - 1) = -1 := by decide
        have left : ∀ d : Fin 4, turn (d + 1) (d + 2) = 1 := by decide
        have inner : ∀ i ∈ Finset.range b, turn (wd (S n + i)) (wd (S n + i + 1)) = -1 := by
          intro i hi
          rw [Finset.mem_range] at hi
          have s := st_block n i (by omega)
          have := (step_in (S n + i) (by rw [s]; dsimp only; omega)).2
          rw [this, right]
        have s := st_block n b (by omega)
        have out := step_out (S n + b) (by rw [s]; dsimp only; omega)
        have this : turn (wd (S n + b)) (wd (S n + b + 1)) = 1 := by
          have h1 := out.2.1
          rw [s] at h1
          have h2 := out.2.2.2
          rw [s] at h2
          rw [h2, eq_add_of_sub_eq h1, left]
        rw [hb, Finset.sum_range_succ, Finset.sum_congr rfl inner, this]
        have val : ((c.d n + 2 - c.d (n + 1)).val : ℤ) = 2 - turn (c.d n) (c.d (n + 1)) := val_turn _ _ (norev n)
        have : (c.d n + 2 - c.d (n + 1)).val = b + 1 := hb
        rw [this] at val
        push_cast at val
        simp
        omega
    exact (blocks L).trans (turning q h hq hh c)
  have neg0 : w.negCount (etaK T k ℓ) = 0 := by
    have empty : {n | n < w.len ∧ w.x (n + 1) ≠ w.x n ∧ stepVal (etaK T k ℓ) (w.x n) (w.d n - 1) = -(1 / 2)}
        = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun j => ?_
      rintro ⟨-, hne, hneg⟩
      change wx (j + 1) ≠ wx j at hne
      change stepVal (etaK T k ℓ) (wx j) (wd j - 1) = -(1 / 2) at hneg
      by_cases hj : (st j).2 + 1 < a (st j).1
      · exact hne (step_in j hj).1
      · obtain ⟨hx, hd, -, -⟩ := step_out j hj
        rw [hx, hd, hη] at hneg
        norm_num at hneg
    unfold MWalk.negCount
    rw [empty, Set.ncard_empty]
  refine ⟨w, ?_, fun n => ⟨S n, ?_⟩⟩
  · rw [formula q m T k ℓ hq hc h w, neg0, turn0]
    simp
  · have s : st (S n) = (n, 0) := by simpa using st_block n 0 (a0 n)
    have e0 : ∀ d : Fin 4, d - e 0 = d := by
      unfold e
      decide
    show mpos (c.x ((st (S n)).1 + 1)) (c.d (st (S n)).1 + 2 - e (st (S n)).2) = _
    rw [s]
    dsimp only
    rw [e0, c.next, mpos_back]

/-- The same cycle followed backwards. -/
theorem reverse {q h : Z2} (c : TorusCycle q h) (η : Fin 2 → Z2 → ℝ) (per : Periodic q η)
    (hη : ∀ n, stepVal η (c.x n) (c.d n) = -(1 / 2)) :
    ∃ c' : TorusCycle q (-h), (∀ n, stepVal η (c'.x n) (c'.d n) = 1 / 2) ∧
      ∀ n, ∃ j z, mpos (c'.x j) (c'.d j) = shiftM q z (mpos (c.x n) (c.d n)) := by
  set L := c.len with hL
  have L0 : 0 < L := c.pos
  have LZ : (L : ℤ) ≠ 0 := by omega
  -- the lift to all integers
  set X : ℤ → Z2 := fun i => c.x (i % (L : ℤ)).toNat + mulG q ((i / (L : ℤ)) • h) with hX
  set D : ℤ → Fin 4 := fun i => c.d (i % (L : ℤ)).toNat with hD
  have xper : ∀ n t, c.x (n + t * L) = c.x n + mulG q ((t : ℤ) • h) := by
    intro n t
    rw [X24a.mulG_zsmul, natCast_zsmul]
    induction t with
    | zero => simp
    | succ t ih => rw [add_one_mul, ← add_assoc, hL, c.winding, ← hL, ih, succ_nsmul, add_assoc]
  have dper : ∀ n t, c.d (n + t * L) = c.d n := by
    intro n t
    induction t with
    | zero => simp
    | succ t ih => rw [add_one_mul, ← add_assoc, hL, c.dper, ← hL, ih]
  have split : ∀ (r : ℕ) (t : ℤ), X (r + t * L) = c.x r + mulG q (t • h) ∧ D (r + t * L) = c.d r := by
    intro r t
    have m1 : ((r : ℤ) + t * L) % (L : ℤ) = ((r % L : ℕ) : ℤ) := by
      rw [Int.add_mul_emod_self_right]
      norm_cast
    have m2 : ((r : ℤ) + t * L) / (L : ℤ) = ((r / L : ℕ) : ℤ) + t := by
      rw [Int.add_mul_ediv_right _ _ LZ]
      norm_cast
    have r0 : r % L + r / L * L = r := by rw [mul_comm, Nat.mod_add_div]
    constructor
    · simp only [hX, m1, m2, Int.toNat_natCast]
      have := xper (r % L) (r / L)
      rw [r0] at this
      rw [this, add_smul, mulG_add, add_assoc]
    · simp only [hD, m1, Int.toNat_natCast]
      have := dper (r % L) (r / L)
      rw [r0] at this
      exact this.symm
  have rep : ∀ i : ℤ, ∃ (r : ℕ) (t : ℤ), i = r + t * L := by
    intro i
    refine ⟨(i % (L : ℤ)).toNat, i / (L : ℤ), ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ LZ), Int.emod_add_ediv_mul]
  have Xnext : ∀ i, X (i + 1) = X i + step (D i) := by
    intro i
    obtain ⟨r, t, rfl⟩ := rep i
    rw [show (r : ℤ) + t * L + 1 = ((r + 1 : ℕ) : ℤ) + t * L by push_cast; ring, (split _ _).1, (split _ _).1,
      (split _ _).2, c.next]
    abel
  have shift : ∀ i, X (i + L) = X i + mulG q h ∧ D (i + L) = D i := by
    intro i
    obtain ⟨r, t, rfl⟩ := rep i
    rw [show (r : ℤ) + t * L + L = (r : ℤ) + (t + 1) * L by ring, (split _ _).1, (split _ _).1, (split _ _).2,
      (split _ _).2, add_smul, one_smul, mulG_add, add_assoc]
    exact ⟨rfl, rfl⟩
  have qz : ∀ (y z : Z2) (d : Fin 4), stepVal η (y + mulG q z) d = stepVal η y d := by
    intro y z d
    unfold stepVal
    simp only [add_sub_right_comm y (mulG q z), per _ _ z]
  have s2 : ∀ d : Fin 4, step (d + 2) = -step d := by decide
  have back : ∀ n : ℤ, X (-n) = X (-n - 1) + step (D (-n - 1)) := by
    intro n
    rw [← Xnext, sub_add_cancel]
  let c' : TorusCycle q (-h) :=
    { len := L
      pos := L0
      x := fun n => X (-n)
      d := fun n => D (-n - 1) + 2
      next := fun n => by
        show X (-((n + 1 : ℕ) : ℤ)) = X (-(n : ℤ)) + step (D (-(n : ℤ) - 1) + 2)
        have i : (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by push_cast; ring
        rw [i, s2, back n, add_neg_cancel_right]
      dper := fun n => by
        show D (-((n + L : ℕ) : ℤ) - 1) + 2 = D (-(n : ℤ) - 1) + 2
        have i : (-((n + L : ℕ) : ℤ) - 1) + L = -(n : ℤ) - 1 := by push_cast; ring
        have := (shift (-((n + L : ℕ) : ℤ) - 1)).2
        rw [i] at this
        rw [this]
      winding := fun n => by
        show X (-((n + L : ℕ) : ℤ)) = X (-(n : ℤ)) + mulG q (-h)
        have i : (-((n + L : ℕ) : ℤ)) + L = -(n : ℤ) := by push_cast; ring
        have := (shift (-((n + L : ℕ) : ℤ))).1
        rw [i] at this
        rw [this, X24a.mulG_neg, add_neg_cancel_right]
      simple := fun n k hn hk ⟨z, hz⟩ => by
        have m : ∀ j : ℤ, 0 ≤ j % (L : ℤ) := fun j => Int.emod_nonneg _ LZ
        have lt : ∀ j : ℤ, (j % (L : ℤ)).toNat < L := fun j => by
          have h1 := Int.emod_lt_of_pos j (show (0 : ℤ) < L by omega)
          have h2 := m j
          omega
        have h1 : (-(n : ℤ) % (L : ℤ)).toNat = (-(k : ℤ) % (L : ℤ)).toNat := by
          refine c.simple _ _ (lt _) (lt _) ⟨(-(k : ℤ) / (L : ℤ)) • h + z - (-(n : ℤ) / (L : ℤ)) • h, ?_⟩
          simp only [hX] at hz
          rw [sub_eq_add_neg, mulG_add, mulG_add, X24a.mulG_neg, ← add_assoc, ← add_assoc, ← hz,
            add_neg_cancel_right]
        have h2 : Int.ModEq L (-(n : ℤ)) (-(k : ℤ)) := by
          have h3 := m (-(n : ℤ))
          have h4 := m (-(k : ℤ))
          unfold Int.ModEq
          omega
        have h5 : n % L = k % L := Int.natCast_modEq_iff.1 (by simpa using h2.neg)
        rwa [Nat.mod_eq_of_lt (show n < L from hn), Nat.mod_eq_of_lt (show k < L from hk)] at h5 }
  refine ⟨c', fun n => ?_, fun n => ?_⟩
  · show stepVal η (X (-n)) (D (-n - 1) + 2) = 1 / 2
    rw [back, val_back]
    obtain ⟨r, t, i⟩ := rep (-(n : ℤ) - 1)
    rw [i, (split _ _).1, (split _ _).2, qz, hη, neg_neg]
  · -- the step number `n` of the cycle is the step number `j` of the reversed one, up to a translation
    set j := (-((n : ℤ) + 1) % (L : ℤ)).toNat with hj
    have jZ : (j : ℤ) = -((n : ℤ) + 1) % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ LZ)
    set t := -((n : ℤ) + 1) / (L : ℤ) with ht
    have i : -(j : ℤ) - 1 = (n : ℤ) + t * L := by
      have := Int.emod_add_ediv_mul (-((n : ℤ) + 1)) L
      rw [← jZ, ← ht] at this
      omega
    refine ⟨j, t • h, ?_⟩
    show mpos (X (-j)) (D (-j - 1) + 2) = _
    rw [back, i, (split _ _).1, (split _ _).2, mpos_back]
    apply Subtype.ext
    show 2 • (c.x n + mulG q (t • h)) + step (c.d n) = 2 • c.x n + step (c.d n) + 2 • mulG q (t • h)
    module

theorem holds : zeroWalk := by
  intro turning formula q m hq T k ℓ hc h hh c s hs hη
  have q0 : q ≠ 0 := by
    intro h0
    have : toC q = 0 := by
      rw [h0]
      apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at hq
    norm_num at hq
  rcases hs with rfl | rfl
  · rw [if_pos rfl]
    obtain ⟨w, cost, thr⟩ := forward q0 hh turning formula T k ℓ hc c (fun n => by
      rw [hη]
      norm_num)
    refine ⟨w, cost, fun n => ?_⟩
    obtain ⟨i, hi⟩ := thr n
    refine ⟨i, 0, ?_⟩
    rw [hi, X24a.mulG_zero, smul_zero, add_zero]
  · rw [if_neg (show (-1 : ℤ) ≠ 1 by decide)]
    have per : Periodic q (etaK T k ℓ) := by
      intro i x z
      obtain ⟨P, hP, hal⟩ := T.al0_grad ℓ
      unfold etaK
      rw [T.E0_per k i x z, hal i (x + mulG q z), hal i x, add_right_comm x, hP, hP]
      try rfl
    obtain ⟨c', hη', mids⟩ := reverse c (etaK T k ℓ) per (fun n => by
      rw [hη]
      norm_num)
    obtain ⟨w, cost, thr⟩ := forward q0 (neg_ne_zero.2 hh) turning formula T k ℓ hc c' hη'
    refine ⟨w, cost, fun n => ?_⟩
    obtain ⟨j, z, hz⟩ := mids n
    obtain ⟨i, hi⟩ := thr j
    refine ⟨i, z, ?_⟩
    rw [hi, hz]
    rfl

end X15a

theorem zeroWalk_holds : zeroWalk := X15a.holds

end FinalRotors

#print axioms FinalRotors.zeroWalk_holds
