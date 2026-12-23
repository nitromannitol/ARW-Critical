/-
Symmetry in final rotors: the switches of a simple medial walk of the
plane which turns once counterclockwise contain a simple counterclockwise circuit.

The medial lattice turned by an eighth is the square lattice, so the walk is a simple circuit there,
and `Loop` applies to it. Its winding numbers on the faces of the primal lattice jump across each
primal edge as those of the closed primal walk of its switches do, so the two agree, and the latter
winds about the face on the left of an arc. Cutting the primal walk at repeated sites leaves a
simple circuit which winds about that face; it runs counterclockwise.
-/
import FinalRotors.F
import FinalRotors.J20
import FinalRotors.J2Walk
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit AlignedRotor.Circuit.Loop

namespace X14b

lemma step_vals : step 0 0 = 1 ∧ step 0 1 = 0 ∧ step 1 0 = 0 ∧ step 1 1 = 1 ∧ step 2 0 = -1 ∧
    step 2 1 = 0 ∧ step 3 0 = 0 ∧ step 3 1 = -1 := by decide

lemma four (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

/-! ### Closed walks which winds about a face contain a simple counterclockwise circuit -/

/-- The winding number about `f` of the first `S` steps of a walk which may also stand still. -/
def gwind (S : ℕ) (v : ℕ → Z2) (e : ℕ → Fin 4) (f : Z2) : ℤ :=
  ∑ n ∈ Finset.range S, if v (n + 1) ≠ v n then wt f (v n) (e n) else 0

/-- A simple closed walk of positive winding is a `Loop`. -/
lemma simple_ccw (S : ℕ) (v : ℕ → Z2) (e : ℕ → Fin 4) (f : Z2) (hS : 3 ≤ S)
    (hstep : ∀ n < S, v (n + 1) ≠ v n → v (n + 1) = v n + step (e n)) (hclose : v S = v 0)
    (inj : ∀ i j, i < j → j < S → v i ≠ v j) (hpos : 0 < gwind S v e f) :
    ∃ (m : ℕ) (l : Loop m), ∀ i, ∃ n < S, l.x i = v n ∧ l.d i = e n ∧ v (n + 1) ≠ v n := by
  obtain ⟨p, rfl⟩ : ∃ p, S = p + 1 := ⟨S - 1, by omega⟩
  have moves : ∀ n < p + 1, v (n + 1) ≠ v n := by
    intro n hn h
    rcases Nat.lt_or_ge (n + 1) (p + 1) with h1 | h1
    · exact inj n (n + 1) (by omega) h1 h.symm
    · have : n = p := by omega
      subst this
      rw [hclose] at h
      exact inj 0 n (by omega) (by omega) h
  let x : ZMod (p + 1) → Z2 := fun k => v k.val
  let d : ZMod (p + 1) → Fin 4 := fun k => e k.val
  have xinj : Function.Injective x := by
    intro a b h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    refine ZMod.val_injective _ ?_
    rcases lt_trichotomy a.val b.val with c | c | c
    · exact absurd h (inj _ _ c hb)
    · exact c
    · exact absurd h.symm (inj _ _ c ha)
  have next : ∀ k, x (k + 1) = x k + step (d k) := by
    intro k
    have hk := ZMod.val_lt k
    have e1 : x (k + 1) = v (k.val + 1) := by
      have c : (((k.val + 1 : ℕ)) : ZMod (p + 1)) = k + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      show v (k + 1).val = v (k.val + 1)
      rw [← c, ZMod.val_natCast]
      rcases Nat.lt_or_ge (k.val + 1) (p + 1) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]
      · have : k.val + 1 = p + 1 := by omega
        rw [this, Nat.mod_self, hclose]
    rw [e1]
    exact hstep _ hk (moves _ hk)
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ := J2W.loop_of_closed hS x d xinj next
  · refine ⟨_, l, fun i => ⟨(i + k0).val, ZMod.val_lt _, lx i, ld i, moves _ (ZMod.val_lt _)⟩⟩
  · exfalso
    have rev : l.wind f = -∑ k, wt f (x k) (d k) := by
      have h : ∀ k, wt f (l.x k) (l.d k) = -wt f (x (k0 - k - 1)) (d (k0 - k - 1)) := by
        intro k
        have n := next (k0 - k - 1)
        rw [sub_add_cancel] at n
        rw [lx, ld, n]
        generalize x (k0 - k - 1) = y
        generalize d (k0 - k - 1) = a
        obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
        rcases four a with rfl | rfl | rfl | rfl
        · rw [show (0 : Fin 4) + 2 = 2 by decide]; simp [wt]
        · rw [show (1 : Fin 4) + 2 = 3 by decide]
          simp [wt, s10, s11]
        · rw [show (2 : Fin 4) + 2 = 0 by decide]; simp [wt]
        · rw [show (3 : Fin 4) + 2 = 1 by decide]
          simp [wt, s30, s31, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      rw [Loop.wind, Finset.sum_congr rfl fun k _ => h k, Finset.sum_neg_distrib, neg_inj]
      refine Equiv.sum_comp ((Equiv.subLeft k0).trans (Equiv.subRight 1))
        fun k => wt f (x k) (d k)
    have tot : ∑ k, wt f (x k) (d k) = gwind (p + 1) v e f := by
      have h : gwind (p + 1) v e f = ∑ n ∈ Finset.range (p + 1), wt f (v n) (e n) :=
        Finset.sum_congr rfl fun n hn => if_pos (moves n (Finset.mem_range.1 hn))
      rw [h]
      exact Fin.sum_univ_eq_sum_range (fun n => wt f (v n) (e n)) (p + 1)
    have : NeZero (p + 1) := ⟨by omega⟩
    have h01 := disk_wind_holds (p + 1) l f
    omega

lemma exists_ccw (S : ℕ) : ∀ (v : ℕ → Z2) (e : ℕ → Fin 4) (f : Z2),
    (∀ n < S, v (n + 1) ≠ v n → v (n + 1) = v n + step (e n)) → v S = v 0 → 0 < gwind S v e f →
    ∃ (m : ℕ) (l : Loop m), ∀ i, ∃ n < S, l.x i = v n ∧ l.d i = e n ∧ v (n + 1) ≠ v n := by
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro v e f hstep hclose hpos
    by_cases rep : ∃ i j, i < j ∧ j < S ∧ v i = v j
    · obtain ⟨i, j, hij, hj, hv⟩ := rep
      obtain ⟨a, rfl⟩ : ∃ a, j = i + a := ⟨j - i, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, S = i + a + b := ⟨S - (i + a), by omega⟩
      set v1 : ℕ → Z2 := fun n => v (i + n) with h1
      set e1 : ℕ → Fin 4 := fun n => e (i + n) with h1e
      set v2 : ℕ → Z2 := fun n => if n ≤ i then v n else v (n + a) with h2
      set e2 : ℕ → Fin 4 := fun n => if n < i then e n else e (n + a) with h2e
      have low : ∀ n ≤ i, v2 n = v n := fun n hn => if_pos hn
      have high : ∀ n, i ≤ n → v2 n = v (n + a) := by
        intro n hn
        rcases eq_or_lt_of_le hn with rfl | h
        · rw [low _ le_rfl, hv]
        · exact if_neg (by omega)
      have split : gwind (i + a + b) v e f = gwind a v1 e1 f + gwind (i + b) v2 e2 f := by
        unfold gwind
        rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add _ i b]
        have A : (∑ n ∈ Finset.range i, if v2 (n + 1) ≠ v2 n then wt f (v2 n) (e2 n) else 0)
            = ∑ n ∈ Finset.range i, if v (n + 1) ≠ v n then wt f (v n) (e n) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_range] at hn
          rw [low (n + 1) (by omega), low n (by omega), show e2 n = e n from if_pos hn]
        have B : (∑ n ∈ Finset.range b, if v2 (i + n + 1) ≠ v2 (i + n)
              then wt f (v2 (i + n)) (e2 (i + n)) else 0)
            = ∑ n ∈ Finset.range b, if v (i + a + n + 1) ≠ v (i + a + n)
              then wt f (v (i + a + n)) (e (i + a + n)) else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have c : e2 (i + n) = e (i + n + a) := if_neg (by omega)
          rw [high (i + n + 1) (by omega), high (i + n) (by omega), c,
            show i + n + 1 + a = i + a + n + 1 by omega, show i + n + a = i + a + n by omega]
        rw [A, B]
        have C : (∑ n ∈ Finset.range a, if v1 (n + 1) ≠ v1 n then wt f (v1 n) (e1 n) else 0)
            = ∑ n ∈ Finset.range a, if v (i + n + 1) ≠ v (i + n)
              then wt f (v (i + n)) (e (i + n)) else 0 := rfl
        rw [C]
        ring
      rw [split] at hpos
      rcases (show 0 < gwind a v1 e1 f ∨ 0 < gwind (i + b) v2 e2 f by omega) with h | h
      · obtain ⟨m, l, hl⟩ := ih a (by omega) v1 e1 f
          (fun n hn => hstep (i + n) (by omega)) hv.symm h
        refine ⟨m, l, fun k => ?_⟩
        obtain ⟨n, hn, c1, c2, c3⟩ := hl k
        exact ⟨i + n, by omega, c1, c2, c3⟩
      · have st : ∀ n < i + b, v2 (n + 1) ≠ v2 n → v2 (n + 1) = v2 n + step (e2 n) := by
          intro n hn
          rcases Nat.lt_or_ge n i with c | c
          · rw [low (n + 1) (by omega), low n (by omega), show e2 n = e n from if_pos c]
            exact hstep n (by omega)
          · rw [high (n + 1) (by omega), high n c, show e2 n = e (n + a) from if_neg (by omega),
              show n + 1 + a = n + a + 1 by omega]
            exact hstep (n + a) (by omega)
        have cl : v2 (i + b) = v2 0 := by
          rw [high (i + b) (by omega), low 0 (by omega), show i + b + a = i + a + b by omega,
            hclose]
        obtain ⟨m, l, hl⟩ := ih (i + b) (by omega) v2 e2 f st cl h
        refine ⟨m, l, fun k => ?_⟩
        obtain ⟨n, hn, c1, c2, c3⟩ := hl k
        rcases Nat.lt_or_ge n i with c | c
        · refine ⟨n, by omega, ?_, ?_, ?_⟩
          · rw [c1, low n (by omega)]
          · rw [c2]; exact if_pos c
          · rwa [low (n + 1) (by omega), low n (by omega)] at c3
        · refine ⟨n + a, by omega, ?_, ?_, ?_⟩
          · rw [c1, high n c]
          · rw [c2]; exact if_neg (by omega)
          · rwa [high (n + 1) (by omega), high n c, show n + 1 + a = n + a + 1 by omega] at c3
    · have inj : ∀ i j, i < j → j < S → v i ≠ v j := fun i j h1 h2 h => rep ⟨i, j, h1, h2, h⟩
      refine simple_ccw S v e f ?_ hstep hclose inj hpos
      by_contra hS
      have : S = 0 ∨ S = 1 ∨ S = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [gwind] at hpos
      · simp [gwind, hclose] at hpos
      · have back : v 0 ≠ v 1 := inj 0 1 (by omega) (by omega)
        have s0 := hstep 0 (by omega) back.symm
        have s1 := hstep 1 (by omega) (by rw [hclose]; exact back)
        rw [hclose, s0, add_assoc] at s1
        have : step (e 0) + step (e 1) = 0 := left_eq_add.1 s1
        have opp : ∀ a b : Fin 4, step a + step b = 0 → b = a + 2 := by decide
        have hb := opp _ _ this
        have zero : ∀ (y : Z2) (a : Fin 4), wt f y a + wt f (y + step a) (a + 2) = 0 := by
          intro y a
          obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
          rcases four a with rfl | rfl | rfl | rfl
          · rw [show (0 : Fin 4) + 2 = 2 by decide]; simp [wt]
          · rw [show (1 : Fin 4) + 2 = 3 by decide]
            simp [wt, s10, s11]
          · rw [show (2 : Fin 4) + 2 = 0 by decide]; simp [wt]
          · rw [show (3 : Fin 4) + 2 = 1 by decide]
            simp [wt, s30, s31, ← sub_eq_add_neg, sub_eq_iff_eq_add]
        have m1 : v 2 ≠ v 1 := by rw [hclose]; exact back
        have z := zero (v 0) (e 0)
        rw [← s0, ← hb] at z
        simp only [gwind, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.reduceAdd, if_pos back.symm, if_pos m1] at hpos
        simp only [Nat.zero_add] at hpos z
        omega

/-! ### The medial lattice turned by an eighth -/

/-- The site of the turned lattice at the midpoint where the arc `(x, d)` starts. -/
def Y (x : Z2) (d : Fin 4) : Z2 :=
  ![x 0 - x 1 + (![0, -1, -1, 0] : Fin 4 → ℤ) d, x 0 + x 1 + (![0, 0, -1, -1] : Fin 4 → ℤ) d]

/-- The face of the turned lattice which is the face `g`. -/
def rot (g : Z2) : Z2 := ![g 0 - g 1 - 1, g 0 + g 1]

lemma Y_mid (x : Z2) (d : Fin 4) :
    2 * Y x d 0 = (2 * x 0 + step d 0) - (2 * x 1 + step d 1) - 1 ∧
      2 * Y x d 1 = (2 * x 0 + step d 0) + (2 * x 1 + step d 1) - 1 := by
  obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
  rcases four d with rfl | rfl | rfl | rfl <;>
    simp only [Y, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, *] <;> omega

lemma mpos_iff (x x' : Z2) (a b : Fin 4) : mpos x a = mpos x' b ↔
    2 * x 0 + step a 0 = 2 * x' 0 + step b 0 ∧ 2 * x 1 + step a 1 = 2 * x' 1 + step b 1 := by
  have v : ∀ (y : Z2) (c : Fin 4) (i : Fin 2), (mpos y c).1 i = 2 * y i + step c i := by
    intro y c i
    show (2 • y + step c) i = _
    simp [two_mul]
  constructor
  · intro h
    exact ⟨by rw [← v, ← v, h], by rw [← v, ← v, h]⟩
  · rintro ⟨h0, h1⟩
    refine Subtype.ext (funext fun i => ?_)
    rw [v, v]
    fin_cases i <;> assumption

lemma Y_eq_iff (x x' : Z2) (a b : Fin 4) : Y x a = Y x' b ↔ mpos x a = mpos x' b := by
  have h1 := Y_mid x a
  have h2 := Y_mid x' b
  rw [mpos_iff]
  constructor
  · intro h
    rw [h] at h1
    omega
  · intro h
    funext i
    fin_cases i
    · show Y x a 0 = Y x' b 0
      omega
    · show Y x a 1 = Y x' b 1
      omega

lemma Y_arc (x : Z2) (d : Fin 4) : Y x (d - 1) = Y x d + step (d - 1) := by
  obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
  have c : (0 : Fin 4) - 1 = 3 ∧ (1 : Fin 4) - 1 = 0 ∧ (2 : Fin 4) - 1 = 1 ∧
      (3 : Fin 4) - 1 = 2 := by decide
  funext i
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl <;> rcases four d with rfl | rfl | rfl | rfl <;>
    simp only [Y, Pi.add_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      c.1, c.2.1, c.2.2.1, c.2.2.2, *] <;> omega

/-- The next arc either goes round the same site or switches to the neighbour. -/
lemma arc_cases (x x' : Z2) (a b : Fin 4) (h : mpos x' b = mpos x (a - 1)) :
    (x' = x ∧ b = a - 1) ∨ (x' = x + step (a - 1) ∧ b = a + 1) := by
  rw [mpos_iff] at h
  have key : ∀ p q : Fin 4, (step p 0 - step q 0) % 2 = 0 → (step p 1 - step q 1) % 2 = 0 →
      q = p ∨ q = p + 2 := by decide
  have opp : ∀ p : Fin 4, step (p + 2) 0 = -step p 0 ∧ step (p + 2) 1 = -step p 1 := by decide
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by omega
  rcases key (a - 1) b (by omega) (by omega) with e | e
  · refine Or.inl ⟨funext fun i => ?_, e⟩
    subst e
    rcases two i with rfl | rfl <;> omega
  · have e' : b = a + 1 := by
      rw [e]
      have : ∀ p : Fin 4, p - 1 + 2 = p + 1 := by decide
      exact this a
    refine Or.inr ⟨funext fun i => ?_, e'⟩
    subst e
    have := opp (a - 1)
    rw [Pi.add_apply]
    rcases two i with rfl | rfl <;> omega

/-- The jump of the walk of the switches across the edge from the face `g` to the face `g + e₀` is
that of the turned circuit at the midpoint of that edge. -/
lemma jump {m : ℕ} [NeZero m] (l : Loop m) (i : ZMod m) (g x x' : Z2) (a b : Fin 4)
    (arc : mpos x' b = mpos x (a - 1)) (lx : l.x i = Y x' b) (ld : l.d i = b - 1)
    (ld' : l.d (i - 1) = a - 1) (hp : mpos x' b = mpos (g + step 0) 1) :
    (if x' ≠ x then wt g x (a - 1) - wt (g + step 0) x (a - 1) else 0)
      = l.wind (face (l.x i) 2) - l.wind (face (l.x i) 0) := by
  have w : ∀ q : Fin 4, l.wind (face (l.x i) q)
      = if (q - (b - 1)).val < (a - 1 + 2 - (b - 1)).val then 1 else 0 := by
    intro q
    rw [l.wind_face i q, l.wind_right i, zero_add, Loop.rin, ld, ld']
  rw [mpos_iff] at hp
  obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
  have g0 : (g + step 0) 0 = g 0 + 1 ∧ (g + step 0) 1 = g 1 := by
    simp [s00, s01]
  rw [w, w]
  have odd : b = 1 ∨ b = 3 := by
    have key : ∀ b : Fin 4, step b 0 % 2 = 0 → b = 1 ∨ b = 3 := by decide
    exact key b (by omega)
  rcases arc_cases x x' a b arc with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have ea : a = b + 1 := by rw [c2, sub_add_cancel]
    rw [if_neg (not_not_intro c1), ea]
    rcases odd with rfl | rfl <;> decide
  · have ea : a = b - 1 := by rw [c2, add_sub_cancel_right]
    have mv : x' ≠ x := by
      intro h
      have z : step (a - 1) = 0 := left_eq_add.1 (h.symm.trans c1)
      have nz : ∀ p : Fin 4, step p ≠ 0 := by decide
      exact nz _ z
    rw [if_pos mv, wt_horizontal]
    have n0 := congrFun c1 0
    have n1 := congrFun c1 1
    rw [Pi.add_apply] at n0 n1
    rcases odd with rfl | rfl
    · have ea' : a - 1 = 3 := by rw [ea]; decide
      rw [ea'] at n0 n1 ⊢
      have hx : x = g + step 0 + step 1 := by
        simp only [Pi.add_apply, s00, s01, s10, s11, s30, s31] at hp n0 n1
        funext k
        have two : k = 0 ∨ k = 1 := by omega
        rcases two with rfl | rfl <;>
          simp only [Pi.add_apply, s00, s01, s10, s11] <;> omega
      have no : ¬ ((3 : Fin 4) = 1 ∧ x = g + step 0) := by
        rintro ⟨h, -⟩
        exact absurd h (by decide)
      rw [if_neg no, if_pos ⟨rfl, hx⟩]
      decide
    · have ea' : a - 1 = 1 := by rw [ea]; decide
      rw [ea'] at n0 n1 ⊢
      have hx : x = g + step 0 := by
        simp only [Pi.add_apply, s00, s01, s10, s11, s30, s31] at hp n0 n1
        funext k
        have two : k = 0 ∨ k = 1 := by omega
        rcases two with rfl | rfl <;>
          simp only [Pi.add_apply, s00, s01, s10, s11] <;> omega
      have no : ¬ ((1 : Fin 4) = 3 ∧ x = g + step 0 + step 1) := by
        rintro ⟨h, -⟩
        exact absurd h (by decide)
      rw [if_pos ⟨rfl, hx⟩, if_neg no]
      decide

/-- Away from the midpoint of that edge the walk of the switches does not jump. -/
lemma no_jump (g x x' : Z2) (a b : Fin 4) (arc : mpos x' b = mpos x (a - 1))
    (hp : mpos x' b ≠ mpos (g + step 0) 1) :
    (if x' ≠ x then wt g x (a - 1) - wt (g + step 0) x (a - 1) else 0) = 0 := by
  split_ifs with mv
  swap
  · rfl
  obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
  rw [wt_horizontal, if_neg, if_neg, sub_zero]
  · rintro ⟨e, h⟩
    refine hp (arc.trans ?_)
    rw [mpos_iff, e, h]
    refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply, s00, s01, s10, s11, s30, s31] <;> omega
  · rintro ⟨e, h⟩
    refine hp (arc.trans ?_)
    rw [mpos_iff, e, h]
    refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply, s00, s01, s10, s11, s30, s31] <;> omega

end X14b

open X14b

theorem medialCcw_holds : medialCcw := by
  intro q _ w hs h4
  have hL := w.pos
  set L := w.len with hLdef
  have : NeZero L := ⟨by omega⟩
  have mz : mulG q 0 = 0 := X24a.mulG_zero q
  have perx : Function.Periodic w.x L := fun n => by rw [w.winding, mz, add_zero]
  have perd : Function.Periodic w.d L := w.dper
  set X : ZMod L → Z2 := fun k => w.x k.val with hX
  set D : ZMod L → Fin 4 := fun k => w.d k.val with hD
  have castX : ∀ n : ℕ, X (n : ZMod L) = w.x n := fun n => by
    simp only [hX, ZMod.val_natCast, perx.map_mod_nat]
  have castD : ∀ n : ℕ, D (n : ZMod L) = w.d n := fun n => by
    simp only [hD, ZMod.val_natCast, perd.map_mod_nat]
  have succ : ∀ k : ZMod L, ((k.val + 1 : ℕ) : ZMod L) = k + 1 := fun k => by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have Xs : ∀ k : ZMod L, X (k + 1) = w.x (k.val + 1) := fun k => by rw [← succ, castX]
  have Ds : ∀ k : ZMod L, D (k + 1) = w.d (k.val + 1) := fun k => by rw [← succ, castD]
  have arc : ∀ k, mpos (X (k + 1)) (D (k + 1)) = mpos (X k) (D k - 1) := fun k => by
    rw [Xs, Ds]; exact w.next k.val
  have range : ∀ F : ℕ → ℤ, ∑ k : ZMod L, F k.val = ∑ n ∈ Finset.range L, F n := by
    intro F
    obtain ⟨p, hp⟩ : ∃ p, L = p + 1 := ⟨L - 1, by omega⟩
    revert this
    rw [hp]
    intro _
    exact Fin.sum_univ_eq_sum_range F (p + 1)
  have turning : ∑ k : ZMod L, turn (D k) (D (k + 1)) = 4 := by
    rw [← h4, MWalk.turning, ← hLdef, ← range fun n => turn (w.d n) (w.d (n + 1))]
    exact Finset.sum_congr rfl fun k _ => by rw [Ds]
  have one : ∀ k, D (k + 1) = D k - 1 ∨ D (k + 1) = D k + 1 := fun k =>
    (arc_cases _ _ _ _ (arc k)).imp And.right And.right
  have L3 : 3 ≤ L := by
    have le : ∀ k : ZMod L, turn (D k) (D (k + 1)) ≤ 1 := by
      intro k
      have t : ∀ a : Fin 4, turn a (a - 1) ≤ 1 ∧ turn a (a + 1) ≤ 1 := by decide
      rcases one k with h | h <;> rw [h]
      exacts [(t _).1, (t _).2]
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => le k
    rw [turning, Finset.sum_const, Finset.card_univ, ZMod.card] at this
    simp at this
    omega
  -- the turned circuit
  have inj : Function.Injective fun k => Y (X k) (D k) := by
    intro a b h
    refine ZMod.val_injective _ (hs _ _ (ZMod.val_lt a) (ZMod.val_lt b) ⟨0, ?_⟩)
    rw [mz, smul_zero, add_zero]
    exact congrArg Subtype.val ((Y_eq_iff _ _ _ _).1 h)
  have next : ∀ k, Y (X (k + 1)) (D (k + 1)) = Y (X k) (D k) + step (D k - 1) := fun k => by
    rw [(Y_eq_iff _ _ _ _).2 (arc k), Y_arc]
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ :=
    J2W.loop_of_closed L3 (fun k => Y (X k) (D k)) (fun k => D k - 1) inj next
  swap
  · exfalso
    have ld2 : ∀ k, l.d k = D (k0 - k - 1) + 1 := fun k => by
      have c : ∀ p : Fin 4, p - 1 + 2 = p + 1 := by decide
      rw [ld, c]
    have t : ∀ k, turn (l.d (k - 1)) (l.d k)
        = -turn (D (k0 - k - 1)) (D (k0 - k - 1 + 1)) := by
      intro k
      have c : ∀ a : Fin 4, turn (a - 1 + 1) (a + 1) = -turn a (a - 1) ∧
          turn (a + 1 + 1) (a + 1) = -turn a (a + 1) := by decide
      rw [ld2, ld2, show k0 - (k - 1) - 1 = k0 - k - 1 + 1 by ring]
      rcases one (k0 - k - 1) with h | h <;> rw [h]
      exacts [(c _).1, (c _).2]
    have s := l.sum_turn
    rw [Finset.sum_congr rfl fun k _ => t k, Finset.sum_neg_distrib] at s
    have r : ∑ k : ZMod L, turn (D (k0 - k - 1)) (D (k0 - k - 1 + 1)) = 4 :=
      (Equiv.sum_comp ((Equiv.subLeft k0).trans (Equiv.subRight 1))
        fun k => turn (D k) (D (k + 1))).trans turning
    omega
  -- its index at the start of the arc `j`
  have lxj : ∀ j, l.x (j - k0) = Y (X j) (D j) := fun j => by rw [lx, sub_add_cancel]
  have ldj : ∀ j, l.d (j - k0) = D j - 1 := fun j => by rw [ld, sub_add_cancel]
  set G : Z2 → ℤ := fun g => ∑ j : ZMod L,
    if X (j + 1) ≠ X j then wt g (X j) (D j - 1) else 0 with hG
  have same : ∀ g, l.wind (rot g) - G g = l.wind (rot (g + step 0)) - G (g + step 0) := by
    intro g
    set v := rot (g + step 0) with hv
    have vY : v = Y (g + step 0) 1 := by
      obtain ⟨s00, s01, s10, s11, -⟩ := step_vals
      funext i
      have two : i = 0 ∨ i = 1 := by omega
      rcases two with rfl | rfl <;>
        simp only [hv, rot, Y, Pi.add_apply, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, *] <;> omega
    have face2 : face v 2 = rot g := by
      obtain ⟨s00, s01, s10, s11, -⟩ := step_vals
      rw [face_two]
      funext i
      have two : i = 0 ∨ i = 1 := by omega
      rcases two with rfl | rfl <;>
        simp only [hv, rot, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, *] <;> omega
    set c : ZMod L → ℤ := fun j => if X (j + 1) ≠ X j
      then wt g (X j) (D j - 1) - wt (g + step 0) (X j) (D j - 1) else 0 with hc
    have diff : G g - G (g + step 0) = ∑ j, c (j - 1) := by
      rw [show ∑ j, c (j - 1) = ∑ j, c j from Equiv.sum_comp (Equiv.subRight 1) c, hG,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc]
      split_ifs <;> simp
    have arc' : ∀ j, mpos (X j) (D j) = mpos (X (j - 1)) (D (j - 1) - 1) := fun j => by
      have := arc (j - 1)
      rwa [sub_add_cancel] at this
    have val : ∀ j, c (j - 1) = if X j ≠ X (j - 1) then wt g (X (j - 1)) (D (j - 1) - 1)
        - wt (g + step 0) (X (j - 1)) (D (j - 1) - 1) else 0 := fun j => by
      simp only [hc, sub_add_cancel]
    have total : ∑ j, c (j - 1) = l.wind (face v 2) - l.wind (face v 0) := by
      by_cases hit : ∃ j, mpos (X j) (D j) = mpos (g + step 0) 1
      · obtain ⟨j, hj⟩ := hit
        have vj : l.x (j - k0) = v := by rw [lxj, vY, Y_eq_iff, hj]
        rw [Finset.sum_eq_single j]
        · have ld' : l.d (j - k0 - 1) = D (j - 1) - 1 := by
            rw [sub_right_comm, ldj]
          rw [val, ← vj]
          exact X14b.jump l (j - k0) g _ _ _ _ (arc' j) (lxj j) (ldj j) ld' hj
        · intro i _ hi
          rw [val]
          refine no_jump g _ _ _ _ (arc' i) fun h => hi (inj ?_)
          exact (Y_eq_iff _ _ _ _).2 (h.trans hj.symm)
        · intro h
          exact absurd (Finset.mem_univ j) h
      · have off : ∀ i, l.x i ≠ v := fun i h => by
          have e := lxj (i + k0)
          rw [add_sub_cancel_right, h, vY, eq_comm, Y_eq_iff] at e
          exact hit ⟨_, e⟩
        rw [Finset.sum_eq_zero fun j _ => ?_, l.wind_off v off, face_zero, sub_self]
        rw [val]
        exact no_jump g _ _ _ _ (arc' j) fun h => hit ⟨j, h⟩
    rw [face2, face_zero] at total
    omega
  have agree : ∀ g, l.wind (rot g) = G g := by
    intro g
    have shift : ∀ n : ℕ, l.wind (rot g) - G g
        = l.wind (rot (g + n • step 0)) - G (g + n • step 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [ih, same, succ_nsmul, add_assoc]
    set B : ℤ := (∑ k, |X k 0|) + (∑ k, |l.x k 0|) + |g 0| + |g 1| + 1 with hB
    have s1 : 0 ≤ ∑ k, |X k 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s2 : 0 ≤ ∑ k, |l.x k 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have Bn : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by positivity)
    set h := g + B.toNat • step 0 with hh
    have h0 : h 0 = g 0 + B ∧ h 1 = g 1 := by
      obtain ⟨s00, s01, -⟩ := step_vals
      simp [hh, s00, s01, Bn]
    have a0 := neg_abs_le (g 0)
    have a1 := le_abs_self (g 1)
    have a2 := abs_nonneg (g 0)
    have a3 := abs_nonneg (g 1)
    have z1 : G h = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have b1 : |X k 0| ≤ ∑ k, |X k 0| :=
        Finset.single_le_sum (f := fun k => |X k 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      have b2 := le_abs_self (X k 0)
      have far : ¬ h 0 < X k 0 := by omega
      simp [wt, far]
    have z2 : l.wind (rot h) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have b1 : |l.x k 0| ≤ ∑ k, |l.x k 0| :=
        Finset.single_le_sum (f := fun k => |l.x k 0|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
      have b2 := le_abs_self (l.x k 0)
      have r : rot h 0 = h 0 - h 1 - 1 := rfl
      have far : ¬ rot h 0 < l.x k 0 := by omega
      simp [wt, far]
    have := shift B.toNat
    rw [← hh, z1, z2] at this
    omega
  -- a face on which the walk of the switches winds
  set g : Z2 := X k0 - (![![0, 1], ![0, 0], ![1, 0], ![1, 1]] : Fin 4 → Z2) (D k0) with hg
  have left : face (l.x 0) (l.d 0) = rot g := by
    have x0 := lxj k0
    have d0 := ldj k0
    rw [sub_self] at x0 d0
    rw [x0, d0, hg]
    generalize X k0 = x
    generalize D k0 = a
    obtain ⟨s00, s01, s10, s11, s20, s21, s30, s31⟩ := step_vals
    have c : (0 : Fin 4) - 1 = 3 ∧ (1 : Fin 4) - 1 = 0 ∧ (2 : Fin 4) - 1 = 1 ∧
        (3 : Fin 4) - 1 = 2 := by decide
    funext i
    have two : i = 0 ∨ i = 1 := by omega
    rcases two with rfl | rfl <;> rcases four a with rfl | rfl | rfl | rfl <;>
      simp only [c.1, c.2.1, c.2.2.1, c.2.2.2, face_zero, face_one, face_two, face_three, rot, Y,
        Pi.sub_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, *] <;> omega
  have pos : G g = 1 := by
    rw [← agree, ← left, l.wind_left, l.wind_right, zero_add]
  have gw : gwind L w.x (fun n => w.d n - 1) g = G g := by
    rw [gwind, ← range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Xs]
  obtain ⟨m, c, hc⟩ := exists_ccw L w.x (fun n => w.d n - 1) g
    (fun n _ h => by
      rcases arc_cases _ _ _ _ (w.next n) with ⟨e, -⟩ | ⟨e, -⟩
      exacts [absurd e h, e])
    (by rw [← zero_add L, perx]) (by rw [gw, pos]; exact one_pos)
  exact ⟨m, c, fun i => by
    obtain ⟨n, -, c1, c2, c3⟩ := hc i
    exact ⟨n, c1, c2, c3⟩⟩

end FinalRotors

#print axioms FinalRotors.medialCcw_holds
