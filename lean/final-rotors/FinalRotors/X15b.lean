/-
Symmetry in final rotors: two closed medial walks whose periods are not parallel meet
at a midpoint.

The switches of a medial walk are the edges of a lattice walk with the same period. A shortest path through
these edges from a vertex to a translate of it, by a nonzero multiple of the period, repeats to a periodic
simple path. Two such paths which are not parallel share an edge or cross at right angles (`linesMeet`). A
shared edge gives a shared midpoint. At a crossing one walk uses an edge of the first path, so it meets a
midpoint of one of the two perpendicular edges at the common vertex, and the other walk meets both.
-/
import FinalRotors.F
import FinalRotors.X24a
import FinalRotors.X24c

namespace FinalRotors

namespace X15b

open AlignedRotor

variable {q h : Z2}

/-- The midpoint with doubled coordinates `p` is met by the walk, modulo periods. -/
def Vis (w : MWalk q h) (p : Z2) : Prop := ∃ i z, p = (mpos (w.x i) (w.d i)).1 + 2 • mulG q z

/-- The walk switches along the edge from `a` in direction `e`, in one of the two senses, in some period. -/
def Edge (w : MWalk q h) (a : Z2) (e : Fin 4) : Prop :=
  ∃ n, ∃ k : ℤ, w.x (n + 1) ≠ w.x n ∧
    (a = w.x n + k • mulG q h ∧ e = w.d n - 1 ∨ a = w.x (n + 1) + k • mulG q h ∧ e = w.d n + 1)

/-- The two descriptions of a midpoint. -/
theorem mid_cases (x x' : Z2) (d d' : Fin 4) (H : (mpos x' d').1 = (mpos x d).1) :
    x' = x ∧ d' = d ∨ x' = x + step d ∧ d' = d + 2 := by
  have h0 := congrFun H 0
  have h1 := congrFun H 1
  simp only [mpos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h0 h1
  fin_cases d <;> fin_cases d' <;>
    simp [step, funext_iff, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail] at h0 h1 ⊢ <;> omega

/-- One arc of the walk stays at its vertex, or switches along the edge it points to. -/
theorem step_cases (w : MWalk q h) (n : ℕ) :
    w.x (n + 1) = w.x n ∨ (w.x (n + 1) = w.x n + step (w.d n - 1) ∧ w.d (n + 1) = w.d n + 1) := by
  have e : ∀ d : Fin 4, d - 1 + 2 = d + 1 := by decide
  rcases mid_cases _ _ _ _ (congrArg Subtype.val (w.next n)) with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.trans (e _)⟩

theorem edge_add (w : MWalk q h) {a : Z2} {e : Fin 4} (H : Edge w a e) (m : ℤ) :
    Edge w (a + m • mulG q h) e := by
  obtain ⟨n, k, hne, H⟩ := H
  refine ⟨n, k + m, hne, ?_⟩
  rcases H with ⟨ha, he⟩ | ⟨ha, he⟩
  · exact Or.inl ⟨by rw [ha, add_smul, add_assoc], he⟩
  · exact Or.inr ⟨by rw [ha, add_smul, add_assoc], he⟩

/-- The midpoint of a switched edge is met. -/
theorem vis_mid (w : MWalk q h) {a : Z2} {e : Fin 4} (H : Edge w a e) : Vis w (2 • a + step e) := by
  obtain ⟨n, k, hne, H⟩ := H
  obtain ⟨-, hd⟩ := (step_cases w n).resolve_left hne
  rcases H with ⟨ha, he⟩ | ⟨ha, he⟩
  · refine ⟨n + 1, k • h, ?_⟩
    rw [w.next n, X24a.mulG_zsmul, ha, he]
    show _ = (2 • w.x n + step (w.d n - 1)) + 2 • (k • mulG q h)
    rw [smul_add]
    abel
  · refine ⟨n + 1, k • h, ?_⟩
    rw [X24a.mulG_zsmul, ha, he, ← hd]
    show _ = (2 • w.x (n + 1) + step (w.d (n + 1))) + 2 • (k • mulG q h)
    rw [smul_add]
    abel

/-- At each end of a switched edge a midpoint of a perpendicular edge is met. -/
theorem vis_perp (w : MWalk q h) {a : Z2} {e : Fin 4} (H : Edge w a e) :
    Vis w (2 • a + step (e + 1)) ∨ Vis w (2 • a + step (e + 3)) := by
  obtain ⟨n, k, hne, H⟩ := H
  obtain ⟨-, hd⟩ := (step_cases w n).resolve_left hne
  rcases H with ⟨ha, he⟩ | ⟨ha, he⟩
  · have e1 : ∀ d : Fin 4, d - 1 + 1 = d := by decide
    refine Or.inl ⟨n, k • h, ?_⟩
    rw [X24a.mulG_zsmul, ha, he, e1]
    show _ = (2 • w.x n + step (w.d n)) + 2 • (k • mulG q h)
    rw [smul_add]
    abel
  · have e3 : ∀ d : Fin 4, d + 1 + 3 = d + 1 - 1 := by decide
    refine Or.inr ⟨n + 1 + 1, k • h, ?_⟩
    rw [w.next (n + 1), X24a.mulG_zsmul, ha, he, hd, e3]
    show _ = (2 • w.x (n + 1) + step (w.d n + 1 - 1)) + 2 • (k • mulG q h)
    rw [smul_add]
    abel

/-- A path of `L` switched edges. -/
def IsPath (w : MWalk q h) (L : ℕ) (γ : ℕ → Z2) (D : ℕ → Fin 4) : Prop :=
  ∀ i < L, γ (i + 1) = γ i + step (D i) ∧ Edge w (γ i) (D i)

theorem path_exists (w : MWalk q h) (n : ℕ) : ∃ L γ D, IsPath w L γ D ∧ γ 0 = w.x 0 ∧ γ L = w.x n := by
  induction n with
  | zero => exact ⟨0, fun _ => w.x 0, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, rfl⟩
  | succ n ih =>
    obtain ⟨L, γ, D, hp, h0, hL⟩ := ih
    rcases step_cases w n with hs | ⟨hs, -⟩
    · exact ⟨L, γ, D, hp, h0, by rw [hs]; exact hL⟩
    · have hne : w.x (n + 1) ≠ w.x n := by
        intro hh
        have nz : ∀ d : Fin 4, step d ≠ 0 := by decide
        rw [hs] at hh
        exact nz _ (add_left_cancel (hh.trans (add_zero _).symm))
      refine ⟨L + 1, fun i => if i ≤ L then γ i else w.x (n + 1), fun i => if i < L then D i else w.d n - 1,
        ?_, by simp [h0], by simp⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
      · simp only [if_pos hi'.le, if_pos (show i + 1 ≤ L by omega), if_pos hi']
        exact hp i hi'
      · rw [hi']
        simp only [le_refl, if_true, if_neg (show ¬ L + 1 ≤ L by omega), if_neg (lt_irrefl L), hL]
        exact ⟨hs, n, 0, hne, Or.inl ⟨by rw [zero_smul, add_zero], rfl⟩⟩

/-- There is a path of `L` switched edges from a vertex to another translate of it. -/
def Closes (w : MWalk q h) (L : ℕ) : Prop :=
  ∃ γ D, IsPath w L γ D ∧ ∃ k : ℤ, k ≠ 0 ∧ γ L = γ 0 + k • mulG q h

theorem closes_exists (w : MWalk q h) : ∃ L, Closes w L := by
  obtain ⟨L, γ, D, hp, h0, hL⟩ := path_exists w w.len
  refine ⟨L, γ, D, hp, 1, one_ne_zero, ?_⟩
  rw [hL, h0, one_smul]
  simpa using w.winding 0

/-- A shortest closing path repeats to a periodic simple path. -/
theorem line_exists (w : MWalk q h) (hper : mulG q h ≠ 0) :
    ∃ P : LatticeLine, (∃ k : ℤ, k ≠ 0 ∧ P.p = k • mulG q h) ∧ ∀ n, Edge w (P.X n) (P.D n) := by
  classical
  have ex := closes_exists w
  obtain ⟨L, hLc, hmin⟩ : ∃ L, Closes w L ∧ ∀ L' < L, ¬ Closes w L' :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min ex h⟩
  obtain ⟨γ, D, hp, k, hk, hγ⟩ := hLc
  have hkp : k • mulG q h ≠ 0 := smul_ne_zero hk hper
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at hγ
      exact absurd (add_left_cancel (hγ.symm.trans (add_zero _).symm)) hkp
    · exact h0
  -- the vertices of a shortest path differ modulo periods
  have key : ∀ i j, j < i → i < L → ∀ m : ℤ, γ i ≠ γ j + m • mulG q h := by
    intro i j hji hiL m heq
    by_cases hm : m = 0
    · rw [hm, zero_smul, add_zero] at heq
      refine hmin (L - (i - j)) (by omega) ⟨fun t => if t ≤ j then γ t else γ (t + (i - j)),
        fun t => if t < j then D t else D (t + (i - j)), ?_, k, hk, ?_⟩
      · intro t ht
        rcases lt_trichotomy t j with h1 | h1 | h1
        · simp only [if_pos h1.le, if_pos (show t + 1 ≤ j by omega), if_pos h1]
          exact hp t (by omega)
        · rw [h1]
          have e1 : j + 1 + (i - j) = i + 1 := by omega
          simp only [le_refl, if_true, if_neg (show ¬ j + 1 ≤ j by omega), if_neg (lt_irrefl j), e1,
            Nat.add_sub_cancel' hji.le]
          rw [← heq]
          exact hp i hiL
        · simp only [if_neg (show ¬ t ≤ j by omega), if_neg (show ¬ t + 1 ≤ j by omega),
            if_neg (show ¬ t < j by omega), show t + 1 + (i - j) = t + (i - j) + 1 by omega]
          exact hp _ (by omega)
      · simp only [if_neg (show ¬ L - (i - j) ≤ j by omega), if_pos (Nat.zero_le j),
          show L - (i - j) + (i - j) = L by omega]
        exact hγ
    · refine hmin (i - j) (by omega) ⟨fun t => γ (j + t), fun t => D (j + t),
        fun t ht => hp (j + t) (by omega), m, hm, ?_⟩
      show γ (j + (i - j)) = γ (j + 0) + m • mulG q h
      rw [Nat.add_sub_cancel' hji.le, add_zero]
      exact heq
  have distinct : ∀ i j, i < L → j < L → ∀ m : ℤ, γ i = γ j + m • mulG q h → i = j := by
    intro i j hi hj m heq
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd (show γ j = γ i + (-m) • mulG q h by rw [heq, neg_smul, add_neg_cancel_right])
        (key j i h1 hj (-m))
    · exact h1
    · exact absurd heq (key i j h1 hi m)
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL0
  have rem : ∀ n : ℤ, 0 ≤ n % (L : ℤ) ∧ n % (L : ℤ) < L := fun n =>
    ⟨Int.emod_nonneg n hLz.ne', Int.emod_lt_of_pos n hLz⟩
  have hr : ∀ n : ℤ, (n % (L : ℤ)).toNat < L := fun n => by
    have := rem n
    omega
  set X : ℤ → Z2 := fun n => γ (n % (L : ℤ)).toNat + (n / (L : ℤ)) • (k • mulG q h) with hX
  have next : ∀ n : ℤ, X (n + 1) = X n + step (D (n % (L : ℤ)).toNat) := by
    intro n
    obtain ⟨h1, h2⟩ := rem n
    have h3 := Int.emod_add_mul_ediv n (L : ℤ)
    have hs := (hp _ (hr n)).1
    by_cases hc : n % (L : ℤ) + 1 < L
    · obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique hLz).2
        (show (n % (L : ℤ) + 1) + (L : ℤ) * (n / (L : ℤ)) = n + 1 ∧ 0 ≤ n % (L : ℤ) + 1
            ∧ n % (L : ℤ) + 1 < L from ⟨by omega, by omega, hc⟩)
      have e3 : (n % (L : ℤ) + 1).toNat = (n % (L : ℤ)).toNat + 1 := by omega
      simp only [hX]
      rw [e1, e2, e3, hs]
      abel
    · obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique hLz).2
        (show (0 : ℤ) + (L : ℤ) * (n / (L : ℤ) + 1) = n + 1 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < L from
          ⟨by rw [mul_add, mul_one]; omega, le_rfl, hLz⟩)
      have e3 : (n % (L : ℤ)).toNat + 1 = L := by omega
      rw [e3, hγ] at hs
      simp only [hX]
      rw [e1, e2, Int.toNat_zero, add_smul, one_smul, add_comm ((n / (L : ℤ)) • (k • mulG q h)), ← add_assoc,
        hs]
      abel
  have per : ∀ n : ℤ, X (n + L) = X n + k • mulG q h := by
    intro n
    obtain ⟨h1, h2⟩ := rem n
    have h3 := Int.emod_add_mul_ediv n (L : ℤ)
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique hLz).2
      (show n % (L : ℤ) + (L : ℤ) * (n / (L : ℤ) + 1) = n + L ∧ 0 ≤ n % (L : ℤ) ∧ n % (L : ℤ) < L from
        ⟨by rw [mul_add, mul_one]; omega, h1, h2⟩)
    simp only [hX]
    rw [e1, e2, add_smul, one_smul, add_assoc]
  have inj : Function.Injective X := by
    intro n m H
    simp only [hX] at H
    have e : γ (n % (L : ℤ)).toNat
        = γ (m % (L : ℤ)).toNat + ((m / (L : ℤ) - n / (L : ℤ)) * k) • mulG q h := by
      rw [mul_smul, sub_smul, ← add_sub_assoc, ← H, add_sub_cancel_right]
    have hrr := distinct _ _ (hr n) (hr m) _ e
    rw [hrr] at H
    have hc : n / (L : ℤ) = m / (L : ℤ) := smul_left_injective ℤ hkp (add_left_cancel H)
    have h3 := Int.emod_add_mul_ediv n (L : ℤ)
    have h4 := Int.emod_add_mul_ediv m (L : ℤ)
    have h5 := rem n
    have h6 := rem m
    rw [hc] at h3
    omega
  refine ⟨⟨X, fun n => D (n % (L : ℤ)).toNat, L, k • mulG q h, hL0, hkp, next, per, inj⟩, ⟨k, hk, rfl⟩,
    fun n => ?_⟩
  show Edge w (γ (n % (L : ℤ)).toNat + (n / (L : ℤ)) • (k • mulG q h)) (D (n % (L : ℤ)).toNat)
  rw [← mul_smul]
  exact edge_add w (hp _ (hr n)).2 _

theorem walksMeet_holds : walksMeet := by
  intro q hq h1 h2 hdet w1 w2
  have ne1 : h1 ≠ 0 := by
    rintro rfl
    exact hdet (by simp [det2])
  have ne2 : h2 ≠ 0 := by
    rintro rfl
    exact hdet (by simp [det2])
  obtain ⟨P, ⟨k1, hk1, hP⟩, eP⟩ := line_exists w1 (X24a.mulG_ne_zero hq ne1)
  obtain ⟨Q, ⟨k2, hk2, hQ⟩, eQ⟩ := line_exists w2 (X24a.mulG_ne_zero hq ne2)
  have hd : det2 P.p Q.p ≠ 0 := by
    have e : det2 P.p Q.p = k1 * k2 * (q 0 ^ 2 + q 1 ^ 2) * det2 h1 h2 := by
      rw [hP, hQ]
      simp [det2, mulG]
      ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hk1 hk2) fun H => hq ?_) hdet
    have a : q 0 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have b : q 1 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    funext i
    fin_cases i
    · exact sq_eq_zero_iff.1 a
    · exact sq_eq_zero_iff.1 b
  have meet : ∀ p, Vis w1 p → Vis w2 p →
      ∃ i j z, (mpos (w1.x i) (w1.d i)).1 = (mpos (w2.x j) (w2.d j)).1 + 2 • mulG q z := by
    rintro p ⟨i, z1, a⟩ ⟨j, z2, b⟩
    refine ⟨i, j, z2 - z1, ?_⟩
    rw [sub_eq_add_neg, X24a.mulG_add, X24a.mulG_neg, smul_add, smul_neg, ← add_assoc, ← b, a,
      add_neg_cancel_right]
  have back : ∀ d : Fin 4, 2 • step d + step (d + 2) = step d := by decide
  obtain ⟨n, m, hm⟩ := linesMeet_holds P Q hd
  rcases hm with ⟨hx, hD⟩ | ⟨hx, hD⟩ | ⟨hx, hPD, hQD, hperp⟩
  · exact meet _ (vis_mid w1 (eP n)) (by rw [hx, hD]; exact vis_mid w2 (eQ m))
  · refine meet _ (vis_mid w1 (eP n)) ?_
    have e : 2 • P.X n + step (P.D n) = 2 • Q.X m + step (Q.D m) := by
      rw [hx, hD, Q.next, smul_add, add_assoc, back]
    rw [e]
    exact vis_mid w2 (eQ m)
  · have out : Vis w2 (2 • P.X (n + 1) + step (Q.D m)) := by
      rw [hx, ← hQD]
      exact vis_mid w2 (eQ (m + 1))
    have inc : Vis w2 (2 • P.X (n + 1) + step (Q.D m + 2)) := by
      have e : 2 • P.X (n + 1) + step (Q.D m + 2) = 2 • Q.X m + step (Q.D m) := by
        rw [hx, Q.next, smul_add, add_assoc, back]
      rw [e]
      exact vis_mid w2 (eQ m)
    have both : Vis w2 (2 • P.X (n + 1) + step (P.D (n + 1) + 1))
        ∧ Vis w2 (2 • P.X (n + 1) + step (P.D (n + 1) + 3)) := by
      rw [hPD]
      rcases hperp with H | H
      · have e : ∀ d : Fin 4, d + 1 + 2 = d + 3 := by decide
        rw [H] at out inc
        rw [e] at inc
        exact ⟨out, inc⟩
      · have e : ∀ d : Fin 4, d + 3 + 2 = d + 1 := by decide
        rw [H] at out inc
        rw [e] at inc
        exact ⟨inc, out⟩
    rcases vis_perp w1 (eP (n + 1)) with a | a
    · exact meet _ a both.1
    · exact meet _ a both.2

end X15b

theorem walksMeet_holds : walksMeet := X15b.walksMeet_holds

end FinalRotors

#print axioms FinalRotors.walksMeet_holds
