/-
General facts on lattice sites, lattice lines and their stretches, for lifting a disk:
distances in coordinates of periods, the edge between two faces under a translation, and the face path of a
stretch of a lattice line. -/
import FinalRotors.J3
import FinalRotors.J2P

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace J3Lift

/-! ### Sites as complex numbers -/

lemma toC_sub (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

lemma toC_mulG (q w : Z2) : toC (mulG q w) = toC q * toC w := by
  apply Complex.ext <;> simp [toC, mulG, Complex.mul_re, Complex.mul_im]

lemma mulG_zsmul (q w : Z2) (c : ℤ) : mulG q (c • w) = c • mulG q w := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

lemma norm_single (j : Fin 2) (s : ℤ) (hs : s = 1 ∨ s = -1) : ‖toC (Pi.single j s)‖ = 1 := by
  have e0 : toC (Pi.single 0 s) = (s : ℂ) := by apply Complex.ext <;> simp [toC]
  have e1 : toC (Pi.single 1 s) = (s : ℂ) * I := by apply Complex.ext <;> simp [toC]
  fin_cases j
  · show ‖toC (Pi.single 0 s)‖ = 1
    rw [e0]; rcases hs with rfl | rfl <;> simp
  · show ‖toC (Pi.single 1 s)‖ = 1
    rw [e1]; rcases hs with rfl | rfl <;> simp

lemma coord_le (f x : Z2) (i : Fin 2) : |(f i : ℝ) - x i| ≤ ‖toC (f - x)‖ := by
  rw [toC_sub]
  fin_cases i
  · simpa [toC] using Complex.abs_re_le_norm (toC f - toC x)
  · simpa [toC] using Complex.abs_im_le_norm (toC f - toC x)

/-- The distance of two sites from their coordinates in periods. -/
lemma dist_xi (q x y : Z2) (hq : toC q ≠ 0) :
    ‖toC (x - y)‖ ≤ (|xi q x 0 - xi q y 0| + |xi q x 1 - xi q y 1|) * ‖toC q‖ := by
  have h : toC (x - y) = (toC x / toC q - toC y / toC q) * toC q := by
    rw [toC_sub]; field_simp
  rw [h, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h2 := Complex.norm_le_abs_re_add_abs_im (toC x / toC q - toC y / toC q)
  simpa [xi, Complex.sub_re, Complex.sub_im] using h2

/-! ### Lines -/

lemma line_zsmul (M : LatticeLine) (c n : ℤ) : M.X (n + c * M.len) = M.X n + c • M.p := by
  induction c using Int.induction_on generalizing n with
  | zero => simp
  | succ i ih =>
    rw [show n + ((i : ℤ) + 1) * M.len = n + (i : ℤ) * M.len + M.len by ring, M.per, ih, add_smul,
      one_smul, add_assoc]
  | pred i ih =>
    have h := M.per (n + (-(i : ℤ) - 1) * M.len)
    rw [show n + (-(i : ℤ) - 1) * M.len + M.len = n + -(i : ℤ) * M.len by ring, ih] at h
    rw [sub_smul, one_smul, ← add_sub_assoc, h, add_sub_cancel_right]

lemma step_inj : Function.Injective step := by
  intro a b h
  revert h
  revert a b
  decide

lemma line_D (M : LatticeLine) (c n : ℤ) : M.D (n + c * M.len) = M.D n := by
  apply step_inj
  have h1 := M.next (n + c * M.len)
  rw [show n + c * M.len + 1 = n + 1 + c * M.len by ring, line_zsmul, line_zsmul, M.next n] at h1
  have h2 : M.X n + c • M.p + step (M.D n) = M.X n + c • M.p + step (M.D (n + c * M.len)) := by
    rw [← h1]; abel
  exact (add_left_cancel h2).symm

lemma crossedBy_back (f : Z2) (d : Fin 4) : crossedBy (f + step d) (d + 2) = crossedBy f d := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have a0 : (0 : Fin 4) + 2 = 2 := by decide
  have a1 : (1 : Fin 4) + 2 = 3 := by decide
  have a2 : (2 : Fin 4) + 2 = 0 := by decide
  have a3 : (3 : Fin 4) + 2 = 1 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n32 : (3 : Fin 4) ≠ 2 := by decide
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  fin_cases d <;> simp [crossedBy, a0, a1, a2, a3, s0, s1, s2, s3, n20, n21, n30, n31, n32, n10]

lemma crossedBy_add (f v : Z2) (d : Fin 4) :
    crossedBy (f + v) d = ((crossedBy f d).1 + v, (crossedBy f d).2) := by
  unfold crossedBy
  split_ifs <;> simp [add_right_comm]

lemma edgeOf_add (f v : Z2) (d : Fin 4) :
    edgeOf (f + v) d = ((edgeOf f d).1 + v, (edgeOf f d).2) := by
  unfold edgeOf
  split_ifs <;> simp [sub_add_eq_add_sub]

/-- The end of the crossed bond that names it is a corner of the face, next to the lower left one. -/
lemma corner (f : Z2) (d : Fin 4) :
    (∃ s, Loop.face (crossedBy f d).1 s = f) ∧ ‖toC (f - (crossedBy f d).1)‖ ≤ 1 := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have u0 : ‖toC (unitStep 0)‖ = 1 := norm_single 0 1 (Or.inl rfl)
  have u1 : ‖toC (unitStep 1)‖ = 1 := norm_single 1 1 (Or.inl rfl)
  have z : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
  unfold crossedBy
  split_ifs
  · refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [Loop.face_one, s0]; simp
    · rw [toC_sub, toC_add, sub_add_cancel_left, norm_neg, u0]
  · refine ⟨⟨3, ?_⟩, ?_⟩
    · rw [Loop.face_three, s1]; simp
    · rw [toC_sub, toC_add, sub_add_cancel_left, norm_neg, u1]
  · exact ⟨⟨0, Loop.face_zero _⟩, by rw [sub_self, z]; simp⟩
  · exact ⟨⟨0, Loop.face_zero _⟩, by rw [sub_self, z]; simp⟩

/-- A stretch of a line, moved by `v`, run from the time `s` to the time `u`. -/
lemma seg (M : LatticeLine) (v : Z2) (s u : ℤ) (hsu : s ≠ u) :
    ∃ A : FPath, A.x 0 = M.X s + v ∧ A.x A.n = M.X u + v ∧
      (∀ f, f ∈ A.faces ↔ ∃ w, min s u ≤ w ∧ w ≤ max s u ∧ f = M.X w + v) ∧
      (∀ e, e ∈ A.crossed ↔ ∃ w, min s u ≤ w ∧ w < max s u ∧ e = crossedBy (M.X w + v) (M.D w)) := by
  rcases lt_or_gt_of_ne hsu with h | h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, u = s + n := ⟨(u - s).toNat, by omega⟩
    have hmin : min s u = s := by omega
    have hmax : max s u = u := by omega
    refine ⟨{ n := n, x := fun t => M.X (s + t) + v, d := fun t => M.D (s + t), pos := by omega,
              next := ?_, inj := ?_ }, by simp, by simp [hn], ?_, ?_⟩
    · intro t _
      show M.X (s + ((t + 1 : ℕ) : ℤ)) + v = M.X (s + t) + v + step (M.D (s + t))
      rw [show s + ((t + 1 : ℕ) : ℤ) = s + t + 1 by push_cast; ring, M.next]; abel
    · intro a _ b _ hab
      have := M.inj (add_right_cancel hab)
      omega
    · intro f
      rw [hmin, hmax]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht' : t ≤ n := ht
        exact ⟨s + t, by omega, by omega, rfl⟩
      · rintro ⟨w, h1, h2, rfl⟩
        refine ⟨(w - s).toNat, show (w - s).toNat ≤ n by omega, ?_⟩
        show M.X (s + ((w - s).toNat : ℤ)) + v = M.X w + v
        rw [show s + ((w - s).toNat : ℤ) = w by omega]
    · intro e
      rw [hmin, hmax]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht' : t < n := ht
        exact ⟨s + t, by omega, by omega, rfl⟩
      · rintro ⟨w, h1, h2, rfl⟩
        refine ⟨(w - s).toNat, show (w - s).toNat < n by omega, ?_⟩
        show crossedBy (M.X (s + ((w - s).toNat : ℤ)) + v) (M.D (s + ((w - s).toNat : ℤ))) = _
        rw [show s + ((w - s).toNat : ℤ) = w by omega]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, u = s - n := ⟨(s - u).toNat, by omega⟩
    have hmin : min s u = u := by omega
    have hmax : max s u = s := by omega
    have back : ∀ w, crossedBy (M.X (w + 1) + v) (M.D w + 2) = crossedBy (M.X w + v) (M.D w) := by
      intro w
      rw [M.next, add_right_comm, crossedBy_back]
    refine ⟨{ n := n, x := fun t => M.X (s - t) + v, d := fun t => M.D (s - t - 1) + 2, pos := by omega,
              next := ?_, inj := ?_ }, by simp, by simp [hn], ?_, ?_⟩
    · intro t _
      show M.X (s - ((t + 1 : ℕ) : ℤ)) + v = M.X (s - t) + v + step (M.D (s - t - 1) + 2)
      have h1 := M.next (s - t - 1)
      rw [sub_add_cancel] at h1
      rw [h1, step_add_two, show s - ((t + 1 : ℕ) : ℤ) = s - t - 1 by push_cast; ring]; abel
    · intro a _ b _ hab
      have := M.inj (add_right_cancel hab)
      omega
    · intro f
      rw [hmin, hmax]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht' : t ≤ n := ht
        exact ⟨s - t, by omega, by omega, rfl⟩
      · rintro ⟨w, h1, h2, rfl⟩
        refine ⟨(s - w).toNat, show (s - w).toNat ≤ n by omega, ?_⟩
        show M.X (s - ((s - w).toNat : ℤ)) + v = M.X w + v
        rw [show s - ((s - w).toNat : ℤ) = w by omega]
    · intro e
      rw [hmin, hmax]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht' : t < n := ht
        refine ⟨s - t - 1, by omega, by omega, ?_⟩
        show crossedBy (M.X (s - t) + v) (M.D (s - t - 1) + 2) = _
        have := back (s - t - 1)
        rwa [sub_add_cancel] at this
      · rintro ⟨w, h1, h2, rfl⟩
        refine ⟨(s - w - 1).toNat, show (s - w - 1).toNat < n by omega, ?_⟩
        show crossedBy (M.X (s - ((s - w - 1).toNat : ℤ)) + v) (M.D (s - ((s - w - 1).toNat : ℤ) - 1) + 2) = _
        rw [show s - ((s - w - 1).toNat : ℤ) = w + 1 by omega, add_sub_cancel_right]
        exact back w

end J3Lift

end FinalRotors
