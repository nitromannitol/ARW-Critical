/-
Symmetry in final rotors, o(n): two periodic simple paths whose periods are not parallel share an edge, or
cross going straight at right angles.

Otherwise the value that gives the two sides of the first path is the same on the faces to the left of all
edges of the second one, and the second one goes from one side of the first to the other.
-/
import FinalRotors.X24b

namespace FinalRotors

namespace X24c

open AlignedRotor AlignedRotor.Circuit Complex

/-- A periodic path stays at bounded distance from a straight line. -/
theorem near_exists (L : LatticeLine) : ∃ M : ℝ, L.Near M := by
  set g : ℤ → ℝ := fun r => ‖toC (L.X r - L.X 0) - (((r : ℝ) / L.len : ℝ) : ℂ) * toC L.p‖ with hg
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) L.len, g r, fun n => ?_⟩
  have hlen : (0 : ℤ) < L.len := by exact_mod_cast L.pos
  have hlen' : (L.len : ℝ) ≠ 0 := by exact_mod_cast L.pos.ne'
  have hr : n % (L.len : ℤ) ∈ Finset.Ico (0 : ℤ) L.len :=
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hlen.ne', Int.emod_lt_of_pos _ hlen⟩
  have key : g n = g (n % (L.len : ℤ)) := by
    have hdec : n % (L.len : ℤ) + (n / (L.len : ℤ)) * L.len = n := by
      rw [mul_comm]; exact Int.emod_add_mul_ediv n L.len
    have hX := X24b.per_int L (n / (L.len : ℤ)) (n % (L.len : ℤ))
    rw [hdec] at hX
    have h1 : toC (L.X n - L.X 0) = toC (L.X (n % (L.len : ℤ)) - L.X 0)
        + ((n / (L.len : ℤ) : ℤ) : ℂ) * toC L.p := by
      rw [hX]
      apply Complex.ext <;> simp [toC] <;> ring
    have h2 : ((n : ℝ) / L.len)
        = ((n % (L.len : ℤ) : ℤ) : ℝ) / L.len + ((n / (L.len : ℤ) : ℤ) : ℝ) := by
      have h3 : (n : ℝ) = ((n % (L.len : ℤ) : ℤ) : ℝ) + ((n / (L.len : ℤ) : ℤ) : ℝ) * (L.len : ℝ) := by
        exact_mod_cast hdec.symm
      rw [div_add' _ _ _ hlen', ← h3]
    simp only [hg]
    rw [h1, h2]
    congr 1
    push_cast
    ring
  show g n ≤ _
  rw [key]
  exact Finset.single_le_sum (f := g) (fun _ _ => norm_nonneg _) hr

/-- The distance from the line changes by at most the distance moved. -/
theorem abs_off_sub (L : LatticeLine) (f g : Z2) : |L.off f - L.off g| ≤ ‖toC (f - g)‖ := by
  have hpos := X24b.norm_p_pos L
  have e : L.off f - L.off g = (toC (f - g) * (starRingEnd ℂ) (toC L.p)).im / ‖toC L.p‖ := by
    unfold LatticeLine.off
    rw [div_sub_div_same, ← Complex.sub_im, ← sub_mul]
    congr 3
    apply Complex.ext <;> simp [toC]
  rw [e, abs_div, abs_norm, div_le_iff₀ hpos]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]

theorem norm_corner (x : Z2) (d : Fin 4) : ‖toC (Loop.face x d - x)‖ ≤ 2 := by
  have h : ∀ d : Fin 4, ∀ i, |(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) d i| ≤ 1 := by decide
  have h1 : ∀ i, |((Loop.face x d - x) i : ℝ)| ≤ 1 := by
    intro i
    have : (Loop.face x d - x) i = -(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) d i := by
      unfold Loop.face
      simp only [Pi.sub_apply]
      omega
    rw [this]
    push_cast
    rw [abs_neg]
    exact_mod_cast h d i
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h2 := h1 0
  have h3 := h1 1
  show |((Loop.face x d - x) 0 : ℝ)| + |((Loop.face x d - x) 1 : ℝ)| ≤ 2
  linarith

/-- The two faces on the left and on the right of the path at a corner differ only if the other path goes
through the vertex from one to the other. -/
theorem corner : ∀ (f : Fin 4 → ZMod 2) (a b d e : Fin 4), (∀ j, f j = f (j - 1) + if j = a ∨ j = b then 1 else 0) →
    e ≠ d + 2 → a ≠ b → a ≠ d + 2 → a ≠ e → b ≠ d + 2 → b ≠ e →
    ¬ (e = d ∧ b = a + 2 ∧ (d = a + 2 + 1 ∨ d = a + 2 + 3)) → f (d + 1) = f e := by
  decide

theorem meet (P Q : LatticeLine) (hdet : det2 P.p Q.p ≠ 0) : ∃ n m, MeetAt P Q n m := by
  classical
  by_contra hno
  have no : ∀ n m, ¬ MeetAt P Q n m := fun n m h => hno ⟨n, m, h⟩
  obtain ⟨s, hs, hfar⟩ := lineSides_holds P
  obtain ⟨M, hM⟩ := near_exists P
  set lam : ℤ → ZMod 2 := fun m => s (Loop.face (Q.X m) (Q.D m)) with hlam
  have two : ∀ d : Fin 4, d + 2 + 2 = d := by decide
  have back : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
  -- the value on the left of the second path never changes
  have const : ∀ m, lam (m + 1) = lam m := by
    intro m
    set v := Q.X (m + 1) with hv
    set d := Q.D m with hd
    set e := Q.D (m + 1) with he
    have h0 : lam m = s (Loop.face v (d + 1)) := by
      show s (Loop.face (Q.X m) (Q.D m)) = _
      rw [hv, hd, Q.next, Loop.face_step]
    have h1 : lam (m + 1) = s (Loop.face v e) := rfl
    rw [h0, h1]
    have turn : e ≠ d + 2 := by
      intro h
      have h2 : Q.X (m + 1 + 1) = Q.X m := by
        rw [Q.next, ← he, h, Q.next, ← hd, add_assoc, back, add_zero]
      have h3 := Q.inj h2
      omega
    have jump : ∀ j, s (Loop.face v j) = s (Loop.face v (j - 1)) + if P.OnEdge v j then 1 else 0 := by
      intro j
      have h := hs v j
      have z2 : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
      split_ifs with hon
      · exact z2 _ _ fun h' => (h.1 h') hon
      · rw [add_zero]
        exact h.2 hon
    by_cases hvis : ∃ k, v = P.X k
    · obtain ⟨k, hk⟩ := hvis
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by ring⟩
      set a := P.D n + 2 with ha
      set b := P.D (n + 1) with hb
      have edges : ∀ j, P.OnEdge v j ↔ j = a ∨ j = b := by
        intro j
        constructor
        · rintro ⟨n', ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
          · have h4 := P.inj (hk.symm.trans h2)
            right; rw [hb, h4, h3]
          · have h4 := P.inj (hk.symm.trans h2)
            have h5 : n' = n := by omega
            left; rw [ha, ← h5, h3]
        · rintro (rfl | rfl)
          · exact ⟨n, Or.inr ⟨hk, ha⟩⟩
          · exact ⟨n + 1, Or.inl ⟨hk, hb⟩⟩
      have hPn : P.X n = v + step a := by
        rw [hk, P.next, ha, add_assoc, back, add_zero]
      have hQm : Q.X m = v + step (d + 2) := by
        rw [hv, Q.next, ← hd, add_assoc, back, add_zero]
      have hPD : P.D n = a + 2 := by rw [ha, two]
      have a_d : a ≠ d + 2 := by
        intro h
        have h2 : P.D n = d := by
          have := congrArg (· + 2) h
          simpa only [ha, two] using this
        exact no n m (Or.inl ⟨by rw [hPn, hQm, h], h2⟩)
      have a_e : a ≠ e := by
        intro h
        refine no n (m + 1) (Or.inr (Or.inl ⟨?_, ?_⟩))
        · rw [hPn, h, Q.next (m + 1), ← hv, ← he]
        · rw [hPD, h, he]
      have b_d : b ≠ d + 2 := by
        intro h
        refine no (n + 1) m (Or.inr (Or.inl ⟨?_, ?_⟩))
        · rw [← hk, hv]
        · rw [← hb, h, hd]
      have b_e : b ≠ e := by
        intro h
        exact no (n + 1) (m + 1) (Or.inl ⟨by rw [← hk, hv], by rw [← hb, h, he]⟩)
      have a_b : a ≠ b := by
        intro h
        have h2 : P.X (n + 1 + 1) = P.X n := by
          rw [P.next, ← hk, ← hb, ← h, ← hPn]
        have h3 := P.inj h2
        omega
      refine (corner (fun j => s (Loop.face v j)) a b d e (fun j => ?_) turn a_b a_d a_e b_d b_e ?_).symm
      · rw [jump j]
        simp only [edges]
      · rintro ⟨h2, h3, h4⟩
        refine no n m (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))
        · rw [← hk, hv]
        · rw [← hb, h3, ← hPD]
        · rw [← he, ← hd, h2]
        · rw [← hd, hPD]
          exact h4
    · have off : ∀ j, ¬ P.OnEdge v j := by
        rintro j ⟨n, ⟨h2, -⟩ | ⟨h2, -⟩⟩
        · exact hvis ⟨n, h2⟩
        · exact hvis ⟨n + 1, h2⟩
      have all : ∀ j, s (Loop.face v j) = s (Loop.face v (j - 1)) := fun j => (hs v j).2 (off j)
      have h01 : s (Loop.face v 1) = s (Loop.face v 0) := all 1
      have h12 : s (Loop.face v 2) = s (Loop.face v 1) := all 2
      have h23 : s (Loop.face v 3) = s (Loop.face v 2) := all 3
      have c : ∀ j, s (Loop.face v j) = s (Loop.face v 0) := by
        intro j
        fin_cases j
        · rfl
        · exact h01
        · exact h12.trans h01
        · exact h23.trans (h12.trans h01)
      rw [c e, c (d + 1)]
  have all : ∀ m, lam m = lam 0 := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [const, ih]
    | pred i ih =>
      have h := const (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  -- the second path goes far to both sides of the first one
  have hpos := X24b.norm_p_pos P
  set δ : ℝ := (det2 P.p Q.p : ℝ) / ‖toC P.p‖ with hδ
  have hδ0 : δ ≠ 0 := div_ne_zero (by exact_mod_cast hdet) hpos.ne'
  have along : ∀ k : ℤ, P.off (Q.X (k * Q.len)) = P.off (Q.X 0) + k * δ := by
    intro k
    have h := X24b.per_int Q k 0
    rw [zero_add] at h
    rw [h, X24b.off_eq, X24b.off_eq, hδ, det2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have face_off : ∀ m, |P.off (Loop.face (Q.X m) (Q.D m)) - P.off (Q.X m)| ≤ 2 := fun m =>
    (abs_off_sub P _ _).trans (norm_corner _ _)
  obtain ⟨K, hK⟩ := exists_nat_gt ((M + 2 + 2 + |P.off (Q.X 0)|) / |δ|)
  rw [div_lt_iff₀ (abs_pos.2 hδ0)] at hK
  have far : ∀ k : ℤ, k * δ = K * |δ| → M + 2 < P.off (Loop.face (Q.X (k * Q.len)) (Q.D (k * Q.len))) := by
    intro k hk
    have h1 := abs_le.1 (face_off (k * Q.len))
    have h2 := along k
    rw [hk] at h2
    have h3 := neg_abs_le (P.off (Q.X 0))
    linarith [h1.1]
  have far' : ∀ k : ℤ, k * δ = -(K * |δ|) →
      P.off (Loop.face (Q.X (k * Q.len)) (Q.D (k * Q.len))) < -(M + 2) := by
    intro k hk
    have h1 := abs_le.1 (face_off (k * Q.len))
    have h2 := along k
    rw [hk] at h2
    have h3 := le_abs_self (P.off (Q.X 0))
    linarith [h1.2]
  obtain ⟨k, k', hk, hk'⟩ : ∃ k k' : ℤ, (k : ℝ) * δ = K * |δ| ∧ (k' : ℝ) * δ = -(K * |δ|) := by
    rcases lt_or_gt_of_ne hδ0 with h | h
    · refine ⟨-K, K, ?_, ?_⟩ <;> rw [abs_of_neg h] <;> push_cast <;> ring
    · refine ⟨K, -K, ?_, ?_⟩ <;> rw [abs_of_pos h] <;> push_cast <;> ring
  refine hfar M hM _ _ (far k hk) (far' k' hk') ?_
  show lam (k * Q.len) = lam (k' * Q.len)
  rw [all, all (k' * Q.len)]

end X24c

theorem linesMeet_holds : linesMeet := X24c.meet

end FinalRotors

#print axioms FinalRotors.linesMeet_holds
