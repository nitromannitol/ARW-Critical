/-
Symmetry in final rotors, o(n): on a unit change the zero sum at a site says that the function takes the same
value on the two edges of each passage.
-/
import FinalRotors.X24a

namespace FinalRotors

namespace X24e

open AlignedRotor

variable {q h : Z2}

/-- Equal sites of the torus. -/
def Cong (q a b : Z2) : Prop := ∃ z, a = b + mulG q z

theorem cong_add (a b v : Z2) : Cong q (a + v) (b + v) ↔ Cong q a b := by
  refine exists_congr fun z => ?_
  rw [add_right_comm, add_left_inj]

theorem cong_trans_iff {a b y : Z2} (hab : Cong q a b) : Cong q a y ↔ Cong q b y := by
  obtain ⟨z, hz⟩ := hab
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w - z, ?_⟩
    rw [sub_eq_add_neg, X24a.mulG_add, X24a.mulG_neg, ← add_assoc, ← hw, hz, add_neg_cancel_right]
  · rintro ⟨w, hw⟩
    exact ⟨z + w, by rw [hz, hw, X24a.mulG_add, add_right_comm, add_assoc]⟩

variable (c : TorusCycle q h)

theorem cong_mod (n : ℕ) : Cong q (c.x n) (c.x (n % c.len)) :=
  ⟨((n / c.len : ℕ) : ℤ) • h, by rw [X24a.mulG_zsmul]; exact X24a.x_mod c n⟩

/-- Within one period a site of the cycle is visited once. -/
theorem visit (m n : ℕ) (y : Z2) (hy : Cong q (c.x m) y) (hn : n < c.len) :
    Cong q (c.x n) y ↔ n = m % c.len := by
  have hy' : Cong q (c.x (m % c.len)) y := (cong_trans_iff (cong_mod c m)).1 hy
  constructor
  · intro h1
    refine c.simple n (m % c.len) hn (Nat.mod_lt _ c.pos) ?_
    obtain ⟨z, hz⟩ := hy'
    obtain ⟨w, hw⟩ := h1
    refine ⟨w - z, ?_⟩
    rw [sub_eq_add_neg, X24a.mulG_add, X24a.mulG_neg, hz, hw]
    abel
  · rintro rfl
    exact hy'

open scoped Classical in
/-- The flow along a direction counts the steps of the cycle that leave the site that way, less those that
arrive from there. -/
theorem stepVal_flow (y : Z2) (d : Fin 4) : stepVal c.flow y d
    = ∑ n ∈ Finset.range c.len, ((if Cong q (c.x n) y ∧ c.d n = d then (1 : ℝ) else 0)
      - (if Cong q (c.x (n + 1)) y ∧ c.d n = d + 2 then (1 : ℝ) else 0)) := by
  have flow : ∀ (i : Fin 2) (p : Z2), c.flow i p
      = ∑ n ∈ Finset.range c.len, ((if Cong q (c.x n) p ∧ c.d n = ![(0 : Fin 4), 1] i then (1 : ℝ) else 0)
        - (if Cong q (c.x (n + 1)) p ∧ c.d n = ![(2 : Fin 4), 3] i then (1 : ℝ) else 0)) := by
    intro i p
    unfold TorusCycle.flow
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Cong]
    congr!
  -- a step in a direction `e` shifts the site that is asked for
  have shift : ∀ (n : ℕ) (e : Fin 4) (p v : Z2), c.d n = e → step e = v →
      (Cong q (c.x (n + 1)) p ↔ Cong q (c.x n) (p - v)) := by
    intro n e p v h1 h2
    rw [c.next, h1, h2]
    conv_lhs => rw [show p = p - v + v by abel]
    exact cong_add _ _ _
  have back : ∀ (n : ℕ) (e : Fin 4) (p v : Z2), c.d n = e → step e = -v →
      (Cong q (c.x (n + 1)) (p - v) ↔ Cong q (c.x n) p) := by
    intro n e p v h1 h2
    rw [c.next, h1, h2, ← sub_eq_add_neg]
    exact cong_add (c.x n) p (-v)
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have pos : ∀ (i : Fin 2) (e e' : Fin 4), ![(0 : Fin 4), 1] i = e → ![(2 : Fin 4), 3] i = e' → e + 2 = e' →
      c.flow i y = ∑ n ∈ Finset.range c.len, ((if Cong q (c.x n) y ∧ c.d n = e then (1 : ℝ) else 0)
        - (if Cong q (c.x (n + 1)) y ∧ c.d n = e + 2 then (1 : ℝ) else 0)) := by
    intro i e e' h1 h2 h3
    rw [flow, h1, h2, h3]
  have neg : ∀ (i : Fin 2) (e e' d : Fin 4), ![(0 : Fin 4), 1] i = e → ![(2 : Fin 4), 3] i = e' →
      d = e' → d + 2 = e → step e = unitStep i → step e' = -unitStep i →
      -c.flow i (y - unitStep i) = ∑ n ∈ Finset.range c.len,
        ((if Cong q (c.x n) y ∧ c.d n = d then (1 : ℝ) else 0)
        - (if Cong q (c.x (n + 1)) y ∧ c.d n = d + 2 then (1 : ℝ) else 0)) := by
    intro i e e' d h1 h2 h3 h4 h5 h6
    rw [flow, h1, h2, h4, h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [neg_sub]
    congr 1
    · refine if_congr (and_congr_left fun h => ?_) rfl rfl
      exact back n e' y _ h h6
    · refine if_congr (and_congr_left fun h => ?_) rfl rfl
      exact (shift n e y _ h h5).symm
  unfold stepVal
  fin_cases d
  · exact pos 0 0 2 rfl rfl rfl
  · exact pos 1 1 3 rfl rfl rfl
  · exact neg 0 0 2 2 rfl rfl rfl rfl s0 s2
  · exact neg 1 1 3 3 rfl rfl rfl rfl s1 s3

/-- At a passage of the cycle the flow goes out along the next step and in along the last one. -/
theorem sum_flow (n : ℕ) (y : Z2) (hy : Cong q (c.x (n + 1)) y) (w : Fin 4 → ℝ) :
    ∑ d : Fin 4, stepVal c.flow y d * w d = w (c.d (n + 1)) - w (c.d n + 2) := by
  classical
  have key : ∀ d, stepVal c.flow y d
      = (if d = c.d (n + 1) then (1 : ℝ) else 0) - (if d = c.d n + 2 then (1 : ℝ) else 0) := by
    intro d
    rw [stepVal_flow, Finset.sum_sub_distrib]
    congr 1
    · have h1 : ∀ m ∈ Finset.range c.len, (if Cong q (c.x m) y ∧ c.d m = d then (1 : ℝ) else 0)
          = if m = (n + 1) % c.len then (if d = c.d (n + 1) then 1 else 0) else 0 := by
        intro m hm
        rw [ite_and]
        refine if_ctx_congr (visit c (n + 1) m y hy (Finset.mem_range.1 hm)) (fun h => ?_) fun _ => rfl
        rw [h, ← X24a.d_mod c (n + 1)]
        exact if_congr eq_comm rfl rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range c.len),
        if_pos (Finset.mem_range.2 (Nat.mod_lt _ c.pos))]
    · have hy0 : Cong q (c.x n) (y - step (c.d n)) := by
        have h1 := hy
        rw [c.next] at h1
        rw [show y = y - step (c.d n) + step (c.d n) by abel] at h1
        exact (cong_add _ _ _).1 h1
      have two : ∀ a b : Fin 4, a = b + 2 ↔ b = a + 2 := by decide
      have h1 : ∀ m ∈ Finset.range c.len, (if Cong q (c.x (m + 1)) y ∧ c.d m = d + 2 then (1 : ℝ) else 0)
          = if m = n % c.len then (if d = c.d n + 2 then 1 else 0) else 0 := by
        intro m hm
        have hm' := Finset.mem_range.1 hm
        have hn' : n % c.len < c.len := Nat.mod_lt _ c.pos
        have dmod : c.d (n % c.len) = c.d n := (X24a.d_mod c n).symm
        have e : Cong q (c.x (m + 1)) y ∧ c.d m = d + 2 ↔ m = n % c.len ∧ d = c.d n + 2 := by
          constructor
          · rintro ⟨h2, h3⟩
            have h4 : (m + 1) % c.len = (n + 1) % c.len := by
              have h5 : Cong q (c.x ((m + 1) % c.len)) y := (cong_trans_iff (cong_mod c (m + 1))).1 h2
              exact (visit c (n + 1) _ y hy (Nat.mod_lt _ c.pos)).1 h5
            have h6 : m % c.len = n % c.len := Nat.ModEq.add_right_cancel' 1 h4
            rw [Nat.mod_eq_of_lt hm'] at h6
            refine ⟨h6, ?_⟩
            rw [h6, dmod] at h3
            exact (two _ _).1 h3
          · rintro ⟨rfl, h3⟩
            refine ⟨?_, by rw [dmod]; exact (two _ _).2 h3⟩
            have h4 : (n % c.len + 1) % c.len = (n + 1) % c.len := Nat.mod_add_mod n c.len 1
            have h5 := (visit c (n + 1) ((n % c.len + 1) % c.len) y hy (Nat.mod_lt _ c.pos)).2 h4
            exact (cong_trans_iff (cong_mod c (n % c.len + 1))).2 h5
        rw [if_congr e rfl rfl, ite_and]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range c.len),
        if_pos (Finset.mem_range.2 (Nat.mod_lt _ c.pos))]
  simp only [key, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end X24e

open AlignedRotor Complex in
theorem unitPass_holds : unitPass := by
  intro q m T k j c hc ζ W w hsum n z hW
  have hy : X24e.Cong q (c.x (n + 1)) (c.x (n + 1) + mulG q z) := by
    refine ⟨-z, ?_⟩
    rw [X24a.mulG_neg, add_neg_cancel_right]
  have diff : ∀ y d, stepVal (T.E ζ (k + unitStep j)) y d - stepVal (T.E ζ k) y d = stepVal c.flow y d := by
    have hF : ∀ i x, T.E ζ (k + unitStep j) i x - T.E ζ k i x = c.flow i x := by
      intro i x
      have hk : toC (k + unitStep j) = toC k + toC (unitStep j) := by
        apply Complex.ext <;> simp [toC]
      have e : constField ((ζ - toC (k + unitStep j)) / (starRingEnd ℂ) (toC q)) i x
          = constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
            + constField ((ζ - toC k) / (starRingEnd ℂ) (toC q)) i x := by
        rw [show (ζ - toC (k + unitStep j)) / (starRingEnd ℂ) (toC q)
          = -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) + (ζ - toC k) / (starRingEnd ℂ) (toC q) by
          rw [hk]; ring]
        unfold constField
        split_ifs <;> simp
      rw [← hc i x]
      unfold TorusFields.E
      rw [e]
      ring
    intro y d
    unfold stepVal
    split_ifs <;> rw [← hF] <;> ring
  have h := hsum _ hW
  simp only [diff] at h
  rw [X24e.sum_flow c n _ hy] at h
  have h' := sub_eq_zero.1 h
  exact_mod_cast h'.symm

end FinalRotors

#print axioms FinalRotors.unitPass_holds
