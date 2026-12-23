/-
The error field differs from the orientation field by a gradient whose potential is bounded on the rim.
-/
import FinalRotors.X1a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit X1a

namespace X1d

theorem pp_nonpos (u : Z2 → ℤ) (d : Fin 4) (x : Z2) : -(3 / 4) ≤ pp u d x ∧ pp u d x ≤ 0 := by
  have h0 := Int.emod_nonneg (u x + kap d) (by norm_num : (4 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (u x + kap d) (by norm_num : (0 : ℤ) < 4)
  have h2 : (0 : ℝ) ≤ (((u x + kap d) % 4 : ℤ) : ℝ) := by exact_mod_cast h0
  have h3 : (((u x + kap d) % 4 : ℤ) : ℝ) ≤ 3 := by exact_mod_cast Int.lt_add_one_iff.1 h1
  unfold pp
  constructor <;> linarith

/-- The error field minus `η`, along one step. -/
theorem stepVal_sub (u : Z2 → ℤ) (η : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => errField u i y - η i y) x d = stepVal (errField u) x d - stepVal η x d := by
  unfold stepVal
  split_ifs <;> ring

theorem stepVal_along (F : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) : stepVal F x d = along F d x := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d <;> simp [stepVal, along, u0, u1, s2, s3, sub_eq_add_neg]

theorem stepVal_err (u : Z2 → ℤ) (x : Z2) (d : Fin 4) :
    stepVal (errField u) x d = pp u d x - pp u (d + 2) (x + step d) := by
  rw [stepVal_along, along_eq]

/-- The curl of the error field minus `η` vanishes on every face of the box. -/
theorem curl_zero (P Q : Z2) (w : Z2 → ℤ) (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ)
    (hD : DualTree P Q w par) (hO : Oriented P Q w par η) (f : Z2) (hf : f ∈ Set.Icc P (Q - 1)) :
    ∑ k : Fin 4, (stepVal (errField w) (f + corner (k - 1)) (k + 1)
      - stepVal η (f + corner (k - 1)) (k + 1)) = 0 := by
  classical
  -- the arrow of the second corner of the side `k` points back to the first one
  let cw : Fin 4 → Prop := fun k => topDir (w (f + corner k)) = k - 1
  have hb : ∑ k : Fin 4, stepVal (errField w) (f + corner (k - 1)) (k + 1)
      = ∑ k : Fin 4, (1 / 4 - if cw k then (1 : ℝ) else 0) := by
    have hstep : ∀ k : Fin 4, corner (k - 1) + step (k + 1) = corner k := by decide
    have e1 : ∀ k : Fin 4, k + 1 + 2 = k + 3 := by decide
    simp_rw [stepVal_err, add_assoc f, hstep, e1]
    rw [Finset.sum_sub_distrib]
    have hr : ∑ k : Fin 4, pp w (k + 1) (f + corner (k - 1)) = ∑ k : Fin 4, pp w (k + 2) (f + corner k) := by
      refine (Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) fun k => pp w (k + 1) (f + corner (k - 1))).symm.trans
        (Finset.sum_congr rfl fun k _ => ?_)
      have e : ∀ k : Fin 4, k + 1 + 1 = k + 2 := by decide
      simp only [Equiv.coe_addRight, e, add_sub_cancel_right]
    rw [hr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e2 : ∀ k : Fin 4, (((k + 3) - (k + 2)).val : ℕ) = 1 := by decide
    have e3 : ∀ t k : Fin 4, Wraps t (k + 2) (k + 3) ↔ t = k - 1 := by decide
    rw [pp_sub, e2]
    simp only [e3, cw, Nat.cast_one]
  have hη : ∑ k : Fin 4, stepVal η (f + corner (k - 1)) (k + 1)
      = ∑ k : Fin 4, (1 / 2 - (if cw k then (1 : ℝ) else 0) - if k = par f then 1 else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hstep : ∀ k : Fin 4, corner k + step (k - 1) = corner (k - 1) := by decide
    have e1 : ∀ k : Fin 4, k - 1 + 2 = k + 1 := by decide
    have hrev : stepVal η (f + corner (k - 1)) (k + 1) = -stepVal (dualRot η) f k := by
      rw [stepVal_dual, ← stepVal_rev, add_assoc, hstep, e1]
    have hbox : ∀ j, f + corner j ∈ Set.Icc P Q := face_corner hf
    have htop : ∀ (x : Z2) (d : Fin 4), topDir (w x) = d → topSite w x = x + step d := by
      rintro x d rfl
      rfl
    have hfwd : f + corner (k - 1) + step (k + 1) = f + corner k := by
      have h : ∀ k : Fin 4, corner (k - 1) + step (k + 1) = corner k := by decide
      rw [add_assoc, h]
    have hbwd : f + corner k + step (k - 1) = f + corner (k - 1) := by rw [add_assoc, hstep]
    have hcross : crossEdge f k = edgeOf (f + corner k) (k - 1) := rfl
    have harrow : ArrowEdge w (crossEdge f k) ↔
        cw k ∨ topDir (w (f + corner (k - 1))) = k + 1 := by
      rw [hcross, arrow_edgeOf, hbwd]
      have hinj : ∀ a b : Fin 4, step a = step b → a = b := by decide
      constructor
      · rintro (h | h)
        · exact Or.inl (hinj _ _ (add_left_cancel (h.trans hbwd.symm)))
        · exact Or.inr (hinj _ _ (add_left_cancel (h.trans hfwd.symm)))
      · rintro (h | h)
        · exact Or.inl ((htop _ _ h).trans hbwd)
        · exact Or.inr ((htop _ _ h).trans hfwd)
    by_cases hcw : cw k
    · have hpk : k ≠ par f := by
        intro h
        exact hD.1 f hf (h ▸ harrow.2 (Or.inl hcw))
      have h := hO.2.1 (f + corner k) (hbox k) (by rw [htop _ _ hcw, hbwd]; exact hbox _)
      rw [hcw, ← stepVal_dual] at h
      rw [hrev, h, if_pos hcw, if_neg hpk]
      norm_num
    by_cases hccw : topDir (w (f + corner (k - 1))) = k + 1
    · have hpk : k ≠ par f := by
        intro h
        exact hD.1 f hf (h ▸ harrow.2 (Or.inr hccw))
      have h := hO.2.1 (f + corner (k - 1)) (hbox _) (by rw [htop _ _ hccw, hfwd]; exact hbox _)
      rw [hccw] at h
      rw [h, if_neg hcw, if_neg hpk]
      norm_num
    have hna : ¬ArrowEdge w (crossEdge f k) := fun h => (harrow.1 h).elim hcw hccw
    by_cases hpk : k = par f
    · rw [hrev, hpk, hO.2.2 f hf, if_neg (hpk ▸ hcw), if_pos rfl]
      norm_num
    -- the side is crossed by the tree from the other face
    have hmem : crossEdge f k ∈ edges P Q := by
      rw [hcross, edgeOf_mem, hbwd]
      exact ⟨hbox _, hbox _⟩
    obtain ⟨g, hg, hge⟩ := hD.2.2 _ hmem hna
    rw [hcross, crossEdge_def] at hge
    have hdual : stepVal (dualRot η) f k = -(1 / 2) := by
      rcases edge_eq hge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hk : k = par g := sub_left_injective h2
        rw [← hk] at h1
        have hfg : f = g := add_right_cancel h1
        exact absurd (hfg ▸ hk) hpk
      · have s : ∀ a b : Fin 4, step (a - 1) + step (b - 1) = 0 → a = b + 2 := by decide
        have hsum : step (par g - 1) + step (k - 1) = 0 := by
          have h3 := h2
          rw [h1, add_assoc] at h3
          exact add_eq_left.1 h3.symm
        have hk : par g = k + 2 := s _ _ hsum
        have v := hO.2.2 g hg
        rw [stepVal_dual] at v
        rw [stepVal_dual, ← neg_neg (stepVal η _ _), ← stepVal_rev, ← v]
        have e2 : ∀ k : Fin 4, k - 1 + 2 = k + 2 - 1 := by decide
        rw [hbwd, e2, ← hk]
        have e3 : f + corner (k - 1) = g + corner (par g) := by
          rw [← hbwd]
          have h4 : ∀ a : Fin 4, corner a + step (a - 1) = corner (a - 1) := by decide
          have h5 : g + corner (par g) + step (par g - 1) = g + corner (par g - 1) := by rw [add_assoc, h4]
          have h6 : ∀ a b : Fin 4, b = a + 2 → step (b - 1) = -step (a - 1) := by decide
          rw [h1, h6 k (par g) hk, neg_add_cancel_right]
        rw [e3]
    rw [hrev, hdual, if_neg hcw, if_neg hpk]
    norm_num
  rw [Finset.sum_sub_distrib, hb, hη]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num
  ring

/-- A field with no curl on the faces of a rectangle is a gradient on its edges. -/
theorem potential (P Q : Z2) (hPQ : P ≤ Q) (ω : Fin 2 → Z2 → ℝ)
    (hcurl : ∀ f ∈ Set.Icc P (Q - 1), ω 0 f + ω 1 (f + unitStep 0) = ω 1 f + ω 0 (f + unitStep 1)) :
    ∃ g : Z2 → ℝ, g P = 0 ∧ ∀ e ∈ edges P Q, ω e.1 e.2 = g (e.2 + unitStep e.1) - g e.2 := by
  let at' : ℕ → ℕ → Z2 := fun a b => ![P 0 + a, P 1 + b]
  let g : Z2 → ℝ := fun x => ∑ t ∈ Finset.range (x 0 - P 0).toNat, ω 0 (at' t 0)
    + ∑ t ∈ Finset.range (x 1 - P 1).toNat, ω 1 (at' (x 0 - P 0).toNat t)
  have hat : ∀ a b : ℕ, g (at' a b) = ∑ t ∈ Finset.range a, ω 0 (at' t 0) + ∑ t ∈ Finset.range b, ω 1 (at' a t) := by
    intro a b
    have h0 : (at' a b 0 - P 0).toNat = a := by simp [at']
    have h1 : (at' a b 1 - P 1).toNat = b := by simp [at']
    simp only [g, h0, h1]
  have e0 : ∀ a b : ℕ, at' a b + unitStep 0 = at' (a + 1) b := by
    intro a b
    funext i
    fin_cases i
    · simp [at', unitStep, add_assoc]
    · simp [at', unitStep]
  have e1 : ∀ a b : ℕ, at' a b + unitStep 1 = at' a (b + 1) := by
    intro a b
    funext i
    fin_cases i
    · simp [at', unitStep]
    · simp [at', unitStep, add_assoc]
  have hsur : ∀ x ∈ Set.Icc P Q, ∃ a b : ℕ, x = at' a b := by
    intro x hx
    rw [mem_box] at hx
    refine ⟨(x 0 - P 0).toNat, (x 1 - P 1).toNat, ?_⟩
    funext i
    fin_cases i <;> simp [at'] <;> omega
  have hh : ∀ b a : ℕ, at' (a + 1) b ∈ Set.Icc P Q → g (at' (a + 1) b) - g (at' a b) = ω 0 (at' a b) := by
    intro b
    induction b with
    | zero =>
      intro a _
      rw [hat, hat, Finset.sum_range_succ]
      simp
    | succ b ih =>
      intro a ha
      have hb := (mem_box.1 ha)
      simp [at'] at hb
      have hsq : at' a b ∈ Set.Icc P (Q - 1) := by
        have h0 : P 0 ≤ Q 0 := hPQ 0
        have h1 : P 1 ≤ Q 1 := hPQ 1
        rw [mem_box]
        simp [at']
        omega
      have hmem : at' (a + 1) b ∈ Set.Icc P Q := by
        rw [mem_box]
        simp [at']
        omega
      have c := hcurl _ hsq
      rw [e0, e1] at c
      have i := ih a hmem
      rw [hat, hat] at i ⊢
      rw [Finset.sum_range_succ (fun t => ω 1 (at' (a + 1) t)), Finset.sum_range_succ (fun t => ω 1 (at' a t))]
      linarith
  refine ⟨g, ?_, fun e he => ?_⟩
  · simp [g]
  obtain ⟨i, x⟩ := e
  rw [mem_edges] at he
  obtain ⟨a, b, rfl⟩ := hsur x he.1
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at he ⊢
  · have h := he.2
    rw [e0] at h ⊢
    exact (hh b a h).symm
  · rw [e1, hat, hat, Finset.sum_range_succ]
    ring

end X1d

open X1d in
/-- The error field is `η` plus a gradient, and the potential is at most `8` on the rim. -/
theorem eta_potential_holds : eta_potential := by
  refine ⟨8, fun p q u hpq hac par η hD hO => ?_⟩
  set w := ringCounts p q u with hw
  have hPQ : p - 1 ≤ q + 1 := by
    intro i
    have : p i ≤ q i := hpq i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  set ω : Fin 2 → Z2 → ℝ := fun i y => errField w i y - η i y with hω
  have hcurl : ∀ f ∈ Set.Icc (p - 1) (q + 1 - 1), ω 0 f + ω 1 (f + unitStep 0) = ω 1 f + ω 0 (f + unitStep 1) := by
    intro f hf
    have h := curl_zero _ _ w par η hD hO f hf
    simp only [← stepVal_sub, ← hω, Fin.sum_univ_four] at h
    have c3 : corner (0 - 1) = unitStep 0 := by decide
    have c0 : corner (1 - 1) = unitStep 0 + unitStep 1 := by decide
    have c1 : corner (2 - 1) = unitStep 1 := by decide
    have c2 : corner (3 - 1) = 0 := by decide
    rw [c3, c0, c1, c2, add_zero] at h
    have s0 : stepVal ω (f + unitStep 0) (0 + 1) = ω 1 (f + unitStep 0) := rfl
    have s1 : stepVal ω (f + (unitStep 0 + unitStep 1)) (1 + 1) = -ω 0 (f + unitStep 1) := by
      change -ω 0 (f + (unitStep 0 + unitStep 1) - unitStep 0) = _
      rw [add_comm (unitStep 0), ← add_assoc, add_sub_cancel_right]
    have s2 : stepVal ω (f + unitStep 1) (2 + 1) = -ω 1 f := by
      change -ω 1 (f + unitStep 1 - unitStep 1) = _
      rw [add_sub_cancel_right]
    have s3 : stepVal ω f (3 + 1) = ω 0 f := rfl
    rw [s0, s1, s2, s3] at h
    linarith
  obtain ⟨g, hg0, hg⟩ := potential _ _ hPQ ω hcurl
  -- the difference of `g` along a step inside the box
  have hdiff : ∀ (x : Z2) (d : Fin 4), x ∈ Set.Icc (p - 1) (q + 1) → x + step d ∈ Set.Icc (p - 1) (q + 1) →
      g (x + step d) - g x = stepVal ω x d := by
    intro x d hx hy
    have he := hg (edgeOf x d) (edgeOf_mem.2 ⟨hx, hy⟩)
    have hs : stepVal ω x d = (sgn d : ℝ) * ω (edgeOf x d).1 (edgeOf x d).2 := by
      rw [stepVal_along, along_edge]
    rcases edge_ends x d with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [hs, he, h2, h1, h3]
      simp
    · rw [hs, he, h2, h1, h3]
      simp
  have hbound : ∀ (x : Z2) (d : Fin 4), x ∈ Set.Icc (p - 1) (q + 1) → x + step d ∈ Set.Icc (p - 1) (q + 1) →
      |g (x + step d) - g x| ≤ 2 := by
    intro x d hx hy
    have hη : |stepVal η x d| = 1 / 2 := by
      have h := hO.1 _ (edgeOf_mem.2 ⟨hx, hy⟩)
      have hs : stepVal η x d = (sgn d : ℝ) * η (edgeOf x d).1 (edgeOf x d).2 := by
        rw [stepVal_along, along_edge]
      have h1 : |(sgn d : ℝ)| = 1 := by
        rcases edge_ends x d with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ <;> rw [h3] <;> simp
      rw [hs, abs_mul, h1, one_mul, h]
    rw [hdiff x d hx hy, hω, stepVal_sub, stepVal_err]
    have a := pp_nonpos w d x
    have b := pp_nonpos w (d + 2) (x + step d)
    have c := abs_le.1 hη.le
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  -- along the ring
  have hring : ∀ (n : ℕ) (x : Z2), x ∈ Set.Icc (p - 1) (q + 1) → x ∉ Set.Icc p q → rank p q x ≤ n →
      |g x| ≤ 2 * (side p q x : ℝ) := by
    have hside : ∀ x, (0 : ℝ) ≤ 2 * (side p q x : ℝ) := by
      intro x
      have : 0 ≤ side p q x := by unfold side; split_ifs <;> omega
      have : (0 : ℝ) ≤ (side p q x : ℝ) := by exact_mod_cast this
      linarith
    have hP : ∀ x : Z2, x = p - 1 → |g x| ≤ 2 * (side p q x : ℝ) := by
      rintro x rfl
      rw [hg0, abs_zero]
      exact hside _
    intro n
    induction n with
    | zero =>
      intro x hx hr h
      by_cases h0 : x = p - 1
      · exact hP x h0
      have := ring_step p q x hpq hx hr h0
      omega
    | succ n ih =>
      intro x hx hr h
      by_cases h0 : x = p - 1
      · exact hP x h0
      obtain ⟨h1, h2, h3, -, h5⟩ := ring_step p q x hpq hx hr h0
      have i := ih _ h1 h2 (by omega)
      rcases h5 with ⟨hd, hs⟩ | hs
      · have htop : ∀ y, y ∉ Set.Icc p q → topDir (w y) = ringDir p q y := by
          intro y hy
          have h := top_ring p q u y hy
          have hinj : ∀ a b : Fin 4, step a = step b → a = b := by decide
          exact hinj _ _ (add_left_cancel h)
        have hzero : stepVal ω x (ringDir p q x) = 0 := by
          have hη : stepVal η x (ringDir p q x) = 1 / 2 := by
            have h := hO.2.1 x hx (by rw [top_ring p q u x hr]; exact h1)
            rwa [htop x hr] at h
          have a1 : pp w (ringDir p q x) x = 0 := by
            unfold pp
            rw [mod_kap, htop x hr, sub_self]
            simp
          have a2 : pp w (ringDir p q x + 2) (x + step (ringDir p q x)) = -(1 / 2) := by
            have e : ∀ d : Fin 4, ((d + 2 - d).val : ℕ) = 2 := by decide
            unfold pp
            rw [mod_kap, htop _ h2, hd, e]
            norm_num
          rw [hω, stepVal_sub, stepVal_err, a1, a2, hη]
          norm_num
        have e := hdiff x _ hx h1
        rw [hzero, sub_eq_zero] at e
        rwa [← e, ← hs]
      · have e := hbound x _ hx h1
        have c : (side p q (x + step (ringDir p q x)) : ℝ) + 1 = (side p q x : ℝ) := by exact_mod_cast hs
        have t := abs_sub_abs_le_abs_sub (g x) (g (x + step (ringDir p q x)))
        rw [abs_sub_comm] at t
        linarith
  have hring' : ∀ x ∈ Set.Icc (p - 1) (q + 1), x ∉ Set.Icc p q → |g x| ≤ 6 := by
    intro x hx hr
    have h := hring (rank p q x).toNat x hx hr (Int.self_le_toNat _)
    have : side p q x ≤ 3 := by unfold side; split_ifs <;> omega
    have : (side p q x : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  refine ⟨g, fun e he => ?_, fun x hx => ?_⟩
  · have h := hg e he
    simp only [hω] at h
    linarith
  obtain ⟨hx, hin⟩ := hx
  by_cases hr : x ∈ Set.Icc p q
  swap
  · exact (hring' x hx hr).trans (by norm_num)
  -- a site on the boundary of the rectangle has a neighbour on the ring
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, x + step d ∉ Set.Icc p q := by
    have hr' := mem_box.1 hr
    have : ¬((p 0 < x 0 ∧ p 1 < x 1) ∧ x 0 < q 0 ∧ x 1 < q 1) := by
      intro h
      apply hin
      intro i
      fin_cases i
      · exact ⟨h.1.1, h.2.1⟩
      · exact ⟨h.1.2, h.2.2⟩
    have : x 0 = q 0 ∨ x 1 = q 1 ∨ x 0 = p 0 ∨ x 1 = p 1 := by omega
    rcases this with h | h | h | h
    · refine ⟨0, fun c => ?_⟩
      have := (mem_box.1 c).2.1
      simp [step] at this
      omega
    · refine ⟨1, fun c => ?_⟩
      have := (mem_box.1 c).2.2
      simp [step] at this
      omega
    · refine ⟨2, fun c => ?_⟩
      have := (mem_box.1 c).1.1
      simp [step] at this
      omega
    · refine ⟨3, fun c => ?_⟩
      have := (mem_box.1 c).1.2
      simp [step] at this
      omega
  have hy := step_big hr d
  have a := hbound x d hx hy
  have b := hring' _ hy hd
  have t := abs_sub_abs_le_abs_sub (g x) (g (x + step d))
  rw [abs_sub_comm] at t
  linarith

end FinalRotors

#print axioms FinalRotors.eta_potential_holds
