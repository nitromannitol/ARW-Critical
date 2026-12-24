-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The cubes which meet the boundary of a translated box (l. 795-798 of the text).
-/
import DirectedSandpile.Defs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The points near the two ends of an interval. -/
def card_straddle_le_ends (α β k : ℤ) : Finset ℤ :=
  Finset.Icc (α - k) (α + k) ∪ Finset.Icc (β - k) (β + k)

theorem card_straddle_le_ends_card (α β : ℤ) (k : ℕ) :
    ((card_straddle_le_ends α β k).card : ℝ) ≤ 2 * (2 * k + 1) := by
  have h : ∀ γ : ℤ, (Finset.Icc (γ - (k : ℤ)) (γ + k)).card = 2 * k + 1 := by
    intro γ; rw [Int.card_Icc]; omega
  have := Finset.card_union_le (Finset.Icc (α - (k : ℤ)) (α + k))
    (Finset.Icc (β - (k : ℤ)) (β + k))
  rw [h, h] at this
  unfold card_straddle_le_ends
  have h' : ((Finset.Icc (α - (k : ℤ)) (α + k) ∪ Finset.Icc (β - (k : ℤ)) (β + k)).card : ℝ) ≤
      ((2 * k + 1 + (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast this
  refine h'.trans (le_of_eq ?_)
  push_cast; ring

/-- One coordinate of a point of a cube which meets the interval and its complement. -/
theorem card_straddle_le_coord (α β k w a b : ℤ) (ha : α < a ∧ a ≤ β)
    (hwa : a - w < k ∧ w - a < k) (hwb : b - w < k ∧ w - b < k) :
    w ∈ Finset.Icc (α - k) (β + k) ∧ (¬ (α < b ∧ b ≤ β) → w ∈ card_straddle_le_ends α β k) := by
  refine ⟨by rw [Finset.mem_Icc]; omega, fun h => ?_⟩
  unfold card_straddle_le_ends
  rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
  omega

theorem card_straddle_le_length (a b L : ℝ) (c : ℤ) (k : ℕ) (hL : 1 ≤ L) (hab : a ≤ b) :
    ((Finset.Icc (⌊L * a⌋ + c - (k : ℤ)) (⌊L * b⌋ + c + k)).card : ℝ) ≤
      (b - a + 2 * k + 2) * L := by
  have hmono : ⌊L * a⌋ ≤ ⌊L * b⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_left hab (by linarith))
  rw [Int.card_Icc]
  have e : ⌊L * b⌋ + c + (k : ℤ) + 1 - (⌊L * a⌋ + c - k) = ⌊L * b⌋ - ⌊L * a⌋ + 2 * k + 1 := by
    ring
  rw [e]
  have e2 : (((⌊L * b⌋ - ⌊L * a⌋ + 2 * (k : ℤ) + 1).toNat : ℕ) : ℝ) =
      (⌊L * b⌋ : ℝ) - ⌊L * a⌋ + 2 * k + 1 := by
    have : (((⌊L * b⌋ - ⌊L * a⌋ + 2 * (k : ℤ) + 1).toNat : ℕ) : ℤ) =
        ⌊L * b⌋ - ⌊L * a⌋ + 2 * k + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [e2]
  have h1 := Int.floor_le (L * b)
  have h2 := Int.sub_one_lt_floor (L * a)
  have h3 : (2 * (k : ℝ) + 2) ≤ (2 * k + 2) * L :=
    le_mul_of_one_le_right (by positivity) hL
  nlinarith

theorem card_straddle_le (W : Box d) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : Pt d,
      (straddle d k ((W.lattice R).image (· + z))).Finite ∧
        ((straddle d k ((W.lattice R).image (· + z))).ncard : ℝ) ≤ c * R ^ (d + 1) := by
  set M0 : ℝ := W.t1 - W.t0 + 2 * k + 2 with hM0
  set M : Fin d → ℝ := fun i => W.hi i - W.lo i + 2 * k + 2 with hM
  set e : ℝ := 2 * (2 * k + 1) with he
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have he0 : 0 ≤ e := by positivity
  have hM01 : 1 ≤ M0 := by
    have := W.t_lt; rw [hM0]; linarith
  have hM1 : ∀ i, 1 ≤ M i := fun i => by
    have := W.lt i; simp only [hM]; linarith
  have hP : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => zero_le_one.trans (hM1 i)
  refine ⟨e * (∏ i, M i) * (1 + d * M0), mul_nonneg (mul_nonneg he0 hP)
    (by have := Nat.cast_nonneg (α := ℝ) d; nlinarith), fun R hR z => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  set α0 : ℤ := ⌊R ^ 2 * W.t0⌋ + z.1 with hα0
  set β0 : ℤ := ⌊R ^ 2 * W.t1⌋ + z.1 with hβ0
  set α : Fin d → ℤ := fun i => ⌊R * W.lo i⌋ + z.2 i with hα
  set β : Fin d → ℤ := fun i => ⌊R * W.hi i⌋ + z.2 i with hβ
  set F0 := Finset.Icc (α0 - (k : ℤ)) (β0 + k) with hF0
  set F : Fin d → Finset ℤ := fun i => Finset.Icc (α i - (k : ℤ)) (β i + k) with hF
  set E0 := card_straddle_le_ends α0 β0 k with hE0
  set E : Fin d → Finset ℤ := fun i => card_straddle_le_ends (α i) (β i) k with hE
  set S : Finset (Pt d) := E0 ×ˢ Fintype.piFinset F ∪
    Finset.univ.biUnion (fun i => F0 ×ˢ Fintype.piFinset (Function.update F i (E i))) with hS
  have hA : ∀ a : Pt d, a ∈ (W.lattice R).image (· + z) ↔
      (α0 < a.1 ∧ a.1 ≤ β0) ∧ ∀ i, α i < a.2 i ∧ a.2 i ≤ β i := by
    intro a
    have e1 : a ∈ (W.lattice R).image (· + z) ↔ a - z ∈ W.lattice R := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro h; exact ⟨a - z, h, sub_add_cancel a z⟩
    rw [e1]
    simp only [Box.lattice, Finset.mem_product, Finset.mem_Ioc, Fintype.mem_piFinset,
      Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, hα0, hβ0, hα, hβ]
    refine and_congr (by omega) (forall_congr' fun i => by omega)
  have htile : ∀ q a : Pt d, a ∈ tile d k q →
      ((k : ℤ) * q.1 < a.1 ∧ a.1 ≤ k * q.1 + k) ∧
        ∀ i, (k : ℤ) * q.2 i < a.2 i ∧ a.2 i ≤ k * q.2 i + k := by
    intro q a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    simp only [isoCube, Finset.mem_product, Finset.mem_Ioc, Fintype.mem_piFinset] at hu
    constructor
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; omega
    · intro i
      have := hu.2 i
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
  have hsub : straddle d k ((W.lattice R).image (· + z)) ⊆ (S : Set (Pt d)) := by
    rintro w ⟨q, hw, ⟨a, haq, haA⟩, ⟨b, hbq, hbA⟩⟩
    rw [hA] at haA hbA
    have tw := htile q w hw
    have ta := htile q a haq
    have tb := htile q b hbq
    have c0 := card_straddle_le_coord α0 β0 k w.1 a.1 b.1 haA.1
      (by omega) (by omega)
    have ci : ∀ i, w.2 i ∈ F i ∧ (¬ (α i < b.2 i ∧ b.2 i ≤ β i) → w.2 i ∈ E i) := fun i => by
      have := tw.2 i
      have := ta.2 i
      have := tb.2 i
      exact card_straddle_le_coord (α i) (β i) k (w.2 i) (a.2 i) (b.2 i) (haA.2 i)
        (by omega) (by omega)
    rw [Finset.mem_coe, hS, Finset.mem_union]
    by_cases hb0 : α0 < b.1 ∧ b.1 ≤ β0
    · right
      have : ∃ i, ¬ (α i < b.2 i ∧ b.2 i ≤ β i) := by
        by_contra h
        exact hbA ⟨hb0, fun i => not_not.1 fun hi => h ⟨i, hi⟩⟩
      obtain ⟨i, hi⟩ := this
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_product.2 ⟨c0.1, ?_⟩⟩
      refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact (ci j).2 hi
      · rw [Function.update_of_ne hj]; exact (ci j).1
    · left
      exact Finset.mem_product.2 ⟨c0.2 hb0, Fintype.mem_piFinset.2 fun i => (ci i).1⟩
  have hfin := S.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hF0card : (F0.card : ℝ) ≤ M0 * R ^ 2 :=
    card_straddle_le_length _ _ _ _ _ hR2 W.t_lt.le
  have hFcard : ∀ i, ((F i).card : ℝ) ≤ M i * R := fun i =>
    card_straddle_le_length _ _ _ _ _ hR (W.lt i).le
  have hE0card : (E0.card : ℝ) ≤ e := card_straddle_le_ends_card _ _ _
  have hEcard : ∀ i, ((E i).card : ℝ) ≤ e := fun i => card_straddle_le_ends_card _ _ _
  have hMR : ∏ i, M i * R = (∏ i, M i) * R ^ d := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : ((E0 ×ˢ Fintype.piFinset F).card : ℝ) ≤ e * (∏ i, M i) * R ^ (d + 1) := by
    rw [Finset.card_product, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod]
    have h1 : ∏ i, ((F i).card : ℝ) ≤ (∏ i, M i) * R ^ d :=
      (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hFcard i).trans_eq hMR
    refine (mul_le_mul hE0card h1 (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) he0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ d)) (mul_nonneg he0 hP)
  have hi : ∀ i, ((F0 ×ˢ Fintype.piFinset (Function.update F i (E i))).card : ℝ) ≤
      M0 * e * (∏ i, M i) * R ^ (d + 1) := by
    intro i
    rw [Finset.card_product, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod]
    have h1 : (∏ j, ((Function.update F i (E i) j).card : ℝ)) * R ≤ e * ((∏ j, M j) * R ^ d) := by
      have hpt : ∀ j, ((Function.update F i (E i) j).card : ℝ) * (if j = i then R else 1) ≤
          (if j = i then e else 1) * (M j * R) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, ite_true]
          refine mul_le_mul (hEcard j) ?_ hR0.le he0
          exact le_mul_of_one_le_left hR0.le (hM1 j)
        · simp only [Function.update_of_ne hj, ite_eq_right hj, mul_one, one_mul]
          exact hFcard j
      have := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
        (fun j _ => hpt j)
      rwa [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), hMR] at this
    set Q := ∏ j, ((Function.update F i (E i) j).card : ℝ) with hQ
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    have h2 := mul_le_mul hF0card le_rfl hQ0 (mul_nonneg (zero_le_one.trans hM01) (sq_nonneg R))
    refine h2.trans ?_
    have e1 : M0 * R ^ 2 * Q = (M0 * R) * (Q * R) := by ring
    have e2 : M0 * e * (∏ i, M i) * R ^ (d + 1) = (M0 * R) * (e * ((∏ j, M j) * R ^ d)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (zero_le_one.trans hM01) hR0.le)
  have hScard : (S.card : ℝ) ≤ e * (∏ i, M i) * R ^ (d + 1) +
      ∑ _i : Fin d, M0 * e * (∏ i, M i) * R ^ (d + 1) := by
    have h1 := Finset.card_union_le (E0 ×ˢ Fintype.piFinset F)
      (Finset.univ.biUnion (fun i => F0 ×ˢ Fintype.piFinset (Function.update F i (E i))))
    have h2 := Finset.card_biUnion_le (s := Finset.univ)
      (t := fun i => F0 ×ˢ Fintype.piFinset (Function.update F i (E i)))
    have h3 : S.card ≤ (E0 ×ˢ Fintype.piFinset F).card +
        ∑ i, (F0 ×ˢ Fintype.piFinset (Function.update F i (E i))).card :=
      h1.trans (Nat.add_le_add_left h2 _)
    have h4 : (S.card : ℝ) ≤ ((E0 ×ˢ Fintype.piFinset F).card : ℝ) +
        ∑ i, ((F0 ×ˢ Fintype.piFinset (Function.update F i (E i))).card : ℝ) := by
      exact_mod_cast h3
    exact h4.trans (add_le_add h0 (Finset.sum_le_sum fun i _ => hi i))
  have hn : ((straddle d k ((W.lattice R).image (· + z))).ncard : ℝ) ≤ (S.card : ℝ) := by
    have := Set.ncard_le_ncard hsub S.finite_toSet
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  refine hn.trans (hScard.trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end DirectedSandpile
