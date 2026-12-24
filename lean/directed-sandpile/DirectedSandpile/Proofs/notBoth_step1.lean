-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Step 1 of the proof of Lemma not-both (eq. U-large, l. 928–945): comparison below the first
contact time, with the integer part of the affine function.
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs
import DirectedSandpile.Proofs.Comparison

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- An integer affine function of the space variable. -/
private def notBoth_step1_aff (a : Fin d → ℤ) (b : ℤ) (z : Pt d) : ℤ :=
  (∑ i, a i * z.2 i) + b

/-- `T` does not change when an integer affine function is added. -/
private theorem notBoth_step1_T_add (f : Pt d → ℤ) (a : Fin d → ℤ) (b : ℤ) (z : Pt d) :
    T (fun w => f w + notBoth_step1_aff a b w) z = T f z := by
  have hu : ∀ (i j : Fin d), (unit i : Site d) j = if j = i then 1 else 0 := by
    intro i j; simp [unit, Pi.single_apply]
  have hsum : ∀ i : Fin d,
      (∑ j, a j * (z.2 + unit i) j) + (∑ j, a j * (z.2 - unit i) j)
        = 2 * ∑ j, a j * z.2 j := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hnbr : nbr (fun y => f (z.1 - 1, y) + notBoth_step1_aff a b (z.1 - 1, y)) z.2
      = nbr (fun y => f (z.1 - 1, y)) z.2 + 2 * (d : ℤ) * ((∑ j, a j * z.2 j) + b) := by
    have h1 : ∀ i : Fin d,
        (f (z.1 - 1, z.2 + unit i) + notBoth_step1_aff a b (z.1 - 1, z.2 + unit i)) +
          (f (z.1 - 1, z.2 - unit i) + notBoth_step1_aff a b (z.1 - 1, z.2 - unit i))
        = (f (z.1 - 1, z.2 + unit i) + f (z.1 - 1, z.2 - unit i)) +
          2 * ((∑ j, a j * z.2 j) + b) := by
      intro i
      simp only [notBoth_step1_aff]
      linear_combination hsum i
    unfold nbr
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold T
  rw [hnbr]
  simp only [notBoth_step1_aff]
  ring

theorem notBoth_step1 (hd : 1 ≤ d) (L m K : ℕ) (hL : 1 ≤ L) (hm : 1 ≤ m) (_hK : 1 ≤ K)
    (hKL : 8 * K ≤ L ^ 2) (η f g : Pt d → ℤ) (hf : Subsol (cyl d (L * m)) η f)
    (hg : Supersol (cyl d (L * m)) η g) (_M : SymMat d) (_h s0 s1 : ℝ) (hs : s0 < s1) (q : Rd d)
    (c : ℝ) (τ0 : ℤ) (hτ : -((K : ℤ) * (m : ℤ) ^ 2) < τ0) (hτ0 : τ0 ≤ 0) (V : Pt d → ℝ)
    (hV : ∀ z, V z = (g z : ℝ) - f z - (s1 - s0) * quadP z - (inner ℝ q (toRd z.2) + c))
    (hpos : ∀ z ∈ clos (cyl d (L * m)), z.1 < τ0 → 0 ≤ V z) (y : Site d)
    (hy : ‖toRd y‖ ≤ ((L * m : ℕ) : ℝ) / 2) :
    (s1 - s0) * ((L * m : ℕ) : ℝ) ^ 2 / 4 - 6 * d * ((L * m : ℕ) : ℝ) ≤
      V (-((K : ℤ) * (m : ℤ) ^ 2), y) := by
  have hRN : 1 ≤ L * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  set R : ℕ := L * m with hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hRN
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ : 0 < s1 - s0 := sub_pos.2 hs
  -- the integer parts of the affine function
  set a : Fin d → ℤ := fun i => ⌊q i⌋ with ha
  set b : ℤ := ⌊c⌋ with hb
  have hinner : ∀ x : Site d, inner ℝ q (toRd x) = ∑ i, q i * (x i : ℝ) := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [toRd, mul_comm]
  have haff : ∀ z : Pt d, (∀ i, |(z.2 i : ℝ)| ≤ R + 1) →
      |(inner ℝ q (toRd z.2) + c) - (notBoth_step1_aff a b z : ℝ)| ≤ 3 * d * R := by
    intro z hz
    have e : (inner ℝ q (toRd z.2) + c) - (notBoth_step1_aff a b z : ℝ)
        = (∑ i, (q i - (a i : ℝ)) * (z.2 i : ℝ)) + (c - (b : ℝ)) := by
      rw [hinner]
      simp only [notBoth_step1_aff, sub_mul, Finset.sum_sub_distrib]
      push_cast
      ring
    have h1 : |∑ i, (q i - (a i : ℝ)) * (z.2 i : ℝ)| ≤ (d : ℝ) * (R + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.univ, |(q i - (a i : ℝ)) * (z.2 i : ℝ)| ≤ (R : ℝ) + 1 := by
        intro i _
        rw [abs_mul]
        have hfr : |q i - (a i : ℝ)| ≤ 1 := by
          rw [ha]
          show |Int.fract (q i)| ≤ 1
          rw [abs_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
        calc |q i - (a i : ℝ)| * |(z.2 i : ℝ)| ≤ 1 * ((R : ℝ) + 1) :=
              mul_le_mul hfr (hz i) (abs_nonneg _) zero_le_one
          _ = (R : ℝ) + 1 := one_mul _
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : |c - (b : ℝ)| ≤ 1 := by
      rw [hb]
      show |Int.fract c| ≤ 1
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : (d : ℝ) ≤ d * R := le_mul_of_one_le_right (by positivity) hR1
    have h4 : (1 : ℝ) ≤ d * R := hd1.trans h3
    nlinarith [h1, h2]
  -- the set below the contact time
  set A : Finset (Pt d) := (cyl d R).filter fun z => z.1 < τ0 with hA
  have hmem : ∀ z : Pt d, z ∈ cyl d R ↔
      (-(R : ℤ) ^ 2 < z.1 ∧ z.1 ≤ 0) ∧ ∀ i, -(R : ℤ) < z.2 i ∧ z.2 i ≤ R := by
    intro z
    simp [cyl, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ioc]
  -- coordinates on the closure of the cylinder
  have hcoord : ∀ z ∈ clos (cyl d R), ∀ i, |(z.2 i : ℝ)| ≤ R + 1 := by
    intro z hz i
    have key : -((R : ℤ) + 1) ≤ z.2 i ∧ z.2 i ≤ (R : ℤ) + 1 := by
      rcases Finset.mem_union.1 hz with hz | hz
      · have := ((hmem z).1 hz).2 i
        omega
      · obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.1 hz
        have hwi := ((hmem w).1 hw).2 i
        rcases Finset.mem_insert.1 hzw with h1 | h1
        · rw [h1]; simp only; omega
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h1
          have hu : -1 ≤ (unit j : Site d) i ∧ (unit j : Site d) i ≤ 1 := by
            simp only [unit, Pi.single_apply]
            split <;> omega
          rcases Finset.mem_insert.1 hj with h2 | h2
          · rw [h2]; simp only [Pi.add_apply]; omega
          · rw [Finset.mem_singleton.1 h2]; simp only [Pi.sub_apply]; omega
    rw [abs_le]
    constructor
    · exact_mod_cast key.1
    · exact_mod_cast key.2
  -- the integer constant of the comparison
  set k : ℤ := ⌊3 * d * R - (s1 - s0) * (R : ℝ) ^ 2 / 2⌋ with hk
  set u : Pt d → ℤ := fun w => f w + notBoth_step1_aff a b w with hu
  set v : Pt d → ℤ := fun w => g w + notBoth_step1_aff 0 k w with hv
  have hcomp : ∀ z ∈ (A : Set (Pt d)), u z ≤ v z := by
    refine comparison (A : Set (Pt d)) (-(R : ℤ) ^ 2) ?_ η u v ?_ ?_ ?_
    · intro z hz
      have hz' := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
      exact ((hmem z).1 hz').1.1.le
    · intro z hz
      have hz' := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
      rw [hu, notBoth_step1_T_add]
      exact hf z hz'
    · intro z hz
      have hz' := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
      rw [hv, notBoth_step1_T_add]
      exact hg z hz'
    · intro z hz w hw hwA
      obtain ⟨hzc, hzt⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
      have hwclos : w ∈ clos (cyl d R) :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hzc, hw⟩)
      have hwt : w.1 = z.1 - 1 := by
        rcases Finset.mem_insert.1 hw with h1 | h1
        · rw [h1]
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h1
          rcases Finset.mem_insert.1 hj with h2 | h2
          · rw [h2]
          · rw [Finset.mem_singleton.1 h2]
      have hwτ : w.1 < τ0 := by omega
      have hwnot : w ∉ cyl d R := fun h' =>
        hwA (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h', hwτ⟩))
      have hP : (R : ℝ) ^ 2 / 2 ≤ quadP w := by
        have hsq : (0 : ℝ) ≤ ∑ i : Fin d, (w.2 i : ℝ) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        have hwt0 : (w.1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : w.1 ≤ 0)
        by_cases ht : w.1 ≤ -(R : ℤ) ^ 2
        · have htR : (w.1 : ℝ) ≤ -(R : ℝ) ^ 2 := by exact_mod_cast ht
          unfold quadP
          nlinarith [sq_nonneg (R : ℝ)]
        · have : ∃ i, ¬(-(R : ℤ) < w.2 i ∧ w.2 i ≤ R) := by
            by_contra hcon
            push Not at hcon
            exact hwnot ((hmem w).2 ⟨⟨by omega, by omega⟩, fun i => hcon i⟩)
          obtain ⟨i, hi⟩ := this
          have h1 : (R : ℤ) ^ 2 ≤ w.2 i ^ 2 := by
            have : w.2 i ≤ -(R : ℤ) ∨ (R : ℤ) ≤ w.2 i := by omega
            rcases this with h | h <;> nlinarith [Int.natCast_nonneg R]
          have h2 : (R : ℝ) ^ 2 ≤ (w.2 i : ℝ) ^ 2 := by exact_mod_cast h1
          have h3 : (w.2 i : ℝ) ^ 2 ≤ ∑ j : Fin d, (w.2 j : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun j => (w.2 j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
              (Finset.mem_univ i)
          unfold quadP
          linarith
      have hVw := hpos w hwclos hwτ
      rw [hV] at hVw
      have hA' := (abs_le.1 (haff w (hcoord w hwclos))).1
      have hPm : (s1 - s0) * ((R : ℝ) ^ 2 / 2) ≤ (s1 - s0) * quadP w :=
        mul_le_mul_of_nonneg_left hP hσ.le
      have hreal : ((u w - g w : ℤ) : ℝ) ≤ 3 * d * R - (s1 - s0) * (R : ℝ) ^ 2 / 2 := by
        simp only [hu, Int.cast_sub, Int.cast_add]
        linarith
      have hint : u w - g w ≤ k := Int.le_floor.2 hreal
      have hvw : v w = g w + k := by
        simp [hv, notBoth_step1_aff]
      omega
  -- the point `(τ, y)` lies below the contact time
  have hKm : 8 * ((K : ℝ) * (m : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 := by
    have h1 : 8 * (K : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hKL
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (m : ℝ))
    rw [hR]; push_cast; nlinarith [h2]
  have hyc : ∀ i, |(y i : ℝ)| ≤ (R : ℝ) / 2 := by
    intro i
    have h1 := PiLp.norm_apply_le (toRd y) i
    have h2 : ‖(toRd y) i‖ = |(y i : ℝ)| := by simp [toRd]
    rw [h2] at h1
    exact h1.trans hy
  set τ : ℤ := -((K : ℤ) * (m : ℤ) ^ 2) with hτdef
  have hτR : (τ : ℝ) = -((K : ℝ) * (m : ℝ) ^ 2) := by rw [hτdef]; push_cast; ring
  have hzcyl : ((τ, y) : Pt d) ∈ cyl d R := by
    refine (hmem _).2 ⟨⟨?_, by omega⟩, fun i => ?_⟩
    · have h1 : -(R : ℝ) ^ 2 < (τ : ℝ) := by
        rw [hτR]; nlinarith [hKm, hR1]
      exact_mod_cast h1
    · have h1 := abs_le.1 (hyc i)
      have h2 : -(R : ℝ) < (y i : ℝ) := by linarith [h1.1]
      have h3 : (y i : ℝ) ≤ R := by linarith [h1.2]
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hzA : ((τ, y) : Pt d) ∈ (A : Set (Pt d)) :=
    Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hzcyl, hτ⟩)
  have hfin := hcomp _ hzA
  have hPz : quadP ((τ, y) : Pt d) ≤ (R : ℝ) ^ 2 / 4 := by
    have h1 : ‖toRd y‖ ^ 2 = ∑ i : Fin d, (y i : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [toRd]
    have h2 : ‖toRd y‖ ^ 2 ≤ ((R : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    unfold quadP
    simp only
    rw [← h1, hτR]
    nlinarith [hKm, h2]
  have hA' := (abs_le.1 (haff (τ, y) (hcoord _ (Finset.mem_union_left _ hzcyl)))).2
  have hPm : (s1 - s0) * quadP ((τ, y) : Pt d) ≤ (s1 - s0) * ((R : ℝ) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hPz hσ.le
  have hk' : (k : ℝ) ≤ 3 * d * R - (s1 - s0) * (R : ℝ) ^ 2 / 2 := Int.floor_le _
  have hfin' : (f (τ, y) : ℝ) + (notBoth_step1_aff a b (τ, y) : ℝ) ≤ (g (τ, y) : ℝ) + k := by
    have h1 : f (τ, y) + notBoth_step1_aff a b (τ, y) ≤ g (τ, y) + k := by
      have h2 : v (τ, y) = g (τ, y) + k := by simp [hv, notBoth_step1_aff]
      rw [← h2]; exact hfin
    exact_mod_cast h1
  rw [hV]
  simp only at hA' ⊢
  linarith

end DirectedSandpile
