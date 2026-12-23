/-
Symmetry in final rotors, the bad-site bound: the tiles. A square of side at least `|q|` is covered by the
squares of radius `|q|` about the points of a grid of spacing `⌊|q|⌋`; there are `O(|B|/N)` of them, and their
enlargements by a fixed factor have bounded overlap.
-/
import FinalRotors.J4

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

theorem j4_tiles_holds : j4_tiles := by
  intro M
  set P : ℕ := ⌈3 * |M|⌉₊ with hP
  refine ⟨(2 * P + 1) * (2 * P + 1), fun q hq c L hL => ?_⟩
  set s : ℝ := ‖toC q‖ with hs
  have hs0 : 0 ≤ s := by linarith
  -- the spacing
  set h : ℕ := ⌊s⌋₊ with hh
  have hhs : (h : ℝ) ≤ s := Nat.floor_le hs0
  have hsh : s < (h : ℝ) + 1 := Nat.lt_floor_add_one s
  have h5 : 5 ≤ h := Nat.le_floor (by exact_mod_cast hq)
  have hpos : 0 < h := by omega
  have h4 : 4 / 5 * s ≤ (h : ℝ) := by
    have : (5 : ℝ) ≤ h := by exact_mod_cast h5
    linarith
  -- one side of the square
  have side : ∀ m : ℝ, ∃ (a : ℤ) (n : ℕ), h ≤ n ∧
      ∀ t : ℤ, (m - L / 2 ≤ (t : ℝ) ∧ (t : ℝ) < m + L / 2) ↔ a ≤ t ∧ t < a + n := by
    intro m
    set a : ℤ := ⌈m - L / 2⌉ with ha
    set b : ℤ := ⌈m + L / 2⌉ with hb
    have hab : a + (h : ℤ) ≤ b := by
      have h1 : a + (h : ℤ) - 1 < b := by
        rw [hb, Int.lt_ceil]
        have := Int.ceil_lt_add_one (m - L / 2)
        rw [← ha] at this
        push_cast
        linarith
      omega
    refine ⟨a, (b - a).toNat, by omega, fun t => ?_⟩
    have e : a + ((b - a).toNat : ℤ) = b := by omega
    rw [e, ha, hb, Int.ceil_le, Int.lt_ceil]
  obtain ⟨a0, n0, hn0, hx⟩ := side c.re
  obtain ⟨a1, n1, hn1, hy⟩ := side c.im
  -- points of the grid of integers
  set pt : ℤ → ℤ → ℕ × ℕ → Z2 := fun u v p => ![u + p.1, v + p.2] with hpt
  have box : boxAt c L = ((Finset.range n0 ×ˢ Finset.range n1).image (pt a0 a1) : Set Z2) := by
    ext x
    rw [Finset.coe_image]
    constructor
    · rintro ⟨x0, x0', x1, x1'⟩
      have e0 := (hx (x 0)).1 ⟨x0, x0'⟩
      have e1 := (hy (x 1)).1 ⟨x1, x1'⟩
      refine ⟨((x 0 - a0).toNat, (x 1 - a1).toNat), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        dsimp only
        omega
      · funext i
        fin_cases i
        · change a0 + ((x 0 - a0).toNat : ℤ) = x 0
          omega
        · change a1 + ((x 1 - a1).toNat : ℤ) = x 1
          omega
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      have e0 := (hx (a0 + p.1)).2 (by omega)
      have e1 := (hy (a1 + p.2)).2 (by omega)
      exact ⟨e0.1, e0.2, e1.1, e1.2⟩
  have inj : Function.Injective (pt a0 a1) := by
    intro p p' e
    have e0 : a0 + (p.1 : ℤ) = a0 + p'.1 := congrFun e 0
    have e1 : a1 + (p.2 : ℤ) = a1 + p'.2 := congrFun e 1
    exact Prod.ext (by omega) (by omega)
  have card : (boxAt c L).ncard = n0 * n1 := by
    rw [box, Set.ncard_coe_finset, Finset.card_image_of_injective _ inj, Finset.card_product,
      Finset.card_range, Finset.card_range]
  -- the centres
  set k0 : ℕ := (n0 - 1) / h + 1 with hk0
  set k1 : ℕ := (n1 - 1) / h + 1 with hk1
  set ctr : ℕ × ℕ → Z2 := fun p => pt a0 a1 (h * p.1, h * p.2) with hctr
  set Y : Finset Z2 := (Finset.range k0 ×ˢ Finset.range k1).image ctr with hY
  have inside : ∀ n k : ℕ, h ≤ n → k < (n - 1) / h + 1 → h * k < n := by
    intro n k hn hk
    have h1 : h * k ≤ h * ((n - 1) / h) := Nat.mul_le_mul_left h (Nat.le_of_lt_succ hk)
    have h2 := Nat.mul_div_le (n - 1) h
    omega
  have many : ∀ n : ℕ, h ≤ n → (((n - 1) / h + 1 : ℕ) : ℝ) ≤ 2 * n / h := by
    intro n hn
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hpos
    have h1 : h * ((n - 1) / h + 1) ≤ 2 * n := by
      have := Nat.mul_div_le (n - 1) h
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [le_div_iff₀ hh0]
    calc (((n - 1) / h + 1 : ℕ) : ℝ) * h = ((h * ((n - 1) / h + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 2 * n := by push_cast; ring
  refine ⟨Y, fun x0 hx0 => ?_, fun x hxB => ?_, ?_, fun y => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx0
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [box, Finset.mem_coe]
    refine Finset.mem_image.2 ⟨(h * p.1, h * p.2), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨inside n0 p.1 hn0 hp.1, inside n1 p.2 hn1 hp.2⟩
  · rw [box, Finset.mem_coe] at hxB
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hxB
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have lt : ∀ n t : ℕ, t < n → t / h < (n - 1) / h + 1 := fun n t ht =>
      Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    refine ⟨ctr (p.1 / h, p.2 / h), Finset.mem_image.2 ⟨(p.1 / h, p.2 / h), ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨lt n0 p.1 hp.1, lt n1 p.2 hp.2⟩
    · have near : ∀ (u : ℤ) (t : ℕ), |((u + t : ℤ) : ℝ) - ((u + (h * (t / h) : ℕ) : ℤ) : ℝ)| ≤ 1 * s := by
        intro u t
        have e : (t : ℝ) = ((h * (t / h) : ℕ) : ℝ) + ((t % h : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod t h).symm
        have m : ((t % h : ℕ) : ℝ) ≤ h := by exact_mod_cast (Nat.mod_lt t hpos).le
        rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, add_sub_add_left_eq_sub, e,
          add_sub_cancel_left, Nat.abs_cast, one_mul]
        exact m.trans hhs
      intro i
      fin_cases i
      · exact near a0 p.1
      · exact near a1 p.2
  · have hh0 : (0 : ℝ) < h := by exact_mod_cast hpos
    have hNN : NN q = s ^ 2 := by rw [hs, NN, Complex.normSq_eq_norm_sq]
    have c1 : Y.card ≤ k0 * k1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have c2 : (Y.card : ℝ) ≤ (2 * n0 / h) * (2 * n1 / h) := by
      refine le_trans (by exact_mod_cast c1 : (Y.card : ℝ) ≤ (k0 : ℝ) * k1) ?_
      exact mul_le_mul (many n0 hn0) (many n1 hn1) (Nat.cast_nonneg _) (by positivity)
    refine c2.trans ?_
    rw [card, hNN, div_mul_div_comm, div_le_div_iff₀ (mul_pos hh0 hh0) (by positivity)]
    have sq : (4 / 5 * s) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have nn : (0 : ℝ) ≤ (n0 : ℝ) * n1 := by positivity
    have := mul_le_mul_of_nonneg_left sq nn
    push_cast
    nlinarith [mul_nonneg nn (sq_nonneg s)]
  · set S : Set Z2 := {x0 | x0 ∈ Y ∧ y ∈ win M q x0} with hS
    rcases S.eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he, Set.ncard_empty]
      exact Nat.zero_le _
    set I : Finset ℤ := Finset.Icc (-(P : ℤ)) P with hI
    set shift : ℤ × ℤ → Z2 := fun d => ![z 0 + h * d.1, z 1 + h * d.2] with hshift
    have sub : S ⊆ ((I ×ˢ I).image shift : Set Z2) := by
      intro x0 hx0
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hx0.1
      obtain ⟨p', -, hp'⟩ := Finset.mem_image.1 hz.1
      have small : ∀ (i : Fin 2) (u : ℤ) (k k' : ℕ), x0 i = u + (h * k : ℕ) → z i = u + (h * k' : ℕ) →
          (k : ℤ) - k' ∈ I ∧ z i + h * ((k : ℤ) - k') = x0 i := by
        intro i u k k' e e'
        refine ⟨?_, by rw [e, e']; push_cast; ring⟩
        have a := hx0.2 i
        have b := hz.2 i
        have d : |(x0 i : ℝ) - z i| ≤ 2 * (|M| * s) := by
          have m : M * ‖toC q‖ ≤ |M| * s := mul_le_mul_of_nonneg_right (le_abs_self M) hs0
          have a' := abs_le.1 (a.trans m)
          have b' := abs_le.1 (b.trans m)
          rw [abs_le]
          constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
        have f : (x0 i : ℝ) - z i = h * ((k : ℝ) - k') := by
          rw [e, e']
          push_cast
          ring
        rw [f, abs_mul, Nat.abs_cast] at d
        have g : |(k : ℝ) - k'| ≤ 3 * |M| := by
          have m1 : |M| * s ≤ |M| * (5 / 4 * h) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg M)
          have m2 : (h : ℝ) * |(k : ℝ) - k'| ≤ h * (5 / 2 * |M|) := by nlinarith
          have := le_of_mul_le_mul_left m2 (by exact_mod_cast hpos : (0 : ℝ) < h)
          linarith [abs_nonneg M]
        have g' : |(k : ℝ) - k'| ≤ P := g.trans (Nat.le_ceil _)
        have g'' : |(k : ℤ) - k'| ≤ (P : ℤ) := by exact_mod_cast g'
        rw [hI, Finset.mem_Icc]
        exact abs_le.1 g''
      have q0 := small 0 a0 p.1 p'.1 (by rw [← hp]; rfl) (by rw [← hp']; rfl)
      have q1 := small 1 a1 p.2 p'.2 (by rw [← hp]; rfl) (by rw [← hp']; rfl)
      rw [Finset.coe_image]
      refine ⟨((p.1 : ℤ) - p'.1, (p.2 : ℤ) - p'.2), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨q0.1, q1.1⟩
      · funext i
        fin_cases i
        · exact q0.2
        · exact q1.2
    refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    have cI : I.card = 2 * P + 1 := by
      rw [hI, Int.card_Icc]
      omega
    rw [Finset.card_product, cI]

#print axioms j4_tiles_holds

end FinalRotors
