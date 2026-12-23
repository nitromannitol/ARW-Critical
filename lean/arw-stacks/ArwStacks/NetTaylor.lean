/-
The discrete Taylor polynomial of degree two: a function whose third differences are at most `D`
on a cube of side `m` differs there from a polynomial of degree at most two by at most
`(d ^ 3 + 1) D m ^ 3`.  The error is bounded along paths of unit steps from the lowest corner,
first for the second differences, then for the first differences, then for the function itself.
-/
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity

namespace ArwStacks

open PotentialNetCut

variable {d : ℕ}

/-- The forward difference in one direction. -/
private noncomputable def step (k : Fin d) (f : Site d → ℝ) : Site d → ℝ :=
  fun z => f (z + Pi.single k 1) - f z

/-- A function whose unit steps between `x` and `y` are at most `M` changes by at most `M` times
the number of steps. -/
private lemma path_bound (f : Site d → ℝ) (x : Site d) (M : ℝ) :
    ∀ (n : ℕ) (y : Site d), x ≤ y → ∑ k, (y k - x k).toNat = n →
      (∀ z k, x ≤ z → z + Pi.single k 1 ≤ y → |step k f z| ≤ M) → |f y - f x| ≤ M * n := by
  intro n
  induction n with
  | zero =>
    intro y hxy hn _
    have hy : y = x := by
      funext k
      have h1 := Finset.sum_eq_zero_iff.1 hn k (Finset.mem_univ k)
      have h2 : x k ≤ y k := hxy k
      omega
    simp [hy]
  | succ n ih =>
    intro y hxy hn hstep
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hn]; omega :
      ∑ k, (y k - x k).toNat ≠ 0)
    set y' : Site d := y - Pi.single k 1 with hy'
    have hadd : y' + Pi.single k 1 = y := sub_add_cancel _ _
    have hle : y' ≤ y := by
      intro j
      change y j - (Pi.single k 1 : Site d) j ≤ y j
      rw [Pi.single_apply]
      split_ifs <;> omega
    have hxy' : x ≤ y' := by
      intro j
      have h1 : x j ≤ y j := hxy j
      change x j ≤ y j - (Pi.single k 1 : Site d) j
      rw [Pi.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have hsum : ∑ j, (y' j - x j).toNat = n := by
      have h1 : ∀ j, (y j - x j).toNat = (y' j - x j).toNat + (Pi.single k 1 : Fin d → ℕ) j := by
        intro j
        rw [hy', Pi.sub_apply, Pi.single_apply, Pi.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
        Finset.sum_pi_single'] at hn
      simp only [Finset.mem_univ, ite_true] at hn
      omega
    have h1 := ih y' hxy' hsum fun z j hz hzy => hstep z j hz (hzy.trans hle)
    have h2 := hstep y' k hxy' hadd.le
    unfold step at h2
    rw [hadd] at h2
    have h3 := abs_sub_le (f y) (f y') (f x)
    push_cast
    linarith

/-- The same inside a cube of side `m`, where there are at most `d m` steps. -/
private lemma path_cube (f : Site d → ℝ) (x y : Site d) (M : ℝ) (m : ℕ) (hM : 0 ≤ M)
    (hxy : x ≤ y) (hym : ∀ k, y k ≤ x k + m)
    (hstep : ∀ z k, x ≤ z → z + Pi.single k 1 ≤ y → |step k f z| ≤ M) :
    |f y - f x| ≤ M * (d * m) := by
  refine (path_bound f x M _ y hxy rfl hstep).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have h : ∑ k, (y k - x k).toNat ≤ ∑ _k : Fin d, m :=
    Finset.sum_le_sum fun k _ => by have := hym k; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact_mod_cast h

/-- The first difference of a quadratic expression. -/
private lemma quad_step (b : Fin d → ℝ) (q : Fin d → Fin d → ℝ) (n : Fin d → ℝ) (a : Fin d) :
    (∑ k, b k * (n k + (Pi.single a 1 : Fin d → ℝ) k)
        + ∑ k, ∑ l, q k l * ((n k + (Pi.single a 1 : Fin d → ℝ) k)
          * (n l + (Pi.single a 1 : Fin d → ℝ) l)))
      - (∑ k, b k * n k + ∑ k, ∑ l, q k l * (n k * n l))
      = b a + ∑ l, (q a l + q l a) * n l + q a a := by
  have h : ∀ k l : Fin d, q k l * ((n k + (Pi.single a 1 : Fin d → ℝ) k)
        * (n l + (Pi.single a 1 : Fin d → ℝ) l))
      = q k l * (n k * n l) + (Pi.single a 1 : Fin d → ℝ) k * (q k l * n l)
        + (Pi.single a 1 : Fin d → ℝ) l * (q k l * n k)
        + (Pi.single a 1 : Fin d → ℝ) k * ((Pi.single a 1 : Fin d → ℝ) l * q k l) := by
    intro k l
    ring
  have hs : ∀ g : Fin d → ℝ, ∑ k, (Pi.single a 1 : Fin d → ℝ) k * g k = g a := by
    intro g
    simp [Pi.single_apply]
  simp only [h]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have hb : ∑ k, b k * (Pi.single a 1 : Fin d → ℝ) k = b a := by
    simp [Pi.single_apply]
  rw [hb]
  ring

/-- The discrete Taylor polynomial of degree two. -/
theorem NetTaylor_of : NetTaylor := by
  intro d
  refine ⟨(d : ℝ) ^ 3 + 1, by positivity, fun G x m D _ hD hthird => ?_⟩
  let g : Fin d → ℝ := fun k => step k G x
  let h : Fin d → Fin d → ℝ := fun a b => step b (step a G) x
  let n : Site d → Fin d → ℝ := fun y k => (y k : ℝ) - (x k : ℝ)
  let p : Site d → ℝ := fun y => G x + (∑ k, (g k - h k k / 2) * n y k
    + ∑ k, ∑ l, h k l / 2 * (n y k * n y l))
  have hsym : ∀ a b, h a b = h b a := by
    intro a b
    simp only [h, step]
    rw [add_right_comm]
    ring
  have hn : ∀ (y : Site d) (a k : Fin d),
      n (y + Pi.single a 1) k = n y k + (Pi.single a 1 : Fin d → ℝ) k := by
    intro y a k
    simp only [n, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have hp1 : ∀ a y, step a p y = g a + ∑ l, h a l * n y l := by
    intro a y
    have hq := quad_step (fun k => g k - h k k / 2) (fun k l => h k l / 2) (n y) a
    have hl : ∑ l, (h a l / 2 + h l a / 2) * n y l = ∑ l, h a l * n y l :=
      Finset.sum_congr rfl fun l _ => by rw [hsym l a]; ring
    simp only [step, p, hn]
    rw [hl] at hq
    linarith
  have hp2 : ∀ a b y, step b (step a p) y = h a b := by
    intro a b y
    change step a p (y + Pi.single b 1) - step a p y = _
    rw [hp1, hp1]
    have : ∑ l, h a l * (Pi.single b 1 : Fin d → ℝ) l = h a b := by
      simp [Pi.single_apply]
    simp only [hn, mul_add, Finset.sum_add_distrib, this]
    ring
  let E : Site d → ℝ := fun y => G y - p y
  have hE1 : ∀ a y, step a E y = step a G y - step a p y := fun a y => by
    simp only [step, E]; ring
  have hE2 : ∀ a b y, step b (step a E) y = step b (step a G) y - h a b := by
    intro a b y
    rw [← hp2 a b y]
    change step a E (y + Pi.single b 1) - step a E y
      = step a G (y + Pi.single b 1) - step a G y
        - (step a p (y + Pi.single b 1) - step a p y)
    rw [hE1, hE1]
    ring
  have hdm : (0 : ℝ) ≤ d * m := by positivity
  -- second differences
  have h2 : ∀ a b y, x ≤ y → (∀ k, y k + (Pi.single a 1 : Site d) k
        + (Pi.single b 1 : Site d) k ≤ x k + m) →
      |step b (step a E) y| ≤ D * (d * m) := by
    intro a b y hxy hym
    have hnn : ∀ (c k : Fin d), (0 : ℤ) ≤ (Pi.single c 1 : Site d) k := by
      intro c k
      rw [Pi.single_apply]; split_ifs <;> omega
    rw [hE2]
    refine path_cube (step b (step a G)) x y D m hD hxy (fun k => ?_) fun z c hz hzy => ?_
    · have := hym k; have := hnn a k; have := hnn b k; omega
    · have hcount : (fun k => (([a, b, c] : List (Fin d)).count k : ℤ))
          = Pi.single a 1 + Pi.single b 1 + Pi.single c 1 := by
        funext k
        simp only [List.count_cons, List.count_nil, Pi.add_apply, Pi.single_apply, beq_iff_eq,
          eq_comm (a := k)]
        push_cast
        ring
      have hbound : ∀ k, x k ≤ z k ∧ z k + (Pi.single a 1 : Site d) k
          + (Pi.single b 1 : Site d) k + (Pi.single c 1 : Site d) k ≤ x k + m := by
        intro k
        have h3 : z k + (Pi.single c 1 : Site d) k ≤ y k := hzy k
        have h4 : x k ≤ z k := hz k
        have := hym k
        exact ⟨h4, by omega⟩
      refine hthird [a, b, c] rfl z (fun k => ?_) (fun k => ?_)
      · have := hbound k; have := hnn a k; have := hnn b k; have := hnn c k
        omega
      · rw [hcount]
        simp only [Pi.add_apply]
        have := hbound k; have := hnn a k; have := hnn b k; have := hnn c k
        omega
  -- first differences
  have h1 : ∀ a y, x ≤ y → (∀ k, y k + (Pi.single a 1 : Site d) k ≤ x k + m) →
      |step a E y| ≤ D * (d * m) * (d * m) := by
    intro a y hxy hym
    have h0 : step a E x = 0 := by
      rw [hE1, hp1]
      simp [g, n]
    have := path_cube (step a E) x y (D * (d * m)) m (mul_nonneg hD hdm) hxy (fun k => by
      have h3 := hym k
      rw [Pi.single_apply] at h3
      split_ifs at h3 <;> omega) fun z b hz hzy => h2 a b z hz fun k => by
        have h3 : z k + (Pi.single b 1 : Site d) k ≤ y k := hzy k
        have := hym k
        omega
    rwa [h0, sub_zero] at this
  refine ⟨p, ?_, fun y hy => ?_⟩
  · refine ⟨G x - ∑ k, (g k - h k k / 2) * (x k : ℝ) + ∑ k, ∑ l, h k l / 2 * ((x k : ℝ) * x l),
      fun k => g k - h k k / 2 - ∑ l, h k l * (x l : ℝ), fun k l => h k l / 2, fun y => ?_⟩
    have hsw : ∑ k, ∑ l, h k l / 2 * ((x k : ℝ) * (y l : ℝ))
        = ∑ k, ∑ l, h k l / 2 * ((y k : ℝ) * (x l : ℝ)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        rw [hsym l k]; ring
    have hmix : ∑ k, (∑ l, h k l * (x l : ℝ)) * (y k : ℝ)
        = ∑ k, ∑ l, h k l / 2 * ((y k : ℝ) * (x l : ℝ))
          + ∑ k, ∑ l, h k l / 2 * ((x k : ℝ) * (y l : ℝ)) := by
      rw [hsw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hquad : ∑ k, ∑ l, h k l / 2 * (n y k * n y l)
        = ∑ k, ∑ l, h k l / 2 * ((y k : ℝ) * y l)
          - ∑ k, (∑ l, h k l * (x l : ℝ)) * (y k : ℝ)
          + ∑ k, ∑ l, h k l / 2 * ((x k : ℝ) * x l) := by
      rw [hmix]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        simp only [n]; ring
    have hlin : ∑ k, (g k - h k k / 2) * n y k
        = ∑ k, (g k - h k k / 2) * (y k : ℝ) - ∑ k, (g k - h k k / 2) * (x k : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [n]; ring
    have hb : ∑ k, (g k - h k k / 2 - ∑ l, h k l * (x l : ℝ)) * (y k : ℝ)
        = ∑ k, (g k - h k k / 2) * (y k : ℝ)
          - ∑ k, (∑ l, h k l * (x l : ℝ)) * (y k : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [p]
    rw [hquad, hlin, hb]
    ring
  · have hxy : x ≤ y := fun k => (hy k).1
    have h0 : E x = 0 := by simp [E, p, n]
    have := path_cube E x y (D * (d * m) * (d * m)) m
      (mul_nonneg (mul_nonneg hD hdm) hdm) hxy (fun k => (hy k).2) fun z a hz hzy =>
        h1 a z hz fun k => by
          have h3 : z k + (Pi.single a 1 : Site d) k ≤ y k := hzy k
          have := (hy k).2
          omega
    rw [h0, sub_zero] at this
    refine this.trans ?_
    have e : 0 ≤ D * (m : ℝ) ^ 3 := by positivity
    nlinarith

end ArwStacks
