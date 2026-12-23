/-
The increment of the full potential under a unit change of `ℓ` has bounded oscillation along the two
comparison cycles (`walkOsc`).
-/
import FinalRotors.F5K

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

private lemma const_on (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (h : ∀ m, a ≤ m → m < b → f (m + 1) = f m) :
    f b = f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [h b hab (Nat.lt_succ_self b), ih fun m h1 h2 => h m h1 (Nat.lt_succ_of_lt h2)]

open F5 in
theorem walkOsc_holds : walkOsc := by
  refine ⟨6, fun q m hq _ T R k ℓ i hcl hcl' j k0 hk h0 h1 c hcyc z n n' d d' hnn hlen => ?_⟩
  classical
  have hq0 := ne_zero_of_five hq
  obtain ⟨hfin, -, hrep, -, -⟩ := torusBasics_holds q hq0
  set S := hfin.toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ x ∈ fund q := fun x => hfin.mem_toFinset
  -- the other pair that defines the cycle
  obtain ⟨kb, s, hs, hcb, hkk, hE⟩ : ∃ (kb : Z2) (s : ℤ), (s = 1 ∨ s = -1) ∧ Compatible kb ℓ ∧
      (k = kb + unitStep j ∨ kb = k + unitStep j) ∧
      ∀ x d, stepVal (T.E 0 k) x d - stepVal (T.E 0 kb) x d = s * stepVal c.flow x d := by
    rcases hk with hk | hk
    · refine ⟨k0 + unitStep j, -1, Or.inr rfl, h1, Or.inr (by rw [hk]), fun x d => ?_⟩
      rw [hk]
      push_cast
      linarith [E_flow c hcyc x d]
    · refine ⟨k0, 1, Or.inl rfl, h0, Or.inl hk, fun x d => ?_⟩
      rw [hk]
      push_cast
      linarith [E_flow c hcyc x d]
  have hs0 : s ≠ 0 := by omega
  have hsr : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases hs with rfl | rfl <;> simp
  set ℓ' := ℓ + unitStep i with hℓ'
  have hv := fun ℓ1 x => vertex R c (ℓ := ℓ1) (ℓb := ℓ) (fun d => hE x d) hs0
  have nat : ∀ ℓ1 x, 0 ≤ pairS T R 0 x k ℓ1 kb ℓ := fun ℓ1 x => by
    obtain ⟨n, hn⟩ := (hv ℓ1 x).1
    rw [hn]
    exact Nat.cast_nonneg _
  have one : ∀ ℓ1 x, pairS T R 0 x k ℓ1 kb ℓ ≠ 0 → 1 ≤ pairS T R 0 x k ℓ1 kb ℓ := by
    intro ℓ1 x h
    obtain ⟨n, hn⟩ := (hv ℓ1 x).1
    rw [hn] at h ⊢
    have : n ≠ 0 := fun e => h (by rw [e, Nat.cast_zero])
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have zero : ∀ x, pairS T R 0 x k ℓ kb ℓ = 0 := by
    have h0' : ∑ x ∈ S, pairS T R 0 x k ℓ kb ℓ = 0 := by
      rw [total R hq hS hcl hcb]
      simp
    intro x
    obtain ⟨y, hy, w, rfl⟩ := hrep x
    rw [pairS_per]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => nat ℓ y).1 h0' y ((hS y).2 hy)
  have few : ∑ x ∈ S, pairS T R 0 x k ℓ' kb ℓ ≤ 1 := by
    rw [total R hq hS hcl' hcb]
    have : (k 0 - kb 0) * (ℓ' 0 - ℓ 0) + (k 1 - kb 1) * (ℓ' 1 - ℓ 1) ≤ 1 := by
      rcases hkk with h | h <;> rw [h, hℓ'] <;> fin_cases i <;> fin_cases j <;> simp [unitStep]
    exact_mod_cast this
  -- the two differences of full potentials
  set Φ : Z2 → Z2 → Fin 4 → ℝ := fun ℓ1 x d => Ufull R k ℓ1 x d - Ufull R kb ℓ x d with hΦdef
  have edge : ∀ ℓ1, Compatible k ℓ1 → ∀ x d, Φ ℓ1 x d = Φ ℓ1 (x + step d) (d + 2) := by
    intro ℓ1 hc1 x d
    simp only [hΦdef]
    rw [← Ufull_edge R hc1 x d, ← Ufull_edge R hcb x d]
  have dd : ∀ ℓ1 x d e, Φ ℓ1 x d - Φ ℓ1 x e = (rf R k ℓ1 x d - rf R kb ℓ x d)
      - (rf R k ℓ1 x e - rf R kb ℓ x e) := by
    intro ℓ1 x d e
    simp only [hΦdef, Ufull_rf]
    ring
  have rfb : ∀ ℓ1 x d, stepVal c.flow x d = 1 ∨ stepVal c.flow x d = -1 →
      |rf R k ℓ1 x d - rf R kb ℓ x d| ≤ 5 / 4 := by
    intro ℓ1 x d hd
    have e : rf R k ℓ1 x d - rf R kb ℓ x d
        = (pdir d (R.Ta k ℓ1 x) - pdir d (R.Ta kb ℓ x)) - s * stepVal c.flow x d / 2 := by
      have := hE x d
      unfold rf
      linarith
    have a1 := pdir_mem d (R.Ta k ℓ1 x)
    have a2 := pdir_mem d (R.Ta kb ℓ x)
    have a3 : -1 ≤ (s : ℝ) * stepVal c.flow x d ∧ (s : ℝ) * stepVal c.flow x d ≤ 1 := by
      rcases hsr with h | h <;> rcases hd with h' | h' <;> rw [h, h'] <;> norm_num
    rw [e, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have stp : ∀ ℓ1, Compatible k ℓ1 → ∀ a,
      |Φ ℓ1 (c.x (a + 1)) (c.d (a + 1)) - Φ ℓ1 (c.x a) (c.d a)| ≤ 5 / 2 ∧
      (pairS T R 0 (c.x (a + 1)) k ℓ1 kb ℓ = 0 →
        Φ ℓ1 (c.x (a + 1)) (c.d (a + 1)) = Φ ℓ1 (c.x a) (c.d a)) := by
    intro ℓ1 hc1 a
    have f1 := (flow_step hq c (a + 1)).1
    have f2 := (flow_step hq c a).2
    have back : Φ ℓ1 (c.x a) (c.d a) = Φ ℓ1 (c.x (a + 1)) (c.d a + 2) := by
      rw [c.next a]
      exact edge ℓ1 hc1 _ _
    rw [back]
    constructor
    · rw [dd]
      have b1 := abs_le.1 (rfb ℓ1 (c.x (a + 1)) (c.d (a + 1)) (Or.inl f1))
      have b2 := abs_le.1 (rfb ℓ1 (c.x (a + 1)) (c.d a + 2) (Or.inr f2))
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · intro h0'
      have := (hv ℓ1 (c.x (a + 1))).2 h0' (c.d (a + 1)) (c.d a + 2) (by rw [f1]; norm_num)
        (by rw [f2]; norm_num)
      have := dd ℓ1 (c.x (a + 1)) (c.d (a + 1)) (c.d a + 2)
      linarith
  -- with the same `ℓ` the difference is constant along the cycle
  have Y : Φ ℓ (c.x n') (c.d n') = Φ ℓ (c.x n) (c.d n) :=
    const_on (fun a => Φ ℓ (c.x a) (c.d a)) hnn fun a _ _ => (stp ℓ hcl a).2 (zero _)
  -- with the changed `ℓ` there is at most one jump in a period
  have uniq : ∀ a b, n ≤ a → a < b → b < n' → pairS T R 0 (c.x (a + 1)) k ℓ' kb ℓ ≠ 0 →
      pairS T R 0 (c.x (b + 1)) k ℓ' kb ℓ ≠ 0 → False := by
    intro a b ha hab hb pa pb
    obtain ⟨y1, hy1, w1, e1⟩ := hrep (c.x (a + 1))
    obtain ⟨y2, hy2, w2, e2⟩ := hrep (c.x (b + 1))
    rw [e1, pairS_per] at pa
    rw [e2, pairS_per] at pb
    have ne : y1 ≠ y2 := by
      intro h
      refine cls_ne c (a := a + 1) (b := b + 1) (by omega) (by omega) (w1 + -w2) ?_
      rw [e1, e2, h, X24a.mulG_add, X24a.mulG_neg]
      abel
    have sub : ({y1, y2} : Finset Z2) ⊆ S := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (hS _).2 hy1
      · rw [Finset.mem_singleton.1 hy]
        exact (hS _).2 hy2
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => nat ℓ' y)
    rw [Finset.sum_pair ne] at h2
    have o1 := one ℓ' y1 pa
    have o2 := one ℓ' y2 pb
    linarith
  have Y' : |Φ ℓ' (c.x n') (c.d n') - Φ ℓ' (c.x n) (c.d n)| ≤ 5 / 2 := by
    set f : ℕ → ℝ := fun a => Φ ℓ' (c.x a) (c.d a) with hf
    show |f n' - f n| ≤ 5 / 2
    by_cases hbad : ∃ a, n ≤ a ∧ a < n' ∧ pairS T R 0 (c.x (a + 1)) k ℓ' kb ℓ ≠ 0
    · obtain ⟨a, ha, han, pa⟩ := hbad
      have l : f a = f n := const_on f ha fun b h1 h2 => (stp ℓ' hcl' b).2 <| by
        by_contra pb
        exact uniq b a h1 h2 han pb pa
      have r : f n' = f (a + 1) := const_on f han fun b h1 h2 => (stp ℓ' hcl' b).2 <| by
        by_contra pb
        exact uniq a b ha h1 h2 pa pb
      rw [r, ← l]
      exact (stp ℓ' hcl' a).1
    · have e : f n' = f n := const_on f hnn fun b h1 h2 => (stp ℓ' hcl' b).2 <| by
        by_contra pb
        exact hbad ⟨b, h1, h2, pb⟩
      rw [e, sub_self, abs_zero]
      norm_num
  -- the increment at fixed `k`
  have inc : ∀ x d, Ufull R k ℓ' x d - Ufull R k ℓ x d = Φ ℓ' x d - Φ ℓ x d := fun x d => by
    simp only [hΦdef]
    ring
  have shift : ∀ x d, Ufull R k ℓ' (x + mulG q z) d - Ufull R k ℓ (x + mulG q z) d
      = (Ufull R k ℓ' x d - Ufull R k ℓ x d)
        + (((toC ℓ' + hhalf) / (starRingEnd ℂ) (toC q) - (toC ℓ + hhalf) / (starRingEnd ℂ) (toC q))
            * (starRingEnd ℂ) (toC (mulG q z))).re := by
    intro x d
    simp only [Ufull_rf, R.V_per, rf_per, toC_add', map_add, mul_add, sub_mul, Complex.add_re,
      Complex.sub_re]
    ring
  have dirs : ∀ x d e, |(Ufull R k ℓ' x d - Ufull R k ℓ x d) - (Ufull R k ℓ' x e - Ufull R k ℓ x e)|
      ≤ 3 / 2 := by
    intro x d e
    have eq : (Ufull R k ℓ' x d - Ufull R k ℓ x d) - (Ufull R k ℓ' x e - Ufull R k ℓ x e)
        = (pdir d (R.Ta k ℓ' x) - pdir d (R.Ta k ℓ x))
          - (pdir e (R.Ta k ℓ' x) - pdir e (R.Ta k ℓ x)) := by
      simp only [Ufull_rf, rf]
      ring
    have a1 := pdir_mem d (R.Ta k ℓ' x)
    have a2 := pdir_mem d (R.Ta k ℓ x)
    have a3 := pdir_mem e (R.Ta k ℓ' x)
    have a4 := pdir_mem e (R.Ta k ℓ x)
    rw [eq, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  rw [shift, shift, add_sub_add_right_eq_sub]
  have d1 := abs_le.1 (dirs (c.x n') d' (c.d n'))
  have d2 := abs_le.1 (dirs (c.x n) d (c.d n))
  have m1 := inc (c.x n') (c.d n')
  have m2 := inc (c.x n) (c.d n)
  have y' := abs_le.1 Y'
  rw [abs_le]
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, y'.1, y'.2]

end FinalRotors

#print axioms FinalRotors.walkOsc_holds
