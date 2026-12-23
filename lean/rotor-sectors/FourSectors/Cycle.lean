import FourSectors.StatementsRate

/-!
A finite connected set of sites has a closed walk of dual boundary edges through its two extreme outward edges.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace CycleAux

/-! ### The turned axes -/

theorem step_add_two (k : Fin 4) : step (k + 2) = -step k := by
  fin_cases k <;> funext i <;> fin_cases i <;> simp [step]

theorem step_add_three (k : Fin 4) : step (k + 3) = -step (k + 1) := by
  fin_cases k <;> funext i <;> fin_cases i <;> simp [step]

theorem corner_zero (k : Fin 4) : corner k 0 = step k := rfl
theorem corner_one (k : Fin 4) : corner k 1 = step k + step (k + 1) := rfl
theorem corner_two (k : Fin 4) : corner k 2 = step (k + 1) := rfl
theorem corner_three (k : Fin 4) : corner k 3 = 0 := rfl

theorem corner_shift (k d : Fin 4) :
    corner k d = step (k + d) + corner k (d + 3) ∧ corner k (d + 1) = step (k + d) + corner k (d + 2) := by
  have h0 : (0 : Fin 4) + 3 = 3 := by decide
  have h1 : (1 : Fin 4) + 3 = 0 := by decide
  have h2 : (2 : Fin 4) + 3 = 1 := by decide
  have h3 : (3 : Fin 4) + 3 = 2 := by decide
  have i0 : (0 : Fin 4) + 1 = 1 := by decide
  have i1 : (1 : Fin 4) + 1 = 2 := by decide
  have i2 : (2 : Fin 4) + 1 = 3 := by decide
  have i3 : (3 : Fin 4) + 1 = 0 := by decide
  have j0 : (0 : Fin 4) + 2 = 2 := by decide
  have j1 : (1 : Fin 4) + 2 = 3 := by decide
  have j2 : (2 : Fin 4) + 2 = 0 := by decide
  have j3 : (3 : Fin 4) + 2 = 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl
  · rw [h0, i0, j0, add_zero]
    simp only [corner_zero, corner_one, corner_two, corner_three, add_zero, and_self]
  · rw [h1, i1, j1]
    simp only [corner_zero, corner_one, corner_two, corner_three, add_zero]
    exact ⟨add_comm _ _, trivial⟩
  · rw [h2, i2, j2, step_add_two]
    simp only [corner_zero, corner_one, corner_two, corner_three]
    constructor <;> abel
  · rw [h3, i3, j3, step_add_three]
    simp only [corner_zero, corner_one, corner_two, corner_three]
    constructor <;> abel

/-- The last corner of the block of corners in the set that starts at `j`. -/
def nx (B : Fin 4 → Bool) (j : Fin 4) : Fin 4 :=
  if !B (j + 1) then j else if !B (j + 2) then j + 1 else j + 2

theorem nx_spec : ∀ (B : Fin 4 → Bool) (j : Fin 4), B j = true → B (j + 3) = false →
    B (nx B j) = true ∧ B (nx B j + 1) = false := by
  unfold nx
  decide

theorem nx_inj : ∀ (B : Fin 4 → Bool) (i j : Fin 4), B i = true → B (i + 3) = false → B j = true →
    B (j + 3) = false → nx B i = nx B j → i = j := by
  unfold nx
  decide

end CycleAux

open CycleAux

set_option maxHeartbeats 1600000 in
theorem cycleLemma_holds : CycleLemma := by
  classical
  intro k C hconn t p hp ht xmax hmax xmin hmin hext
  set e1 := step k with he1
  set e2 := step (k + 1) with he2
  -- the separating edges and the successor
  set E : Set (Z2 × Fin 4) := {f | IsSep k C f} with hE
  have hEfin : E.Finite := by
    refine ((C ×ˢ (Finset.univ : Finset (Fin 4))).image fun c => (c.1 - corner k c.2, c.2)).finite_toSet.subset
      fun f hf => ?_
    rw [Finset.coe_image]
    exact ⟨(f.1 + corner k f.2, f.2), by simpa using hf.1, by simp⟩
  set B : Z2 → Fin 4 → Bool := fun q d => decide (q + corner k d ∈ C) with hB
  set succ : Z2 × Fin 4 → Z2 × Fin 4 := fun f =>
    (f.1 + step (k + f.2), nx (B (f.1 + step (k + f.2))) (f.2 + 3)) with hsucc
  have hin : ∀ f ∈ E, B (f.1 + step (k + f.2)) (f.2 + 3) = true ∧
      B (f.1 + step (k + f.2)) (f.2 + 3 + 3) = false := by
    intro f hf
    obtain ⟨h1, h2⟩ := corner_shift k f.2
    have e : f.2 + 3 + 3 = f.2 + 2 := by omega
    rw [e]
    simp only [hB, decide_eq_true_eq, decide_eq_false_iff_not]
    rw [add_assoc, ← h1, add_assoc, ← h2]
    exact hf
  have hmaps : ∀ f ∈ E, succ f ∈ E := by
    intro f hf
    have h := nx_spec (B (f.1 + step (k + f.2))) (f.2 + 3) (hin f hf).1 (hin f hf).2
    simp only [hB, decide_eq_true_eq, decide_eq_false_iff_not] at h
    exact h
  have hinj : Set.InjOn succ E := by
    intro f hf g hg h
    simp only [hsucc, Prod.mk.injEq] at h
    obtain ⟨hq, hd⟩ := h
    rw [← hq] at hd
    have hg' := hin g hg
    rw [← hq] at hg'
    have h3 := nx_inj _ _ _ (hin f hf).1 (hin f hf).2 hg'.1 hg'.2 hd
    have h4 : f.2 = g.2 := add_right_cancel h3
    rw [h4] at hq
    exact Prod.ext (add_right_cancel hq) h4
  -- the orbit of the outward edge at the maximum
  have hpne : xmax + step p ∉ C := by
    intro h
    have := (hext _ h).2
    rw [map_add] at this
    linarith
  have hmne : xmin - step p ∉ C := by
    intro h
    have := (hext _ h).1
    rw [map_sub] at this
    linarith
  obtain ⟨f0, hf0, hf0c, hf0k, hf0k'⟩ : ∃ f0 ∈ E, (f0.1 + corner k f0.2 = xmax ∧
      f0.1 + corner k (f0.2 + 1) = xmax + step p) ∧ (p = k → f0 = (xmax, 3)) ∧
      (p = k + 1 → f0 = (xmax - e1, 0)) := by
    have i0 : (0 : Fin 4) + 1 = 1 := by decide
    have i3 : (3 : Fin 4) + 1 = 0 := by decide
    have hk : k ≠ k + 1 := by omega
    rcases hp with h | h
    · have d1 : (xmax, (3 : Fin 4)).1 + corner k (xmax, (3 : Fin 4)).2 = xmax := by
        simp [corner_three]
      have d2 : (xmax, (3 : Fin 4)).1 + corner k ((xmax, (3 : Fin 4)).2 + 1) = xmax + step p := by
        simp only [i3, corner_zero, h]
      exact ⟨(xmax, 3), ⟨by rw [d1]; exact hmax, by rw [d2]; exact hpne⟩, ⟨d1, d2⟩, fun _ => rfl,
        fun h' => absurd (h.symm.trans h') hk⟩
    · have d1 : (xmax - e1, (0 : Fin 4)).1 + corner k (xmax - e1, (0 : Fin 4)).2 = xmax := by
        simp [corner_zero, he1]
      have d2 : (xmax - e1, (0 : Fin 4)).1 + corner k ((xmax - e1, (0 : Fin 4)).2 + 1)
          = xmax + step p := by
        simp only [i0, corner_one, h, ← he1, ← he2]
        abel
      exact ⟨(xmax - e1, 0), ⟨by rw [d1]; exact hmax, by rw [d2]; exact hpne⟩, ⟨d1, d2⟩,
        fun h' => absurd (h'.symm.trans h) hk, fun _ => rfl⟩
  set σ : E → E := fun f => ⟨succ f.1, hmaps f.1 f.2⟩ with hσ
  have hσinj : Function.Injective σ := fun a b h =>
    Subtype.ext (hinj a.2 b.2 (Subtype.ext_iff.1 h))
  have : Finite E := hEfin.to_subtype
  set x0 : E := ⟨f0, hf0⟩ with hx0
  set n := Function.minimalPeriod σ x0 with hn
  have hn0 : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (hσinj.mem_periodicPts x0)
  set w : ℕ → Z2 × Fin 4 := fun i => (σ^[i] x0).1 with hw
  have hper : ∀ i, w (i + n) = w i := by
    intro i
    simp only [hw]
    rw [Function.iterate_add_apply, hn, Function.iterate_minimalPeriod]
  have hwE : ∀ i, w i ∈ E := fun i => (σ^[i] x0).2
  have hwsucc : ∀ i, w (i + 1) = succ (w i) := by
    intro i
    simp only [hw]
    rw [Function.iterate_succ_apply']
  have hw0 : w 0 = f0 := rfl
  set O : Finset (Z2 × Fin 4) := (Finset.range n).image w with hO
  have hOE : ∀ f ∈ O, f ∈ E := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
    exact hwE i
  have hOw : ∀ f ∈ O, ∃ i, w i = f := by
    intro f hf
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hf
    exact ⟨i, h⟩
  have hOsucc : O.image succ = O := by
    have hio : Set.InjOn succ (O : Set (Z2 × Fin 4)) := fun a ha b hb h => hinj (hOE a ha) (hOE b hb) h
    refine Finset.eq_of_subset_of_card_le (fun f hf => ?_) (Finset.card_image_of_injOn hio).ge
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    rw [Finset.mem_range] at hi
    rw [← hwsucc, hO, Finset.mem_image]
    rcases eq_or_lt_of_le (show i + 1 ≤ n by omega) with h | h
    · refine ⟨0, Finset.mem_range.2 hn0, ?_⟩
      have := hper 0
      rw [zero_add] at this
      rw [h, this]
    · exact ⟨i + 1, Finset.mem_range.2 h, rfl⟩
  -- balance at each dual vertex
  set χ : Z2 × Fin 4 → ℤ := fun f => if f ∈ O then 1 else 0 with hχ
  have hcard : ∀ (φ : Fin 4 → Z2 × Fin 4) (P : Z2 × Fin 4 → Prop) [DecidablePred P], Function.Injective φ →
      (∀ d, P (φ d)) → (∀ f, P f → φ f.2 = f) → ((O.filter P).card : ℤ) = ∑ d, χ (φ d) := by
    intro φ P _ hφ h1 h2
    have e : O.filter P = (Finset.univ.filter fun d => φ d ∈ O).image φ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hf, hPf⟩
        exact ⟨f.2, by rw [h2 f hPf]; exact hf, h2 f hPf⟩
      · rintro ⟨d, hd, rfl⟩
        exact ⟨hd, h1 d⟩
    rw [e, Finset.card_image_of_injective _ hφ, Finset.card_filter]
    push_cast
    rfl
  have hbal : ∀ q, ∑ d : Fin 4, χ (q, d) = ∑ d : Fin 4, χ (q - step (k + d), d) := by
    intro q
    have h1 := hcard (fun d => (q, d)) (fun f => f.1 = q) (fun a b h => (Prod.mk.inj h).2)
      (fun _ => rfl) (fun f hf => by rw [← hf])
    have h2 := hcard (fun d => (q - step (k + d), d)) (fun f => (succ f).1 = q)
      (fun a b h => (Prod.mk.inj h).2) (fun d => by simp [hsucc]) (fun f hf => by
        simp only [hsucc] at hf
        rw [← hf, add_sub_cancel_right])
    rw [← h1, ← h2]
    congr 1
    conv_lhs => rw [← hOsucc]
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    intro a ha b hb h
    exact hinj (hOE a (Finset.mem_filter.1 ha).1) (hOE b (Finset.mem_filter.1 hb).1) h
  -- crossing numbers
  set c1 : Z2 → ℤ := fun x => χ (x, 3) - χ (x - e2, 1) with hc1
  set c2 : Z2 → ℤ := fun x => χ (x - e1, 0) - χ (x, 2) with hc2
  have hclosed : ∀ x, c2 x + c1 (x + e2) = c1 x + c2 (x + e1) := by
    intro x
    have h := hbal x
    have s0 : x - step (k + 0) = x - e1 := by rw [add_zero]
    have s1 : x - step (k + 1) = x - e2 := rfl
    have s2 : x - step (k + 2) = x + e1 := by rw [step_add_two, sub_neg_eq_add]
    have s3 : x - step (k + 3) = x + e2 := by rw [step_add_three, sub_neg_eq_add]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, s0, s1, s2, s3] at h
    simp only [hc1, hc2, add_sub_cancel_right]
    linarith
  have hsep : ∀ f, χ f ≠ 0 → f ∈ O ∧ IsSep k C f := by
    intro f hf
    have h : f ∈ O := by
      by_contra h
      exact hf (if_neg h)
    exact ⟨h, hOE f h⟩
  have h01 : (0 : Fin 4) + 1 = 1 := by decide
  have h12 : (1 : Fin 4) + 1 = 2 := by decide
  have h23 : (2 : Fin 4) + 1 = 3 := by decide
  have h30 : (3 : Fin 4) + 1 = 0 := by decide
  have hc1ne : ∀ x, c1 x ≠ 0 → ¬(x ∈ C ↔ x + e1 ∈ C) := by
    intro x hx
    have h : χ (x, 3) ≠ 0 ∨ χ (x - e2, 1) ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hx (by simp only [hc1, h.1, h.2, sub_self])
    rcases h with h | h
    · obtain ⟨-, a, b⟩ := hsep _ h
      simp only [h30, corner_three, corner_zero, add_zero, ← he1] at a b
      tauto
    · obtain ⟨-, a, b⟩ := hsep _ h
      have u1 : x - e2 + (e1 + e2) = x + e1 := by abel
      have u2 : x - e2 + e2 = x := by abel
      simp only [h12, corner_one, corner_two, ← he1, ← he2, u1, u2] at a b
      tauto
  have hc2ne : ∀ x, c2 x ≠ 0 → ¬(x ∈ C ↔ x + e2 ∈ C) := by
    intro x hx
    have h : χ (x - e1, 0) ≠ 0 ∨ χ (x, 2) ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hx (by simp only [hc2, h.1, h.2, sub_self])
    rcases h with h | h
    · obtain ⟨-, a, b⟩ := hsep _ h
      have u1 : x - e1 + e1 = x := by abel
      have u2 : x - e1 + (e1 + e2) = x + e2 := by abel
      simp only [h01, corner_zero, corner_one, ← he1, ← he2, u1, u2] at a b
      tauto
    · obtain ⟨-, a, b⟩ := hsep _ h
      simp only [h23, corner_two, corner_three, add_zero, ← he2] at a b
      tauto
  -- coordinates along the turned axes
  have zadd : ∀ x y z : Z2, zdot (x + y) z = zdot x z + zdot y z := by
    intro x y z
    simp only [zdot, Pi.add_apply]
    ring
  have zsmul : ∀ (m : ℕ) (x z : Z2), zdot (m • x) z = m * zdot x z := by
    intro m x z
    simp only [zdot, Pi.smul_apply, nsmul_eq_mul]
    ring
  have zsub : ∀ x y z : Z2, zdot (x - y) z = zdot x z - zdot y z := by
    intro x y z
    simp only [zdot, Pi.sub_apply]
    ring
  have z11 : zdot e1 e1 = 1 := by
    rw [he1]
    clear_value e1 e2
    fin_cases k <;> simp [zdot, step]
  have z22 : zdot e2 e2 = 1 := by
    rw [he2]
    fin_cases k <;> simp [zdot, step]
  have z12 : zdot e1 e2 = 0 := by
    rw [he1, he2]
    fin_cases k <;> simp [zdot, step]
  have z21 : zdot e2 e1 = 0 := by
    rw [he1, he2]
    fin_cases k <;> simp [zdot, step]
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ ∀ y ∈ C, |zdot y e1| ≤ M ∧ |zdot y e2| ≤ M := by
    refine ⟨C.sup (fun y => (zdot y e1).natAbs + (zdot y e2).natAbs) + 1, by omega, fun y hy => ?_⟩
    have := Finset.le_sup (f := fun y => (zdot y e1).natAbs + (zdot y e2).natAbs) hy
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
  have c2u : ∀ y, c2 y ≠ 0 → |zdot y e1| ≤ M ∧ zdot y e2 ≤ M := by
    intro y hy
    have h := hc2ne y hy
    by_cases hC : y ∈ C
    · have := hM y hC
      exact ⟨this.1, (abs_le.1 this.2).2⟩
    · have hC' : y + e2 ∈ C := by_contra fun hn => h (iff_of_false hC hn)
      have := hM _ hC'
      rw [zadd, zadd, z21, z22, add_zero] at this
      exact ⟨this.1, by have := (abs_le.1 this.2).2; omega⟩
  have c1v : ∀ y, c1 y ≠ 0 → |zdot y e2| ≤ M := by
    intro y hy
    have h := hc1ne y hy
    by_cases hC : y ∈ C
    · exact (hM y hC).2
    · have hC' : y + e1 ∈ C := by_contra fun hn => h (iff_of_false hC hn)
      have := (hM _ hC').2
      rwa [zadd, z12, add_zero] at this
  have c1top : ∀ y : Z2, (M : ℤ) < zdot y e2 → c1 y = 0 := by
    intro y hy
    by_contra h
    have := (abs_le.1 (c1v y h)).2
    omega
  have c2top : ∀ y : Z2, (M : ℤ) < zdot y e2 → c2 y = 0 := by
    intro y hy
    by_contra h
    have := (c2u y h).2
    omega
  -- the potential
  have hsum : ∀ (c : Z2 → ℤ), (∀ y : Z2, (M : ℤ) < zdot y e2 → c y = 0) → ∀ x : Z2,
      Summable fun l : ℕ => c (x + l • e2) := by
    intro c hc x
    refine summable_of_ne_finset_zero (s := Finset.range (((M : ℤ) - zdot x e2).toNat + 1)) fun l hl => ?_
    rw [Finset.mem_range] at hl
    refine hc _ ?_
    rw [zadd, zsmul, z22, mul_one]
    omega
  set g : Z2 → ℤ := fun x => ∑' l : ℕ, c2 (x + l • e2) with hg
  have hshift : ∀ (c : Z2 → ℤ), (∀ y : Z2, (M : ℤ) < zdot y e2 → c y = 0) → ∀ x : Z2,
      ∑' l : ℕ, c (x + l • e2) = c x + ∑' l : ℕ, c (x + (l + 1) • e2) := by
    intro c hc x
    rw [(hsum c hc x).tsum_eq_zero_add, zero_smul, add_zero]
  have g2 : ∀ x, g x - g (x + e2) = c2 x := by
    intro x
    have e : ∀ l : ℕ, x + (l + 1) • e2 = x + e2 + l • e2 := fun l => by
      rw [succ_nsmul]
      abel
    have h := hshift c2 c2top x
    simp only [e] at h
    simp only [hg]
    rw [h]
    ring
  have g1 : ∀ x, g x - g (x + e1) = c1 x := by
    intro x
    have e : ∀ l : ℕ, x + e1 + l • e2 = x + l • e2 + e1 := fun l => by abel
    have e' : ∀ l : ℕ, x + (l + 1) • e2 = x + l • e2 + e2 := fun l => by
      rw [succ_nsmul]
      abel
    have s1 : Summable fun l : ℕ => c1 (x + (l + 1) • e2) :=
      (summable_nat_add_iff (f := fun l : ℕ => c1 (x + l • e2)) 1).2 (hsum c1 c1top x)
    have h := hshift c1 c1top x
    have h' : (fun l : ℕ => c2 (x + l • e2) - c2 (x + e1 + l • e2))
        = fun l : ℕ => c1 (x + l • e2) - c1 (x + (l + 1) • e2) := by
      funext l
      rw [e, e']
      have := hclosed (x + l • e2)
      omega
    simp only [hg]
    rw [← (hsum c2 c2top x).tsum_sub (hsum c2 c2top (x + e1)), h', (hsum c1 c1top x).tsum_sub s1, h]
    ring
  have gzero_u : ∀ x : Z2, (M : ℤ) < |zdot x e1| → g x = 0 := by
    intro x hx
    have : ∀ l : ℕ, c2 (x + l • e2) = 0 := by
      intro l
      by_contra h
      have := (c2u _ h).1
      rw [zadd, zsmul, z21, mul_zero, add_zero] at this
      omega
    simp only [hg, this, tsum_zero]
  have gzero_top : ∀ x : Z2, (M : ℤ) < zdot x e2 → g x = 0 := by
    intro x hx
    have : ∀ l : ℕ, c2 (x + l • e2) = 0 := by
      intro l
      refine c2top _ ?_
      rw [zadd, zsmul, z22, mul_one]
      omega
    simp only [hg, this, tsum_zero]
  have gzero_bot : ∀ x : Z2, zdot x e2 < -(M : ℤ) → g x = 0 := by
    intro x hx
    have hrow : ∀ j : ℕ, g x = g (x + j • e1) := by
      intro j
      induction j with
      | zero => rw [zero_smul, add_zero]
      | succ j ih =>
        have h0 : c1 (x + j • e1) = 0 := by
          by_contra h
          have := (abs_le.1 (c1v _ h)).1
          rw [zadd, zsmul, z12, mul_zero, add_zero] at this
          omega
        have h1 := g1 (x + j • e1)
        rw [h0, sub_eq_zero] at h1
        rw [ih, h1, succ_nsmul, add_assoc]
    set j := ((M : ℤ) - zdot x e1).toNat + 1 with hj
    rw [hrow j]
    refine gzero_u _ (lt_of_lt_of_le ?_ (le_abs_self _))
    rw [zadd, zsmul, z11, mul_one]
    omega
  -- constant on the set
  have gC : ∀ x ∈ C, ∀ y ∈ C, g x = g y := by
    intro x hx y hy
    have key : ∀ y, Relation.ReflTransGen (fun a b => b ∈ C ∧ ∃ d, b = a + step d) x y → y ∈ C ∧ g x = g y := by
      intro y h
      induction h with
      | refl => exact ⟨hx, rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨haC, hga⟩ := ih
        obtain ⟨hbC, d, rfl⟩ := hab
        refine ⟨hbC, hga.trans ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, d = k + j := ⟨d - k, by abel⟩
        have z1 : ∀ z : Z2, z ∈ C → z + e1 ∈ C → g z = g (z + e1) := by
          intro z hz hz'
          have h0 : c1 z = 0 := by
            by_contra h
            exact hc1ne z h (iff_of_true hz hz')
          have := g1 z
          omega
        have z2 : ∀ z : Z2, z ∈ C → z + e2 ∈ C → g z = g (z + e2) := by
          intro z hz hz'
          have h0 : c2 z = 0 := by
            by_contra h
            exact hc2ne z h (iff_of_true hz hz')
          have := g2 z
          omega
        have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj with rfl | rfl | rfl | rfl
        · rw [add_zero] at hbC ⊢
          exact z1 a haC hbC
        · exact z2 a haC hbC
        · rw [step_add_two, ← sub_eq_add_neg] at hbC ⊢
          have := z1 (a - e1) hbC (by rwa [sub_add_cancel])
          rw [sub_add_cancel] at this
          exact this.symm
        · rw [step_add_three, ← sub_eq_add_neg] at hbC ⊢
          have := z2 (a - e2) hbC (by rwa [sub_add_cancel])
          rw [sub_add_cancel] at this
          exact this.symm
    exact (key y (hconn x hx y hy)).2
  -- the two rays
  have hp' : (step p = e1 ∨ step p = e2) := by
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have gstep : ∀ z : Z2, z ∉ C → z + step p ∉ C → g z = g (z + step p) := by
    intro z hz hz'
    rcases hp' with h | h
    · rw [h] at hz' ⊢
      have h0 : c1 z = 0 := by
        by_contra hc
        exact hc1ne z hc (iff_of_false hz hz')
      have := g1 z
      omega
    · rw [h] at hz' ⊢
      have h0 : c2 z = 0 := by
        by_contra hc
        exact hc2ne z hc (iff_of_false hz hz')
      have := g2 z
      omega
  have gup : g (xmax + step p) = 0 := by
    have hout : ∀ m : ℕ, xmax + step p + m • step p ∉ C := by
      intro m h
      have := (hext _ h).2
      rw [map_add, map_add, map_nsmul, nsmul_eq_mul] at this
      have h0 : 0 ≤ (m : ℝ) * t (step p) := mul_nonneg (Nat.cast_nonneg _) ht.le
      linarith
    have hray : ∀ m : ℕ, g (xmax + step p) = g (xmax + step p + m • step p) := by
      intro m
      induction m with
      | zero => rw [zero_smul, add_zero]
      | succ m ih =>
        have e : xmax + step p + (m + 1) • step p = xmax + step p + m • step p + step p := by
          rw [succ_nsmul]
          abel
        rw [ih, e]
        exact gstep _ (hout m) (e ▸ hout (m + 1))
    rw [hray (2 * M)]
    have hx := hM xmax hmax
    rcases hp' with h | h
    · refine gzero_u _ (lt_of_lt_of_le ?_ (le_abs_self _))
      rw [h, zadd, zadd, zsmul, z11, mul_one]
      have := (abs_le.1 hx.1).1
      omega
    · refine gzero_top _ ?_
      rw [h, zadd, zadd, zsmul, z22, mul_one]
      have := (abs_le.1 hx.2).1
      omega
  have gdown : g (xmin - step p) = 0 := by
    have hout : ∀ m : ℕ, xmin - step p - m • step p ∉ C := by
      intro m h
      have := (hext _ h).1
      rw [map_sub, map_sub, map_nsmul, nsmul_eq_mul] at this
      have h0 : 0 ≤ (m : ℝ) * t (step p) := mul_nonneg (Nat.cast_nonneg _) ht.le
      linarith
    have hray : ∀ m : ℕ, g (xmin - step p) = g (xmin - step p - m • step p) := by
      intro m
      induction m with
      | zero => rw [zero_smul, sub_zero]
      | succ m ih =>
        have e : xmin - step p - (m + 1) • step p + step p = xmin - step p - m • step p := by
          rw [succ_nsmul]
          abel
        rw [ih, ← e]
        exact (gstep _ (hout (m + 1)) (e.symm ▸ hout m)).symm
    rw [hray (2 * M)]
    have hx := hM xmin hmin
    rcases hp' with h | h
    · refine gzero_u _ (lt_of_lt_of_le ?_ (neg_le_abs _))
      rw [h, zsub, zsub, zsmul, z11, mul_one]
      have := (abs_le.1 hx.1).2
      omega
    · refine gzero_bot _ ?_
      rw [h, zsub, zsub, zsmul, z22, mul_one]
      have := (abs_le.1 hx.2).2
      omega
  -- conclusion
  have gmax : g xmax = 1 := by
    have hχ0 : χ f0 = 1 := if_pos (Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn0, hw0⟩)
    rcases hp with h | h
    · have hstep : step p = e1 := by rw [h]
      have h3 : χ (xmax, 3) = 1 := hf0k h ▸ hχ0
      have h4 : χ (xmax - e2, 1) = 0 := by
        by_contra hc
        have h5 := (hsep _ hc).2.1
        have u : xmax - e2 + (e1 + e2) = xmax + e1 := by abel
        simp only [corner_one, ← he1, ← he2] at h5
        rw [u, ← hstep] at h5
        exact hpne h5
      have h6 := g1 xmax
      have h7 : c1 xmax = 1 := by simp only [hc1, h3, h4, sub_zero]
      rw [← hstep, gup, sub_zero, h7] at h6
      exact h6
    · have hstep : step p = e2 := by rw [h]
      have h3 : χ (xmax - e1, 0) = 1 := hf0k' h ▸ hχ0
      have h4 : χ (xmax, 2) = 0 := by
        by_contra hc
        have h5 := (hsep _ hc).2.1
        simp only [corner_two, ← he2, ← hstep] at h5
        exact hpne h5
      have h6 := g2 xmax
      have h7 : c2 xmax = 1 := by simp only [hc2, h3, h4, sub_zero]
      rw [← hstep, gup, sub_zero, h7] at h6
      exact h6
  have gmin : g xmin = 1 := (gC xmin hmin xmax hmax).trans gmax
  have hfinal : ∃ i, (w i).1 + corner k (w i).2 = xmin ∧ (w i).1 + corner k ((w i).2 + 1) = xmin - step p := by
    rcases hp' with h | h
    · have h6 := g1 (xmin - e1)
      rw [sub_add_cancel, ← h, gdown, gmin] at h6
      have h7 : χ (xmin - e1, 3) = 0 := by
        by_contra hc
        have h5 := (hsep _ hc).2.1
        simp only [corner_three, add_zero, ← h] at h5
        exact hmne h5
      have h8 : χ (xmin - e1 - e2, 1) ≠ 0 := by
        intro hc
        rw [← h] at hc h7
        simp only [hc1, h7, hc, sub_zero] at h6
        omega
      obtain ⟨i, hi⟩ := hOw _ (hsep _ h8).1
      refine ⟨i, ?_, ?_⟩
      · rw [hi]
        simp only [corner_one, ← he1, ← he2]
        abel
      · rw [hi, h]
        simp only [h12, corner_two, ← he2]
        abel
    · have h6 := g2 (xmin - e2)
      rw [sub_add_cancel, ← h, gdown, gmin] at h6
      have h7 : χ (xmin - e2 - e1, 0) = 0 := by
        by_contra hc
        have h5 := (hsep _ hc).2.1
        have u : xmin - e2 - e1 + e1 = xmin - e2 := by abel
        simp only [corner_zero, ← he1] at h5
        rw [u, ← h] at h5
        exact hmne h5
      have h8 : χ (xmin - e2, 2) ≠ 0 := by
        intro hc
        rw [← h] at hc h7
        simp only [hc2, h7, hc, sub_zero] at h6
        omega
      obtain ⟨i, hi⟩ := hOw _ (hsep _ h8).1
      refine ⟨i, ?_, ?_⟩
      · rw [hi]
        simp only [corner_two, ← he2]
        abel
      · rw [hi, h]
        simp only [h23, corner_three, add_zero]
  refine ⟨n, w, hn0, hper, hwE, fun i => ?_, ⟨0, ?_⟩, hfinal⟩
  · rw [hwsucc]
  · rw [hw0]
    exact hf0c

end AlignedRotor.FourSectors
