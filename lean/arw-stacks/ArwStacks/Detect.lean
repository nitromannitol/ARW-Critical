/-
Detection (`e:detect`, l.624-632): a positive mean of `v` on a cube of side `r` forces the positive
part of the potential to be of order `r ^ 2` on average.

The test function is a product over the coordinates of a flat profile with quadratic caps of width
`m`, as in the text.
-/
import ArwStacks.Green
import ArwStacks.Restriction
import ArwStacks.DetectProf

open ArwMonotonicity ArwDensity
open scoped Matrix

namespace ArwStacks

namespace Detection

variable {d : ℕ}

/-- The test function on the cube `z + [0, r) ^ d`. -/
noncomputable def bump (m r : ℤ) (z x : Site d) : ℝ := ∏ k, prof m r (x k - z k)

lemma mem_cube_iff (z x : Site d) (r : ℕ) :
    x ∈ ArwDensity.shift d z (cube d r) ↔ ∀ k, 0 ≤ x k - z k ∧ x k - z k < r := by
  unfold ArwDensity.shift cube
  rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
  simp [Finset.mem_Ico, sub_eq_add_neg]

section

variable {m r : ℕ} (hm : 0 < m) (hmr : 2 * m ≤ r + 1) (z : Site d)
include hm hmr

/-- Next to the cube all coordinates are in `[-1, r]`. -/
lemma bump_factor {x : Site d} (hx : ∀ k, -1 ≤ x k - z k ∧ x k - z k ≤ r) (k : Fin d) :
    0 ≤ prof m r (x k - z k) ∧ prof m r (x k - z k) ≤ 1 :=
  ⟨prof_nonneg (by omega) (by omega) (hx k).1 (hx k).2, prof_le_one _ _ _⟩

/-- The test function vanishes on the sites next to the cube. -/
lemma bump_eq_zero {x : Site d} (hx : ∀ k, -1 ≤ x k - z k ∧ x k - z k ≤ r)
    (h : x ∉ ArwDensity.shift d z (cube d r)) : bump m r z x = 0 := by
  rw [mem_cube_iff, not_forall] at h
  obtain ⟨k, hk⟩ := h
  have := hx k
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    (prof_end (by omega) (by omega) (by omega))

/-- `0 ≤ (I - P) φ ≤ 2 m ^ (-2)` on the cube. -/
lemma bump_lap (hd : 1 ≤ d) (x : ArwDensity.shift d z (cube d r)) :
    let φ : ArwDensity.shift d z (cube d r) → ℝ := fun y => bump m r z y
    0 ≤ φ x - (walk d _ *ᵥ φ) x ∧ φ x - (walk d _ *ᵥ φ) x ≤ 2 / (m : ℝ) ^ 2 := by
  intro φ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hin := (mem_cube_iff z x r).1 x.2
  have hin' : ∀ k, -1 ≤ (x : Site d) k - z k ∧ (x : Site d) k - z k ≤ r :=
    fun k => by have := hin k; omega
  let f : Site d → ℝ := fun y => if y ∈ ArwDensity.shift d z (cube d r) then bump m r z y else 0
  have hφf : φ = fun y : ArwDensity.shift d z (cube d r) => f y :=
    funext fun y => (ite_eq_left y.2).symm
  have h1 : (walk d _ *ᵥ φ) x = nbrAvg (bump m r z) x := by
    rw [hφf, Restrict.walk_mulVec _ f (fun y hy => ite_eq_right hy) x]
    unfold nbrAvg
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hy : nbr (x : Site d) p ∈ ArwDensity.shift d z (cube d r)
    · exact ite_eq_left hy
    · refine (ite_eq_right hy).trans (bump_eq_zero hm hmr z (fun k => ?_) hy).symm
      obtain ⟨l, s⟩ := p
      have := hin k
      by_cases hl : k = l
      · subst hl
        cases s <;> simp [nbr] <;> omega
      · simp only [nbr, Function.update_of_ne hl]
        omega
  let t : Fin d → ℤ := fun k => (x : Site d) k - z k
  let rest : Fin d → ℝ := fun k => ∏ l ∈ Finset.univ.erase k, prof m r (t l)
  let δ : Fin d → ℝ := fun k =>
    2 * prof m r (t k) - prof m r (t k + 1) - prof m r (t k - 1)
  have hsplit : ∀ k, bump m r z x = prof m r (t k) * rest k := fun k =>
    (Finset.mul_prod_erase Finset.univ (fun l => prof m r (t l)) (Finset.mem_univ k)).symm
  have hstep : ∀ (k : Fin d) (e : ℤ), bump m r z (Function.update (x : Site d) k
      ((x : Site d) k + e)) = prof m r (t k + e) * rest k := by
    intro k e
    unfold bump
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    · exact congrArg _ (by simp only [t]; ring)
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hpair : ∀ k : Fin d, ∑ s : Bool, bump m r z (nbr (x : Site d) (k, s))
      = 2 * bump m r z x - δ k * rest k := by
    intro k
    have e1 : bump m r z (nbr (x : Site d) (k, true)) = prof m r (t k + 1) * rest k := hstep k 1
    have e2 : bump m r z (nbr (x : Site d) (k, false)) = prof m r (t k - 1) * rest k :=
      hstep k (-1)
    rw [Fintype.sum_bool, e1, e2, hsplit k]
    simp only [δ]
    ring
  have h2 : φ x - (walk d _ *ᵥ φ) x = (∑ k, δ k * rest k) / (2 * (d : ℝ)) := by
    rw [h1]
    unfold nbrAvg
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => hpair k, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change bump m r z x - _ = _
    field_simp
    ring
  have hrest : ∀ k, 0 ≤ rest k ∧ rest k ≤ 1 := fun k =>
    ⟨Finset.prod_nonneg fun l _ => (bump_factor hm hmr z hin' l).1,
      Finset.prod_le_one₀ (fun l _ => (bump_factor hm hmr z hin' l).1)
        fun l _ => (bump_factor hm hmr z hin' l).2⟩
  have hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 4 / (m : ℝ) ^ 2 := fun k => by
    have := prof_diff m r (t k)
    rwa [Int.cast_natCast] at this
  rw [h2]
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hδ k).1 (hrest k).1)
    (by positivity), ?_⟩
  have hsum : ∑ k, δ k * rest k ≤ (d : ℝ) * (4 / (m : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun k _ => (mul_le_of_le_one_right (hδ k).1 (hrest k).2).trans
      (hδ k).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  refine hsum.trans_eq ?_
  ring

/-- The test function is close to `1` on average. -/
lemma sum_one_sub_bump :
    ∑ x : ArwDensity.shift d z (cube d r), (1 - bump m r z x)
      ≤ 2 * (d : ℝ) * m * (r : ℝ) ^ (d - 1) := by
  let g : ℤ → ℝ := fun t => 1 - prof m r t
  have hcoord : ∀ k : Fin d, ∑ y ∈ cube d r, g (y k) ≤ (r : ℝ) ^ (d - 1) * (2 * m) := by
    intro k
    have e : ∑ y ∈ cube d r, g (y k)
        = (r : ℝ) ^ (d - 1) * ∑ t ∈ Finset.Ico (0 : ℤ) r, g t := by
      have h := Finset.sum_prod_piFinset (Finset.Ico (0 : ℤ) r)
        (fun (l : Fin d) (t : ℤ) => if l = k then g t else 1)
      unfold cube
      rw [Finset.sum_congr rfl fun y _ => (show g (y k) = ∏ l, if l = k then g (y l) else 1 by
        rw [Finset.prod_ite_eq' Finset.univ k (fun l => g (y l)),
          ite_eq_left (Finset.mem_univ k)]), h,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [ite_true]
      have hrest : ∀ l ∈ Finset.univ.erase k,
          (∑ t ∈ Finset.Ico (0 : ℤ) r, if l = k then g t else (1 : ℝ)) = r := by
        intro l hl
        simp [Finset.ne_of_mem_erase hl]
      rw [Finset.prod_congr rfl hrest, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [e]
    exact mul_le_mul_of_nonneg_left (sum_one_sub_prof m r hm) (by positivity)
  have hle : ∀ x : ArwDensity.shift d z (cube d r),
      1 - bump m r z x ≤ ∑ k, g ((x : Site d) k - z k) := by
    intro x
    have hin : ∀ k, -1 ≤ (x : Site d) k - z k ∧ (x : Site d) k - z k ≤ r :=
      fun k => by have := (mem_cube_iff z x r).1 x.2 k; omega
    have hf := bump_factor hm hmr z hin
    have key : ∀ s : Finset (Fin d),
        1 - ∏ k ∈ s, prof m r ((x : Site d) k - z k) ≤ ∑ k ∈ s, g ((x : Site d) k - z k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have h0 : ∏ k ∈ s, prof m r ((x : Site d) k - z k) ≤ 1 :=
          Finset.prod_le_one₀ (fun k _ => (hf k).1) fun k _ => (hf k).2
        have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 (hf a).2)
        simp only [g] at ih ⊢
        nlinarith
    exact key Finset.univ
  refine (Finset.sum_le_sum fun x _ => hle x).trans ?_
  have hre : ∑ x : ArwDensity.shift d z (cube d r), ∑ k, g ((x : Site d) k - z k)
      = ∑ y ∈ cube d r, ∑ k, g (y k) := by
    rw [Finset.sum_coe_sort (ArwDensity.shift d z (cube d r)) fun x => ∑ k, g (x k - z k)]
    unfold ArwDensity.shift
    rw [Finset.sum_map]
    simp
  rw [hre, Finset.sum_comm]
  refine (Finset.sum_le_sum fun k _ => hcoord k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end Detection

open Detection in
/-- C6. -/
theorem Detect_holds : Detect := by
  intro d hd γ hγ
  have : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hdr : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨g, hg, hg1, hgγ⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ g ≤ γ :=
    ⟨min γ 1, lt_min hγ one_pos, min_le_right _ _, min_le_left _ _⟩
  refine ⟨g ^ 3 / (256 * (d : ℝ) ^ 2), by positivity, ⌈8 * (d : ℝ) / g⌉₊,
    Nat.one_le_ceil_iff.2 (by positivity), fun r hr z v hv hmean => ?_⟩
  -- the width of the caps
  have hr8 : 8 * (d : ℝ) ≤ g * r := by
    have h := (Nat.le_ceil (8 * (d : ℝ) / g)).trans (Nat.cast_le.2 hr)
    rw [div_le_iff₀ hg] at h
    linarith
  have hr0 : (0 : ℝ) < r := by
    have h : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine h.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at hr8
    linarith
  obtain ⟨m, hmlo, hmhi⟩ : ∃ m : ℕ, g * r / (8 * d) ≤ m ∧ (m : ℝ) ≤ g * r / (4 * d) := by
    have h1 : 1 ≤ g * r / (8 * d) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine ⟨⌈g * r / (8 * d)⌉₊, Nat.le_ceil _, ?_⟩
    have h2 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    have e : g * r / (4 * d) = g * r / (8 * d) + g * r / (8 * d) := by
      field_simp
      ring
    linarith
  have hm : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmlo
    exact_mod_cast this
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmg : 4 * (d : ℝ) * m ≤ g * r := by
    rw [le_div_iff₀ (by positivity)] at hmhi
    linarith
  have hmr : 2 * m ≤ r + 1 := by
    have h1 : (m : ℝ) * 2 ≤ m * (4 * d) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact mul_le_mul_of_nonneg_left (by linarith) hm'.le
    have h2 : g * r ≤ r := mul_le_of_le_one_left hr0.le hg1
    have h3 : ((2 * m : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      linarith
    exact (Nat.cast_le.1 h3).trans (Nat.le_succ r)
  -- the test function
  let V := ArwDensity.shift d z (cube d r)
  let φ : V → ℝ := fun x => bump m r z x
  let u : V → ℝ := pot d V v
  have hpos : g * (r : ℝ) ^ d / 2 ≤ ∑ x, φ x * v x := by
    have h1 : ∑ x, v x - ∑ x, (1 - φ x) ≤ ∑ x, φ x * v x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hφ : φ x ≤ 1 := by
        have hin : ∀ k, -1 ≤ (x : Site d) k - z k ∧ (x : Site d) k - z k ≤ r :=
          fun k => by have := (mem_cube_iff z x r).1 x.2 k; omega
        exact Finset.prod_le_one₀ (fun k _ => (bump_factor hm hmr z hin k).1)
          fun k _ => (bump_factor hm hmr z hin k).2
      have := mul_le_mul_of_nonneg_left (abs_le.1 (hv x)).2 (sub_nonneg.2 hφ)
      linarith
    have h2 : ∑ x, (1 - φ x) ≤ g * (r : ℝ) ^ d / 2 := by
      refine (sum_one_sub_bump hm hmr z).trans ?_
      have e : (r : ℝ) ^ d = (r : ℝ) ^ (d - 1) * r := (pow_sub_one_mul (by omega) _).symm
      have := mul_le_mul_of_nonneg_right hmg (pow_nonneg hr0.le (d - 1))
      rw [e]
      linarith
    have h3 : g * (r : ℝ) ^ d ≤ ∑ x, v x :=
      (mul_le_mul_of_nonneg_right hgγ (by positivity)).trans hmean
    linarith
  have hup : ∑ x, φ x * v x ≤ 2 / (m : ℝ) ^ 2 * ∑ x, max (u x) 0 := by
    have hv' : ∀ x, v x = u x - (walk d V *ᵥ u) x := fun x => (Restrict.pot_eq V v x).symm
    rw [Finset.sum_congr rfl fun x _ => by rw [hv' x], sum_mul_sub_walk, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := bump_lap hm hmr z hd1 x
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) h.1).trans
      (mul_le_mul_of_nonneg_right h.2 (le_max_right _ _))
  change _ ≤ ∑ x, max (u x) 0
  have h := hpos.trans hup
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm' 2)] at h
  have hmsq : (g * r / (8 * d)) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hmlo 2
  have h4 := mul_le_mul_of_nonneg_left hmsq (show (0 : ℝ) ≤ g * (r : ℝ) ^ d / 2 by positivity)
  have e : g ^ 3 / (256 * (d : ℝ) ^ 2) * (r : ℝ) ^ (d + 2)
      = g * (r : ℝ) ^ d / 2 * (g * r / (8 * d)) ^ 2 / 2 := by
    rw [pow_add]
    field_simp
    ring
  rw [e]
  linarith

end ArwStacks
