/-
The distances of `n` points of a cube of side `M`, each to the exterior and the earlier points,
have a product at most `(C M / n^(1/d))^n`.
-/
import Incompressibility.Copies

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d n : ℕ}

private def l1 (x y : Site d) : ℕ := ∑ k, (x k - y k).natAbs

/-- A point next to the face of the cube. -/
private def outer (hd : 0 < d) (x : Site d) : Site d := Function.update x ⟨0, hd⟩ (-1)

private def near (hd : 0 < d) (c : Fin n → Site d) (i : Fin n) : Finset (Site d) :=
  insert (outer hd (c i)) ((Finset.univ.filter fun j => j < i).image c)

/-- The distance of the point number `i` to the outer point and the earlier points. -/
private def rad (hd : 0 < d) (c : Fin n → Site d) (i : Fin n) : ℕ :=
  (near hd c i).inf' (Finset.insert_nonempty _ _) (l1 (c i))

private lemma rad_attained (hd : 0 < d) {M : ℕ} (c : Fin n → Site d) (i : Fin n) :
    ∃ y : Site d, (y ∉ cube d M ∨ ∃ j < i, c j = y) ∧ l1 (c i) y = rad hd c i := by
  obtain ⟨y, hy, h⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty (outer hd (c i))
    ((Finset.univ.filter fun j => j < i).image c)) (l1 (c i))
  refine ⟨y, ?_, h.symm⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  · refine Or.inl fun hc => ?_
    have := (mem_cube.1 hc ⟨0, hd⟩).1
    simp [outer] at this
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact Or.inr ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩

private lemma rad_le (hd : 0 < d) {M : ℕ} (c : Fin n → Site d) (i : Fin n)
    (hi : c i ∈ cube d M) : rad hd c i ≤ M := by
  refine (Finset.inf'_le _ (Finset.mem_insert_self _ _)).trans ?_
  have h0 := mem_cube.1 hi ⟨0, hd⟩
  rw [l1, Finset.sum_eq_single ⟨0, hd⟩ (fun k _ hk => by simp [outer, hk])
    fun h => absurd (Finset.mem_univ _) h]
  simp only [outer, Function.update_self]
  omega

private lemma rad_le_earlier (hd : 0 < d) (c : Fin n → Site d) {i j : Fin n} (hij : i < j) :
    rad hd c j ≤ l1 (c j) (c i) := by
  have h : c i ∈ near hd c j := Finset.mem_insert_of_mem (Finset.mem_image_of_mem c
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩))
  exact Finset.inf'_le (l1 (c j)) h

/-- Points of the cube at mutual distance at least `m` are few: two of them lie in different
cells of side `⌈m / d⌉`. -/
private lemma pack (hd : 0 < d) {M m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) (c : Fin n → Site d)
    (S : Finset (Fin n)) (hc : ∀ i ∈ S, c i ∈ cube d M)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → m ≤ l1 (c i) (c j)) :
    S.card * m ^ d ≤ (2 * d * M) ^ d := by
  set h := (m + d - 1) / d with hh
  have h1 : 1 ≤ h := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have hdh : m ≤ d * h := by
    have := Nat.div_add_mod (m + d - 1) d
    have := Nat.mod_lt (m + d - 1) hd
    rw [← hh] at *
    omega
  have hdh' : d * h ≤ m + d - 1 := Nat.mul_div_le _ _
  have hhm : h ≤ m := by
    refine Nat.div_le_of_le_mul ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hd)
    simp only [Nat.succ_eq_add_one, Nat.zero_add]
    have : (1 + b) * (1 + a) = 1 + b + a + a * b := by ring
    omega
  set q := (M - 1) / h + 1 with hq
  have few : S.card ≤ q ^ d := by
    have hmaps : ∀ i ∈ S, (fun k => (c i k).toNat / h) ∈
        Fintype.piFinset fun _ : Fin d => Finset.range q := by
      refine fun i hi => Fintype.mem_piFinset.2 fun k => Finset.mem_range.2 ?_
      have := mem_cube.1 (hc i hi) k
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hinj : Set.InjOn (fun i k => (c i k).toNat / h) S := by
      intro i hi j hj hij
      by_contra hne
      have close : ∀ k, (c i k - c j k).natAbs ≤ h - 1 := by
        intro k
        have e : (c i k).toNat / h = (c j k).toNat / h := congrFun hij k
        have a := Nat.div_add_mod (c i k).toNat h
        have b := Nat.div_add_mod (c j k).toNat h
        have := Nat.mod_lt (c i k).toNat h1
        have := Nat.mod_lt (c j k).toNat h1
        have := (mem_cube.1 (hc i hi) k).1
        have := (mem_cube.1 (hc j hj) k).1
        rw [e] at a
        omega
      have : l1 (c i) (c j) ≤ d * (h - 1) :=
        (Finset.sum_le_sum fun k _ => close k).trans_eq (by simp)
      have := far i hi j hj hne
      rw [Nat.mul_sub_one] at *
      omega
    refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq ?_
    simp
  have side : q * m ≤ 2 * d * M := by
    have a : (M - 1) / h * h ≤ M - 1 := Nat.div_mul_le_self _ _
    have b : q * h ≤ 2 * M := by
      rw [hq, Nat.add_one_mul]
      omega
    calc q * m ≤ q * (d * h) := Nat.mul_le_mul_left _ hdh
      _ = d * (q * h) := by ring
      _ ≤ d * (2 * M) := Nat.mul_le_mul_left _ b
      _ = 2 * d * M := by ring
  calc S.card * m ^ d ≤ q ^ d * m ^ d := Nat.mul_le_mul_right _ few
    _ = (q * m) ^ d := (mul_pow _ _ _).symm
    _ ≤ (2 * d * M) ^ d := Nat.pow_le_pow_left side _

private lemma prod_rad (hd : 0 < d) {M : ℕ} (c : Fin n → Site d) (hc : ∀ i, c i ∈ cube d M)
    (S : Finset (Fin n)) :
    (∏ i ∈ S, rad hd c i) ^ d * S.card.factorial ≤ (2 * d * M) ^ (d * S.card) := by
  induction S using Finset.induction_on_min_value (rad hd c) with
  | empty => simp
  | insert i S hi hmin ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rcases Nat.eq_zero_or_pos (rad hd c i) with h0 | hpos
    · simp [h0, hd.ne']
    have low : ∀ j ∈ insert i S, rad hd c i ≤ rad hd c j := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [le_rfl, hmin j hj]
    have key := pack hd hpos (rad_le hd c i (hc i)) c (insert i S) (fun j _ => hc j)
      fun a ha b hb hab => by
        rcases lt_or_gt_of_ne hab with h | h
        · refine (low b hb).trans ((rad_le_earlier hd c h).trans_eq ?_)
          exact Finset.sum_congr rfl fun k _ => by omega
        · exact (low a ha).trans (rad_le_earlier hd c h)
    rw [Finset.card_insert_of_notMem hi] at key
    calc (rad hd c i * ∏ j ∈ S, rad hd c j) ^ d * (S.card + 1).factorial
        = ((S.card + 1) * rad hd c i ^ d) *
            ((∏ j ∈ S, rad hd c j) ^ d * S.card.factorial) := by
          rw [Nat.factorial_succ, mul_pow]
          ring
      _ ≤ (2 * d * M) ^ d * (2 * d * M) ^ (d * S.card) := Nat.mul_le_mul key ih
      _ = (2 * d * M) ^ (d * (S.card + 1)) := by
          rw [← pow_add]
          ring_nf

theorem PackBound_holds : PackBound := by
  intro d hd
  have hd' : 0 < d := hd
  refine ⟨6 * d, by positivity, fun M n c hn hc => ?_⟩
  refine ⟨fun i => (rad hd' c i : ℝ), fun i => ?_, ?_⟩
  · obtain ⟨y, hy, h⟩ := rad_attained hd' (M := M) c i
    refine ⟨Nat.cast_nonneg _, y, hy, le_of_eq ?_⟩
    dsimp only
    rw [← h, l1, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  set P : ℝ := ∏ i, (rad hd' c i : ℝ) with hP
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  have hrd : r ^ d = n := by
    rw [hr, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd'.ne']
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have count : P ^ d * (n.factorial : ℝ) ≤ (2 * d * M : ℝ) ^ (d * n) := by
    have := prod_rad hd' c hc Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [hP, ← Nat.cast_prod]
    exact_mod_cast this
  have fact : (n : ℝ) ^ n ≤ (3 ^ d) ^ n * n.factorial := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg _) n
    rw [div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos), ← Real.exp_one_pow] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos 1).le ?_ n)
      (Nat.cast_nonneg _))
    exact Real.exp_one_lt_three.le.trans (le_self_pow₀ (by norm_num) hd'.ne')
  have main : (P * r ^ n) ^ d ≤ ((6 * d * M : ℝ) ^ n) ^ d := by
    calc (P * r ^ n) ^ d = P ^ d * (n : ℝ) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm n d, pow_mul, hrd]
      _ ≤ P ^ d * ((3 ^ d) ^ n * n.factorial) :=
          mul_le_mul_of_nonneg_left fact (pow_nonneg hP0 _)
      _ = (3 ^ d) ^ n * (P ^ d * n.factorial) := by ring
      _ ≤ (3 ^ d) ^ n * (2 * d * M : ℝ) ^ (d * n) :=
          mul_le_mul_of_nonneg_left count (by positivity)
      _ = ((6 * d * M : ℝ) ^ n) ^ d := by
          rw [← pow_mul, ← pow_mul, mul_comm n d, ← mul_pow]
          congr 1
          ring
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd'.ne').1 main
  rw [div_pow, le_div_iff₀ (pow_pos hr0 n)]
  exact this

end ArwIncompressibility
