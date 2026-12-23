/- The lower tail of the number of particles on a large cube, for the wired law of the cube. -/
import Incompressibility.Copies
import ArwDensity.Means

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

private lemma occ_zeroExt {d : ℕ} (U : Finset (Site d)) (x : U → Bool) :
    occ U (zeroExt U x) = ArwDensity.occ x := by
  unfold occ ArwDensity.occ
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun v _ => by simp [zeroExt]

private lemma occ_le {d R : ℕ} (a : cube d R → Bool) : (ArwDensity.occ a : ℝ) ≤ (R : ℝ) ^ d := by
  have h : ArwDensity.occ a ≤ R ^ d := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_coe, card_cube]
  exact_mod_cast h

/-- There is a side `R` whose mean count, divided by `(R+1)^d`, is almost the density. -/
private lemma good_side {d : ℕ} {lam a : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {μ : Measure (Site d → Bool)} (hμ : IsWiredLimit d lam μ) (ha : a < dens d μ) :
    ∃ R : ℕ, 1 ≤ R ∧ a * ((R : ℝ) + 1) ^ d ≤ meanCount (wired d lam (cube d R)) := by
  have h1 := mean_cube (wired d lam) (family_wired hd hlam) μ hμ hd
  have h2 : Tendsto (fun w : ℕ => ((w : ℝ) / ((w : ℝ) + 1)) ^ d) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow d
  have h3 := h1.mul h2
  rw [mul_one] at h3
  obtain ⟨R, hR, hR1⟩ :=
    ((h3.eventually_const_lt ha).and (eventually_ge_atTop 1)).exists
  refine ⟨R, hR1, ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hp : (0 : ℝ) < ((R : ℝ) + 1) ^ d := by positivity
  rw [card_cube, Nat.cast_pow, div_pow, div_mul_div_cancel₀ (pow_pos hR0 d).ne'] at hR
  exact ((lt_div_iff₀ hp).1 hR).le

/-- The exponential moment of the count on one cube. -/
private lemma one_copy {d R : ℕ} {lam t : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (ht : 0 ≤ t)
    (htR : t * (R : ℝ) ^ d ≤ 1) :
    ∑ a : cube d R → Bool, wired d lam (cube d R) a * Real.exp (-(t * ArwDensity.occ a))
      ≤ Real.exp (-(t * meanCount (wired d lam (cube d R))) + (t * (R : ℝ) ^ d) ^ 2) := by
  have hF := family_wired (lam := lam) hd hlam
  set w := wired d lam (cube d R) with hw
  set M := meanCount w with hM
  have hw0 : ∀ a, 0 ≤ w a := hF.nonneg _
  have hw1 : ∑ a, w a = 1 := hF.sum_one _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (Nat.cast_nonneg _)
  have hM1 : M ≤ (R : ℝ) ^ d := by
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (occ_le a) (hw0 a)).trans_eq ?_
    rw [← Finset.sum_mul, hw1, one_mul]
  have key : ∀ a : cube d R → Bool, Real.exp (-(t * ArwDensity.occ a)) ≤
      Real.exp (-(t * M)) * (1 - t * (ArwDensity.occ a - M) + (t * (R : ℝ) ^ d) ^ 2) := by
    intro a
    have hX : |-(t * (ArwDensity.occ a - M))| ≤ t * (R : ℝ) ^ d := by
      rw [abs_neg, abs_mul, abs_of_nonneg ht]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) ht
      · linarith [Nat.cast_nonneg (α := ℝ) (ArwDensity.occ a)]
      · linarith [occ_le a]
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hX.trans htR))).2
    have h2 := sq_le_sq' (abs_le.1 hX).1 (abs_le.1 hX).2
    have h3 : -(t * ArwDensity.occ a) = -(t * M) + -(t * (ArwDensity.occ a - M)) := by ring
    rw [h3, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hsum : ∑ a, w a * (1 - t * (ArwDensity.occ a - M) + (t * (R : ℝ) ^ d) ^ 2)
      = 1 + (t * (R : ℝ) ^ d) ^ 2 := by
    have e : ∀ a : cube d R → Bool,
        w a * (1 - t * (ArwDensity.occ a - M) + (t * (R : ℝ) ^ d) ^ 2)
          = w a * (1 + t * M + (t * (R : ℝ) ^ d) ^ 2) - t * (w a * ArwDensity.occ a) :=
      fun a => by ring
    have hM' : ∑ a, w a * (ArwDensity.occ a : ℝ) = M := rfl
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw1, hM']
    ring
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (hw0 a)).trans ?_
  simp only [mul_left_comm (w _)]
  rw [← Finset.mul_sum, hsum, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp ((t * (R : ℝ) ^ d) ^ 2)]

/-- Domination and independence: the exponential moment on the large cube. -/
private lemma copies_exp (geo : Th.GridFacts) (dom : BlockDomination) {d R n : ℕ} {lam t : ℝ}
    (hd : 2 ≤ d) (hlam : 0 < lam) (hR : 1 ≤ R) (ht : 0 ≤ t) (htR : t * (R : ℝ) ^ d ≤ 1) :
    ∑ y : cube d n → Bool, wired d lam (cube d n) y * Real.exp (-(t * ArwDensity.occ y))
      ≤ Real.exp (-(t * meanCount (wired d lam (cube d R))) + (t * (R : ℝ) ^ d) ^ 2)
          ^ (n / (R + 1)) ^ d := by
  have : NeZero d := ⟨by omega⟩
  have h := (geo d hd R n hR).1
  have hF := family_wired (lam := lam) (d := d) (by omega) hlam
  set g : (cube d R → Bool) → ℝ := fun a => Real.exp (-(t * ArwDensity.occ a)) with hg
  set F : (cube d (n / (R + 1)) → cube d R → Bool) → ℝ := fun z => -∏ j, g (z j) with hFF
  have hmono : Monotone F := by
    intro z z' hz
    refine neg_le_neg (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_)
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ht))
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    rw [Finset.mem_filter] at hv ⊢
    have h1 : z j v ≤ z' j v := hz j v
    rw [hv.2] at h1
    exact ⟨hv.1, top_le_iff.1 h1⟩
  have key := wired_copies geo dom hd hlam hR h F hmono
  simp only [hFF, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at key
  have hfac : ∑ x : cube d (n / (R + 1)) → cube d R → Bool,
      (∏ j, wired d lam (cube d R) (x j)) * ∏ j, g (x j)
        = (∑ a, wired d lam (cube d R) a * g a) ^ (n / (R + 1)) ^ d := by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (_ : cube d (n / (R + 1))) a => wired d lam (cube d R) a * g a,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_cube]
  have hle : ∀ y : cube d n → Bool,
      Real.exp (-(t * ArwDensity.occ y)) ≤ ∏ j, g (copyRes R n h y j) := by
    intro y
    simp only [hg, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ht))
    exact_mod_cast copies_le geo hd hR h y
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y) (hF.nonneg _ y)).trans ?_
  refine key.trans (hfac.le.trans (pow_le_pow_left₀ ?_ (one_copy (by omega) hlam ht htR) _))
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hF.nonneg _ a) (Real.exp_pos _).le

/-- The copies cover almost all of a large cube. -/
private lemma many_copies (d R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (n : ℝ) ^ d ≤ (((n / (R + 1)) * (R + 1) : ℕ) : ℝ) ^ d := by
  have h : Tendsto (fun n : ℕ => (1 - (R : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (R : ℝ)).const_sub 1).pow d
  filter_upwards [h.eventually_const_le (show 1 - ε < 1 by linarith), eventually_ge_atTop (R + 1)]
    with n hn hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : n ≤ (n / (R + 1)) * (R + 1) + R := by
    have h2 := Nat.div_add_mod n (R + 1)
    have h3 : n % (R + 1) < R + 1 := Nat.mod_lt n (by omega)
    rw [Nat.mul_comm] at h2
    omega
  have h4 : (n : ℝ) - R ≤ (((n / (R + 1)) * (R + 1) : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ (((n / (R + 1)) * (R + 1) : ℕ) : ℝ) + R := by exact_mod_cast h1
    linarith
  have h5 : (0 : ℝ) ≤ 1 - (R : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn0]
    exact_mod_cast (show R ≤ n by omega)
  calc (1 - ε) * (n : ℝ) ^ d ≤ (1 - (R : ℝ) / n) ^ d * (n : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = ((n : ℝ) - R) ^ d := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
    _ ≤ _ := pow_le_pow_left₀ (by
        have : (R : ℝ) ≤ n := by exact_mod_cast (show R ≤ n by omega)
        linarith) h4 _

theorem CubeLower_holds : Th.GridFacts → BlockProduct → CubeLower := by
  intro geo hBP d lam hd hlam μ hμ δ hδ
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure μ := hμ.1
  have hF := family_wired (lam := lam) (d := d) (by omega) hlam
  set ρ := dens d μ with hρ
  have hρ1 : ρ ≤ 1 := measureReal_le_one
  rcases lt_or_ge ρ δ with hneg | hδρ
  · -- the event is empty
    refine ⟨1, one_pos, 1, fun L hL => ?_⟩
    have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (by exact_mod_cast hL) _
    refine (Finset.sum_eq_zero fun x hx => ?_).trans_le (Real.exp_pos _).le
    have h1 : (occ (cube d L) (zeroExt (cube d L) x) : ℝ) ≤ (ρ - δ) * (L : ℝ) ^ d :=
      (Finset.mem_filter.1 hx).2
    have h2 : (ρ - δ) * (L : ℝ) ^ d < 0 := mul_neg_of_neg_of_pos (by linarith) hL0
    have h3 : (0 : ℝ) ≤ (occ (cube d L) (zeroExt (cube d L) x) : ℝ) := Nat.cast_nonneg _
    exact absurd (h3.trans h1) (not_le.2 h2)
  obtain ⟨R, hR, hgood⟩ := good_side (a := ρ - δ / 2) (by omega) hlam hμ
    (show ρ - δ / 2 < dens d μ by linarith)
  have hB : (0 : ℝ) < (R : ℝ) ^ d := pow_pos (by exact_mod_cast hR) _
  set B := (R : ℝ) ^ d with hBdef
  set t : ℝ := min (δ / (8 * B ^ 2)) (1 / B) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htB : t * B ≤ 1 := (le_div_iff₀ hB).1 (min_le_right _ _)
  have htB2 : t * B ^ 2 ≤ δ / 8 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 8 * B ^ 2 by positivity)).1
      (min_le_left (δ / (8 * B ^ 2)) (1 / B))
    linarith
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (many_copies d R (show 0 < δ / 4 by positivity))
  refine ⟨t * δ / 8, by positivity, L0, fun L hL => ?_⟩
  set N : ℕ := (L / (R + 1)) ^ d with hN
  set M := meanCount (wired d lam (cube d R)) with hM
  have hmk : (((L / (R + 1)) * (R + 1) : ℕ) : ℝ) ^ d = (N : ℝ) * ((R : ℝ) + 1) ^ d := by
    rw [hN]
    push_cast
    rw [mul_pow]
  have hNL : (N : ℝ) ≤ (L : ℝ) ^ d := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.div_le_self L (R + 1)) d
  have hNM : (ρ - 3 * δ / 4) * (L : ℝ) ^ d ≤ (N : ℝ) * M := by
    have h1 := hL0 L hL
    rw [hmk] at h1
    have h2 : (ρ - 3 * δ / 4) ≤ (ρ - δ / 2) * (1 - δ / 4) := by nlinarith
    calc (ρ - 3 * δ / 4) * (L : ℝ) ^ d
        ≤ (ρ - δ / 2) * ((1 - δ / 4) * (L : ℝ) ^ d) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (ρ - δ / 2) * ((N : ℝ) * ((R : ℝ) + 1) ^ d) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (N : ℝ) * ((ρ - δ / 2) * ((R : ℝ) + 1) ^ d) := by ring
      _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_left hgood (Nat.cast_nonneg _)
  have markov : wiredPr lam (cube d L)
      {ω | (occ (cube d L) ω : ℝ) ≤ (ρ - δ) * (L : ℝ) ^ d} ≤
        Real.exp (t * ((ρ - δ) * (L : ℝ) ^ d)) *
          ∑ y : cube d L → Bool, wired d lam (cube d L) y *
            Real.exp (-(t * ArwDensity.occ y)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun y hy => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hF.nonneg _ y) (Real.exp_pos _).le))
    have h1 : (occ (cube d L) (zeroExt (cube d L) y) : ℝ) ≤ (ρ - δ) * (L : ℝ) ^ d :=
      (Finset.mem_filter.1 hy).2
    rw [occ_zeroExt] at h1
    rw [mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (hF.nonneg _ y) (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left h1 ht0.le
    linarith
  refine markov.trans ?_
  refine (mul_le_mul_of_nonneg_left (copies_exp (n := L) geo hBP.2 hd hlam hR ht0.le htB)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  change t * ((ρ - δ) * (L : ℝ) ^ d) + (N : ℝ) * (-(t * M) + (t * B) ^ 2)
    ≤ -(t * δ / 8 * (L : ℝ) ^ d)
  have h1 := mul_le_mul_of_nonneg_left hNM ht0.le
  have h2 : (N : ℝ) * (t * B) ^ 2 ≤ (L : ℝ) ^ d * (t * δ / 8) := by
    refine mul_le_mul hNL ?_ (sq_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left htB2 ht0.le
    nlinarith
  nlinarith

end ArwIncompressibility
