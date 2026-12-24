-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
E05, eq:eerror (l.1224-1257).  The route of the text: split the short times and
the Green sum at an integer `h`.  Beyond `h` both parts are controlled by
eq:shortkernel and eq:boxkernel (P07).  Up to `h` the two expressions differ by
a telescoping term in time, and by the sites outside the cube, which matter only
when `x` is within `h` of the boundary of its cube.  The one-point bound (P04)
controls both.
-/
import D4.Pieces.Evolution
import D4.Pieces.Scales
import D4.Proofs.Shared.LatticeLaw
import Sandpile.Support.Iterate
import LatticeProb.Walk.GreenAndPotential.LatticeGreen
import LatticeProb.Walk.GreenAndPotential.WindowD4

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The walk kernel -/

private lemma E05_shortDistance_pk_nonneg (i : ℕ) (x y : Z4) : 0 ≤ pk i x y :=
  Sandpile.heatKernel_nonneg i x y

private lemma E05_shortDistance_pk_shift (i : ℕ) (x y : Z4) : pk i x y = pk i 0 (y - x) := by
  have h := Sandpile.heatKernel_add_right (d := 4) i 0 (y - x) x
  rw [zero_add, sub_add_cancel] at h
  exact h

private lemma E05_shortDistance_pk_far {i : ℕ} {x y : Z4} (h : pk i x y ≠ 0) (k : Fin 4) :
    (x k - y k).natAbs ≤ i := by
  have hb : Sandpile.boxDist x y ≤ i := by
    by_contra hc
    exact h (Sandpile.heatKernel_eq_zero_of_lt i x y (by omega))
  exact le_trans (Finset.le_sup (f := fun k => (x k - y k).natAbs) (Finset.mem_univ k)) hb

private lemma E05_shortDistance_pk_zero {i : ℕ} {x y : Z4} (h : y ∉ Sandpile.boxFinset x i) :
    pk i x y = 0 := by
  by_contra hc
  refine h (Sandpile.mem_boxFinset ?_)
  exact Finset.sup_le fun k _ => E05_shortDistance_pk_far hc k

private lemma E05_shortDistance_walkPow_eq (i : ℕ) (f : Z4 → ℝ) (x : Z4) :
    walkPow i f x = ∑ y ∈ Sandpile.boxFinset x i, pk i x y * f y :=
  tsum_eq_sum fun y hy => by rw [E05_shortDistance_pk_zero hy, zero_mul]

private lemma E05_shortDistance_pk_sum (i : ℕ) (x : Z4) :
    ∑ y ∈ Sandpile.boxFinset x i, pk i x y = 1 := by
  rw [← Sandpile.tsum_heatKernel (d := 4) (by norm_num) i x]
  exact (tsum_eq_sum fun y hy => E05_shortDistance_pk_zero hy).symm

private lemma E05_shortDistance_walkPow_le {f : Z4 → ℝ} {c : ℝ} (hf : ∀ y, f y ≤ c) (i : ℕ)
    (x : Z4) : walkPow i f x ≤ c := by
  rw [E05_shortDistance_walkPow_eq]
  calc ∑ y ∈ Sandpile.boxFinset x i, pk i x y * f y
      ≤ ∑ y ∈ Sandpile.boxFinset x i, pk i x y * c :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hf y) (E05_shortDistance_pk_nonneg _ _ _)
    _ = c := by rw [← Finset.sum_mul, E05_shortDistance_pk_sum, one_mul]

private lemma E05_shortDistance_walkPow_nonneg {f : Z4 → ℝ} (hf : ∀ y, 0 ≤ f y) (i : ℕ)
    (x : Z4) : 0 ≤ walkPow i f x :=
  tsum_nonneg fun y => mul_nonneg (E05_shortDistance_pk_nonneg _ _ _) (hf y)

private lemma E05_shortDistance_pk_summable (x y : Z4) : Summable fun i => pk i x y := by
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun i => E05_shortDistance_pk_nonneg _ _ _) (fun i => ?_)
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
      (LatticeProb.diagConst 4))
  have h := LatticeProb.srwHeat_four_le (s := i + 1) (by omega) (x - y)
  rw [← LatticeProb.heatKernel_eq_srwHeat] at h
  rw [mul_one_div]
  exact h

/-- `Σ_{i > h} p_i(x, y)`. -/
private noncomputable def E05_shortDistance_tail (h : ℕ) (x y : Z4) : ℝ :=
  ∑' i : ℕ, {i : ℕ | h < i}.indicator (fun i => pk i x y) i

private lemma E05_shortDistance_tail_nonneg (h : ℕ) (x y : Z4) :
    0 ≤ E05_shortDistance_tail h x y :=
  tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => E05_shortDistance_pk_nonneg _ _ _) _

private lemma E05_shortDistance_green_split (h : ℕ) (x y : Z4) :
    greenM x y = (∑ i ∈ Finset.range (h + 1), pk i x y) + E05_shortDistance_tail h x y := by
  have hs := E05_shortDistance_pk_summable x y
  have h1 : Summable fun i => (Finset.range (h + 1) : Set ℕ).indicator (fun i => pk i x y) i :=
    hs.indicator _
  have h2 : Summable fun i => {i : ℕ | h < i}.indicator (fun i => pk i x y) i := hs.indicator _
  have h3 : ∑ i ∈ Finset.range (h + 1), pk i x y
      = ∑' i, (Finset.range (h + 1) : Set ℕ).indicator (fun i => pk i x y) i := by
    rw [tsum_eq_sum (s := Finset.range (h + 1))
      (fun i hi => Set.indicator_of_notMem (by simpa using hi) _)]
    exact Finset.sum_congr rfl fun i hi =>
      (Set.indicator_of_mem (Finset.mem_coe.2 hi) (fun i => pk i x y)).symm
  rw [h3, E05_shortDistance_tail, ← h1.tsum_add h2]
  show ∑' i, pk i x y = _
  refine tsum_congr fun i => ?_
  by_cases hi : i < h + 1
  · rw [Set.indicator_of_mem (by simpa using hi), Set.indicator_of_notMem, add_zero]
    show ¬ h < i
    omega
  · rw [Set.indicator_of_notMem (by simpa using hi), Set.indicator_of_mem, zero_add]
    show h < i
    omega

/-! ### The deterministic splitting -/

private lemma E05_shortDistance_split (H : Z4 → ℝ)
    (hr : ∀ j x, 0 ≤ rho H j x ∧ rho H (j + 1) x ≤ rho H j x)
    (hd : ∀ j x, Sval H j x = ∑ i ∈ Finset.range (j + 1), walkPow i (rho H (j - i)) x)
    (N δ : ℝ) (M h j : ℕ) (x : Z4) (hh : (h : ℝ) < δ * N ^ 2) (hj : h ≤ j) :
    |eerr N δ M H j x| ≤
      ((∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2),
            walkPow i (rho H (j - i)) x)
        + ∑ y ∈ cubeOf M x, E05_shortDistance_tail h x y * rho H j y)
      + (∑ i ∈ Finset.range (h + 1), walkPow i (fun y => rho H (j - i) y - rho H j y) x)
      + ∑ i ∈ Finset.range (h + 1),
          walkPow i ((cubeOf M x : Set Z4)ᶜ.indicator (rho H j)) x := by
  classical
  have hanti : ∀ y, Antitone fun j => rho H j y := fun y =>
    antitone_nat_of_succ_le fun j => (hr j y).2
  set w : ℕ → ℝ := fun i => walkPow i (rho H (j - i)) x with hw
  set far := ∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2), w i
    with hfar
  set box := ∑ y ∈ cubeOf M x, E05_shortDistance_tail h x y * rho H j y with hbox
  set tel := ∑ i ∈ Finset.range (h + 1), walkPow i (fun y => rho H (j - i) y - rho H j y) x
    with htel
  set out := ∑ i ∈ Finset.range (h + 1),
    walkPow i ((cubeOf M x : Set Z4)ᶜ.indicator (rho H j)) x with hout
  have h1 : Sval H j x - Bsum N δ (rho H) j x
      = far + ∑ i ∈ Finset.range (h + 1), w i := by
    have h2 : Sval H j x - Bsum N δ (rho H) j x
        = ∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => (i : ℝ) < δ * N ^ 2), w i := by
      rw [hd, Bsum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : δ * N ^ 2 ≤ (i : ℝ)
      · rw [ite_eq_left hi, ite_eq_right (not_lt.2 hi), sub_self]
      · rw [ite_eq_right hi, ite_eq_left (not_le.1 hi), sub_zero]
    rw [h2, ← Finset.sum_filter_add_sum_filter_not
      ((Finset.range (j + 1)).filter fun i : ℕ => (i : ℝ) < δ * N ^ 2) (fun i => h < i)]
    congr 1
    · rw [hfar, Finset.filter_filter]
      exact Finset.sum_congr (Finset.filter_congr fun i _ => and_comm) fun _ _ => rfl
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h3⟩
        omega
      · intro h3
        have h4 : i ≤ h := by omega
        refine ⟨⟨by omega, lt_of_le_of_lt (by exact_mod_cast h4) hh⟩, by omega⟩
  have h5 : greenOn (cubeOf M x) (rho H j) x
      = (∑ i ∈ Finset.range (h + 1), ∑ y ∈ cubeOf M x, pk i x y * rho H j y) + box := by
    rw [greenOn, Finset.sum_comm, hbox, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [E05_shortDistance_green_split h, add_mul, Finset.sum_mul]
  have h6 : ∀ i, w i - ∑ y ∈ cubeOf M x, pk i x y * rho H j y
      = walkPow i (fun y => rho H (j - i) y - rho H j y) x
        + walkPow i ((cubeOf M x : Set Z4)ᶜ.indicator (rho H j)) x := by
    intro i
    have h7 : ∑ y ∈ cubeOf M x, pk i x y * rho H j y
        = walkPow i ((cubeOf M x : Set Z4).indicator (rho H j)) x := by
      unfold walkPow
      rw [tsum_eq_sum (s := cubeOf M x) fun y hy => by
        rw [Set.indicator_of_notMem (by simpa using hy), mul_zero]]
      exact Finset.sum_congr rfl fun y hy => by
        rw [Set.indicator_of_mem (Finset.mem_coe.2 hy)]
    rw [h7]
    simp only [hw, E05_shortDistance_walkPow_eq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ (cubeOf M x : Set Z4)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (by simpa using hy)]
      ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy)]
      ring
  have h8 : eerr N δ M H j x = far + tel + out - box := by
    have h9 : (∑ i ∈ Finset.range (h + 1), w i)
        - (∑ i ∈ Finset.range (h + 1), ∑ y ∈ cubeOf M x, pk i x y * rho H j y)
        = tel + out := by
      rw [htel, hout, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h6 i
    rw [eerr, h1, h5]
    linarith
  have hfar0 : 0 ≤ far := Finset.sum_nonneg fun i _ =>
    E05_shortDistance_walkPow_nonneg (fun y => (hr _ y).1) _ _
  have hbox0 : 0 ≤ box := Finset.sum_nonneg fun y _ =>
    mul_nonneg (E05_shortDistance_tail_nonneg _ _ _) (hr _ y).1
  have htel0 : 0 ≤ tel := Finset.sum_nonneg fun i _ =>
    E05_shortDistance_walkPow_nonneg
      (fun y => sub_nonneg.2 (hanti y (Nat.sub_le j i))) _ _
  have hout0 : 0 ≤ out := Finset.sum_nonneg fun i _ =>
    E05_shortDistance_walkPow_nonneg
      (fun y => Set.indicator_nonneg (fun z _ => (hr j z).1) y) _ _
  rw [h8, abs_le]
  constructor <;> linarith

/-- The telescoping sum in time (l.1246-1251). -/
private lemma E05_shortDistance_tele {r : ℕ → ℝ} (h0 : ∀ j, 0 ≤ r j) (ha : Antitone r)
    {i a J : ℕ} (hia : i ≤ a) :
    ∑ j ∈ Finset.Icc a J, (r (j - i) - r j) ≤ (i : ℝ) * r 0 := by
  by_cases hiJ : i ≤ J + 1
  swap
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (h0 0)
  have h1 : ∑ j ∈ Finset.Icc a J, (r (j - i) - r j)
      ≤ ∑ j ∈ Finset.Ico i (J + 1), (r (j - i) - r j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      fun j _ _ => sub_nonneg.2 (ha (Nat.sub_le j i))
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  have h2 : ∑ j ∈ Finset.Ico i (J + 1), r (j - i) = ∑ k ∈ Finset.range (J + 1 - i), r k := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
  have h3 : ∑ k ∈ Finset.range (J + 1 - i), r k ≤ ∑ k ∈ Finset.range (J + 1), r k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      fun k _ _ => h0 k
  have h4 := Finset.sum_range_add_sum_Ico r hiJ
  have h5 : ∑ k ∈ Finset.range i, r k ≤ (i : ℝ) * r 0 := by
    have := Finset.sum_le_card_nsmul (Finset.range i) r (r 0) fun k _ => ha (Nat.zero_le k)
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have h6 : ∑ j ∈ Finset.Ico i (J + 1), (r (j - i) - r j)
      = ∑ j ∈ Finset.Ico i (J + 1), r (j - i) - ∑ j ∈ Finset.Ico i (J + 1), r j :=
    Finset.sum_sub_distrib _ _
  linarith

/-! ### Counting -/

/-- The sites within `h` of the boundary of their cube of side `M`. -/
private def E05_shortDistance_near (M h : ℕ) (x : Z4) : Prop :=
  ∃ k : Fin 4, ¬ ((h : ℤ) ≤ x k % (M : ℤ) ∧ x k % (M : ℤ) + (h : ℤ) < (M : ℤ))

private lemma E05_shortDistance_inside {M h i : ℕ} (_hM : 1 ≤ M) {x y : Z4}
    (hx : ¬ E05_shortDistance_near M h x) (hi : i ≤ h) (hp : pk i x y ≠ 0) :
    y ∈ cubeOf M x := by
  unfold cubeOf cube
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Ico]
  have h1 : (h : ℤ) ≤ x k % (M : ℤ) ∧ x k % (M : ℤ) + (h : ℤ) < (M : ℤ) := by
    by_contra hc
    exact hx ⟨k, hc⟩
  have h2 := E05_shortDistance_pk_far hp k
  have h3 := Int.mul_ediv_add_emod (x k) (M : ℤ)
  dsimp only
  omega

private lemma E05_shortDistance_residue {M : ℕ} (hM : 1 ≤ M) (m : ℕ) (r : ℤ) :
    ((Finset.Icc (-(m : ℤ)) m).filter fun v => v % (M : ℤ) = r).card ≤ 2 * m / M + 1 := by
  have hM0 : (M : ℤ) ≠ 0 := by omega
  have h1 : ((Finset.Icc (-(m : ℤ)) m).filter fun v => v % (M : ℤ) = r).card
      ≤ (Finset.Icc (0 : ℤ) ((2 * m / M : ℕ) : ℤ)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v + m) / (M : ℤ)) (fun v hv => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hv
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_⟩
      rw [Int.natCast_ediv]
      exact Int.ediv_le_ediv (by omega) (by push_cast; omega)
    · intro v hv v' hv' he
      rw [Finset.mem_coe, Finset.mem_filter] at hv hv'
      have key : ∀ u : ℤ, u % (M : ℤ) = r → (u + m) / (M : ℤ) = u / M + (r + m) / M := by
        intro u hu
        have h2 : u + m = (r + m) + (u / (M : ℤ)) * M := by
          have h3 := Int.mul_ediv_add_emod u (M : ℤ)
          rw [mul_comm (u / (M : ℤ))]
          omega
        rw [h2, Int.add_mul_ediv_right _ _ hM0, add_comm]
      simp only at he
      rw [key v hv.2, key v' hv'.2] at he
      have h4 : v / (M : ℤ) = v' / (M : ℤ) := by omega
      have h5 := Int.mul_ediv_add_emod v (M : ℤ)
      have h6 := Int.mul_ediv_add_emod v' (M : ℤ)
      rw [h4, hv.2] at h5
      rw [hv'.2] at h6
      omega
  rw [Int.card_Icc] at h1
  generalize 2 * m / M = q at h1 ⊢
  omega

private lemma E05_shortDistance_bad1 {M : ℕ} (hM : 1 ≤ M) (m h : ℕ) :
    ((Finset.Icc (-(m : ℤ)) m).filter fun v =>
      ¬ ((h : ℤ) ≤ v % (M : ℤ) ∧ v % (M : ℤ) + (h : ℤ) < (M : ℤ))).card
      ≤ 2 * h * (2 * m / M + 1) := by
  set R : Finset ℤ := Finset.Ico 0 (h : ℤ) ∪ Finset.Ico ((M : ℤ) - h) M with hR
  have h1 : ((Finset.Icc (-(m : ℤ)) m).filter fun v =>
      ¬ ((h : ℤ) ≤ v % (M : ℤ) ∧ v % (M : ℤ) + (h : ℤ) < (M : ℤ)))
      ⊆ R.biUnion fun r => (Finset.Icc (-(m : ℤ)) m).filter fun v => v % (M : ℤ) = r := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_biUnion]
    refine ⟨v % (M : ℤ), ?_, Finset.mem_filter.2 ⟨hv.1, rfl⟩⟩
    have h2 := Int.emod_nonneg v (show (M : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos v (show (0 : ℤ) < M by omega)
    rw [hR, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    have h4 := hv.2
    omega
  have h5 : R.card ≤ 2 * h := by
    refine le_trans (Finset.card_union_le _ _) ?_
    rw [Int.card_Ico, Int.card_Ico]
    omega
  calc _ ≤ _ := Finset.card_le_card h1
    _ ≤ R.card * (2 * m / M + 1) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun r _ => E05_shortDistance_residue hM m r
    _ ≤ 2 * h * (2 * m / M + 1) := Nat.mul_le_mul_right _ h5

private lemma E05_shortDistance_count {M : ℕ} (hM : 1 ≤ M) (m h : ℕ) (S : Finset Z4)
    (hS : ∀ x ∈ S, ∀ k, -(m : ℤ) ≤ x k ∧ x k ≤ m) [DecidablePred (E05_shortDistance_near M h)] :
    (S.filter (E05_shortDistance_near M h)).card
      ≤ 4 * (2 * h * (2 * m / M + 1) * (2 * m + 1) ^ 3) := by
  classical
  set I : Finset ℤ := Finset.Icc (-(m : ℤ)) m with hI
  set B : Finset ℤ := I.filter fun v =>
    ¬ ((h : ℤ) ≤ v % (M : ℤ) ∧ v % (M : ℤ) + (h : ℤ) < (M : ℤ)) with hB
  have hIc : I.card = 2 * m + 1 := by
    rw [hI, Int.card_Icc]
    omega
  have h1 : S.filter (E05_shortDistance_near M h)
      ⊆ Finset.univ.biUnion fun k : Fin 4 =>
          Fintype.piFinset (Function.update (fun _ : Fin 4 => I) k B) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, k, hk⟩ := hx
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, Fintype.mem_piFinset.2 fun l => ?_⟩
    have h2 : x l ∈ I := Finset.mem_Icc.2 (hS x hxS l)
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self]
      exact Finset.mem_filter.2 ⟨h2, hk⟩
    · rw [Function.update_of_ne hl]
      exact h2
  have h3 : ∀ k : Fin 4, (Fintype.piFinset (Function.update (fun _ : Fin 4 => I) k B)).card
      = B.card * (2 * m + 1) ^ 3 := by
    intro k
    rw [Fintype.card_piFinset]
    have : (fun l => (Function.update (fun _ : Fin 4 => I) k B l).card)
        = Function.update (fun _ : Fin 4 => I.card) k B.card := by
      funext l
      exact Function.apply_update (fun _ (s : Finset ℤ) => s.card) (fun _ => I) k B l
    rw [this, Finset.prod_update_of_mem (Finset.mem_univ k), Finset.prod_const, hIc,
      Finset.card_sdiff_of_subset (by simp)]
    simp
  refine le_trans (Finset.card_le_card h1) ?_
  refine le_trans (Finset.card_biUnion_le_card_mul _ _ (B.card * (2 * m + 1) ^ 3)
    fun k _ => (h3 k).le) ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (E05_shortDistance_bad1 hM m h))

/-! ### The pair sum -/

private lemma E05_shortDistance_cube_norm {M : ℕ} (hM : 1 ≤ M) {x y : Z4} (hy : y ∈ cubeOf M x) :
    ‖toE (y - x)‖ ≤ 2 * (M : ℝ) := by
  have h1 : ∀ k : Fin 4, (((y - x) k : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    intro k
    unfold cubeOf cube at hy
    rw [Fintype.mem_piFinset] at hy
    have h2 := hy k
    rw [Finset.mem_Ico] at h2
    dsimp only at h2
    have h3 := Int.mul_ediv_add_emod (x k) (M : ℤ)
    have h4 := Int.emod_nonneg (x k) (show (M : ℤ) ≠ 0 by omega)
    have h5 := Int.emod_lt_of_pos (x k) (show (0 : ℤ) < M by omega)
    have h6 : -(M : ℤ) ≤ (y - x) k ∧ (y - x) k ≤ M := by
      rw [Pi.sub_apply]
      omega
    refine sq_le_sq' ?_ ?_
    · exact_mod_cast h6.1
    · exact_mod_cast h6.2
  have h7 : ‖toE (y - x)‖ ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (M : ℝ) ^ 2) fun k _ => h1 k) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)
  exact le_of_sq_le_sq h7 (by positivity)

/-- The terms beyond `h`, summed against the pair probabilities, after the
translation: eq:shortkernel and eq:boxkernel apply. -/
private lemma E05_shortDistance_pairs {N δ δ1 : ℝ} {M H1 H2 h : ℕ} (hM : 1 ≤ M)
    (hδ : δ ≤ δ1) (hH1 : H1 ≤ h) (hH2 : H2 ≤ h) (p : Z4 → ℝ) (hp : ∀ z, 0 ≤ p z)
    (x : Z4) (Y : Finset Z4) (_hY : cubeOf M x ⊆ Y) :
    ∑ y ∈ Y, ((∑ i ∈ (Finset.range ⌈δ * N ^ 2⌉₊).filter
            (fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2), pk i x y)
        + (cubeOf M x : Set Z4).indicator (E05_shortDistance_tail h x) y) * p (y - x)
      ≤ (∑' z : Z4, p z * ∑' i : ℕ,
            {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator (fun i => pk i 0 z) i)
        + ∑' z : Z4, {z : Z4 | ‖toE z‖ ≤ 2 * (M : ℝ)}.indicator
            (fun z => p z * ∑' i : ℕ, {i : ℕ | H2 < i}.indicator (fun i => pk i 0 z) i) z := by
  classical
  have hsum1 : Summable fun z : Z4 => p z * ∑' i : ℕ,
      {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator (fun i => pk i 0 z) i := by
    refine summable_of_ne_finset_zero (s := Sandpile.boxFinset (0 : Z4) ⌈δ1 * N ^ 2⌉₊)
      fun z hz => ?_
    have h0 : ∀ i : ℕ, {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator
        (fun i => pk i 0 z) i = 0 := by
      intro i
      refine Set.indicator_apply_eq_zero.2 fun hi => ?_
      refine E05_shortDistance_pk_zero fun hc => hz ?_
      have h1 : i ≤ ⌈δ1 * N ^ 2⌉₊ := by
        exact_mod_cast le_trans hi.2.le (Nat.le_ceil _)
      unfold Sandpile.boxFinset at hc ⊢
      rw [Fintype.mem_piFinset] at hc ⊢
      intro k
      have := hc k
      rw [Finset.mem_Icc] at this ⊢
      omega
    rw [tsum_congr h0, tsum_zero, mul_zero]
  have hsum2 : Summable fun z : Z4 => {z : Z4 | ‖toE z‖ ≤ 2 * (M : ℝ)}.indicator
      (fun z => p z * ∑' i : ℕ, {i : ℕ | H2 < i}.indicator (fun i => pk i 0 z) i) z := by
    refine summable_of_ne_finset_zero (s := Sandpile.boxFinset (0 : Z4) (2 * M)) fun z hz => ?_
    refine Set.indicator_apply_eq_zero.2 fun hc => absurd ?_ hz
    refine Sandpile.mem_boxFinset (Finset.sup_le fun k _ => ?_)
    have h1 : |((z k : ℤ) : ℝ)| ≤ 2 * (M : ℝ) := by
      refine le_trans ?_ (show ‖toE z‖ ≤ 2 * (M : ℝ) from hc)
      have := PiLp.norm_apply_le (toE z) k
      rwa [Real.norm_eq_abs] at this
    have h2 : |z k| ≤ 2 * (M : ℤ) := by exact_mod_cast h1
    have h3 := abs_le.1 h2
    show ((0 : Z4) k - z k).natAbs ≤ 2 * M
    rw [Pi.zero_apply]
    omega
  have hnn1 : ∀ z : Z4, 0 ≤ p z * ∑' i : ℕ,
      {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator (fun i => pk i 0 z) i := fun z =>
    mul_nonneg (hp z) (tsum_nonneg fun _ =>
      Set.indicator_nonneg (fun _ _ => E05_shortDistance_pk_nonneg _ _ _) _)
  have hnn2 : ∀ z : Z4, 0 ≤ {z : Z4 | ‖toE z‖ ≤ 2 * (M : ℝ)}.indicator
      (fun z => p z * ∑' i : ℕ, {i : ℕ | H2 < i}.indicator (fun i => pk i 0 z) i) z := fun z =>
    Set.indicator_nonneg (fun w _ => mul_nonneg (hp w) (tsum_nonneg fun _ =>
      Set.indicator_nonneg (fun _ _ => E05_shortDistance_pk_nonneg _ _ _) _)) _
  have hinj : Set.InjOn (fun y : Z4 => y - x) (Y : Set Z4) :=
    fun a _ b _ hab => sub_left_injective hab
  simp only [add_mul]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum (g := fun y => p (y - x) * ∑' i : ℕ,
      {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator (fun i => pk i 0 (y - x)) i)
      fun y _ => ?_) ?_
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hp _)
      have hs : Summable fun i : ℕ => {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator
          (fun i => pk i 0 (y - x)) i := (E05_shortDistance_pk_summable 0 (y - x)).indicator _
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (hs.sum_le_tsum
        ((Finset.range ⌈δ * N ^ 2⌉₊).filter fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2)
        fun i _ => Set.indicator_nonneg (fun _ _ => E05_shortDistance_pk_nonneg _ _ _) _)
      rw [Finset.mem_filter] at hi
      have hmem : i ∈ {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2} :=
        ⟨lt_of_le_of_lt hH1 hi.2.1,
          lt_of_lt_of_le hi.2.2 (mul_le_mul_of_nonneg_right hδ (sq_nonneg _))⟩
      rw [Set.indicator_of_mem hmem, E05_shortDistance_pk_shift]
    · rw [← Finset.sum_image (f := fun z => p z * ∑' i : ℕ,
        {i : ℕ | H1 < i ∧ (i : ℝ) < δ1 * N ^ 2}.indicator (fun i => pk i 0 z) i) hinj]
      exact hsum1.sum_le_tsum _ fun z _ => hnn1 z
  · refine le_trans (Finset.sum_le_sum
      (g := fun y => {z : Z4 | ‖toE z‖ ≤ 2 * (M : ℝ)}.indicator
        (fun z => p z * ∑' i : ℕ, {i : ℕ | H2 < i}.indicator (fun i => pk i 0 z) i) (y - x))
      fun y _ => ?_) ?_
    · by_cases hy : y ∈ (cubeOf M x : Set Z4)
      swap
      · rw [Set.indicator_of_notMem hy, zero_mul]
        exact hnn2 _
      have hz : y - x ∈ {z : Z4 | ‖toE z‖ ≤ 2 * (M : ℝ)} :=
        E05_shortDistance_cube_norm hM (Finset.mem_coe.1 hy)
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hz, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hp _)
      have hs : ∀ (k : ℕ), Summable fun i : ℕ =>
          {i : ℕ | k < i}.indicator (fun i => pk i 0 (y - x)) i := fun k =>
        (E05_shortDistance_pk_summable 0 (y - x)).indicator _
      unfold E05_shortDistance_tail
      refine Summable.tsum_le_tsum (fun i => ?_)
        ((E05_shortDistance_pk_summable x y).indicator _) (hs H2)
      have e : (fun i => pk i x y) = fun i => pk i 0 (y - x) :=
        funext fun i => E05_shortDistance_pk_shift i x y
      rw [e]
      exact Set.indicator_le_indicator_of_subset (fun j (hj : h < j) => lt_of_le_of_lt hH2 hj)
        (fun _ => E05_shortDistance_pk_nonneg _ _ _) i
    · rw [← Finset.sum_image (f := fun z => {z : Z4 | ‖toE z‖ ≤ 2 * (M : ℝ)}.indicator
        (fun z => p z * ∑' i : ℕ, {i : ℕ | H2 < i}.indicator (fun i => pk i 0 z) i) z) hinj]
      exact hsum2.sum_le_tsum _ fun z _ => hnn2 z

/-! ### eq:eerror -/

/-- The numbers: the bound of the expectation is at most `ε`. -/
private lemma E05_shortDistance_numbers {N R T c C ε W η1 q X J S : ℝ} {h m M : ℕ}
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT : 0 < T) (hc0 : 0 < c) (hC0 : 0 ≤ C) (hε : 0 < ε)
    (hW : W = c * (T + 1) * (2 * R + 1) ^ 4) (hη1 : η1 = ε / (4 * W)) (hq : q = C / N ^ 2)
    (hm : (m : ℝ) ≤ R * N) (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ N)
    (_hX0 : 0 ≤ X) (hX : X ≤ (2 * (m : ℝ) + 1) ^ 4) (hJ0 : 0 ≤ J) (hJ : J ≤ (T + 1) * N ^ 2)
    (hS0 : 0 ≤ S)
    (hS : S ≤ 4 * (2 * (h : ℝ) * ((((2 * m / M : ℕ)) : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 3))
    (hMbig : W * C * ((h : ℝ) + 1) * (8 * (h : ℝ)) * 4 / ε ≤ M)
    (hNbig : c * ((h : ℝ) + 1) ^ 2 * C * (2 * R + 1) ^ 4 * 4 / ε ≤ N) :
    (N ^ 4)⁻¹ * (X * (J * (c * (2 * η1 / N ^ 2)) + ((h : ℝ) + 1) ^ 2 * (c * q))
      + J * (((h : ℝ) + 1) * c * q) * S) ≤ ε := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hW0 : 0 < W := by rw [hW]; positivity
  have hη10 : 0 ≤ η1 := by rw [hη1]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hNsq : N ≤ N ^ 2 := le_self_pow₀ hN1 two_ne_zero
  set a : ℝ := (2 * R + 1) * N with ha
  have ha0 : 0 < a := by positivity
  have ea : a = 2 * (R * N) + N := by rw [ha]; ring
  have h2m : 2 * (m : ℝ) + 1 ≤ a := by
    rw [ea]
    linarith only [hm, hN1]
  have hXa : X ≤ a ^ 4 := le_trans hX (pow_le_pow_left₀ (by positivity) h2m 4)
  have hSa : S ≤ 8 * (h : ℝ) * a ^ 4 / M := by
    have h4 : (((2 * m / M : ℕ)) : ℝ) + 1 ≤ a / M := by
      have h5 : (((2 * m / M : ℕ)) : ℝ) ≤ 2 * (m : ℝ) / M := by
        refine le_trans Nat.cast_div_le (le_of_eq ?_)
        push_cast
        rfl
      have h6 : 2 * (m : ℝ) / M + 1 ≤ a / M := by
        rw [div_add_one hMpos.ne', div_le_div_iff_of_pos_right hMpos, ea]
        linarith only [hm, hMN]
      exact le_trans (add_le_add h5 le_rfl) h6
    have h7 : (2 * (m : ℝ) + 1) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by positivity) h2m 3
    have h8 : 2 * (h : ℝ) * ((((2 * m / M : ℕ)) : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 3
        ≤ 2 * (h : ℝ) * (a / M) * a ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h7 (by positivity)
        (by positivity)
    refine le_trans hS (le_trans (mul_le_mul_of_nonneg_left h8 (by norm_num)) (le_of_eq ?_))
    ring
  have hstep : (N ^ 4)⁻¹ * (X * (J * (c * (2 * η1 / N ^ 2)) + ((h : ℝ) + 1) ^ 2 * (c * q))
        + J * (((h : ℝ) + 1) * c * q) * S)
      ≤ (N ^ 4)⁻¹ * (a ^ 4 *
        (((T + 1) * N ^ 2) * (c * (2 * η1 / N ^ 2)) + ((h : ℝ) + 1) ^ 2 * (c * q))
      + ((T + 1) * N ^ 2) * (((h : ℝ) + 1) * c * q) * (8 * (h : ℝ) * a ^ 4 / M)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine mul_le_mul hXa (add_le_add ?_ le_rfl) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hJ (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hJ (by positivity)) hSa hS0
        (by positivity)
  refine le_trans hstep ?_
  have hform : (N ^ 4)⁻¹ * (a ^ 4 *
        (((T + 1) * N ^ 2) * (c * (2 * η1 / N ^ 2)) + ((h : ℝ) + 1) ^ 2 * (c * q))
      + ((T + 1) * N ^ 2) * (((h : ℝ) + 1) * c * q) * (8 * (h : ℝ) * a ^ 4 / M))
      = W * (2 * η1) + c * ((h : ℝ) + 1) ^ 2 * C * (2 * R + 1) ^ 4 / N ^ 2
        + W * C * ((h : ℝ) + 1) * (8 * (h : ℝ)) / M := by
    rw [ha, hq, hW]
    field_simp
  rw [hform]
  have t1 : W * (2 * η1) = ε / 2 := by
    rw [hη1]
    field_simp
    ring
  have t2 : c * ((h : ℝ) + 1) ^ 2 * C * (2 * R + 1) ^ 4 / N ^ 2 ≤ ε / 4 := by
    have h1 := (div_le_iff₀ hε).1 hNbig
    have h2 : N * ε ≤ N ^ 2 * ε := mul_le_mul_of_nonneg_right hNsq hε.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1, h2]
  have t3 : W * C * ((h : ℝ) + 1) * (8 * (h : ℝ)) / M ≤ ε / 4 := by
    have h2 := (div_le_iff₀ hε).1 hMbig
    rw [div_le_iff₀ hMpos]
    linarith only [h2]
  linarith only [t1, t2, t3, hε]

theorem E05_shortDistance_holds (h01 : E01_duhamel) (h04 : P04_onePoint)
    (h07 : P07_kernelSums) : E05_shortDistance := by
  classical
  intro χ hχ b A Cf hb hA hCf K hK η T ε hη hηT hε
  set L : ℝ := A + Cf + 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set c : ℝ := b + L with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max R0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz =>
    le_trans (by simpa using hR0 hz) (le_max_left _ _)
  have hT : 0 < T := lt_trans hη hηT
  set W : ℝ := c * (T + 1) * (2 * R + 1) ^ 4 with hW
  have hW0 : 0 < W := by positivity
  set η1 : ℝ := ε / (4 * W) with hη1
  have hη10 : 0 < η1 := by positivity
  obtain ⟨c4, C4, -, h4⟩ := h04 χ hχ b L hb hL0
  set C : ℝ := max C4 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  obtain ⟨h7a, h7b⟩ := h07 χ hχ b L hb hL0
  obtain ⟨δ1, hδ1, H1, h7a'⟩ := h7a η1 hη10
  obtain ⟨H2, h7b'⟩ := h7b η1 hη10
  set h : ℕ := max H1 H2 with hh
  refine ⟨δ1, hδ1, fun δ hδ hδδ1 => ?_⟩
  obtain ⟨M1, hM1⟩ := exists_nat_ge (W * C * ((h : ℝ) + 1) * (8 * (h : ℝ)) * 4 / ε)
  refine ⟨max M1 1, fun M hM => ?_⟩
  have hM1' : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1'
  filter_upwards [h4, h7a', h7b' (M : ℝ), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (M : ℝ), eventually_gt_atTop (((h : ℝ) + 1) / δ),
    eventually_gt_atTop (((h : ℝ) + 1) / η),
    eventually_ge_atTop (c * ((h : ℝ) + 1) ^ 2 * C * (2 * R + 1) ^ 4 * 4 / ε)]
    with N hN4 hN7a hN7b hN1 hNM hNδ hNη hNε
  intro Ω _ P _ hf Fl hin f hfm hfb
  dsimp only
  set n := Vsc χ N with hn
  have hn0 : 0 ≤ n := LatticeLaw_Vsc_nonneg hχ N
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hNsq : N ≤ N ^ 2 := le_self_pow₀ hN1 two_ne_zero
  have hhδ : (h : ℝ) < δ * N ^ 2 := by
    have h1 : (h : ℝ) + 1 < N * δ := (div_lt_iff₀ hδ).1 hNδ
    have h2 := mul_le_mul_of_nonneg_left hNsq hδ.le
    linarith only [h1, h2]
  have hha : h ≤ ⌈η * N ^ 2⌉₊ := by
    have h1 : (h : ℝ) + 1 < N * η := (div_lt_iff₀ hη).1 hNη
    have h2 := mul_le_mul_of_nonneg_left hNsq hη.le
    have h3 : (h : ℝ) ≤ (⌈η * N ^ 2⌉₊ : ℝ) := le_trans (by linarith only [h1, h2]) (Nat.le_ceil _)
    exact_mod_cast h3
  set H : Ω → Z4 → ℝ := fun ω x => payoff n b (A + f ω x) hf ω x with hH
  have hmh := hin.measurable_h
  have hch := hin.continuous
  have hEm : ∀ x, MeasurableSet {ω | Ev n b L hf ω x} := fun x =>
    LatticeLaw_measurableSet_ev hn0 hmh hch x
  have hHm : ∀ x, Measurable fun ω => H ω x := fun x =>
    LatticeLaw_measurable_payoff hn0 hmh hch x (measurable_const.add (hfm x))
  set e : Ω → Z4 → ℝ := fun ω y => {ω | Ev n b L hf ω y}.indicator (fun _ => (1 : ℝ)) ω with he
  have he0 : ∀ ω y, 0 ≤ e ω y := fun ω y => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hH0 : ∀ ω y, 0 ≤ H ω y := by
    intro ω y
    simp only [hH, payoff]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hHe : ∀ ω y, H ω y ≤ c * e ω y := by
    intro ω y
    by_cases h0 : H ω y = 0
    · rw [h0]
      exact mul_nonneg hc0.le (he0 _ _)
    have h1 : Below n b hf ω y := by
      by_contra hb'
      exact h0 (by simp only [hH, payoff]; rw [ite_eq_right hb'])
    have h2 : H ω y = max (hf n y ω - mlat n + (A + f ω y)) 0 := by
      simp only [hH, payoff]
      rw [ite_eq_left h1]
    have h3 : 0 < hf n y ω - mlat n + (A + f ω y) := by
      by_contra h3
      exact h0 (by rw [h2, max_eq_right (not_lt.1 h3)])
    have h4' := abs_le.1 (hfb ω y)
    have h5 : ω ∈ {ω | Ev n b L hf ω y} := ⟨h1, by rw [hL]; linarith [h4'.2]⟩
    have h6 : hf n y ω - mlat n ≤ b := by
      have h7 := h1 n ⟨hn0, le_rfl⟩
      rwa [LatticeLaw_slope_mul] at h7
    have h8 : e ω y = 1 := by
      simp only [he]
      rw [Set.indicator_of_mem h5]
    rw [h8, mul_one, h2, max_eq_left h3.le, hc, hL]
    linarith [h4'.2]
  have hHc : ∀ ω y, H ω y ≤ c := fun ω y =>
    le_trans (hHe ω y) (mul_le_of_le_one_right hc0.le
      (Set.indicator_le_self' (fun _ _ => zero_le_one) ω))
  have hE01 : ∀ ω, _ := fun ω => h01 (H ω) c (fun x => ⟨hH0 ω x, hHc ω x⟩)
  have hr : ∀ ω j x, 0 ≤ rho (H ω) j x ∧ rho (H ω) (j + 1) x ≤ rho (H ω) j x :=
    fun ω => (hE01 ω).2.1
  have hd : ∀ ω j x, Sval (H ω) j x
      = ∑ i ∈ Finset.range (j + 1), walkPow i (rho (H ω) (j - i)) x := fun ω => (hE01 ω).2.2.1
  have hanti : ∀ ω y, Antitone fun j => rho (H ω) j y := fun ω y =>
    antitone_nat_of_succ_le fun j => (hr ω j y).2
  have hrH : ∀ ω j y, rho (H ω) j y ≤ H ω y := fun ω j y => hanti ω y (Nat.zero_le j)
  -- measurability
  have hwm : ∀ (i : ℕ) (g : Ω → Z4 → ℝ), (∀ y, Measurable fun ω => g ω y) → ∀ x,
      Measurable fun ω => walkPow i (g ω) x := by
    intro i g hg x
    simp only [E05_shortDistance_walkPow_eq]
    exact Finset.measurable_sum _ fun y _ => measurable_const.mul (hg y)
  have hrm : ∀ j x, Measurable fun ω => rho (H ω) j x := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro x
      cases j with
      | zero => exact hHm x
      | succ k =>
        have hSm : ∀ y, Measurable fun ω => Sval (H ω) k y := by
          intro y
          simp only [hd]
          exact Finset.measurable_sum _ fun i _ =>
            hwm i (fun ω => rho (H ω) (k - i)) (fun z => ih (k - i) (by omega) z) y
        show Measurable fun ω => max (H ω x - walkPow 1 (Sval (H ω) k) x) 0
        exact ((hHm x).sub (hwm 1 _ hSm x)).max measurable_const
  have heerr : ∀ j x, Measurable fun ω => eerr N δ M (H ω) j x := by
    intro j x
    unfold eerr Bsum greenOn
    refine Measurable.sub (Measurable.sub ?_ ?_) ?_
    · simp only [hd]
      exact Finset.measurable_sum _ fun i _ => hwm i _ (fun z => hrm _ z) x
    · refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact hwm i _ (fun z => hrm _ z) x
      · exact measurable_const
    · exact Finset.measurable_sum _ fun y _ => measurable_const.mul (hrm _ _)
  -- the sites
  set m : ℕ := ⌊R * N⌋₊ with hm
  set XK : Finset Z4 := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) m).filter
    (fun x => N⁻¹ • toE x ∈ K) with hXK
  have hbox : ∀ x : Z4, N⁻¹ • toE x ∈ K → ∀ k, -(m : ℤ) ≤ x k ∧ x k ≤ m := by
    intro x hx k
    have h1 : ‖toE x‖ ≤ R * N := by
      have h2 := hRK _ hx
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hN0.le, inv_mul_le_iff₀ hN0] at h2
      rwa [mul_comm]
    have h3 : |((x k : ℤ) : ℝ)| ≤ R * N := by
      have := PiLp.norm_apply_le (toE x) k
      rw [Real.norm_eq_abs] at this
      exact le_trans this h1
    have h4 : (x k).natAbs ≤ m := by
      refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h3
    omega
  have hXKmem : ∀ x, x ∈ XK ↔ N⁻¹ • toE x ∈ K := by
    intro x
    rw [hXK, Finset.mem_filter]
    refine ⟨fun h' => h'.2, fun h' => ⟨Fintype.mem_piFinset.2 fun k => ?_, h'⟩⟩
    exact Finset.mem_Icc.2 (hbox x h' k)
  set Js : Finset ℕ := Finset.Icc ⌈η * N ^ 2⌉₊ ⌊T * N ^ 2⌋₊ with hJs
  set F : Finset ℕ := (Finset.range ⌈δ * N ^ 2⌉₊).filter
    (fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2) with hF
  set Y : Z4 → Finset Z4 := fun x => Sandpile.boxFinset x ⌈δ * N ^ 2⌉₊ ∪ cubeOf M x with hY
  set w : Z4 → Z4 → ℝ := fun x y => (∑ i ∈ F, pk i x y)
    + (cubeOf M x : Set Z4).indicator (E05_shortDistance_tail h x) y with hw
  have hw0 : ∀ x y, 0 ≤ w x y := fun x y =>
    add_nonneg (Finset.sum_nonneg fun _ _ => E05_shortDistance_pk_nonneg _ _ _)
      (Set.indicator_nonneg (fun _ _ => E05_shortDistance_tail_nonneg _ _ _) _)
  set e2 : Ω → Z4 → Z4 → ℝ := fun ω x y =>
    {ω | Ev n b L hf ω x ∧ Ev n b L hf ω y}.indicator (fun _ => (1 : ℝ)) ω with he2
  have he2m : ∀ x y, MeasurableSet {ω | Ev n b L hf ω x ∧ Ev n b L hf ω y} := fun x y =>
    (hEm x).inter (hEm y)
  have he2mul : ∀ ω x y, e ω x * e ω y = e2 ω x y := by
    intro ω x y
    have := Set.inter_indicator_mul (s := {ω | Ev n b L hf ω x}) (t := {ω | Ev n b L hf ω y})
      (fun _ : Ω => (1 : ℝ)) (fun _ => (1 : ℝ)) ω
    simp only [mul_one] at this
    exact this.symm
  set near : Z4 → ℝ := fun x => if E05_shortDistance_near M h x then 1 else 0 with hnear
  have hnear0 : ∀ x, 0 ≤ near x := fun x => by
    simp only [hnear]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  set U : Ω → ℝ := fun ω => (N ^ 4)⁻¹ * ∑ x ∈ XK,
    ((Js.card : ℝ) * (c * ∑ y ∈ Y x, w x y * e2 ω x y)
      + (∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x)
      + (Js.card : ℝ) * (((h : ℝ) + 1) * c * near x * e ω x)) with hU
  -- the pointwise bound
  have hpt : ∀ ω x, x ∈ XK →
      ∑ j ∈ Js, (if Ev n b L hf ω x then |eerr N δ M (H ω) j x| else 0)
        ≤ (Js.card : ℝ) * (c * ∑ y ∈ Y x, w x y * e2 ω x y)
          + (∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x)
          + (Js.card : ℝ) * (((h : ℝ) + 1) * c * near x * e ω x) := by
    intro ω x _
    set a : ℝ := c * ∑ y ∈ Y x, w x y * e2 ω x y with ha
    set o : ℝ := ((h : ℝ) + 1) * c * near x * e ω x with ho
    set tl : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (h + 1),
      walkPow i (fun y => rho (H ω) (j - i) y - rho (H ω) j y) x with htl
    have ha0 : 0 ≤ a := mul_nonneg hc0.le (Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw0 _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have ho0 : 0 ≤ o :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hc0.le) (hnear0 _)) (he0 _ _)
    have htl0 : ∀ j, 0 ≤ tl j := fun j => Finset.sum_nonneg fun i _ =>
      E05_shortDistance_walkPow_nonneg
        (fun y => sub_nonneg.2 (hanti ω y (Nat.sub_le j i))) _ _
    have hj : ∀ j ∈ Js, (if Ev n b L hf ω x then |eerr N δ M (H ω) j x| else 0)
        ≤ a + tl j + o := by
      intro j hj
      split_ifs with hE
      swap
      · exact add_nonneg (add_nonneg ha0 (htl0 _)) ho0
      have hex : e ω x = 1 := by
        simp only [he]
        exact Set.indicator_of_mem (show ω ∈ {ω | Ev n b L hf ω x} from hE) _
      have hhj : h ≤ j := le_trans hha (Finset.mem_Icc.1 hj).1
      refine le_trans (E05_shortDistance_split (H ω) (hr ω) (hd ω) N δ M h j x hhδ hhj)
        (add_le_add (add_le_add ?_ le_rfl) ?_)
      · -- the terms beyond `h`
        have hfar : ∑ i ∈ (Finset.range (j + 1)).filter
              (fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2), walkPow i (rho (H ω) (j - i)) x
            ≤ ∑ i ∈ F, ∑ y ∈ Y x, pk i x y * (c * e ω y) := by
          have hsub : (Finset.range (j + 1)).filter
              (fun i : ℕ => h < i ∧ (i : ℝ) < δ * N ^ 2) ⊆ F := by
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [hF, Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.lt_ceil.2 hi.2.2, hi.2⟩
          refine le_trans (Finset.sum_le_sum fun i hi => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Finset.sum_nonneg fun y _ =>
              mul_nonneg (E05_shortDistance_pk_nonneg _ _ _) (mul_nonneg hc0.le (he0 _ _)))
          have hi' := (Finset.mem_filter.1 hi).2.2
          have hbf : Sandpile.boxFinset x i ⊆ Y x := by
            refine le_trans ?_ Finset.subset_union_left
            intro y hy
            have hiI : i ≤ ⌈δ * N ^ 2⌉₊ := (Nat.lt_ceil.2 hi').le
            unfold Sandpile.boxFinset at hy ⊢
            rw [Fintype.mem_piFinset] at hy ⊢
            intro k
            have := hy k
            rw [Finset.mem_Icc] at this ⊢
            omega
          rw [E05_shortDistance_walkPow_eq]
          refine le_trans (Finset.sum_le_sum fun y _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hbf fun y _ _ =>
              mul_nonneg (E05_shortDistance_pk_nonneg _ _ _) (mul_nonneg hc0.le (he0 _ _)))
          exact mul_le_mul_of_nonneg_left (le_trans (hrH _ _ _) (hHe _ _))
            (E05_shortDistance_pk_nonneg _ _ _)
        have hbx : ∑ y ∈ cubeOf M x, E05_shortDistance_tail h x y * rho (H ω) j y
            ≤ ∑ y ∈ Y x,
              (cubeOf M x : Set Z4).indicator (E05_shortDistance_tail h x) y * (c * e ω y) := by
          have hcu : cubeOf M x ⊆ Y x := Finset.subset_union_right
          refine le_trans (Finset.sum_le_sum fun y hy => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hcu fun y _ _ => mul_nonneg
              (Set.indicator_nonneg (fun _ _ => E05_shortDistance_tail_nonneg _ _ _) _)
              (mul_nonneg hc0.le (he0 _ _)))
          rw [Set.indicator_of_mem (Finset.mem_coe.2 hy)]
          exact mul_le_mul_of_nonneg_left (le_trans (hrH _ _ _) (hHe _ _))
            (E05_shortDistance_tail_nonneg _ _ _)
        refine le_trans (add_le_add hfar hbx) (le_of_eq ?_)
        rw [Finset.sum_comm, ← Finset.sum_add_distrib, ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← he2mul, hex, one_mul]
        simp only [hw]
        rw [← Finset.sum_mul]
        ring
      · -- the sites outside the cube
        rw [ho, hex, mul_one]
        by_cases hx : E05_shortDistance_near M h x
        · have : near x = 1 := by
            simp only [hnear]
            exact ite_eq_left hx
          rw [this, mul_one]
          refine le_trans (Finset.sum_le_card_nsmul _ _ c fun i _ => ?_) (le_of_eq ?_)
          · refine E05_shortDistance_walkPow_le (fun y => ?_) _ _
            exact Set.indicator_apply_le' (fun _ => le_trans (hrH _ _ _) (hHc _ _))
              fun _ => hc0.le
          · rw [Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
        · have : near x = 0 := by
            simp only [hnear]
            exact ite_eq_right hx
          rw [this, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
          have hi' : i ≤ h := by
            have := Finset.mem_range.1 hi
            omega
          unfold walkPow
          refine (tsum_congr fun y => ?_).trans tsum_zero
          by_cases hp : pk i x y = 0
          · rw [hp, zero_mul]
          have hy := E05_shortDistance_inside hM1' hx hi' hp
          rw [Set.indicator_of_notMem (by simpa using hy), mul_zero]
    have htel : ∑ j ∈ Js, tl j
        ≤ ∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x := by
      simp only [htl]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ ⌈η * N ^ 2⌉₊ := by
        have := Finset.mem_range.1 hi
        omega
      simp only [E05_shortDistance_walkPow_eq]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (E05_shortDistance_pk_nonneg _ _ _)
      exact E05_shortDistance_tele (fun j => (hr ω j y).1) (hanti ω y) hi'
    refine le_trans (Finset.sum_le_sum hj) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    linarith only [htel]
  set S : Ω → ℝ := fun ω => (N ^ 4)⁻¹ * ∑ j ∈ Js,
    ∑ x ∈ XK, (if Ev n b L hf ω x then |eerr N δ M (H ω) j x| else 0) with hS
  have hSeq : ∀ ω, (N ^ 4)⁻¹ * ∑ j ∈ Js, ∑' x : Z4,
      (if N⁻¹ • toE x ∈ K ∧ Ev n b L hf ω x then |eerr N δ M (H ω) j x| else 0) = S ω := by
    intro ω
    simp only [hS]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_eq_sum (s := XK) fun x hx => ite_eq_right fun h' => hx ((hXKmem x).2 h'.1)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (hXKmem x).1 hx
    simp only [hx', true_and]
  change Integrable (fun ω => (N ^ 4)⁻¹ * ∑ j ∈ Js, ∑' x : Z4,
        (if N⁻¹ • toE x ∈ K ∧ Ev n b L hf ω x then |eerr N δ M (H ω) j x| else 0)) P ∧
      ∫ ω, (N ^ 4)⁻¹ * ∑ j ∈ Js, ∑' x : Z4,
        (if N⁻¹ • toE x ∈ K ∧ Ev n b L hf ω x then |eerr N δ M (H ω) j x| else 0) ∂P ≤ ε
  simp only [hSeq]
  have hSm : Measurable S := by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun x _ => ?_)
    exact Measurable.ite (hEm x) (heerr j x).norm measurable_const
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun x _ => ?_)
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hSU : ∀ ω, S ω ≤ U ω := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x hx => hpt ω x hx
  -- the expectation of the bound
  have hei : ∀ x, Integrable (fun ω => e ω x) P := fun x =>
    (integrable_const (1 : ℝ)).indicator (hEm x)
  have he2i : ∀ x y, Integrable (fun ω => e2 ω x y) P := fun x y =>
    (integrable_const (1 : ℝ)).indicator (he2m x y)
  have hHi : ∀ y, Integrable (fun ω => H ω y) P := fun y =>
    Integrable.of_bound (hHm y).aestronglyMeasurable c (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hH0 _ _)]
      exact hHc _ _)
  have hwi : ∀ i x, Integrable (fun ω => walkPow i (H ω) x) P := by
    intro i x
    simp only [E05_shortDistance_walkPow_eq]
    exact integrable_finsetSum _ fun y _ => (hHi y).const_mul _
  set q : ℝ := C / N ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hPq : ∀ x, (P {ω | Ev n b L hf ω x}).toReal ≤ q := by
    intro x
    have h1 := (hN4 Ω P hf Fl hin x).2.1
    rw [hq, le_div_iff₀ (by positivity), mul_comm]
    exact le_trans h1 (le_max_left _ _)
  have hei' : ∀ x, ∫ ω, e ω x ∂P ≤ q := by
    intro x
    have : ∫ ω, e ω x ∂P = (P {ω | Ev n b L hf ω x}).toReal :=
      integral_indicator_one (hEm x)
    rw [this]
    exact hPq x
  have hHq : ∀ y, ∫ ω, H ω y ∂P ≤ c * q := by
    intro y
    refine le_trans (integral_mono (hHi y) ((hei y).const_mul c) fun ω => hHe ω y) ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hei' y) hc0.le
  have hwq : ∀ i x, ∫ ω, walkPow i (H ω) x ∂P ≤ c * q := by
    intro i x
    simp only [E05_shortDistance_walkPow_eq]
    rw [integral_finsetSum _ fun y _ => (hHi y).const_mul _]
    calc ∑ y ∈ Sandpile.boxFinset x i, ∫ ω, pk i x y * H ω y ∂P
        ≤ ∑ y ∈ Sandpile.boxFinset x i, pk i x y * (c * q) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hHq y) (E05_shortDistance_pk_nonneg _ _ _)
      _ = c * q := by rw [← Finset.sum_mul, E05_shortDistance_pk_sum, one_mul]
  have hpair : ∀ x, ∑ y ∈ Y x, w x y * ∫ ω, e2 ω x y ∂P ≤ 2 * η1 / N ^ 2 := by
    intro x
    set p : Z4 → ℝ := fun z => (P {ω | Ev n b L hf ω 0 ∧ Ev n b L hf ω z}).toReal with hp
    have h1 : ∀ y, ∫ ω, e2 ω x y ∂P = p (y - x) := by
      intro y
      have : ∫ ω, e2 ω x y ∂P = (P {ω | Ev n b L hf ω x ∧ Ev n b L hf ω y}).toReal :=
        integral_indicator_one (he2m x y)
      rw [this, LatticeLaw_prob_pair hin hn0 b L x y]
    simp only [h1]
    have h2 := E05_shortDistance_pairs (N := N) (δ := δ) (δ1 := δ1) (M := M) (H1 := H1)
      (H2 := H2) (h := h) hM1' hδδ1.le (le_max_left _ _) (le_max_right _ _) p
      (fun _ => ENNReal.toReal_nonneg) x (Y x) Finset.subset_union_right
    refine le_trans h2 ?_
    rw [le_div_iff₀ (by positivity), add_mul, two_mul η1]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact hN7a Ω P hf Fl hin
    · rw [mul_comm]
      exact hN7b Ω P hf Fl hin
  have hterm : ∀ x, Integrable (fun ω => (Js.card : ℝ) * (c * ∑ y ∈ Y x, w x y * e2 ω x y)
      + (∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x)
      + (Js.card : ℝ) * (((h : ℝ) + 1) * c * near x * e ω x)) P ∧
      ∫ ω, ((Js.card : ℝ) * (c * ∑ y ∈ Y x, w x y * e2 ω x y)
        + (∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x)
        + (Js.card : ℝ) * (((h : ℝ) + 1) * c * near x * e ω x)) ∂P
      ≤ (Js.card : ℝ) * (c * (2 * η1 / N ^ 2)) + ((h : ℝ) + 1) ^ 2 * (c * q)
        + (Js.card : ℝ) * (((h : ℝ) + 1) * c * near x * q) := by
    intro x
    have i1 : Integrable (fun ω => ∑ y ∈ Y x, w x y * e2 ω x y) P :=
      integrable_finsetSum _ fun y _ => (he2i x y).const_mul _
    have i1' : Integrable (fun ω => (Js.card : ℝ) * (c * ∑ y ∈ Y x, w x y * e2 ω x y)) P :=
      (i1.const_mul _).const_mul _
    have i2 : Integrable (fun ω => ∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x) P :=
      integrable_finsetSum _ fun i _ => (hwi i x).const_mul _
    have i3 : Integrable (fun ω => (Js.card : ℝ) * (((h : ℝ) + 1) * c * near x * e ω x)) P :=
      ((hei x).const_mul _).const_mul _
    have i12 : Integrable (fun ω => (Js.card : ℝ) * (c * ∑ y ∈ Y x, w x y * e2 ω x y)
        + ∑ i ∈ Finset.range (h + 1), (i : ℝ) * walkPow i (H ω) x) P := i1'.add i2
    refine ⟨i12.add i3, ?_⟩
    rw [integral_add i12 i3, integral_add i1' i2]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun y _ => (he2i x y).const_mul _]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0.le) (Nat.cast_nonneg _)
      simp only [integral_const_mul]
      exact hpair x
    · rw [integral_finsetSum _ fun i _ => (hwi i x).const_mul _]
      refine le_trans (Finset.sum_le_card_nsmul _ _ (((h : ℝ) + 1) * (c * q)) fun i hi => ?_)
        (le_of_eq ?_)
      · rw [integral_const_mul]
        have hi' : (i : ℝ) ≤ (h : ℝ) + 1 := by
          exact_mod_cast (Finset.mem_range.1 hi).le
        refine le_trans (mul_le_mul_of_nonneg_left (hwq i x) (Nat.cast_nonneg _)) ?_
        exact mul_le_mul_of_nonneg_right hi' (mul_nonneg hc0.le hq0)
      · rw [Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    · rw [integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (hei' x)
        (mul_nonneg (mul_nonneg (by positivity) hc0.le) (hnear0 _))
  have hUi : Integrable U P :=
    (integrable_finsetSum _ fun x _ => (hterm x).1).const_mul _
  have hSi : Integrable S P := by
    refine hUi.mono' hSm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hS0 ω)]
    exact hSU ω
  refine ⟨hSi, le_trans (integral_mono hSi hUi hSU) ?_⟩
  -- the numbers
  have hsum : ∫ ω, U ω ∂P ≤ (N ^ 4)⁻¹ * ((XK.card : ℝ) *
        ((Js.card : ℝ) * (c * (2 * η1 / N ^ 2)) + ((h : ℝ) + 1) ^ 2 * (c * q))
      + (Js.card : ℝ) * (((h : ℝ) + 1) * c * q) * ∑ x ∈ XK, near x) := by
    simp only [hU]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => (hterm x).1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.sum_le_sum fun x _ => (hterm x).2) (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  refine le_trans hsum ?_
  have hXKc : (XK.card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 4 := by
    have h1 : XK.card ≤ (2 * m + 1) ^ 4 := by
      refine le_trans (Finset.card_filter_le _ _) (le_of_eq ?_)
      have h2 : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
        rw [Int.card_Icc]
        omega
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2]
    exact_mod_cast h1
  have hJc : (Js.card : ℝ) ≤ (T + 1) * N ^ 2 := by
    have h1 : Js.card ≤ ⌊T * N ^ 2⌋₊ + 1 := by
      rw [hJs, Nat.card_Icc]
      omega
    have h2 : (Js.card : ℝ) ≤ (⌊T * N ^ 2⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h3 := Nat.floor_le (show 0 ≤ T * N ^ 2 by positivity)
    have h4 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
    rw [add_mul, one_mul]
    exact le_trans h2 (add_le_add h3 h4)
  have hnearc : ∑ x ∈ XK, near x
      ≤ 4 * (2 * (h : ℝ) * ((((2 * m / M : ℕ)) : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 3) := by
    have h1 : ∑ x ∈ XK, near x = ((XK.filter (E05_shortDistance_near M h)).card : ℝ) := by
      simp only [hnear]
      rw [Finset.sum_boole]
    have h2 := E05_shortDistance_count hM1' m h XK
      (fun x hx k => hbox x ((hXKmem x).1 hx) k)
    rw [h1]
    exact_mod_cast h2
  have hM1M : (M1 : ℝ) ≤ M := by exact_mod_cast le_trans (le_max_left _ _) hM
  exact E05_shortDistance_numbers hN1 hR1 hT hc0 hC0 hε hW hη1 hq
    (Nat.floor_le (by positivity)) hM1' hNM (Nat.cast_nonneg _) hXKc (Nat.cast_nonneg _) hJc
    (Finset.sum_nonneg fun x _ => hnear0 x) hnearc (le_trans hM1 hM1M) hNε

end D4
