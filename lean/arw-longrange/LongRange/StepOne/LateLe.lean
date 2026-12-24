/-
The visits of the pending jumps: a jump pending at depth `m` contributes at most the sum of
`(2p)^(k-1) P^k(x, j)` over `k ≥ max 1 (D + 2 - m)`.
-/
import LongRange.StepOne.LateLeSum

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

namespace LateLeAux

variable {V : Type u} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p : ℝ) (j : V)
variable (h0 : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) (hp : 0 < p) (hp8 : p ≤ 1 / 8)

/-! ## The sum over the pending list -/

variable (D : ℕ)

noncomputable def total (q : List (V × ℕ)) : ℝ :=
  (q.map fun e => phi P p j (max 1 (D + 2 - e.2)) e.1).sum

lemma total_append (q₁ q₂ : List (V × ℕ)) :
    total P p j D (q₁ ++ q₂) = total P p j D q₁ + total P p j D q₂ := by
  simp [total]

/-! ## Where nothing is left to deliver -/

include h0 h1 hp hp8 in
lemma vis_le {lam : ℝ} (hN : Admissible (chain P p lam)) (η : Conf V) :
    visAt (chain P p lam) (fun _ => 1) j η ≤ bar P p j η := by
  set N := chain P p lam with hNdef
  set W : Finset V := Finset.univ.erase j with hW
  set f : Conf V → ℝ := fun ζ => if 0 < actives (ζ j) then 1 else 0 with hf
  have e1 : ostepAt N (fun _ => 1) W = ostep N W := rfl
  have e2 : onStableAt (fun _ => 1) W f = onStable W f := by
    funext ζ
    unfold onStableAt onStable
    exact if_congr (by simp [StableAt, StableOn]) rfl rfl
  have hv : visAt N (fun _ => 1) j η = stab N W f η := by
    unfold visAt stabAt stab
    rw [← hW, ← hf, e1, e2]
  have hf0 : ∀ ζ, onStable W f ζ ≤ bar P p j ζ := by
    intro ζ
    have h0' := bar_nonneg P p j h0 h1 hp ζ
    unfold onStable
    split_ifs
    · simp only [hf]
      split_ifs with ha
      · have : share P p j j (ζ j) = 1 := by simp [share, ha]
        rw [← this]
        refine Finset.single_le_sum (f := fun y => share P p j y (ζ y)) (fun y _ => ?_)
          (Finset.mem_univ j)
        unfold share
        split_ifs
        · norm_num
        · norm_num
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp.le (phi_nonneg P p j h0 h1 hp 1 y))
      · exact h0'
    · exact h0'
  have hstep : ∀ ζ, ostep N W (bar P p j) ζ ≤ bar P p j ζ := by
    intro ζ
    by_cases hs : StableOn W ζ
    · rw [ostep_of_stable hs]
    obtain ⟨c, hcW, hca, e⟩ := ostep_choice (N := N) hs
    rw [e]
    exact topple_bar P p j h0 h1 hp hp8 hN ζ c (Finset.ne_of_mem_erase hcW) hca
  have hiter : ∀ n ζ, (ostep N W)^[n] (bar P p j) ζ ≤ bar P p j ζ := by
    intro n
    induction n with
    | zero => exact fun ζ => le_rfl
    | succ n ih =>
      intro ζ
      rw [Function.iterate_succ_apply]
      exact (iterate_ostep_mono_on hN (m := mass ζ) (fun ξ _ => hstep ξ) n ζ le_rfl).trans (ih ζ)
  rw [hv]
  refine le_of_tendsto' (tendsto_stab (W := W) hN f η) fun n => ?_
  exact (iterate_ostep_mono_on hN (m := mass η) (fun ξ _ => hf0 ξ) n η le_rfl).trans (hiter n η)

include h0 h1 hp hp8 in
lemma landing_le {lam : ℝ} (hN : Admissible (chain P p lam)) (q : List (V × ℕ)) :
    ∀ η, landing P (visAt (chain P p lam) (fun _ => 1) j) q η
      ≤ bar P p j η + (q.map fun e => phi P p j 1 e.1).sum := by
  induction q with
  | nil =>
    intro η
    simpa [landing] using vis_le P p j h0 h1 hp hp8 hN η
  | cons e q ih =>
    intro η
    set S := (q.map fun e => phi P p j 1 e.1).sum with hS
    have h : ∑ y, P e.1 y * landing P (visAt (chain P p lam) (fun _ => 1) j) q (addParticle η y)
        ≤ ∑ y, P e.1 y * (bar P p j η + S + cost P p j y) := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (h0 _ _)
      have := bar_add P p j h0 h1 hp η y
      linarith [ih (addParticle η y)]
    have h' : ∑ y, P e.1 y * (bar P p j η + S + cost P p j y)
        = bar P p j η + S + ∑ y, P e.1 y * cost P p j y := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
    have := cost_le P p j h0 h1 hp hp8 e.1
    rw [landing, List.map_cons, List.sum_cons, ← hS]
    linarith

include h0 h1 hp hp8 in
lemma leaf {lam : ℝ} (hN : Admissible (chain P p lam)) (a : V → Bool) (q : List (V × ℕ))
    (hq : ∀ e ∈ q, D + 1 ≤ e.2) :
    gAt (chain P p lam) (fun _ => 1) P j a q ≤ total P p j D q := by
  have hb : bar P p j (ofPattern a) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    have : actives (ofPattern a y) = 0 := by
      unfold ofPattern
      split <;> rfl
    simp [share, this]
  have ht : total P p j D q = (q.map fun e => phi P p j 1 e.1).sum := by
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have := hq e he
    rw [show max 1 (D + 2 - e.2) = 1 by omega]
  have := landing_le P p j h0 h1 hp hp8 hN q (ofPattern a)
  rw [hb, zero_add, ← ht] at this
  exact this

include h0 h1 hp hp8 in
/-- A delivery does not raise the sum: the mean number of new jumps is at most `2p`. -/
lemma sum_pending (q₁ q₂ : List (V × ℕ)) (x : V) (m : ℕ) (hm : m ≤ D) :
    ∑ y, P x y * (total P p j D (q₁ ++ q₂) + 2 * p * phi P p j (D + 1 - m) y)
      = total P p j D (q₁ ++ (x, m) :: q₂) := by
  have h := phi_succ P p j h0 h1 hp hp8 (D + 1 - m) (by omega) x
  have hd : max 1 (D + 2 - m) = D + 1 - m + 1 := by omega
  have hc : total P p j D (q₁ ++ (x, m) :: q₂)
      = total P p j D (q₁ ++ q₂) + phi P p j (D + 1 - m + 1) x := by
    simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons, hd]
    ring
  rw [hc, h]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)

lemma binom_mean (n : ℕ) (hn : n ≤ 2) (S c : ℝ) :
    ∑ i ∈ Finset.range 3, ((n.choose i : ℕ) : ℝ) * p ^ i * (1 - p) ^ (n - i) * (S + i * c)
      = S + n * p * c := by
  interval_cases n <;> simp [Finset.sum_range_succ, Nat.choose] <;> ring

/-! ## The induction along the release -/

include h0 h1 hp hp8 in
lemma val_le {lam : ℝ} (hN : Admissible (chain P p lam)) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)), fuel D q ≤ n →
      val P s p D wAll (gAt (chain P p lam) (fun _ => 1) P j) n a q ≤ total P p j D q := by
  intro n
  induction n with
  | zero =>
    intro a q h
    refine leaf P p j h0 h1 hp hp8 D hN a q fun e he => ?_
    have h2 : 2 ^ (D + 1 - e.2) - 1 ≤ fuel D q :=
      List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
    by_contra hc
    have : 2 ^ 1 ≤ 2 ^ (D + 1 - e.2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  | succ n ih =>
    intro a q h
    rw [val]
    split
    · rename_i hf
      refine leaf P p j h0 h1 hp hp8 D hN a q fun e he => ?_
      have := List.find?_eq_none.1 hf e he
      simp only [decide_eq_true_eq] at this
      omega
    · rename_i x m hf
      obtain ⟨hm, l₁, l₂, rfl, hl⟩ := List.find?_eq_some_iff_append.1 hf
      simp only [decide_eq_true_eq] at hm
      have herase : (l₁ ++ (x, m) :: l₂).eraseP (fun e => decide (e.2 ≤ D)) = l₁ ++ l₂ := by
        rw [List.eraseP_append_right _ (fun b hb => by simpa using hl b hb),
          List.eraseP_cons_of_pos (by simpa using hm)]
      rw [herase, ← sum_pending P p j h0 h1 hp hp8 D l₁ l₂ x m hm]
      refine Finset.sum_le_sum fun y _ => ?_
      set T := total P p j D (l₁ ++ l₂) with hT
      set c := phi P p j (D + 1 - m) y with hc
      have hc0 : 0 ≤ c := phi_nonneg P p j h0 h1 hp _ y
      have hfuel : ∀ i < 3, fuel D (l₁ ++ l₂ ++ List.replicate i (y, m + 1)) ≤ n := by
        intro i hi
        have h2 : 2 ^ (D + 1 - m) = 2 * 2 ^ (D - m) := by
          rw [show D + 1 - m = D - m + 1 by omega, pow_succ']
        have h3 : 1 ≤ 2 ^ (D - m) := Nat.one_le_two_pow
        have h4 : i * (2 ^ (D - m) - 1) ≤ 2 * (2 ^ (D - m) - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [fuel, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          List.map_replicate, List.sum_replicate, smul_eq_mul,
          show D + 1 - (m + 1) = D - m by omega] at h ⊢
        omega
      have hval : ∀ (a' : V → Bool), ∀ i < 3,
          val P s p D wAll (gAt (chain P p lam) (fun _ => 1) P j) n a'
            (l₁ ++ l₂ ++ List.replicate i (y, m + 1)) ≤ T + i * c := by
        intro a' i hi
        refine (ih a' _ (hfuel i hi)).trans_eq ?_
        rw [total_append, ← hT]
        simp only [total, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
          show max 1 (D + 2 - (m + 1)) = D + 1 - m by omega, ← hc]
      have hb : ∀ b : Bool, ∑ i ∈ Finset.range 3,
          P x y * (if b then s else 1 - s) * wAll y b *
            (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
            (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
            val P s p D wAll (gAt (chain P p lam) (fun _ => 1) P j) n (Function.update a y b)
              (l₁ ++ l₂ ++ List.replicate i (y, m + 1))
          ≤ P x y * (if b then s else 1 - s) *
            (T + ((1 + (a y).toNat - b.toNat : ℕ) : ℝ) * p * c) := by
        intro b
        have hn : 1 + (a y).toNat - b.toNat ≤ 2 := by
          have := Bool.toNat_le (a y)
          omega
        have hσ : 0 ≤ P x y * (if b then s else 1 - s) :=
          mul_nonneg (h0 x y) (by split <;> linarith)
        rw [← binom_mean p _ hn T c, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hC : 0 ≤ (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
            (1 - p) ^ (1 + (a y).toNat - b.toNat - i) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _))
            (pow_nonneg (by linarith) _)
        refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left
          (hval (Function.update a y b) i (Finset.mem_range.1 hi)) (mul_nonneg hσ hC)).trans_eq ?_)
        · simp only [wAll]
          ring
        · ring
      refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
      rw [Fintype.sum_bool]
      have hP := h0 x y
      have hpc : 0 ≤ p * c := mul_nonneg hp.le hc0
      have key : s * (T + ((1 + (a y).toNat - true.toNat : ℕ) : ℝ) * p * c)
          + (1 - s) * (T + ((1 + (a y).toNat - false.toNat : ℕ) : ℝ) * p * c)
          ≤ T + 2 * p * c := by
        cases a y <;> simp <;> nlinarith [mul_nonneg hs0 hpc, mul_nonneg (sub_nonneg.2 hs1) hpc]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left key hP)
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring

end LateLeAux

open LateLeAux in
theorem LateLe_holds : LateLe.{u} := by
  intro V _ _ P p lam D j h0 h1 hp hp8 hlam hN n a q hfuel _
  have hs : 0 < 1 + lam := by linarith
  exact LateLeAux.val_le P p j h0 h1 hp hp8 D hN _ (div_nonneg hlam.le hs.le)
    ((div_le_one hs).2 (by linarith)) n a q hfuel

end ArwLongrange.StepOne

#print axioms ArwLongrange.StepOne.LateLe_holds
