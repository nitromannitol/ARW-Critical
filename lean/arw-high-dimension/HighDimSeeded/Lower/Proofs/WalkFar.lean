/-
The piece `WalkFarStmt`: a walk of bounded length ends at a given site at distance two or more with
probability `O(τ^2)`. Two of its steps must lie on two axes which the two sites prescribe.
-/
import HighDimSeeded.Lower.Cuts.Kern
import HighDimSeeded.Lower.Proofs.Shared.WalkPow

set_option autoImplicit false

open ArwMonotonicity

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace WalkFar

variable {d n : ℕ}

/-- A walk which changes a coordinate has a step on its axis. -/
private lemma foldl_stay (i : Fin d) : ∀ (l : List (Fin d × Bool)) (w : Torus d n),
    (∀ e ∈ l, e.1 ≠ i) → l.foldl tstep w i = w i := by
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro w h
    rw [List.foldl_cons, ih _ fun a ha => h a (List.mem_cons_of_mem _ ha)]
    exact Function.update_of_ne (h e List.mem_cons_self).symm _ _

private lemma exists_step {m : ℕ} (g : Fin m → Fin d × Bool) (w : Torus d n) (i : Fin d)
    (h : (List.ofFn g).foldl tstep w i ≠ w i) : ∃ k, (g k).1 = i := by
  by_contra hc
  push Not at hc
  refine h (foldl_stay i _ w fun e he => ?_)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
  exact hc k

/-- A walk with a single step on an axis moves that coordinate by one step. -/
private lemma foldl_once (i : Fin d) : ∀ {m : ℕ} (g : Fin m → Fin d × Bool) (w : Torus d n)
    (k : Fin m), (g k).1 = i → (∀ l, (g l).1 = i → l = k) →
    (List.ofFn g).foldl tstep w i = w i + if (g k).2 then 1 else -1 := by
  intro m
  induction m with
  | zero => exact fun _ _ k => k.elim0
  | succ m ih =>
    intro g w k hk huniq
    rw [List.ofFn_succ, List.foldl_cons]
    induction k using Fin.cases with
    | zero =>
      rw [foldl_stay i]
      · subst hk
        exact Function.update_self _ _ _
      · intro e he
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 he
        exact fun h => Fin.succ_ne_zero l (huniq _ h)
    | succ k =>
      have h0 : (g 0).1 ≠ i := fun h => (Fin.succ_ne_zero k).symm (huniq 0 h)
      rw [ih (fun l => g l.succ) _ k hk fun l hl => Fin.succ_injective _ (huniq _ hl)]
      congr 1
      exact Function.update_of_ne h0.symm _ _

private lemma natAbs_unit (b : Bool) :
    ((if b then 1 else -1 : ZMod (2 * n + 2)).valMinAbs).natAbs ≤ 1 := by
  have h1 : ((1 : ZMod (2 * n + 2)).valMinAbs).natAbs ≤ 1 := by
    have h : (1 : ZMod (2 * n + 2)).valMinAbs = 1 :=
      (ZMod.valMinAbs_spec _ _).2 ⟨Int.cast_one.symm, by
        rw [Set.mem_Ioc]
        push_cast
        omega⟩
    rw [h]
    rfl
  cases b
  · rw [ite_eq_right (by simp), ZMod.natAbs_valMinAbs_neg]
    exact h1
  · simpa using h1

/-- Two steps of a walk from `w` to a far site lie on two prescribed axes. -/
private lemma two_axes {m : ℕ} (v w : Torus d n) (hvw : 2 ≤ tdist v w) :
    ∃ i j : Fin d, ∀ g : Fin m → Fin d × Bool, (List.ofFn g).foldl tstep w = v →
      ∃ k l, k ≠ l ∧ (g k).1 = i ∧ (g l).1 = j := by
  have moved : ∀ i : Fin d, ((v i - w i).valMinAbs).natAbs ≠ 0 →
      ∀ g : Fin m → Fin d × Bool, (List.ofFn g).foldl tstep w = v → ∃ k, (g k).1 = i := by
    intro i hi g hg
    refine exists_step g w i fun h => hi ?_
    rw [hg] at h
    simp [h]
  by_cases h2 : ∃ i, 2 ≤ ((v i - w i).valMinAbs).natAbs
  · obtain ⟨i, hi⟩ := h2
    refine ⟨i, i, fun g hg => ?_⟩
    obtain ⟨k, hk⟩ := moved i (by omega) g hg
    by_cases hu : ∀ l, (g l).1 = i → l = k
    · have h := foldl_once i g w k hk hu
      rw [hg] at h
      rw [h, add_sub_cancel_left] at hi
      exact absurd (natAbs_unit (n := n) (g k).2) (by omega)
    · push Not at hu
      obtain ⟨l, hl, hne⟩ := hu
      exact ⟨k, l, hne.symm, hk, hl⟩
  · push Not at h2
    obtain ⟨i, hi⟩ : ∃ i, ((v i - w i).valMinAbs).natAbs ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [tdist, Finset.sum_eq_zero fun i _ => hc i] at hvw
      omega
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ ((v j - w j).valMinAbs).natAbs ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [tdist, Finset.sum_eq_single i (fun j _ hj => hc j hj) (by simp)] at hvw
      exact absurd (h2 i) (by omega)
    refine ⟨i, j, fun g hg => ?_⟩
    obtain ⟨k, hk⟩ := moved i hi g hg
    obtain ⟨l, hl⟩ := moved j hj g hg
    refine ⟨k, l, fun h => hji ?_, hk, hl⟩
    rw [← hl, ← h, hk]

private lemma card_axis (i : Fin d) :
    (Finset.univ.filter fun e : Fin d × Bool => e.1 = i).card = 2 := by
  have : (Finset.univ.filter fun e : Fin d × Bool => e.1 = i) = {(i, true), (i, false)} := by
    ext ⟨a, c⟩
    cases c <;> simp
  rw [this, Finset.card_pair (by simp)]

/-- The words with prescribed axes at two positions. -/
private lemma card_two {m : ℕ} (i j : Fin d) (k l : Fin m) (hkl : k ≠ l) :
    (Finset.univ.filter fun g : Fin m → Fin d × Bool => (g k).1 = i ∧ (g l).1 = j).card
      * d ^ 2 = (2 * d) ^ m := by
  set f : Fin m → Finset (Fin d × Bool) := fun t =>
    if t = k then Finset.univ.filter fun e => e.1 = i
    else if t = l then Finset.univ.filter fun e => e.1 = j else Finset.univ with hf
  have hset : (Finset.univ.filter fun g : Fin m → Fin d × Bool => (g k).1 = i ∧ (g l).1 = j)
      = Fintype.piFinset f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ t
      rw [hf]
      dsimp only
      split_ifs with a b
      · simp [a, h1]
      · simp [b, h2]
      · simp
    · intro h
      have h1 := h k
      have h2 := h l
      simp only [hf, ite_true, ite_eq_right hkl.symm] at h1 h2
      simpa using And.intro h1 h2
  have hl : l ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hkl.symm, Finset.mem_univ _⟩
  have hrest : ∏ t ∈ (Finset.univ.erase k).erase l, (f t).card = (2 * d) ^ (m - 2) := by
    rw [Finset.prod_congr rfl (g := fun _ => 2 * d) fun t ht => ?_, Finset.prod_const,
      Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
    rw [Finset.mem_erase, Finset.mem_erase] at ht
    simp [hf, ht.1, ht.2.1, mul_comm]
  have hm : 2 ≤ m := by
    have := Finset.card_le_univ {k, l}
    rwa [Finset.card_pair hkl, Fintype.card_fin] at this
  rw [hset, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ hl, hrest]
  have hk2 : (f k).card = 2 := by simp [hf, card_axis]
  have hl2 : (f l).card = 2 := by simp [hf, hkl.symm, card_axis]
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  rw [hk2, hl2, Nat.add_sub_cancel, pow_add]
  ring

/-- At most a fraction `m^2 / d^2` of the words lead from `w` to a far site. -/
private lemma card_far {m : ℕ} (v w : Torus d n) (hvw : 2 ≤ tdist v w) :
    (Finset.univ.filter fun g : Fin m → Fin d × Bool => (List.ofFn g).foldl tstep w = v).card
      * d ^ 2 ≤ m ^ 2 * (2 * d) ^ m := by
  obtain ⟨i, j, h⟩ := two_axes (m := m) v w hvw
  set P : Finset (Fin m × Fin m) := Finset.univ.offDiag with hP
  have sub : (Finset.univ.filter fun g : Fin m → Fin d × Bool =>
        (List.ofFn g).foldl tstep w = v)
      ⊆ P.biUnion fun q =>
          Finset.univ.filter fun g : Fin m → Fin d × Bool => (g q.1).1 = i ∧ (g q.2).1 = j := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨k, l, hkl, hk, hl⟩ := h g hg.2
    rw [Finset.mem_biUnion]
    exact ⟨(k, l), by simp [hP, hkl], by simp [hk, hl]⟩
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun _ => (2 * d) ^ m) fun q hq => ?_,
    Finset.sum_const, smul_eq_mul]
  · refine Nat.mul_le_mul_right _ ?_
    rw [hP, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
    exact Nat.sub_le _ _
  · rw [hP, Finset.mem_offDiag] at hq
    exact card_two i j q.1 q.2 hq.2.2

end WalkFar

open WalkFar in
theorem WalkFar_holds : WalkFarStmt := by
  intro L
  refine ⟨4 * (L : ℝ) ^ 2, by positivity, fun d n hd v w hvw m hm => ?_⟩
  rw [Finset.mem_Icc] at hm
  rw [walk_pow, Finset.sum_boole]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := card_far (m := m) v w hvw
  have hR : ((Finset.univ.filter fun g : Fin m → Fin d × Bool =>
      (List.ofFn g).foldl tstep w = v).card : ℝ) * (d : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (2 * d) ^ m := by
    exact_mod_cast h
  have hmL : (m : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm.2) 2
  have hD : (0 : ℝ) < (2 * d) ^ m := by positivity
  have htau : 4 * (L : ℝ) ^ 2 * tauOf d ^ 2 = (L : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    unfold tauOf
    field_simp
    ring
  rw [htau, one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hD (by positivity)]
  exact hR.trans (mul_le_mul_of_nonneg_right hmL hD.le)

end ArwHighDim.Seeded.Lower.LowerCut
