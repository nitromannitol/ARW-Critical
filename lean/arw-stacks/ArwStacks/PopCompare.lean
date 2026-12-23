/-
Backward cycle popping: the comparison of the least supersolutions before and after popping.

With `κ` the numbers of popped letters: each pop gives every popped site one arrow in and one out, so the popped
letters carry the flux `-κ`. Hence `x ↦ x + κ` maps the supersolutions of an environment to those of the
environment shifted by `-κ` at every index, and that environment agrees with the popped one at the indices `≤ 0`.
-/
import ArwStacks.Statements

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace ArwStacks

universe u v

namespace Compare

variable {α : Type*}

lemma count_zero (s : ℤ → α) (S : Set α) : count s S 0 = 0 := by
  simp [count]

lemma count_succ (s : ℤ → α) (S : Set α) (ℓ : ℤ) :
    count s S (ℓ + 1) = count s S ℓ + if s (ℓ + 1) ∈ S then 1 else 0 := by
  unfold count
  rcases le_or_gt 0 ℓ with h | h
  · rw [Finset.Ioc_eq_empty (not_lt.2 h), Finset.Ioc_eq_empty (not_lt.2 (show (0 : ℤ) ≤ ℓ + 1 by omega)),
      ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp)]
    simp [add_comm]
  · rw [Finset.Ioc_eq_empty (not_lt.2 (show ℓ + 1 ≤ 0 by omega)),
      Finset.Ioc_eq_empty (not_lt.2 h.le),
      ← Finset.insert_Ioc_add_one_left_eq_Ioc h, Finset.sum_insert (by simp)]
    simp

/-- Shifting the letters by `c`. -/
lemma count_shift (s : ℤ → α) (S : Set α) (c y : ℤ) :
    count (fun l => s (l - c)) S y = count s S (y - c) - count s S (-c) := by
  induction y using Int.induction_on with
  | zero => simp [count_zero]
  | succ n ih =>
    rw [count_succ, ih, show (n : ℤ) + 1 - c = (n - c) + 1 by ring, count_succ]
    ring
  | pred n ih =>
    have h1 := count_succ (fun l => s (l - c)) S (-(n : ℤ) - 1)
    have h2 := count_succ s S (-(n : ℤ) - 1 - c)
    rw [show -(n : ℤ) - 1 + 1 = -n by ring] at h1
    rw [show -(n : ℤ) - 1 - c + 1 = -n - c by ring] at h2
    linarith

/-- Only the letters at indices `≤ 0` matter for a count up to `y ≤ 0`. -/
lemma count_congr {s s' : ℤ → α} (h : ∀ l ≤ 0, s l = s' l) (S : Set α) {y : ℤ} (hy : y ≤ 0) :
    count s S y = count s' S y := by
  unfold count
  rw [Finset.Ioc_eq_empty (not_lt.2 hy), Finset.sum_empty, Finset.sum_empty]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_Ioc.1 hk).2]

lemma count_neg_bounds (s : ℤ → α) (S : Set α) (n : ℕ) : -(n : ℤ) ≤ count s S (-n) ∧ count s S (-n) ≤ 0 := by
  induction n with
  | zero => simp [count_zero]
  | succ n ih =>
    have h := count_succ s S (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at h
    obtain ⟨h1, h2⟩ := ih
    split_ifs at h <;> push_cast at h ⊢ <;> omega

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- The popped letters of a legal run `0 → k` carry the flux `-k`. -/
lemma arr_neg (e : Dirs A) (k : V → ℕ) (h : Relation.ReflTransGen (net.PopStep e) 0 k) (j : V) :
    net.arr e (fun i => -(k i : ℤ)) j = -(k j : ℤ) := by
  induction h with
  | refl => simp [Net.arr, count_zero]
  | @tail k l _ hstep ih =>
    obtain ⟨C, -, ⟨σ, hσ⟩, rfl⟩ := hstep
    have hterm : ∀ i, count (e i) {a | net.head i a = some j} (-(((if i ∈ C then k i + 1 else k i) : ℕ) : ℤ))
        = count (e i) {a | net.head i a = some j} (-(k i : ℤ))
          - if i ∈ C then (if net.head i (e i (-(k i : ℤ))) = some j then 1 else 0) else 0 := by
      intro i
      by_cases hi : i ∈ C
      · rw [ite_eq_left hi, ite_eq_left hi]
        have h := count_succ (e i) {a | net.head i a = some j} (-((k i + 1 : ℕ) : ℤ))
        rw [show -((k i + 1 : ℕ) : ℤ) + 1 = -(k i : ℤ) by push_cast; ring] at h
        simp only [Set.mem_ofPred_eq] at h
        rw [h]; ring
      · rw [ite_eq_right hi, ite_eq_right hi, sub_zero]
    have hin : (∑ i, if i ∈ C then (if net.head i (e i (-(k i : ℤ))) = some j then (1 : ℤ) else 0) else 0)
        = if j ∈ C then 1 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort C]
      simp only [hσ, Option.some.injEq]
      rw [Equiv.sum_comp σ (fun x : C => if (x : V) = j then (1 : ℤ) else 0),
        Finset.sum_coe_sort C (fun x => if x = j then (1 : ℤ) else 0), Finset.sum_ite_eq']
    unfold Net.arr at ih ⊢
    simp only [hterm]
    rw [Finset.sum_sub_distrib, ih, hin]
    split_ifs <;> push_cast <;> ring

omit [Fintype V] [DecidableEq V] in
lemma dep_mono (b : Bits V) {z w : V → ℤ} (h : z ≤ w) : dep b z ≤ dep b w := by
  intro i
  rcases (h i).lt_or_eq with hlt | heq
  · have h1 : z i + 1 ≤ w i := Int.add_one_le_of_lt hlt
    simp only [dep, bit, Pi.sub_apply]
    split_ifs <;> omega
  · simp only [dep, bit, Pi.sub_apply, heq, le_refl]

end Compare

open Compare

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

theorem PopCompare_holds : PopCompare net := by
  intro ω t z z' hk hz hz'
  dsimp only
  set κ : V → ℤ := fun i => (net.kappa ω.1 i : ℤ) with hκ
  have hpops : net.PopsTo ω.1 (net.kappa ω.1) := by
    unfold Net.kappa
    rw [dite_eq_left hk]
    exact hk.choose_spec
  have hflux : ∀ j, net.arr ω.1 (-κ) j = -κ j := fun j => arr_neg net ω.1 _ hpops.1 j
  -- the environment shifted by `-κ` at every index
  set eh : Dirs A := fun i l => ω.1 i (l - κ i) with heh
  set bh : Bits V := fun i l => ω.2 i (l - κ i) with hbh
  have hb : (net.popped ω).2 = bh := rfl
  have he : ∀ i, ∀ l ≤ 0, (net.popped ω).1 i l = eh i l := by
    intro i l hl
    simp only [Net.popped, ite_eq_left hl, heh, hκ]
  have harr : ∀ y : V → ℤ, ∀ j, net.arr eh y j = net.arr ω.1 (y - κ) j + κ j := by
    intro y j
    have h := hflux j
    unfold Net.arr at h ⊢
    simp only [heh, count_shift, Pi.sub_apply]
    rw [Finset.sum_sub_distrib]
    simp only [Pi.neg_apply] at h
    rw [h]; ring
  have hdep : ∀ x : V → ℤ, dep bh x = dep ω.2 (x - κ) + κ := by
    intro x
    funext i
    simp only [dep, bit, hbh, Pi.sub_apply, Pi.add_apply]
    ring
  have hsuper : ∀ x, net.Super (eh, bh) t x ↔ net.Super ω t (x - κ) := by
    intro x
    refine forall_congr' fun j => ?_
    show t j + net.arr eh (dep bh x) j ≤ x j ↔ t j + net.arr ω.1 (dep ω.2 (x - κ)) j ≤ x j - κ j
    rw [harr, hdep, add_sub_cancel_right]
    omega
  have hagree : ∀ x : V → ℤ, dep bh x ≤ 0 → (net.Super (net.popped ω) t x ↔ net.Super (eh, bh) t x) := by
    intro x hx
    refine forall_congr' fun j => ?_
    have : net.arr (net.popped ω).1 (dep bh x) j = net.arr eh (dep bh x) j :=
      Finset.sum_congr rfl fun i _ => count_congr (he i) _ (hx i)
    show t j + net.arr (net.popped ω).1 (dep bh x) j ≤ x j ↔ t j + net.arr eh (dep bh x) j ≤ x j
    rw [this]
  -- the least supersolution of the shifted environment
  have hzh : IsLeast {x | net.Super (eh, bh) t x} (z + κ) := by
    refine ⟨?_, fun x hx => ?_⟩
    · show net.Super (eh, bh) t (z + κ)
      rw [hsuper, add_sub_cancel_right]
      exact hz.1
    · exact le_sub_iff_add_le.1 (hz.2 ((hsuper x).1 hx))
  have hyh : dep bh (z + κ) = dep ω.2 z + κ := by rw [hdep, add_sub_cancel_right]
  rw [hb]
  refine ⟨fun hy' => ?_, fun hy => ?_⟩
  · have h1 : z + κ ≤ z' := hzh.2 ((hagree z' hy').1 hz'.1)
    have h2 : dep bh (z + κ) ≤ 0 := (dep_mono bh h1).trans hy'
    have h3 : z' ≤ z + κ := hz'.2 ((hagree _ h2).2 hzh.1)
    have hzz : z' = z + κ := le_antisymm h3 h1
    have hyy : dep bh z' = dep ω.2 z + κ := by rw [hzz, hyh]
    refine ⟨by rw [hyy, add_sub_cancel_right], fun i => ?_, fun i S => ?_⟩
    · simp only [hbh, hzz, Pi.add_apply, add_sub_cancel_right]
    · have hi : dep bh z' i ≤ 0 := hy' i
      have hc : count ((net.popped ω).1 i) S (dep bh z' i)
          = count (ω.1 i) S (dep ω.2 z i) - count (ω.1 i) S (-κ i) := by
        rw [count_congr (he i) S hi]
        simp only [heh, count_shift, hyy, Pi.add_apply, add_sub_cancel_right]
      have hbd := count_neg_bounds (ω.1 i) S (net.kappa ω.1 i)
      rw [hc, sub_sub_cancel, abs_le]
      simp only [hκ]
      omega
  · have h2 : dep bh (z + κ) ≤ 0 := by rw [hyh]; exact hy
    have h3 : z' ≤ z + κ := hz'.2 ((hagree _ h2).2 hzh.1)
    exact (dep_mono bh h3).trans_eq hyh

end ArwStacks
