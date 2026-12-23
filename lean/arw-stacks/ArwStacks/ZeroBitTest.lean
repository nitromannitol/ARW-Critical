/-
Without bits, a solution is the least one exactly when the letters at its final indices have no cycle.
-/
import ArwStacks.LeastSolves
import ArwStacks.PopStops

open scoped Classical

namespace ArwStacks

universe u v

namespace ZeroBit

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

lemma count_sub {α : Type*} (s : ℤ → α) (S : Set α) {a b : ℤ} (h : a ≤ b) :
    count s S b = count s S a + ∑ m ∈ Finset.Ioc a b, if s m ∈ S then 1 else 0 := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [Compare.count_succ, ih, ← Finset.insert_Ioc_right_eq_Ioc_add_one hn,
      Finset.sum_insert (by simp)]
    ring

omit [Fintype V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- At most one site of `C` is the head of a letter. -/
lemma sum_head (C : Finset V) (i : V) (a : A i) :
    ∑ j ∈ C, (if net.head i a = some j then (1 : ℤ) else 0)
      = if ∃ j ∈ C, net.head i a = some j then 1 else 0 := by
  by_cases h : ∃ j ∈ C, net.head i a = some j
  · obtain ⟨j, hj, he⟩ := h
    rw [ite_eq_left ⟨j, hj, he⟩, Finset.sum_eq_single_of_mem j hj, ite_eq_left he]
    intro k _ hk
    rw [ite_eq_right]
    rw [he, Option.some_inj]
    exact fun e => hk e.symm
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun j hj => ite_eq_right fun e => h ⟨j, hj, e⟩

end ZeroBit

open ZeroBit

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

theorem ZeroBitTest_holds : ZeroBitTest net := by
  intro e s q hq
  constructor
  · intro hl
    by_contra hac
    set e' : Dirs A := fun i m => e i (q i + m) with he'
    have h0 : ¬ net.Acyclic fun i => e' i (-(((0 : V → ℕ) i : ℕ) : ℤ)) := by
      simpa [he'] using hac
    obtain ⟨l, ⟨C, hCne, ⟨σ, hσ⟩, -⟩, -⟩ := Stops.exists_step net e' 0 h0
    have hσ' : ∀ i : C, net.head i.1 (e i.1 (q i.1)) = some (σ i).1 := by
      intro i
      simpa [he'] using hσ i
    set q' : V → ℤ := fun i => q i - if i ∈ C then 1 else 0 with hq'
    have hterm : ∀ i j, count (e i) {a | net.head i a = some j} (q' i)
        = count (e i) {a | net.head i a = some j} (q i)
          - if i ∈ C then (if net.head i (e i (q i)) = some j then 1 else 0) else 0 := by
      intro i j
      by_cases hi : i ∈ C
      · have h := Compare.count_succ (e i) {a | net.head i a = some j} (q i - 1)
        rw [sub_add_cancel] at h
        simp only [Set.mem_ofPred_eq] at h
        simp only [hq', ite_eq_left hi]
        rw [h]
        ring
      · simp only [hq', ite_eq_right hi, sub_zero]
    have harr : ∀ j, net.arr e q' j = net.arr e q j - if j ∈ C then 1 else 0 := by
      intro j
      have hin : (∑ i, if i ∈ C then (if net.head i (e i (q i)) = some j then (1 : ℤ) else 0) else 0)
          = if j ∈ C then 1 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort C]
        simp only [hσ', Option.some.injEq]
        rw [Equiv.sum_comp σ (fun x : C => if (x : V) = j then (1 : ℤ) else 0),
          Finset.sum_coe_sort C (fun x => if x = j then (1 : ℤ) else 0), Finset.sum_ite_eq']
      unfold Net.arr
      simp only [hterm]
      rw [Finset.sum_sub_distrib, hin]
    have hmem : net.Super0 e s q' := by
      intro j
      rw [harr]
      have := hq j
      simp only [hq']
      omega
    obtain ⟨i, hi⟩ := hCne
    have := hl.2 hmem i
    simp only [hq', ite_eq_left hi] at this
    omega
  · intro hac
    refine ⟨fun j => (hq j).ge, fun p hp => ?_⟩
    set w : V → ℤ := q ⊓ p with hw
    have hwq : ∀ i, w i ≤ q i := fun i => min_le_left _ _
    have hwmem : ∀ j, s j + net.arr e w j ≤ w j := fun j => le_min
      ((add_le_add le_rfl (Least.arr_mono net e (inf_le_left : w ≤ q) j)).trans (hq j).ge)
      ((add_le_add le_rfl (Least.arr_mono net e (inf_le_right : w ≤ p) j)).trans (hp j))
    set n : V → V → ℤ := fun i j =>
      ∑ m ∈ Finset.Ioc (w i) (q i), if net.head i (e i m) = some j then 1 else 0 with hn
    have hn0 : ∀ i j, 0 ≤ n i j := fun i j =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> omega
    have harr : ∀ j, net.arr e q j = net.arr e w j + ∑ i, n i j := by
      intro j
      unfold Net.arr
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [count_sub (e i) _ (hwq i)]
      simp only [hn, Set.mem_ofPred_eq]
      convert rfl
    have hk : ∀ j, q j - w j ≤ ∑ i, n i j := by
      intro j
      have h1 := hwmem j
      have h2 := hq j
      have h3 := harr j
      omega
    set C : Finset V := Finset.univ.filter fun i => w i < q i with hC
    have hCne : ¬ C.Nonempty := by
      intro hne
      obtain ⟨i0, hi0, hout⟩ := hac C hne
      have hsum : ∀ i, ∑ j ∈ C, n i j = ∑ m ∈ Finset.Ioc (w i) (q i),
          if ∃ j ∈ C, net.head i (e i m) = some j then (1 : ℤ) else 0 := by
        intro i
        simp only [hn]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => sum_head net C i _
      have hcard : ∀ i, ∑ _m ∈ Finset.Ioc (w i) (q i), (1 : ℤ) = q i - w i := by
        intro i
        have := hwq i
        simp only [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
        omega
      have hle : ∀ i, ∑ j ∈ C, n i j ≤ q i - w i := by
        intro i
        rw [hsum, ← hcard]
        exact Finset.sum_le_sum fun m _ => by split_ifs <;> omega
      have hlt : ∑ j ∈ C, n i0 j < q i0 - w i0 := by
        have h1 : w i0 < q i0 := (Finset.mem_filter.1 hi0).2
        rw [hsum, ← hcard]
        refine Finset.sum_lt_sum (fun m _ => by split_ifs <;> omega)
          ⟨q i0, Finset.mem_Ioc.2 ⟨h1, le_rfl⟩, ?_⟩
        rw [ite_eq_right]
        · omega
        · rintro ⟨j, hj, he⟩
          exact hout j hj he
      have hout0 : ∀ i ∉ C, ∀ j, n i j = 0 := by
        intro i hi j
        have h1 : q i ≤ w i := not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        simp only [hn, Finset.Ioc_eq_empty (not_lt.2 h1), Finset.sum_empty]
      have h1 : ∑ j ∈ C, (q j - w j) ≤ ∑ i ∈ C, ∑ j ∈ C, n i j := by
        refine (Finset.sum_le_sum fun j _ => hk j).trans_eq ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_subset (Finset.subset_univ C) fun i _ hi => ?_).symm
        exact Finset.sum_eq_zero fun j _ => hout0 i hi j
      have h2 : ∑ i ∈ C, ∑ j ∈ C, n i j < ∑ i ∈ C, (q i - w i) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, hi0, hlt⟩
      omega
    intro i
    have h1 : q i ≤ w i := not_lt.1 fun h =>
      hCne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    exact h1.trans (min_le_right _ _)

end ArwStacks
