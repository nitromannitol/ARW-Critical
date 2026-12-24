import StoredChips.Network
import StoredChips.PopComparison

/-
Taken from `lean/arw-stacks/ArwStacks/Heredity.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Minimality passes to a subset of the sites.
-/

open MeasureTheory

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
theorem Heredity_holds {net : Net V A} : Heredity Ht net := by
  intro S ω hω w hw
  set w' : V → ℕ := fun i => if h : i ∈ S then w ⟨i, h⟩ else 0 with hw'
  have hres : ∀ i : S, w' i.1 = w i := fun i => by simp [hw', i.2]
  have hne : w' ≠ 0 := fun h0 => hw (funext fun i => by rw [← hres, h0]; rfl)
  obtain ⟨j, hj⟩ := hω w' hne
  set d : V → ℤ := dep ω.2 (fun i => -(w' i : ℤ)) - dep ω.2 0 with hd
  have hd0 : ∀ i ∉ S, d i = 0 := fun i hi => by
    have : w' i = 0 := by simp [hw', hi]
    simp [hd, dep, bit, this]
  have hdle : ∀ i, d i ≤ 0 := fun i =>
    sub_nonpos.2 (dep_mono ω.2 (show (fun i => -(w' i : ℤ)) ≤ 0 from fun i => by simp) i)
  have hjS : j ∈ S := by
    by_contra hjS
    have h0 : w' j = 0 := by simp [hw', hjS]
    have : net.arr ω.1 d j ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      unfold count
      rw [Finset.Ioc_eq_empty (not_lt.2 (hdle i)), Finset.sum_empty, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun k _ => by split <;> norm_num
    rw [h0] at hj
    simp only [Nat.cast_zero] at hj
    omega
  refine ⟨⟨j, hjS⟩, ?_⟩
  have harr : (net.restrict S).arr (restrictEnv S ω).1
      (dep (restrictEnv S ω).2 (fun i => -(w i : ℤ)) - dep (restrictEnv S ω).2 0) ⟨j, hjS⟩
      = net.arr ω.1 d j := by
    have hdS : (dep (restrictEnv S ω).2 (fun i => -(w i : ℤ)) - dep (restrictEnv S ω).2 0)
        = fun i : S => d i.1 := by
      funext i
      simp [hd, dep, bit, restrictEnv, hres]
    rw [hdS]
    unfold Net.arr
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hd0 i hi]; simp [count],
      ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : {a | (net.restrict S).head i a = some ⟨j, hjS⟩} = {a | net.head i.1 a = some j} := by
      ext a
      simp only [Set.mem_ofPred_eq, Net.restrict]
      constructor
      · intro h
        obtain ⟨k, hk, h'⟩ := Option.bind_eq_some_iff.1 h
        split at h'
        · rw [hk]
          exact congrArg some (Subtype.ext_iff.1 (Option.some_inj.1 h'))
        · exact absurd h' (by simp)
      · intro h
        exact Option.bind_eq_some_iff.2 ⟨j, h, dite_eq_left hjS⟩
    rw [hset]
    rfl
  rw [harr, ← hres]
  exact hj

end HeightStacks
