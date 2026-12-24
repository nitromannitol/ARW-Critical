/-
The violations of size at most `ℓ`: a configuration of stacks admits a nonzero vector `w` of total
size at most `ℓ` which can be taken back exactly when it lies in one of the strongly connected
elementary events. A vector which can be taken back of least size, with `w j` of its arrows chosen
into every site `j`, gives such an event: a part of the chosen digraph which no arrow enters from
outside can be taken back alone, so by minimality the chosen digraph is strongly connected.
-/
import HighDim.Pieces
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {V : Type}

private lemma rr_zero (b : Bits V) (i : V) : rr b i 0 = 0 := by
  simp [rr]

private lemma rr_nonneg (b : Bits V) (i : V) (m : ℕ) : 0 ≤ rr b i m := by
  cases m with
  | zero => simp [rr]
  | succ m => unfold rr; split_ifs <;> omega

private lemma rr_le (b : Bits V) (i : V) (m : ℕ) : rr b i m ≤ m + 1 := by
  unfold rr; split_ifs <;> omega

private lemma le_of_sum_le [Fintype V] {w : V → ℕ} {ℓ : ℕ} (h : ∑ i, w i ≤ ℓ) (i : V) :
    w i ≤ ℓ :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)).trans h

variable [Fintype V] [DecidableEq V]

/-- Below the origin, `count` counts the letters at `0, -1, ..., -(n-1)` with a minus sign. -/
private lemma count_neg {α : Type*} (s : ℤ → α) (S : Set α) (n : ℕ) :
    count s S (-(n : ℤ)) = -∑ m ∈ Finset.range n, if s (-(m : ℤ)) ∈ S then 1 else 0 := by
  induction n with
  | zero => simp [Compare.count_zero]
  | succ n ih =>
    have h := Compare.count_succ s S (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at h
    rw [Finset.sum_range_succ]
    linarith

/-- The arrows which the vector `w` takes back: the letter at slot `m` of `i` points to the
target, and the slot is one of the `r_i(w_i)` earliest slots of `i`. -/
private noncomputable def arrows (ℓ : ℕ) (ω : Env fun _ : V => Letter V) (w : V → ℕ) :
    Finset (Slot V ℓ) :=
  Finset.univ.filter fun a => ω.1 a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V) ∧
    (a.2.1.val : ℤ) < rr ω.2 a.1 (w a.1)

/-- The number of arrows into `j` which `w` takes back. -/
private lemma neg_arr {ℓ : ℕ} (x : Matrix V V ℝ) (ω : Env fun _ : V => Letter V) (w : V → ℕ)
    (hw : ∀ i, w i ≤ ℓ) (j : V) :
    -(net x).arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j = nin (arrows ℓ ω w) j := by
  have hy : ∀ i, (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) i
      = -(((rr ω.2 i (w i)).toNat : ℕ) : ℤ) := by
    intro i
    rw [Int.toNat_of_nonneg (rr_nonneg _ _ _)]
    simp only [dep, bit, rr, Pi.sub_apply, Pi.zero_apply]
    ring
  have hnin : (nin (arrows ℓ ω w) j : ℤ) = ∑ i, ∑ m : Fin (ℓ + 1),
      if ω.1 i (-(m.val : ℤ)) = some j ∧ (m.val : ℤ) < rr ω.2 i (w i) then 1 else 0 := by
    rw [nin, arrows, Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      simp [hk]
  rw [hnin, Net.arr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy, count_neg, neg_neg]
  have h0 := rr_nonneg ω.2 i (w i)
  have h1 := rr_le ω.2 i (w i)
  have h2 := hw i
  rw [Fin.sum_univ_eq_sum_range (fun m => if ω.1 i (-(m : ℤ)) = some j ∧
    (m : ℤ) < rr ω.2 i (w i) then (1 : ℤ) else 0) (ℓ + 1),
    ← Finset.sum_range_add_sum_Ico _ (show (rr ω.2 i (w i)).toNat ≤ ℓ + 1 by omega)]
  have hz : ∑ m ∈ Finset.Ico (rr ω.2 i (w i)).toNat (ℓ + 1), (if ω.1 i (-(m : ℤ)) = some j ∧
      (m : ℤ) < rr ω.2 i (w i) then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    have : ¬ (m : ℤ) < rr ω.2 i (w i) := by omega
    simp [this]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have : (m : ℤ) < rr ω.2 i (w i) := by omega
  show _ = (if _ then _ else _)
  by_cases hc : ω.1 i (-(m : ℤ)) ∈ {a | (net x).head i a = some j}
  · rw [ite_eq_left hc, ite_eq_left (show ω.1 i (-(m : ℤ)) = some j ∧
      (m : ℤ) < rr ω.2 i (w i) from ⟨hc, this⟩)]
  · rw [ite_eq_right hc, ite_eq_right (show ¬ (ω.1 i (-(m : ℤ)) = some j ∧
      (m : ℤ) < rr ω.2 i (w i)) from fun h => hc h.1)]

/-- For vectors of entries at most `ℓ`, the violation says that `w` takes back at least `w j`
arrows into every site `j`. -/
private lemma viol_iff {ℓ : ℕ} (x : Matrix V V ℝ) (ω : Env fun _ : V => Letter V) (w : V → ℕ)
    (hw : ∀ i, w i ≤ ℓ) : Viol x ω w ↔ ∀ j, w j ≤ nin (arrows ℓ ω w) j := by
  unfold Viol
  simp only [neg_arr x ω w hw, Nat.cast_le]

private lemma card_eq_sum_nin {ℓ : ℕ} (S : Finset (Slot V ℓ)) : S.card = ∑ j, nin S j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Slot V ℓ => a.2.2) (t := Finset.univ)
    (by simp)]
  rfl

/-- An elementary event is a violation by the vector of its numbers of arrows into each site. -/
private lemma viol_of_elem {ℓ : ℕ} (x : Matrix V V ℝ) (ω : Env fun _ : V => Letter V)
    (S : Spec V ℓ) (h : ω ∈ Elem S) : ∃ w : V → ℕ, w ≠ 0 ∧ ∑ i, w i ≤ ℓ ∧ Viol x ω w := by
  have hsum : ∑ i, nin S.1 i ≤ ℓ := by rw [← card_eq_sum_nin]; exact S.2.card_le
  refine ⟨nin S.1, ?_, hsum, ?_⟩
  · obtain ⟨a, ha⟩ := S.2.nonempty
    intro h0
    have h1 : nin S.1 a.2.2 = 0 := congrFun h0 _
    rw [nin, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    exact h1 ha rfl
  · rw [viol_iff x ω _ (le_of_sum_le hsum)]
    intro j
    refine Finset.card_le_card (Finset.filter_subset_filter _ fun a ha => ?_)
    simp only [Elem, Set.mem_ofPred_eq] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h a ha⟩

/-- A nonzero vector of size at most `ℓ` which takes back enough arrows into every site gives an
elementary event containing the configuration: by induction on the size. -/
private lemma exists_spec {ℓ : ℕ} (ω : Env fun _ : V => Letter V) :
    ∀ n, ∀ w : V → ℕ, ∑ i, w i = n → n ≤ ℓ → w ≠ 0 → (∀ j, w j ≤ nin (arrows ℓ ω w) j) →
      ∃ S : Spec V ℓ, ω ∈ Elem S := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih w hn hℓ hw0 hv
  choose T hTsub hTcard using fun j => Finset.exists_subset_card_eq (hv j)
  set S := Finset.univ.biUnion T with hS
  have hSarr : S ⊆ arrows ℓ ω w := fun a ha => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ha
    exact (Finset.mem_filter.1 (hTsub j hj)).1
  have hSnin : nin S = w := by
    funext j
    rw [← hTcard j, nin]
    congr 1
    ext a
    simp only [hS, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, hk⟩, hj⟩
      rw [← hj, (Finset.mem_filter.1 (hTsub k hk)).2]
      exact hk
    · intro ha
      exact ⟨⟨j, ha⟩, (Finset.mem_filter.1 (hTsub j ha)).2⟩
  have harr : ∀ a ∈ S, ω.1 a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V) ∧
      (a.2.1.val : ℤ) < rr ω.2 a.1 (w a.1) := fun a ha => (Finset.mem_filter.1 (hSarr ha)).2
  -- Every site of the chosen digraph carries a positive entry of `w`.
  have hpos : ∀ v ∈ sverts S, 0 < w v := by
    intro v hv'
    rcases Finset.mem_union.1 hv' with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      by_contra h0
      have h1 := (harr a ha).2
      rw [show w a.1 = 0 by omega, rr_zero] at h1
      omega
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      rw [← hSnin, nin]
      exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  have hcard : S.card ≤ ℓ := by rw [card_eq_sum_nin, hSnin, hn]; exact hℓ
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have h1 : 0 < nin S j := by rw [hSnin]; exact Nat.pos_of_ne_zero hj
    unfold nin at h1
    obtain ⟨a, ha⟩ := Finset.card_pos.1 h1
    exact ⟨a, (Finset.mem_filter.1 ha).1⟩
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
    intro a ha b hb h1 h2
    have h3 := (harr a ha).1
    rw [h1, h2, (harr b hb).1] at h3
    exact Prod.ext h1 (Prod.ext h2 (Option.some_injective _ h3).symm)
  have helem : ∀ a ∈ S, ω.1 a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V) ∧
      (a.2.1.val : ℤ) < rr ω.2 a.1 (nin S a.1) := by rw [hSnin]; exact harr
  by_cases hstr : ∀ u ∈ sverts S, ∀ v ∈ sverts S,
      Relation.ReflTransGen (fun p q => ∃ a ∈ S, a.1 = p ∧ a.2.2 = q) u v
  · exact ⟨⟨S, ⟨hne, hcard, hinj, hstr⟩⟩, helem⟩
  -- Otherwise keep only the sites from which `v` can be reached; `u` is not among them.
  push Not at hstr
  obtain ⟨u, hu, v, hv', huv⟩ := hstr
  set R : V → V → Prop := fun p q => ∃ a ∈ S, a.1 = p ∧ a.2.2 = q
  set w' : V → ℕ := fun i => if Relation.ReflTransGen R i v then w i else 0 with hw'
  have hle : ∀ i, w' i ≤ w i := fun i => by simp only [hw']; split_ifs <;> omega
  have hlt : ∑ i, w' i < n := by
    rw [← hn]
    refine Finset.sum_lt_sum (fun i _ => hle i) ⟨u, Finset.mem_univ _, ?_⟩
    have h1 : w' u = 0 := ite_eq_right huv
    rw [h1]
    exact hpos u hu
  refine ih _ hlt w' rfl (hlt.le.trans hℓ) ?_ ?_
  · intro h0
    have h1 : w' v = w v := ite_eq_left Relation.ReflTransGen.refl
    have h2 : w' v = 0 := congrFun h0 v
    exact (hpos v hv').ne' (h1.symm.trans h2)
  · intro j
    by_cases hj : Relation.ReflTransGen R j v
    · have h1 : w' j = nin S j := by rw [hSnin]; exact ite_eq_left hj
      rw [h1]
      refine Finset.card_le_card fun a ha => ?_
      obtain ⟨haS, rfl⟩ := Finset.mem_filter.1 ha
      have hav : Relation.ReflTransGen R a.1 v :=
        Relation.ReflTransGen.head ⟨a, haS, rfl, rfl⟩ hj
      have hwa : w' a.1 = w a.1 := ite_eq_left hav
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [hwa]
      exact harr a haS
    · have h1 : w' j = 0 := ite_eq_right hj
      rw [h1]
      exact Nat.zero_le _

/-- **A3.** The violations of size at most `ℓ` are the union of the strongly connected
elementary events. -/
theorem Violations_holds : Violations := by
  intro V _ _ x ℓ
  ext ω
  constructor
  · intro h
    have h' : ∀ w : V → ℕ, w ≠ 0 → ∑ i, w i ≤ ℓ → ¬ Viol x ω w := h
    simp only [avoid, Set.mem_iInter, Set.mem_compl_iff]
    intro S _ hS
    obtain ⟨w, hw0, hwl, hv⟩ := viol_of_elem x ω S hS
    exact h' w hw0 hwl hv
  · intro h
    simp only [Gcut, Set.mem_ofPred_eq]
    intro w hw0 hwl hv
    obtain ⟨S, hS⟩ :=
      exists_spec ω _ w rfl hwl hw0 ((viol_iff x ω w (le_of_sum_le hwl)).1 hv)
    simp only [avoid, Set.mem_iInter, Set.mem_compl_iff] at h
    exact h S (Finset.mem_univ _) hS

end ArwHighDim
