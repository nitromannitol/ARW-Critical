/-
The geometry of the copies of a small cube placed on a grid in a large cube: they lie in the large
cube, there is no edge between two of them, the sites outside them can be deleted one by one, and
there are few such sites.
-/
import ArwStacks.ThermoCut

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

/-- A coordinate which belongs to one of the `m` blocks of length `R`. -/
private def InBlock (R m : ℕ) (t : ℤ) : Prop :=
  ∃ q : ℕ, q < m ∧ ((R : ℤ) + 1) * q + 1 ≤ t ∧ t ≤ ((R : ℤ) + 1) * q + R

private lemma mem_cube' {d w : ℕ} {x : Site d} : x ∈ cube d w ↔ ∀ i, 0 ≤ x i ∧ x i < w := by
  simp [cube, Fintype.mem_piFinset]

private lemma mem_copy {d R : ℕ} {k x : Site d} :
    x ∈ copy d R k ↔ ∀ i, ((R : ℤ) + 1) * k i + 1 ≤ x i ∧ x i ≤ ((R : ℤ) + 1) * k i + R := by
  unfold copy ArwDensity.shift
  rw [Finset.mem_map_equiv, mem_cube']
  refine forall_congr' fun i => ?_
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
  omega

private lemma mem_copies {d R m : ℕ} {x : Site d} :
    x ∈ copies d R m ↔ ∀ i, InBlock R m (x i) := by
  unfold copies
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hx⟩ i
    have h1 := mem_cube'.1 hk i
    have h2 := mem_copy.1 hx i
    have h3 : ((k i).toNat : ℤ) = k i := Int.toNat_of_nonneg h1.1
    refine ⟨(k i).toNat, by omega, ?_⟩
    rw [h3]
    exact h2
  · intro h
    choose q hq h1 h2 using h
    refine ⟨fun i => (q i : ℤ), mem_cube'.2 fun i => ⟨Int.natCast_nonneg _, ?_⟩,
      mem_copy.2 fun i => ⟨h1 i, h2 i⟩⟩
    exact_mod_cast hq i

private lemma copy_sub {d R n : ℕ} {k : Site d} (hk : k ∈ cube d (n / (R + 1))) :
    copy d R k ⊆ cube d n := by
  intro x hx
  refine mem_cube'.2 fun i => ?_
  have h1 := mem_cube'.1 hk i
  have h2 := mem_copy.1 hx i
  have h3 : ((R : ℤ) + 1) * ((n / (R + 1) : ℕ) : ℤ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n (R + 1)
  have h4 : ((R : ℤ) + 1) * (k i + 1) ≤ ((R : ℤ) + 1) * ((n / (R + 1) : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h5 : 0 ≤ ((R : ℤ) + 1) * k i := mul_nonneg (by positivity) h1.1
  rw [mul_add, mul_one] at h4
  omega

private lemma copy_far {d R : ℕ} {k k' x y : Site d} (h : k ≠ k') (hx : x ∈ copy d R k)
    (hy : y ∈ copy d R k') : ∃ i, 2 ≤ (x i - y i).natAbs := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨i, ?_⟩
  have h1 := mem_copy.1 hx i
  have h2 := mem_copy.1 hy i
  have step : ∀ a b : ℤ, a < b → ((R : ℤ) + 1) * a + ((R : ℤ) + 1) ≤ ((R : ℤ) + 1) * b := by
    intro a b hab
    have := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega)
      (show (0 : ℤ) ≤ (R : ℤ) + 1 by positivity)
    rwa [mul_add, mul_one] at this
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have := step _ _ hlt
    omega
  · have := step _ _ hlt
    omega

private lemma peel (d : ℕ) [NeZero d] (hd : 2 ≤ d) (R n : ℕ) :
    Peel d (cube d n) (copies d R (n / (R + 1))) := by
  intro D hD hsub
  obtain ⟨x, hx⟩ := hD
  have hxc := (Finset.mem_sdiff.1 (hsub hx)).2
  rw [mem_copies, not_forall] at hxc
  obtain ⟨i, hi⟩ := hxc
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne i
  set line : ℕ → Site d := fun t => x + Pi.single j (t : ℤ) with hline
  have hinj : Function.Injective line := by
    intro a b hab
    have := congrFun hab j
    simpa [hline] using this
  have hex : ∃ t, line t ∉ D := by
    by_contra h
    push Not at h
    exact Set.infinite_range_of_injective hinj
      (D.finite_toSet.subset (Set.range_subset_iff.2 h))
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this (by simpa [hline] using hx)
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hsD : line s ∈ D := not_not.1 (Nat.find_min hex (by omega))
  have hyD : line (s + 1) ∉ D := by
    have := Nat.find_spec hex
    rwa [hs] at this
  refine ⟨line s, hsD, line (s + 1), ?_, hyD, ?_⟩
  · unfold Adj
    rw [Finset.sum_eq_single j]
    · simp only [hline, Pi.add_apply, Pi.single_eq_same]
      omega
    · intro k _ hk
      simp [hline, Pi.single_eq_of_ne hk]
    · simp
  · rw [mem_copies, not_forall]
    refine ⟨i, ?_⟩
    have : line (s + 1) i = x i := by simp [hline, Pi.single_eq_of_ne hj.symm]
    rwa [this]

private lemma card_out (R n : ℕ) :
    ((Finset.Ico (0 : ℤ) n).filter fun t => ¬InBlock R (n / (R + 1)) t).card
      ≤ n / (R + 1) + R := by
  set m := n / (R + 1) with hm
  set f : ℕ × ℕ → ℤ := fun p => ((R : ℤ) + 1) * p.1 + 1 + p.2 with hf
  have hmn : (R + 1) * m ≤ n := Nat.mul_div_le n (R + 1)
  have hn : n ≤ (R + 1) * m + R := by
    have h1 := Nat.div_add_mod n (R + 1)
    have h2 := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos R))
    rw [← hm] at h1
    linarith
  have hinj : Set.InjOn f (Finset.range m ×ˢ Finset.range R : Finset (ℕ × ℕ)) := by
    intro p hp p' hp' h
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hp'
    have h' : (R + 1) * p.1 + p.2 = (R + 1) * p'.1 + p'.2 := by
      simp only [hf] at h
      exact_mod_cast (by omega :
        ((R : ℤ) + 1) * (p.1 : ℤ) + p.2 = ((R : ℤ) + 1) * (p'.1 : ℤ) + p'.2)
    have key : ∀ q r : ℕ, r < R → ((R + 1) * q + r) / (R + 1) = q := fun q r hr => by
      rw [Nat.mul_add_div (Nat.succ_pos R), Nat.div_eq_of_lt (by omega), add_zero]
    have h1 : p.1 = p'.1 := by
      rw [← key p.1 p.2 hp.2, ← key p'.1 p'.2 hp'.2, h']
    rw [h1] at h'
    exact Prod.ext h1 (Nat.add_left_cancel h')
  have hsub : (Finset.range m ×ˢ Finset.range R).image f
      ⊆ (Finset.Ico (0 : ℤ) n).filter fun t => InBlock R m t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h0 : 0 ≤ ((R : ℤ) + 1) * p.1 := by positivity
    have h1 : (R + 1) * (p.1 + 1) ≤ (R + 1) * m := Nat.mul_le_mul_left _ hp.1
    have h2 : ((R : ℤ) + 1) * ((p.1 : ℤ) + 1) ≤ n := by exact_mod_cast h1.trans hmn
    rw [mul_add, mul_one] at h2
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩, p.1, hp.1, ?_, ?_⟩ <;>
      simp only [hf] <;> omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    Finset.card_range] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico (0 : ℤ) n)
    (fun t => InBlock R m t)
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at h2
  linarith

private lemma card_rest (d R n : ℕ) :
    (cube d n \ copies d R (n / (R + 1))).card ≤ d * (n / (R + 1) + R) * n ^ (d - 1) := by
  set bad := (Finset.Ico (0 : ℤ) n).filter fun t => ¬InBlock R (n / (R + 1)) t with hbad
  set S : Fin d → Finset (Site d) := fun i =>
    Fintype.piFinset fun j => if j = i then bad else Finset.Ico (0 : ℤ) n with hS
  have hsub : cube d n \ copies d R (n / (R + 1)) ⊆ Finset.univ.biUnion S := by
    intro x hx
    rw [Finset.mem_sdiff, mem_copies, not_forall] at hx
    obtain ⟨hxn, i, hi⟩ := hx
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
    have hj := Finset.mem_Ico.2 (mem_cube'.1 hxn j)
    split
    · subst j
      exact Finset.mem_filter.2 ⟨hj, hi⟩
    · exact hj
  have hS' : ∀ i, (S i).card ≤ (n / (R + 1) + R) * n ^ (d - 1) := by
    intro i
    simp only [hS, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    rw [Finset.prod_congr rfl fun j hj => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), Int.card_Ico, sub_zero, Int.toNat_natCast]]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_out R n)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun i _ => hS' i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

theorem GridFactsAll_of : GridFactsAll := by
  intro d _ _ R n _
  refine ⟨fun k hk => copy_sub hk, fun k _ k' _ h x hx y hy => ?_, card_rest d R n⟩
  obtain ⟨i, hi⟩ := copy_far h hx hy
  constructor
  · rintro rfl
    simp at hi
  · intro hadj
    unfold Adj at hadj
    have := Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega

theorem GridPeel_of : GridPeel := fun d _ hd R n _ => peel d hd R n

theorem GridFacts_of : GridFacts := by
  intro d _ hd R n hR
  obtain ⟨h1, h2, h3⟩ := GridFactsAll_of d (le_trans one_le_two hd) R n hR
  exact ⟨h1, h2, GridPeel_of d hd R n hR, h3⟩

end Th

end ArwStacks
