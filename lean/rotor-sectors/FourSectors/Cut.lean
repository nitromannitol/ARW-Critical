import FourSectors.Statements

/-!
The cut inequality for the sites where the visits exceed those at the shifted site, and their connection to the origin.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace CutProofs

private lemma visits_mem (G : Agg) {y : Z2} (h : 0 < visits G y) : y ∈ G.A := by
  by_contra hy
  have hv : G.v y = 0 := by
    by_contra h0
    exact hy (Deviation.mem_of_pos G y (Nat.pos_of_ne_zero h0))
  simp [visits, hv, hy] at h

private lemma visits_of_mem (G : Agg) {y : Z2} (h : y ∈ G.A) : visits G y = G.v y + 1 := by
  simp [visits, h]

private lemma visits_of_not_mem (G : Agg) {y : Z2} (h : y ∉ G.A) : visits G y = 0 := by
  have hv : G.v y = 0 := by
    by_contra h0
    exact h (Deviation.mem_of_pos G y (Nat.pos_of_ne_zero h0))
  simp [visits, h, hv]

private lemma visits_cast (G : Agg) (y : Z2) :
    (visits G y : ℤ) = (G.v y : ℤ) + G.A.indicator (fun _ => (1 : ℤ)) y := by
  by_cases h : y ∈ G.A
  · rw [visits_of_mem G h, Set.indicator_of_mem h]; push_cast; ring
  · have hv : G.v y = 0 := by
      by_contra h0
      exact h (Deviation.mem_of_pos G y (Nat.pos_of_ne_zero h0))
    rw [visits_of_not_mem G h, Set.indicator_of_notMem h, hv]; simp

private lemma inflow_eq (G : Agg) (x : Z2) :
    ∑ d : Fin 4, dep d (G.v (x - step d) : ℤ) = (visits G x : ℤ) - if x = 0 then (G.n : ℤ) else 0 := by
  have h := AggregateInflow_holds G.n G.A G.v G.isAgg x
  simp only [inflow] at h
  rw [visits_cast]; omega

private lemma dep_nonneg (d : Fin 4) {m : ℤ} (h : 0 ≤ m) : 0 ≤ dep d m := by
  have h0 : dep d 0 = 0 := by revert d; decide
  exact h0 ▸ dep_mono d h

private lemma exists_opposite (d : Fin 4) : ∃ d' : Fin 4, step d' = -step d := by
  revert d; decide

/-- On `D_w` the departures do not decrease under the shift, and increase where the site has fired. -/
private lemma on_Dset (G : Agg) (w : Z2) {y : Z2} (hy : y ∈ Dset G w) :
    G.v (y - w) ≤ G.v y ∧ (0 < G.v y → G.v (y - w) < G.v y) ∧ (G.v y = 0 → y - w ∉ G.A) := by
  have hlt : visits G (y - w) < visits G y := hy
  have hyA : y ∈ G.A := visits_mem G (by omega)
  have hF := visits_of_mem G hyA
  by_cases h : y - w ∈ G.A
  · have hF' := visits_of_mem G h
    exact ⟨by omega, fun _ => by omega, fun h0 => by omega⟩
  · have hv : G.v (y - w) = 0 := by
      by_contra h0
      exact h (Deviation.mem_of_pos G _ (Nat.pos_of_ne_zero h0))
    exact ⟨by omega, fun h0 => by omega, fun _ => h⟩

/-- Off `D_w` the departures do not increase under the shift. -/
private lemma off_Dset (G : Agg) (w : Z2) {y : Z2} (hy : y ∉ Dset G w) : G.v y ≤ G.v (y - w) := by
  have hle : visits G y ≤ visits G (y - w) := not_lt.1 hy
  by_cases h : y ∈ G.A
  · have hF := visits_of_mem G h
    by_cases h' : y - w ∈ G.A
    · have := visits_of_mem G h'
      omega
    · have := visits_of_not_mem G h'
      omega
  · have hv : G.v y = 0 := by
      by_contra h0
      exact h (Deviation.mem_of_pos G y (Nat.pos_of_ne_zero h0))
    omega

open Classical in
private lemma cut (G : Agg) (w : Z2) (B : Finset Z2) (hB : (↑B : Set Z2) ⊆ Dset G w) (h0 : (0 : Z2) ∉ B) :
    (B.filter fun x => G.v x = 0 ∨ topSite (fun y => (G.v y : ℤ)) x ∉ B).card ≤
      ∑ y ∈ (B.biUnion fun x => Finset.univ.image fun d => x + step d).filter
        (fun y => y ∈ Dset G w ∧ y ∉ B), visits G y := by
  set a : Fin 4 → Z2 → ℤ := fun d y => dep d (G.v y : ℤ) - dep d (G.v (y - w) : ℤ) with ha
  -- the difference of the visits at one site of `B`
  have hsite : ∀ x ∈ B, (if x - w ∈ G.A then (0 : ℤ) else 1) + ∑ d, a d x ≤ ∑ d, a d (x - step d) := by
    intro x hx
    have hxD : visits G (x - w) < visits G x := hB hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hxA : x ∈ G.A := visits_mem G (by omega)
    have h1 := inflow_eq G x
    rw [if_neg hx0, sub_zero] at h1
    have h2 : ∑ d : Fin 4, dep d (G.v (x - step d - w) : ℤ) ≤ (visits G (x - w) : ℤ) := by
      have h := inflow_eq G (x - w)
      simp only [sub_right_comm x w] at h
      rw [h]; split <;> omega
    have h3 : ∑ d, a d (x - step d) = (visits G x : ℤ) - ∑ d : Fin 4, dep d (G.v (x - step d - w) : ℤ) := by
      simp only [ha, Finset.sum_sub_distrib, h1]
    have h4 : ∑ d, a d x = (G.v x : ℤ) - (G.v (x - w) : ℤ) := by
      simp only [ha, Finset.sum_sub_distrib, sum_dep]
    have h5 := visits_of_mem G hxA
    rw [h3, h4]
    split_ifs with h
    · have := visits_of_mem G h
      omega
    · have := visits_of_not_mem G h
      have : G.v (x - w) = 0 := by
        by_contra h6
        exact h (Deviation.mem_of_pos G _ (Nat.pos_of_ne_zero h6))
      omega
  -- inner edges cancel
  set out : Fin 4 → Finset Z2 := fun d => B.filter fun x => x + step d ∉ B with hout
  set inn : Fin 4 → Finset Z2 := fun d => B.image (fun x => x - step d) \ B with hinn
  have hcancel : ∀ d, ∑ x ∈ B, a d (x - step d) - ∑ x ∈ B, a d x = ∑ y ∈ inn d, a d y - ∑ y ∈ out d, a d y := by
    intro d
    have h1 : ∑ x ∈ B, a d (x - step d) = ∑ y ∈ B.image (fun x => x - step d), a d y :=
      (Finset.sum_image fun x _ y _ h => sub_left_injective h).symm
    have h2 : B \ B.image (fun x => x - step d) = out d := by
      ext x
      simp only [hout, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
      refine and_congr_right fun _ => not_congr ⟨?_, fun h => ⟨_, h, add_sub_cancel_right _ _⟩⟩
      rintro ⟨y, hy, rfl⟩
      rwa [sub_add_cancel]
    rw [h1, ← h2]
    exact Finset.sum_sdiff_sub_sum_sdiff.symm
  have htotal : ∑ x ∈ B, (if x - w ∈ G.A then (0 : ℤ) else 1) + ∑ d, ∑ y ∈ out d, a d y ≤
      ∑ d, ∑ y ∈ inn d, a d y := by
    have h := Finset.sum_le_sum hsite
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun x d => a d x),
      Finset.sum_comm (f := fun x d => a d (x - step d))] at h
    have h' := Finset.sum_congr rfl fun d (_ : d ∈ Finset.univ) => hcancel d
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h'
    omega
  -- the counted sites
  have hcount : ((B.filter fun x => G.v x = 0 ∨ topSite (fun y => (G.v y : ℤ)) x ∉ B).card : ℤ) ≤
      ∑ x ∈ B, (if x - w ∈ G.A then (0 : ℤ) else 1) + ∑ d, ∑ y ∈ out d, a d y := by
    have hswap : ∑ d, ∑ y ∈ out d, a d y = ∑ x ∈ B, ∑ d, if x + step d ∉ B then a d x else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_filter _ _
    rw [hswap, ← Finset.sum_add_distrib, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hmono, hstrict, hzero⟩ := on_Dset G w (hB hx)
    have hnn : ∀ d, 0 ≤ if x + step d ∉ B then a d x else 0 := by
      intro d
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.2 (dep_mono d (by exact_mod_cast hmono))
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun d _ => hnn d
    by_cases hP : G.v x = 0 ∨ topSite (fun y => (G.v y : ℤ)) x ∉ B
    · rw [if_pos hP]
      by_cases hv : G.v x = 0
      · rw [if_neg (hzero hv)]
        omega
      · have htop := hP.resolve_left hv
        set d := topDir (G.v x : ℤ) with hd
        have h1 : 1 ≤ a d x := by
          have h := dep_topDir_lt (m := (G.v x : ℤ)) (m' := (G.v (x - w) : ℤ))
            (by exact_mod_cast hstrict (Nat.pos_of_ne_zero hv))
          simp only [ha, hd]; omega
        have h2 : (if x + step d ∉ B then a d x else 0) = a d x := if_pos htop
        have h3 := Finset.single_le_sum (s := Finset.univ) (fun e _ => hnn e) (Finset.mem_univ d)
        rw [h2] at h3
        have h4 : (0 : ℤ) ≤ if x - w ∈ G.A then 0 else 1 := by split <;> omega
        omega
    · rw [if_neg hP]
      have h4 : (0 : ℤ) ≤ if x - w ∈ G.A then 0 else 1 := by split <;> omega
      omega
  -- the neighbours outside
  set N := (B.biUnion fun x => Finset.univ.image fun d => x + step d).filter
    (fun y => y ∈ Dset G w ∧ y ∉ B) with hN
  have hbound : ∑ d, ∑ y ∈ inn d, a d y ≤ ∑ y ∈ N, (visits G y : ℤ) := by
    have h1 : ∀ d, ∑ y ∈ inn d, a d y ≤ ∑ y ∈ N, dep d (G.v y : ℤ) := by
      intro d
      have h2 : ∑ y ∈ inn d, a d y ≤ ∑ y ∈ (inn d).filter (fun y => y ∈ Dset G w), dep d (G.v y : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with hy
        · have := dep_nonneg d (Int.natCast_nonneg (G.v (y - w)))
          simp only [ha]; omega
        · exact sub_nonpos.2 (dep_mono d (by exact_mod_cast off_Dset G w hy))
      refine h2.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => dep_nonneg d (Int.natCast_nonneg _))
      intro y hy
      simp only [hinn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image] at hy
      obtain ⟨⟨⟨x, hx, hxy⟩, hyB⟩, hyD⟩ := hy
      obtain ⟨d', hd'⟩ := exists_opposite d
      simp only [hN, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨x, hx, d', by rw [hd', ← sub_eq_add_neg, hxy]⟩, hyD, hyB⟩
    refine (Finset.sum_le_sum fun d _ => h1 d).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [sum_dep]
    exact_mod_cast Nat.le_add_right _ _
  exact_mod_cast hcount.trans (htotal.trans hbound)

end CutProofs

open CutProofs

open Classical in
theorem cutLemma_holds : CutLemma := by
  intro G w
  refine ⟨cut G w, fun x hx => ?_⟩
  set R : Z2 → Z2 → Prop := fun a b => b ∈ Dset G w ∧ ∃ d, b = a + step d with hR
  have hreach : ∀ y, Relation.ReflTransGen R x y → y ∈ Dset G w := by
    intro y hy
    induction hy with
    | refl => exact hx
    | tail _ h _ => exact h.1
  have hfin : {y | Relation.ReflTransGen R x y}.Finite := by
    refine (Deviation.finite_A G).subset fun y hy => ?_
    have h : visits G (y - w) < visits G y := hreach y hy
    exact visits_mem G (by omega)
  set B := hfin.toFinset with hBdef
  have hmem : ∀ y, y ∈ B ↔ Relation.ReflTransGen R x y := fun y => hfin.mem_toFinset
  by_cases h0 : (0 : Z2) ∈ B
  · exact (hmem 0).1 h0
  exfalso
  have hBD : (↑B : Set Z2) ⊆ Dset G w := fun y hy => hreach y ((hmem y).1 hy)
  have hcut := cut G w B hBD h0
  have hempty : (B.biUnion fun x => Finset.univ.image fun d => x + step d).filter
      (fun y => y ∈ Dset G w ∧ y ∉ B) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun y hy h => h.2 ?_
    obtain ⟨z, hz, hzy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hzy
    exact (hmem _).2 (((hmem z).1 hz).tail ⟨h.1, d, rfl⟩)
  rw [hempty, Finset.sum_empty, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcut
  set u : Z2 → ℤ := fun y => (G.v y : ℤ) with hu
  set f : Z2 → Z2 := topSite u with hf
  have hgood : ∀ y ∈ B, 0 < G.v y ∧ f y ∈ B := by
    intro y hy
    have h := hcut hy
    rw [not_or, not_not] at h
    exact ⟨Nat.pos_of_ne_zero h.1, h.2⟩
  have hiter : ∀ k, f^[k] x ∈ B := by
    intro k
    induction k with
    | zero => exact (hmem x).2 Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hgood _ ih).2
  have hpath : ∀ i k, Relation.TransGen
      (fun a b => a ∈ {y | 0 < G.v y} ∧ b ∈ {y | 0 < G.v y} ∧ b = topSite u a) (f^[i] x) (f^[i + (k + 1)] x) := by
    intro i k
    have hstep : ∀ n, (fun a b => a ∈ {y | 0 < G.v y} ∧ b ∈ {y | 0 < G.v y} ∧ b = topSite u a)
        (f^[n] x) (f^[n + 1] x) := fun n =>
      ⟨(hgood _ (hiter n)).1, (hgood _ (hiter (n + 1))).1, Function.iterate_succ_apply' f n x⟩
    induction k with
    | zero => exact Relation.TransGen.single (hstep i)
    | succ k ih => exact ih.tail (hstep (i + (k + 1)))
  have hac := AggregateAcyclic_holds G.n G.A G.v G.isAgg
  have hnotinj : ¬ Function.Injective fun k : ℕ => (⟨f^[k] x, hiter k⟩ : B) := not_injective_infinite_finite _
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hnotinj
  have hij' : f^[i] x = f^[j] x := congrArg Subtype.val hij
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hp := hpath i k
    rw [← add_assoc, ← hij'] at hp
    exact hac _ hp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hp := hpath j k
    rw [← add_assoc, hij'] at hp
    exact hac _ hp

end AlignedRotor.FourSectors
