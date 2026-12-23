/-
Symmetry in final rotors, the disk lemma: the turns of mark (iii) and the comparison of the
marks with the variation of the two face lists.

* `cornerCount_of` : `cornerCount` from `disk_crossed`, `pairing` and `unjoined`. The bound that comes out is
  `3 B + 2 D_*`.
* `marksLe_of` : `marksLe` from `disk_inside`.
-/
import FinalRotors.J2P

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace J2h

variable {X : DiskData} {H : Z2 → ℤ}

/-- The flow of `A` along an edge that meets the disk is the jump of its stream. -/
private lemma flow_eq (hH : IsStreamZ X H) (x : Z2) (k : Fin 4) (hm : X.meets (edgeOf x k)) :
    flowZ X.A x k = H (Loop.face x k) - H (Loop.face x (k - 1)) := by
  have h := hH _ hm
  have f0 : Loop.face x 0 = x := by funext i; fin_cases i <;> simp [Loop.face]
  have f1 : Loop.face x 1 = x - unitStep 0 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have f2 : Loop.face x 2 = x - unitStep 0 - unitStep 1 := by
    funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have f3 : Loop.face x 3 = x - unitStep 1 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have hk : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk k with rfl | rfl | rfl | rfl
  · change X.A 0 x = H x - H (x - unitStep 1) at h
    change X.A 0 x = H (Loop.face x 0) - H (Loop.face x 3)
    rw [f0, f3]; exact h
  · change X.A 1 x = H (x - unitStep 0) - H x at h
    change X.A 1 x = H (Loop.face x 1) - H (Loop.face x 0)
    rw [f1, f0]; exact h
  · change X.A 0 (x - unitStep 0) = H (x - unitStep 0) - H (x - unitStep 0 - unitStep 1) at h
    change -X.A 0 (x - unitStep 0) = H (Loop.face x 2) - H (Loop.face x 1)
    rw [f2, f1]; omega
  · change X.A 1 (x - unitStep 1) = H (x - unitStep 1 - unitStep 0) - H (x - unitStep 1) at h
    change -X.A 1 (x - unitStep 1) = H (Loop.face x 3) - H (Loop.face x 2)
    rw [sub_right_comm] at h
    rw [f3, f2]; omega

/-- At a level `s`, few of the integers lie between two values. -/
private lemma card_sep_le (L : Finset ℤ) (a b : ℤ) :
    (((L.filter fun s => ¬ (s < a ↔ s < b)).card : ℕ) : ℤ) ≤ |a - b| := by
  have hsub : (L.filter fun s => ¬ (s < a ↔ s < b)) ⊆ Finset.Ico (min a b) (max a b) := by
    intro s hs
    have h := (Finset.mem_filter.1 hs).2
    rw [Finset.mem_Ico]
    by_cases h1 : s < a <;> by_cases h2 : s < b <;> simp [h1, h2] at h <;> omega
  have := Finset.card_le_card hsub
  rw [Int.card_Ico] at this
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-! ### The turns of mark (iii) -/

/-- The level at which the turn at the site `c j` is an interval of one face. -/
private def lev (X : DiskData) (H : Z2 → ℤ) (j : ℕ) : ℤ := H (Loop.face (X.c j) (X.d (j - 1))) - 1

private lemma corner_faces (hX : X.Good) (hH : IsStreamZ X H) {j : ℕ} (hj : j ∈ X.corners) :
    X.c j ∈ X.inside ∧ X.d j = X.d (j - 1) - 1 ∧
      H (Loop.face (X.c j) (X.d (j - 1) + 1)) = H (Loop.face (X.c j) (X.d (j - 1))) - 1 ∧
      H (Loop.face (X.c j) (X.d (j - 1) - 1)) = H (Loop.face (X.c j) (X.d (j - 1))) - 1 := by
  classical
  obtain ⟨hj, hc⟩ := Finset.mem_filter.1 hj
  rw [Finset.mem_Ioo] at hj
  have hin : X.c j ∈ X.inside := hX.ends.2.2 j hj.1 hj.2
  obtain ⟨hd, -, h3, h4, -⟩ := hc
  rw [flow_eq hH _ _ (meets_of_inside X hin _)] at h3 h4
  rw [add_sub_cancel_right] at h3
  exact ⟨hin, hd, by omega, by omega⟩

/-- A turn of mark (iii) gives an interval of the left list, at its level, whose ends are not joined. -/
private lemma corner_switch (hX : X.Good) (hH : IsStreamZ X H) {j : ℕ} (hj : j ∈ X.corners)
    (P : Pairing X H (lev X H j)) :
    ∃ a ∈ (Finset.range (switches X H (lev X H j) true).length).filter (fun a =>
        isUp X H (lev X H j) true a = true ∧ P.mate true a ≠ some (a + 1)),
      (sw X H (lev X H j) true a).1 = j := by
  classical
  obtain ⟨-, hd, h1, h2⟩ := corner_faces hX hH hj
  have hj' : 0 < j ∧ j < X.n := Finset.mem_Ioo.1 (Finset.mem_filter.1 hj).1
  have htD : lev X H j = H (Loop.face (X.c j) (X.d (j - 1))) - 1 := rfl
  generalize lev X H j = t at P htD ⊢
  generalize hD : X.d (j - 1) = D at hd h1 h2 htD
  have q0 : t < H (Loop.face (X.c j) D) := by omega
  have q1 : ¬ t < H (Loop.face (X.c j) (D + 1)) := by omega
  have q2 : ¬ t < H (Loop.face (X.c j) (D - 1)) := by omega
  have sec : ∀ D : Fin 4, sectorDirs true D (D - 1) = [D + 1, D] := by decide
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (l := List.range' 1 (X.n - 1)) (a := j)
    (by rw [List.mem_range'_1]; omega)
  have hsw : ∃ u v : List (ℕ × Fin 4), switches X H t true = u ++ (j, D + 1) :: (j, D) :: v := by
    unfold switches
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    refine ⟨_, _, congrArg₂ _ rfl (congrArg₂ (· ++ ·) (?_ : _ = [(j, D + 1), (j, D)]) rfl)⟩
    rw [hD, hd, sec]
    simp [add_sub_cancel_right, q0, q1, q2]
  obtain ⟨u, v, huv⟩ := hsw
  have s0 : sw X H t true u.length = (j, D + 1) := by
    unfold sw
    rw [huv, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  have s1 : sw X H t true (u.length + 1) = (j, D) := by
    unfold sw
    rw [huv, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_succ _)]
    simp
  have d0 : departs X H t true u.length = false := by
    unfold departs
    rw [s0]
    exact decide_eq_false q1
  have d1 : departs X H t true (u.length + 1) = true := by
    unfold departs
    rw [s1]
    exact decide_eq_true q0
  refine ⟨u.length, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_, ?_⟩, by rw [s0]⟩
  · rw [huv]
    simp
  · unfold isUp
    rw [d0]
    rfl
  · intro hm
    have hc := P.chord true (u.length + 1) u.length (P.symm true _ _ hm) d1
    have h3 : (P.path true (u.length + 1)).w 0 =
        (P.path true (u.length + 1)).w (P.path true (u.length + 1)).len := by
      rw [hc.start.1, hc.stop.1, s0, s1]
    have := hc.simple (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 le_rfl) h3
    have := hc.pos
    omega

end J2h

open J2h in
/-- The turns: at each level they are among the intervals that are not closed. -/
theorem cornerCount_of (h_cr : disk_crossed) (h_p : pairing) (h_u : unjoined) : cornerCount := by
  classical
  intro X hX H hH hR
  have hB : 0 ≤ X.B := Finset.sum_nonneg fun e _ => abs_nonneg _
  set L := X.corners.image (lev X H) with hLdef
  have hlev : ∀ s ∈ L, (X.corners.filter fun j => lev X H j = s).card ≤ 2 + bt X H s + 2 * gt X H s := by
    intro s _
    obtain ⟨P⟩ := h_p X hX H hH s
    have hu := h_u X hX H hH s P
    have hsub : (X.corners.filter fun j => lev X H j = s) ⊆
        ((Finset.range (switches X H s true).length).filter fun a =>
          isUp X H s true a = true ∧ P.mate true a ≠ some (a + 1)).image (fun a => (sw X H s true a).1) := by
      intro j hj
      obtain ⟨hjc, hs⟩ := Finset.mem_filter.1 hj
      subst hs
      obtain ⟨a, ha, h⟩ := corner_switch hX hH hjc P
      exact Finset.mem_image.2 ⟨a, ha, h⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have h1 : X.corners.card ≤ 2 * L.card + (∑ s ∈ L, bt X H s) + 2 * ∑ s ∈ L, gt X H s := by
    rw [Finset.card_eq_sum_card_image (lev X H) X.corners, ← hLdef]
    refine (Finset.sum_le_sum hlev).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, smul_eq_mul,
      mul_comm L.card]
  have hL : (L.card : ℤ) ≤ X.B := by
    rcases L.eq_empty_or_nonempty with h | h
    · rw [h]
      simpa using hB
    · obtain ⟨j0, hj0, h0⟩ := Finset.mem_image.1 (L.min'_mem h)
      obtain ⟨j1, hj1, h1⟩ := Finset.mem_image.1 (L.max'_mem h)
      obtain ⟨i0, -, e0, -⟩ := corner_faces hX hH hj0
      obtain ⟨i1, -, -, -⟩ := corner_faces hX hH hj1
      have hr := hR (Loop.face (X.c j1) (X.d (j1 - 1))) ⟨X.c j1, i1, _, rfl⟩
        (Loop.face (X.c j0) (X.d (j0 - 1) + 1)) ⟨X.c j0, i0, _, rfl⟩
      have hsub : L ⊆ Finset.Icc (L.min' h) (L.max' h) := fun s hs =>
        Finset.mem_Icc.2 ⟨L.min'_le s hs, L.le_max' s hs⟩
      have hc := Finset.card_le_card hsub
      rw [Int.card_Icc] at hc
      have := L.min'_le _ (L.max'_mem h)
      unfold lev at h0 h1
      omega
  have hbt : (((∑ s ∈ L, bt X H s : ℕ)) : ℤ) ≤ X.B := by
    have hsw : ∑ s ∈ L, bt X H s =
        ∑ e ∈ X.crossed, (L.filter fun s => ¬ (s < H (leftFace e) ↔ s < H (rightFace e))).card := by
      simp only [bt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsw]
    push_cast
    refine Finset.sum_le_sum fun e he => ?_
    have hm : X.meets e := by
      have := (h_cr X e).1 he
      unfold DiskData.meets
      tauto
    rw [hH e hm]
    exact card_sep_le L _ _
  have hgt : (((∑ s ∈ L, gt X H s : ℕ)) : ℤ) ≤ X.Dstar := by
    have hsw : ∑ s ∈ L, gt X H s =
        ∑ e ∈ X.meeting, (L.filter fun s => X.C e.2 e.1 = 0 ∧ ¬ (s < H (leftFace e) ↔ s < H (rightFace e)) ∧
          0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1).card := by
      simp only [gt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsw]
    unfold DiskData.Dstar
    push_cast
    refine Finset.sum_le_sum fun e he => ?_
    have hm : X.meets e := (Finset.mem_filter.1 he).2
    by_cases hc : X.C e.2 e.1 = 0 ∧ 0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1
    · have hsub : (L.filter fun s => X.C e.2 e.1 = 0 ∧ ¬ (s < H (leftFace e) ↔ s < H (rightFace e)) ∧
          0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1) ⊆
          L.filter fun s => ¬ (s < H (leftFace e) ↔ s < H (rightFace e)) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, hs.2.2.1⟩
      have h2 := card_sep_le L (H (leftFace e)) (H (rightFace e))
      rw [← hH e hm] at h2
      have h3 := hX.off e hm hc.1 hc.2
      have := Finset.card_le_card hsub
      omega
    · rw [Finset.filter_eq_empty_iff.2 fun s _ h => hc ⟨h.1, h.2.2⟩]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  omega

namespace J2h

variable {X : DiskData}

/-- Every edge of the arc meets the disk. -/
private lemma arc_meets (hX : X.Good) {j : ℕ} (hj : j < X.n) : X.meets (edgeOf (X.c j) (X.d j)) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · have h2 := hX.two
    have h1 : X.c (j + 1) ∈ X.inside := hX.ends.2.2 (j + 1) (by omega) (by omega)
    rw [hX.next j hj] at h1
    rw [← edgeOf_rev]
    exact meets_of_inside X h1 _
  · exact meets_of_inside X (hX.ends.2.2 j h hj) _

/-- The lower end of an edge that meets the disk is in the box. -/
private lemma base_mem (h_in : disk_inside) (hX : X.Good) {e : Z2 × Fin 2} (h : X.meets e) :
    e.1 ∈ Set.Icc X.p X.q := by
  have s0 : ∀ i : Fin 2, unitStep 0 i + unitStep 1 i = 1 := by
    intro i; fin_cases i <;> simp [unitStep]
  have s1 : ∀ k i : Fin 2, 0 ≤ unitStep k i ∧ unitStep k i ≤ 1 := by
    intro k i; fin_cases k <;> fin_cases i <;> simp [unitStep]
  rcases h with h | h
  all_goals
    have h' := h_in X hX h
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def] at h'
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩
    all_goals
      have a := h'.1 i
      have b := h'.2 i
      have c := s0 i
      have d := s1 e.2 i
      simp only [Pi.add_apply, Pi.sub_apply] at a b
      omega

/-- The edges of the arc whose value is neither `0` nor `1` are paid for by `D_*`. -/
private lemma bad_card (h_in : disk_inside) (hX : X.Good) :
    ((((Finset.range X.n).filter fun j =>
      ¬ (flowZ X.A (X.c j) (X.d j) = 0 ∨ flowZ X.A (X.c j) (X.d j) = 1)).card : ℕ) : ℤ) ≤ X.Dstar := by
  classical
  set Bad := (Finset.range X.n).filter fun j =>
    ¬ (flowZ X.A (X.c j) (X.d j) = 0 ∨ flowZ X.A (X.c j) (X.d j) = 1) with hBad
  have hlt : ∀ j ∈ Bad, j < X.n := fun j hj => Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  have hinj : Set.InjOn (fun j => edgeOf (X.c j) (X.d j)) Bad := by
    intro j hj k hk h
    have hj' := hlt j hj
    have hk' := hlt k hk
    have mem : ∀ i, i ≤ X.n → i ∈ Set.Iic X.n := fun i hi => hi
    rcases edgeOf_eq h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hX.inj (mem j hj'.le) (mem k hk'.le) h1
    · have a : k = j + 1 := hX.inj (mem k hk'.le) (mem (j + 1) hj') (by rw [h1, hX.next j hj'])
      have b : k + 1 = j := hX.inj (mem (k + 1) hk') (mem j hj'.le)
        (by rw [hX.next k hk', h1, h2, step_step_add_two])
      omega
  calc (Bad.card : ℤ) = ∑ _j ∈ Bad, (1 : ℤ) := by simp
    _ ≤ ∑ j ∈ Bad, ((X.d0 (edgeOf (X.c j) (X.d j)) : ℤ) + X.d1 (edgeOf (X.c j) (X.d j))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := hX.charge j (hlt j hj)
        have h2 := (Finset.mem_filter.1 hj).2
        omega
    _ = ∑ e ∈ Bad.image (fun j => edgeOf (X.c j) (X.d j)), ((X.d0 e : ℤ) + X.d1 e) :=
        (Finset.sum_image (f := fun e => (X.d0 e : ℤ) + X.d1 e) hinj).symm
    _ ≤ X.Dstar := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => by positivity
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
        have hm := arc_meets hX (hlt j hj)
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_Icc.2 (base_mem h_in hX hm), Finset.mem_univ _⟩, hm⟩

end J2h

open J2h in
/-- The marks: each is a turn, or touches a value outside `{0, 1}`, or changes one of the two lists. -/
theorem marksLe_of (h_in : disk_inside) : marksLe := by
  classical
  intro X hX H hH
  have hbad := bad_card h_in hX
  set Bad := (Finset.range X.n).filter fun j =>
    ¬ (flowZ X.A (X.c j) (X.d j) = 0 ∨ flowZ X.A (X.c j) (X.d j) = 1) with hBad
  set dv : ℕ → ℤ := fun i =>
    |H (Loop.face (X.c (i + 1)) (X.d (i + 1))) - H (Loop.face (X.c i) (X.d i))| +
      |H (Loop.face (X.c (i + 1)) (X.d (i + 1) - 1)) - H (Loop.face (X.c i) (X.d i - 1))| with hdv
  have hflow : ∀ j < X.n, flowZ X.A (X.c j) (X.d j) =
      H (Loop.face (X.c j) (X.d j)) - H (Loop.face (X.c j) (X.d j - 1)) :=
    fun j hj => flow_eq hH _ _ (arc_meets hX hj)
  have hsub : X.marks ⊆ X.corners ∪ (Bad ∪ Bad.image (· + 1)) ∪
      (Finset.Ioo 0 X.n).filter (fun j => 1 ≤ dv (j - 1)) := by
    intro j hj
    obtain ⟨hj, hM⟩ := Finset.mem_filter.1 hj
    have hj' := Finset.mem_Ioo.1 hj
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases hc : X.Corner j
    · exact Or.inl (Or.inl (Finset.mem_filter.2 ⟨hj, hc⟩))
    by_cases hb : j ∈ Bad
    · exact Or.inl (Or.inr (Or.inl hb))
    by_cases hb' : j - 1 ∈ Bad
    · exact Or.inl (Or.inr (Or.inr (Finset.mem_image.2 ⟨j - 1, hb', by omega⟩)))
    refine Or.inr (Finset.mem_filter.2 ⟨hj, ?_⟩)
    have hjj : j - 1 + 1 = j := by omega
    have v1 : flowZ X.A (X.c j) (X.d j) = 0 ∨ flowZ X.A (X.c j) (X.d j) = 1 := by
      by_contra h
      exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj'.2, h⟩)
    have v0 : flowZ X.A (X.c (j - 1)) (X.d (j - 1)) = 0 ∨ flowZ X.A (X.c (j - 1)) (X.d (j - 1)) = 1 := by
      by_contra h
      exact hb' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
    simp only [hdv, hjj]
    rcases hM with h | ⟨hs, h, -⟩ | h
    · have e1 := hflow j hj'.2
      have e0 := hflow (j - 1) (by omega)
      have ne : flowZ X.A (X.c j) (X.d j) ≠ flowZ X.A (X.c (j - 1)) (X.d (j - 1)) := by
        intro he
        apply h
        omega
      by_contra hlt
      have a := abs_nonneg (H (Loop.face (X.c j) (X.d j)) - H (Loop.face (X.c (j - 1)) (X.d (j - 1))))
      have b := abs_nonneg (H (Loop.face (X.c j) (X.d j - 1)) - H (Loop.face (X.c (j - 1)) (X.d (j - 1) - 1)))
      have a0 := abs_eq_zero.1 (show |H (Loop.face (X.c j) (X.d j)) -
        H (Loop.face (X.c (j - 1)) (X.d (j - 1)))| = 0 by omega)
      have b0 := abs_eq_zero.1 (show |H (Loop.face (X.c j) (X.d j - 1)) -
        H (Loop.face (X.c (j - 1)) (X.d (j - 1) - 1))| = 0 by omega)
      omega
    · have hin : X.c j ∈ X.inside := hX.ends.2.2 j hj'.1 hj'.2
      rw [flow_eq hH _ _ (meets_of_inside X hin _), add_sub_cancel_right] at h
      have hstep : X.c j = X.c (j - 1) + step (X.d (j - 1)) := by
        have := hX.next (j - 1) (by omega)
        rwa [hjj] at this
      have hf : Loop.face (X.c j) (X.d j + 1) = Loop.face (X.c (j - 1)) (X.d (j - 1)) := by
        rw [hs, hstep, Loop.face_step]
      have hne : H (Loop.face (X.c j) (X.d j)) - H (Loop.face (X.c (j - 1)) (X.d (j - 1))) ≠ 0 := by
        rw [← hf]
        omega
      have a := abs_pos.2 hne
      have b := abs_nonneg (H (Loop.face (X.c j) (X.d j - 1)) - H (Loop.face (X.c (j - 1)) (X.d (j - 1) - 1)))
      omega
    · exact absurd h hc
  have hvar : ((((Finset.Ioo 0 X.n).filter fun j => 1 ≤ dv (j - 1)).card : ℕ) : ℤ) ≤
      leftVar X H + rightVar X H := by
    have him : Finset.Ioo 0 X.n = (Finset.range (X.n - 1)).image (· + 1) := by
      ext j
      rw [Finset.mem_Ioo, Finset.mem_image]
      constructor
      · intro h
        exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
      · rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        omega
    have hsum : leftVar X H + rightVar X H = ∑ j ∈ Finset.Ioo 0 X.n, dv (j - 1) := by
      rw [him, Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
      simp only [Nat.add_sub_cancel]
      unfold leftVar rightVar
      rw [← Finset.sum_add_distrib]
    rw [hsum, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    have : 0 ≤ dv (j - 1) := add_nonneg (abs_nonneg _) (abs_nonneg _)
    split_ifs with h <;> omega
  have hc := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (X.corners ∪ (Bad ∪ Bad.image (· + 1)))
    ((Finset.Ioo 0 X.n).filter fun j => 1 ≤ dv (j - 1))
  have u2 := Finset.card_union_le X.corners (Bad ∪ Bad.image (· + 1))
  have u3 := Finset.card_union_le Bad (Bad.image (· + 1))
  have u4 : (Bad.image (· + 1)).card ≤ Bad.card := Finset.card_image_le
  omega

end FinalRotors

#print axioms FinalRotors.cornerCount_of
#print axioms FinalRotors.marksLe_of
