/-
Symmetry in final rotors, the disk lemma: the variation of the two face lists.

`variationLeft` from the pairing and `leftRuns`: each level between the least and the largest value on the
left list is counted once per change, and there are at most `B` such levels. `variationRight` from
`variationLeft` by the exchange `A` to `A - Ct`, `Ct` to `-Ct`, `η0` and `η1` swapped and the
arc reversed; `d0`, `d1` stay, since the charge condition only takes their sum on the arc.

Here the statements on the disk, `leftRuns` and `streamRange` are hypotheses.
-/
import FinalRotors.J2b

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace J2g

/-! ### Counting levels -/

lemma card_levels_le (T : Finset ℤ) (a b : ℤ) :
    ((T.filter fun t => ¬ (t < a ↔ t < b)).card : ℤ) ≤ |a - b| := by
  have h : (T.filter fun t => ¬ (t < a ↔ t < b)) ⊆ Finset.Ico (min a b) (max a b) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_Ico]
    omega
  have h' := Finset.card_le_card h
  rw [Int.card_Ico] at h'
  have : max a b - min a b = |a - b| := max_sub_min_eq_abs' a b
  have := abs_nonneg (a - b)
  omega

lemma card_levels_eq {lo hi a b : ℤ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    (((Finset.Ico lo hi).filter fun t => ¬ (t < a ↔ t < b)).card : ℤ) = |a - b| := by
  have h : ((Finset.Ico lo hi).filter fun t => ¬ (t < a ↔ t < b)) = Finset.Ico (min a b) (max a b) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
    omega
  rw [h, Int.card_Ico]
  have : max a b - min a b = |a - b| := max_sub_min_eq_abs' a b
  have := abs_nonneg (a - b)
  omega

lemma card_between_le (T : Finset ℤ) (a b : ℤ) :
    ((T.filter fun t => a ≤ t ∧ t < b).card : ℤ) ≤ max (b - a) 0 := by
  have h : (T.filter fun t => a ≤ t ∧ t < b) ⊆ Finset.Ico a b := by
    intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_Ico.2 ht.2
  have h' := Finset.card_le_card h
  rw [Int.card_Ico] at h'
  omega

/-- A word changes its letter at most twice for each of its runs. -/
lemma changes_le (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((Finset.range m).filter fun j => ¬ (P j ↔ P (j + 1))).card + (if P m then 1 else 0)
      ≤ 2 * ((Finset.range (m + 1)).filter fun j => P j ∧ (j = 0 ∨ ¬ P (j - 1))).card := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Finset.range_one, Finset.filter_singleton]
    by_cases h : P 0 <;> simp [h]
  | succ m ih =>
    rw [Finset.range_add_one (n := m), Finset.filter_insert]
    rw [Finset.range_add_one (n := m + 1), Finset.filter_insert]
    have n1 : m ∉ (Finset.range m).filter fun j => ¬ (P j ↔ P (j + 1)) := by simp
    have n2 : m + 1 ∉ (Finset.range (m + 1)).filter fun j => P j ∧ (j = 0 ∨ ¬ P (j - 1)) := by simp
    have e : (m + 1 = 0 ∨ ¬ P (m + 1 - 1)) ↔ ¬ P m := by
      rw [Nat.add_sub_cancel]
      exact ⟨fun h => h.resolve_left (Nat.succ_ne_zero m), Or.inr⟩
    by_cases h0 : P m <;> by_cases h1 : P (m + 1) <;>
      simp only [h0, h1, e, iff_true, iff_false, iff_self, not_true, not_false_eq_true, and_true,
        and_false, false_and, if_true, if_false, Finset.card_insert_of_notMem n1,
        Finset.card_insert_of_notMem n2] at ih ⊢ <;> omega

/-! ### Flows -/

lemma abs_flowZ (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) :
    |flowZ F x d| = |F (edgeOf x d).2 (edgeOf x d).1| := by
  have hd4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hd4 d with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact abs_neg _
  · exact abs_neg _

lemma flowZ_congr {F G : Fin 2 → Z2 → ℤ} {x : Z2} {d : Fin 4}
    (h : F (edgeOf x d).2 (edgeOf x d).1 = G (edgeOf x d).2 (edgeOf x d).1) : flowZ F x d = flowZ G x d := by
  have hd4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hd4 d with rfl | rfl | rfl | rfl
  · exact h
  · exact h
  · exact congrArg Neg.neg h
  · exact congrArg Neg.neg h

lemma flowZ_sub (F G : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) :
    flowZ (fun i y => F i y - G i y) x d = flowZ F x d - flowZ G x d := by
  unfold flowZ
  split_ifs <;> ring

lemma flowZ_neg (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) :
    flowZ (fun i y => -F i y) x d = -flowZ F x d := by
  unfold flowZ
  split_ifs <;> ring

/-! ### The arc -/

variable {X : DiskData}

lemma arc_meets (hX : X.Good) {j : ℕ} (hj : j < X.n) : X.meets (edgeOf (X.c j) (X.d j)) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have h1 : X.c 1 ∈ X.inside := hX.ends.2.2 1 Nat.one_pos (by have := hX.two; omega)
    have h2 := meets_of_inside X h1 (X.d 0 + 2)
    have h3 : X.c 1 = X.c 0 + step (X.d 0) := hX.next 0 hj
    rwa [h3, edgeOf_rev] at h2
  · exact meets_of_inside X (hX.ends.2.2 j h hj) _

/-- The two faces beside an edge of the arc are faces of the closed disk. -/
lemma arc_faces (hX : X.Good) {j : ℕ} (hj : j < X.n) :
    Loop.face (X.c j) (X.d j) ∈ X.closedFaces ∧ Loop.face (X.c j) (X.d j - 1) ∈ X.closedFaces := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have h1 : X.c 1 ∈ X.inside := hX.ends.2.2 1 Nat.one_pos (by have := hX.two; omega)
    have h3 : X.c 1 = X.c 0 + step (X.d 0) := hX.next 0 hj
    refine ⟨⟨X.c 1, h1, X.d 0 + 1, ?_⟩, ⟨X.c 1, h1, X.d 0 + 2, ?_⟩⟩
    · rw [h3, Loop.face_step]
    · rw [h3, face_rev]
  · have h1 := hX.ends.2.2 j h hj
    exact ⟨⟨_, h1, _, rfl⟩, ⟨_, h1, _, rfl⟩⟩

lemma arc_edge_inj (hX : X.Good) :
    Set.InjOn (fun j => edgeOf (X.c j) (X.d j)) (Finset.range X.n : Set ℕ) := by
  intro j hj k hk h
  rw [Finset.coe_range, Set.mem_Iio] at hj hk
  rcases edgeOf_eq h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hX.inj (Set.mem_Iic.2 hj.le) (Set.mem_Iic.2 hk.le) h1
  · exfalso
    have a : k = j + 1 := by
      rw [← hX.next j hj] at h1
      exact hX.inj (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 (show j + 1 ≤ X.n by omega)) h1
    have b : X.c (k + 1) = X.c j := by rw [hX.next k hk, h1, h2, step_step_add_two]
    have := hX.inj (Set.mem_Iic.2 (show k + 1 ≤ X.n by omega)) (Set.mem_Iic.2 hj.le) b
    omega

/-- The edges that meet the disk lie in the box. -/
lemma mem_meeting (h_in : disk_inside) (hX : X.Good) {x : Z2} {d : Fin 4} (hm : X.meets (edgeOf x d)) :
    edgeOf x d ∈ X.meeting := by
  classical
  rw [DiskData.meeting, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨Finset.mem_Icc.2 ?_, Finset.mem_univ _⟩, hm⟩
  rcases edgeOf_ends x d with ⟨a, -⟩ | ⟨a, -⟩
  · rw [a]
    exact box_of_meets h_in hX hm
  · rw [a]
    refine box_of_meets h_in hX (d := d + 2) ?_
    rw [edgeOf_rev]
    exact hm

lemma crossed_meets (h_cr : disk_crossed) {e : Z2 × Fin 2} (he : e ∈ X.crossed) : X.meets e := by
  have h := (h_cr X e).1 he
  unfold DiskData.meets
  by_contra hc
  rw [not_or] at hc
  exact h ⟨fun a => absurd a hc.1, fun a => absurd a hc.2⟩

/-! ### The left list -/

lemma leftVar_le (h_pair : pairing) (h_runs : leftRuns) (h_in : disk_inside) (h_cr : disk_crossed)
    (h_arc : disk_arc) (hX : X.Good) {H : Z2 → ℤ} (hH : IsStreamZ X H)
    (hR : ∀ f ∈ X.closedFaces, ∀ g ∈ X.closedFaces, H f - H g ≤ X.B) :
    leftVar X H ≤ 10 * X.B + 4 * X.Dstar := by
  classical
  have hn := hX.two
  set L : ℕ → ℤ := fun j => H (Loop.face (X.c j) (X.d j)) with hL
  set R : ℕ → ℤ := fun j => H (Loop.face (X.c j) (X.d j - 1)) with hRdef
  have ne : (Finset.range X.n).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  set lo := (Finset.range X.n).inf' ne L with hlo
  set hi := (Finset.range X.n).sup' ne L with hhi
  set T := Finset.Ico lo hi with hT
  have bounds : ∀ j < X.n, lo ≤ L j ∧ L j ≤ hi := fun j hj =>
    ⟨Finset.inf'_le L (Finset.mem_range.2 hj), Finset.le_sup' L (Finset.mem_range.2 hj)⟩
  have hTB : (T.card : ℤ) ≤ X.B := by
    obtain ⟨j1, h1, e1⟩ := Finset.exists_mem_eq_sup' ne L
    obtain ⟨j2, h2, e2⟩ := Finset.exists_mem_eq_inf' ne L
    have := hR _ (arc_faces hX (Finset.mem_range.1 h1)).1 _ (arc_faces hX (Finset.mem_range.1 h2)).1
    have := (bounds 0 (by omega)).1.trans (bounds 0 (by omega)).2
    rw [hT, Int.card_Ico, hlo, hhi, e1, e2] at *
    simp only [hL] at *
    omega
  -- the variation, level by level
  have hvar : leftVar X H
      = ∑ t ∈ T, (((Finset.range (X.n - 1)).filter fun j => ¬ (t < L j ↔ t < L (j + 1))).card : ℤ) := by
    have h1 : leftVar X H = ∑ j ∈ Finset.range (X.n - 1),
        (((T.filter fun t => ¬ (t < L j ↔ t < L (j + 1))).card : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hT, card_levels_eq (bounds j (by omega)) (bounds (j + 1) (by omega)), abs_sub_comm]
    rw [h1]
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hlevel : ∀ t ∈ T, (((Finset.range (X.n - 1)).filter fun j => ¬ (t < L j ↔ t < L (j + 1))).card : ℤ)
      ≤ 8 + 2 * (bt X H t : ℤ) + 4 * (gt X H t : ℤ) + 4 * (mt X H t : ℤ) := by
    intro t _
    have h1 := changes_le (fun j => t < L j) (X.n - 1)
    rw [show X.n - 1 + 1 = X.n by omega] at h1
    have h2 := h_runs X hX H hH t (h_pair X hX H hH t)
    have h3 : ((Finset.range X.n).filter fun j => t < L j ∧ (j = 0 ∨ ¬ t < L (j - 1))).card
        ≤ 4 + bt X H t + 2 * gt X H t + 2 * mt X H t := by
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) h2
      ext j
      simp only [Finset.mem_filter]
      exact Iff.rfl
    omega
  -- the three sums
  have hb : ∑ t ∈ T, (bt X H t : ℤ) ≤ X.B := by
    have h1 : ∑ t ∈ T, (bt X H t : ℤ) = ∑ e ∈ X.crossed,
        ((T.filter fun t => ¬ (t < H (leftFace e) ↔ t < H (rightFace e))).card : ℤ) := by
      simp only [bt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hH e (crossed_meets h_cr he)]
    exact card_levels_le _ _ _
  set G := X.meeting.filter fun e => X.C e.2 e.1 = 0 ∧ 0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1 with hG
  have hg : ∑ t ∈ T, (gt X H t : ℤ) ≤ ∑ e ∈ G, (X.d0 e : ℤ) := by
    have h0 : ∀ t, gt X H t
        = (G.filter fun e => ¬ (t < H (leftFace e) ↔ t < H (rightFace e))).card := by
      intro t
      unfold gt
      rw [hG, Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun e _ => ?_
      tauto
    have h1 : ∑ t ∈ T, (gt X H t : ℤ) = ∑ e ∈ G,
        ((T.filter fun t => ¬ (t < H (leftFace e) ↔ t < H (rightFace e))).card : ℤ) := by
      simp only [h0, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hG, Finset.mem_filter, DiskData.meeting, Finset.mem_filter] at he
    obtain ⟨⟨-, hm⟩, hc, hp⟩ := he
    refine (card_levels_le _ _ _).trans ?_
    rw [← hH e hm]
    exact hX.off e hm hc hp
  have hmsum : ∑ t ∈ T, (mt X H t : ℤ) ≤ ∑ j ∈ Finset.range X.n,
      ((X.d0 (edgeOf (X.c j) (X.d j)) : ℤ) + X.d1 (edgeOf (X.c j) (X.d j))) := by
    have h1 : ∑ t ∈ T, (mt X H t : ℤ) = ∑ j ∈ Finset.range X.n, ((T.filter fun t => L j ≤ t ∧ t < R j).card : ℤ) := by
      simp only [mt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have ha : flowZ X.A (X.c j) (X.d j) = L j - R j := flowZ_stream hH (arc_meets hX hj)
    have hch := hX.charge j hj
    have := card_between_le T (L j) (R j)
    omega
  have hD : ∑ e ∈ G, (X.d0 e : ℤ) + ∑ j ∈ Finset.range X.n,
      ((X.d0 (edgeOf (X.c j) (X.d j)) : ℤ) + X.d1 (edgeOf (X.c j) (X.d j))) ≤ X.Dstar := by
    set E := (Finset.range X.n).image fun j => edgeOf (X.c j) (X.d j) with hE
    have hsum : ∑ j ∈ Finset.range X.n, ((X.d0 (edgeOf (X.c j) (X.d j)) : ℤ) + X.d1 (edgeOf (X.c j) (X.d j)))
        = ∑ e ∈ E, ((X.d0 e : ℤ) + X.d1 e) := by
      rw [hE, Finset.sum_image (arc_edge_inj hX)]
    have hdis : Disjoint G E := by
      rw [Finset.disjoint_left]
      intro e he he'
      rw [hG, Finset.mem_filter] at he
      rw [hE, Finset.mem_image] at he'
      obtain ⟨j, hj, rfl⟩ := he'
      rw [Finset.mem_range] at hj
      exact ((h_arc X hX).2.1 _ _).2 ⟨j, hj, rfl⟩ he.2.1
    have hsub : G ∪ E ⊆ X.meeting := by
      refine Finset.union_subset (Finset.filter_subset _ _) fun e he => ?_
      rw [hE, Finset.mem_image] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact mem_meeting h_in hX (arc_meets hX (Finset.mem_range.1 hj))
    have h1 : ∑ e ∈ G, (X.d0 e : ℤ) ≤ ∑ e ∈ G, ((X.d0 e : ℤ) + X.d1 e) :=
      Finset.sum_le_sum fun e _ => le_add_of_nonneg_right (Int.natCast_nonneg _)
    have h2 : ∑ e ∈ G ∪ E, ((X.d0 e : ℤ) + X.d1 e) ≤ X.Dstar :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by positivity
    rw [Finset.sum_union hdis] at h2
    rw [hsum]
    omega
  have total := Finset.sum_le_sum hlevel
  rw [← hvar] at total
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at total
  omega

/-! ### The exchange -/

/-- `A` to `A - Ct`, `Ct` to `-Ct`, `η0` and `η1` swapped, the arc reversed. -/
def exch (X : DiskData) : DiskData where
  p := X.p
  q := X.q
  m := X.m
  nz := X.nz
  Γ := X.Γ
  n := X.n
  c := fun j => X.c (X.n - j)
  d := fun j => X.d (X.n - 1 - j) + 2
  A := fun i x => X.A i x - X.Ct i x
  Ct := fun i x => -X.Ct i x
  η0 := X.η1
  η1 := X.η0
  d0 := X.d0
  d1 := X.d1

/-- An edge of the reversed arc is an edge of the arc. -/
lemma exch_edge (hX : X.Good) {j : ℕ} (hj : j < X.n) :
    edgeOf ((exch X).c j) ((exch X).d j) = edgeOf (X.c (X.n - 1 - j)) (X.d (X.n - 1 - j)) := by
  show edgeOf (X.c (X.n - j)) (X.d (X.n - 1 - j) + 2) = _
  have h := hX.next (X.n - 1 - j) (by omega)
  rw [show X.n - 1 - j + 1 = X.n - j by omega] at h
  rw [h, edgeOf_rev]

lemma exch_C (hX : X.Good) (i : Fin 2) (x : Z2) : (exch X).C i x = -X.C i x := by
  unfold DiskData.C
  show ∑ j ∈ Finset.range X.n, _ = _
  rw [← Finset.sum_range_reflect (fun j => if edgeOf (X.c j) (X.d j) = (x, i)
    then (if X.d j = 0 ∨ X.d j = 1 then (1 : ℤ) else -1) else 0) X.n, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [exch_edge hX hj]
  have hs : ∀ a : Fin 4, (if a + 2 = 0 ∨ a + 2 = 1 then (1 : ℤ) else -1)
      = -(if a = 0 ∨ a = 1 then (1 : ℤ) else -1) := by decide
  show (if _ then (if X.d (X.n - 1 - j) + 2 = 0 ∨ X.d (X.n - 1 - j) + 2 = 1 then (1 : ℤ) else -1) else 0) = _
  split_ifs with h1 h2 h3 h3 <;>
    first
      | rfl
      | (have := hs (X.d (X.n - 1 - j)); simp_all)

lemma exch_good (h_arc : disk_arc) (hX : X.Good) : (exch X).Good := by
  have hn := hX.two
  have hflow : ∀ j < X.n, flowZ X.Ct (X.c j) (X.d j) = 1 := fun j hj => by
    rw [flowZ_congr (hX.ctEq _ (arc_meets hX hj))]
    exact (h_arc X hX).1 j hj
  constructor
  · exact hn
  · intro j hj
    change j < X.n at hj
    show X.c (X.n - (j + 1)) = X.c (X.n - j) + step (X.d (X.n - 1 - j) + 2)
    have h := hX.next (X.n - 1 - j) (by omega)
    rw [show X.n - 1 - j + 1 = X.n - j by omega] at h
    rw [show X.n - (j + 1) = X.n - 1 - j by omega, h, step_step_add_two]
  · intro a ha b hb h
    change a ∈ Set.Iic X.n at ha
    change b ∈ Set.Iic X.n at hb
    rw [Set.mem_Iic] at ha hb
    have := hX.inj (Set.mem_Iic.2 (Nat.sub_le X.n a)) (Set.mem_Iic.2 (Nat.sub_le X.n b)) h
    omega
  · exact hX.box
  · refine ⟨?_, ?_, fun j h0 hj => ?_⟩
    · show X.c (X.n - 0) ∉ X.inside
      rw [Nat.sub_zero]
      exact hX.ends.2.1
    · show X.c (X.n - X.n) ∉ X.inside
      rw [Nat.sub_self]
      exact hX.ends.1
    · change j < X.n at hj
      exact hX.ends.2.2 (X.n - j) (by omega) (by omega)
  · refine ⟨?_, ?_⟩
    · rw [exch_edge hX (show 0 < X.n by omega), Nat.sub_zero]
      exact hX.cut.2
    · show edgeOf ((exch X).c (X.n - 1)) ((exch X).d (X.n - 1)) ∈ X.crossed
      rw [exch_edge hX (show X.n - 1 < X.n by omega), Nat.sub_self]
      exact hX.cut.1
  · intro v hv
    change v ∈ Set.Icc X.p X.q at hv
    show ∑ k : Fin 4, flowZ (fun i x => X.A i x - X.Ct i x) v k = 0
    simp only [flowZ_sub, Finset.sum_sub_distrib]
    rw [hX.sol v hv, hX.solCt v hv, sub_zero]
  · intro v hv
    change v ∈ Set.Icc X.p X.q at hv
    show ∑ k : Fin 4, flowZ (fun i x => -X.Ct i x) v k = 0
    simp only [flowZ_neg, Finset.sum_neg_distrib]
    rw [hX.solCt v hv, neg_zero]
  · intro e he
    show -X.Ct e.2 e.1 = (exch X).C e.2 e.1
    rw [exch_C hX, hX.ctEq e he]
  · exact hX.noACt
  · have : (fun i x => (exch X).A i x - (exch X).Ct i x) = X.A := by
      funext i x
      show X.A i x - X.Ct i x - -X.Ct i x = X.A i x
      ring
    rw [this]
    exact hX.noA
  · exact hX.half1
  · exact hX.half
  · intro e he
    show X.η0 e.2 e.1 = X.η1 e.2 e.1 + ((exch X).C e.2 e.1 : ℝ)
    rw [exch_C hX, hX.diff e he]
    push_cast
    ring
  · exact hX.ccw1
  · exact hX.ccw0
  · intro e he hc hp
    change X.meets e at he
    rw [exch_C hX, neg_eq_zero] at hc
    have hct : X.Ct e.2 e.1 = 0 := by rw [hX.ctEq e he, hc]
    have hA : (exch X).A e.2 e.1 = X.A e.2 e.1 := by
      show X.A e.2 e.1 - X.Ct e.2 e.1 = _
      rw [hct, sub_zero]
    have hη : (exch X).η0 e.2 e.1 = X.η0 e.2 e.1 := by
      show X.η1 e.2 e.1 = _
      rw [hX.diff e he, hc, Int.cast_zero, add_zero]
    rw [hA] at hp ⊢
    rw [hη] at hp
    exact hX.off e he hc hp
  · intro j hj
    change j < X.n at hj
    have hm : X.n - 1 - j < X.n := by omega
    have hflow' : flowZ (exch X).A ((exch X).c j) ((exch X).d j)
        = 1 - flowZ X.A (X.c (X.n - 1 - j)) (X.d (X.n - 1 - j)) := by
      have h := hX.next (X.n - 1 - j) hm
      rw [show X.n - 1 - j + 1 = X.n - j by omega] at h
      show flowZ (fun i x => X.A i x - X.Ct i x) (X.c (X.n - j)) (X.d (X.n - 1 - j) + 2) = _
      rw [h, flowZ_rev, flowZ_sub, hflow _ hm, neg_sub]
    rw [hflow', exch_edge hX hj]
    show _ ≤ (X.d0 (edgeOf (X.c (X.n - 1 - j)) (X.d (X.n - 1 - j))) : ℤ)
      + X.d1 (edgeOf (X.c (X.n - 1 - j)) (X.d (X.n - 1 - j)))
    have := hX.charge (X.n - 1 - j) hm
    omega

/-- The boundary budget grows by at most two, for the two end edges of the arc. -/
lemma exch_B (h_cr : disk_crossed) (h_arc : disk_arc) (hX : X.Good) : (exch X).B ≤ X.B + 2 := by
  classical
  have hn := hX.two
  have h1 : (exch X).B ≤ X.B + ∑ e ∈ X.crossed, |X.C e.2 e.1| := by
    unfold DiskData.B
    show ∑ e ∈ X.crossed, |X.A e.2 e.1 - X.Ct e.2 e.1| ≤ _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hX.ctEq e (crossed_meets h_cr he)]
    exact abs_sub _ _
  set E : ℕ → Z2 × Fin 2 := fun j => edgeOf (X.c j) (X.d j) with hE
  have hone : ∀ j < X.n, |X.C (E j).2 (E j).1| = 1 := fun j hj => by
    rw [hE, ← abs_flowZ, (h_arc X hX).1 j hj, abs_one]
  have h2 : ∑ e ∈ X.crossed, |X.C e.2 e.1| ≤ ∑ e ∈ ({E 0, E (X.n - 1)} : Finset _), |X.C e.2 e.1| := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => abs_nonneg _
    rw [Finset.mem_filter, abs_ne_zero] at he
    obtain ⟨j, hj, h⟩ := ((h_arc X hX).2.1 _ _).1 he.2
    have h' : E j = e := h
    have hc : j = 0 ∨ j = X.n - 1 := ((h_arc X hX).2.2.2 j hj).1 (by rw [show edgeOf (X.c j) (X.d j) = e from h']; exact he.1)
    rw [Finset.mem_insert, Finset.mem_singleton, ← h']
    rcases hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h3 : ∑ e ∈ ({E 0, E (X.n - 1)} : Finset _), |X.C e.2 e.1| ≤ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun e he => ?_).trans ?_
    · rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact (hone 0 (by omega)).le
      · exact (hone _ (by omega)).le
    · rw [nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_two
  omega

/-- Going round a vertex, a function that only jumps at `o` and `r` agrees before `o` and at `r`. -/
lemma round_eq (f : Fin 4 → ℤ) (o r : Fin 4) (h : o ≠ r) (hf : ∀ q, q ≠ o → q ≠ r → f q = f (q - 1)) :
    f (o - 1) = f r := by
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  rw [show (0 : Fin 4) - 1 = 3 by decide] at h0
  rw [show (1 : Fin 4) - 1 = 0 by decide] at h1
  rw [show (2 : Fin 4) - 1 = 1 by decide] at h2
  rw [show (3 : Fin 4) - 1 = 2 by decide] at h3
  have hd4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have e0 : (0 : Fin 4) - 1 = 3 := by decide
  have e1 : (1 : Fin 4) - 1 = 0 := by decide
  have e2 : (2 : Fin 4) - 1 = 1 := by decide
  have e3 : (3 : Fin 4) - 1 = 2 := by decide
  rcases hd4 o with rfl | rfl | rfl | rfl <;> rcases hd4 r with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [ne_eq, not_false_eq_true, forall_const,
      IsEmpty.forall_iff, e0, e1, e2, e3] at h h0 h1 h2 h3 ⊢ <;> omega

lemma rightVar_le (h_left : variationLeft) (h_st : streamRange) (h_cr : disk_crossed) (h_arc : disk_arc)
    (hX : X.Good) {H : Z2 → ℤ} (hH : IsStreamZ X H)
    (hR : ∀ f ∈ X.closedFaces, ∀ g ∈ X.closedFaces, H f - H g ≤ X.B) :
    rightVar X H ≤ 30 * X.B + 4 * X.Dstar := by
  have hn := hX.two
  have hD : 0 ≤ X.Dstar := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ X.B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases eq_or_lt_of_le hB with hB0 | hB1
  · have : rightVar X H = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have f1 := (arc_faces hX (show j < X.n by omega)).2
      have f2 := (arc_faces hX (show j + 1 < X.n by omega)).2
      have a := hR _ f1 _ f2
      have b := hR _ f2 _ f1
      rw [abs_eq_zero]
      omega
    omega
  have hX' := exch_good h_arc hX
  obtain ⟨H', hH', hR'⟩ := h_st _ hX'
  have hl : leftVar (exch X) H' ≤ 10 * (exch X).B + 4 * X.Dstar := h_left _ hX' H' hH' hR'
  have hB' := exch_B h_cr h_arc hX
  set R : ℕ → ℤ := fun j => H (Loop.face (X.c j) (X.d j - 1)) with hRdef
  set R' : ℕ → ℤ := fun j => H' (Loop.face (X.c j) (X.d j - 1)) with hR'def
  -- the difference of the streams is a stream of `C`, constant on the right list
  have step_eq : ∀ j, j + 1 < X.n → R (j + 1) - R j = R' (j + 1) - R' j := by
    intro j hj
    have hv : X.c (j + 1) ∈ X.inside := hX.ends.2.2 _ (Nat.succ_pos j) hj
    have hor : X.d (j + 1) ≠ X.d j + 2 := arc_no_reversal hX (Nat.succ_pos j) hj
    have e : Loop.face (X.c (j + 1)) (X.d j + 2) = Loop.face (X.c j) (X.d j - 1) := by
      rw [hX.next j (by omega), face_rev]
    have key := round_eq (fun q => H (Loop.face (X.c (j + 1)) q) - H' (Loop.face (X.c (j + 1)) q))
      (X.d (j + 1)) (X.d j + 2) hor (fun q hqo hqr => by
        have hm : X.meets (edgeOf (X.c (j + 1)) q) := meets_of_inside X hv q
        have a : flowZ X.A (X.c (j + 1)) q
            = H (Loop.face (X.c (j + 1)) q) - H (Loop.face (X.c (j + 1)) (q - 1)) := flowZ_stream hH hm
        have b : flowZ (fun i x => X.A i x - X.Ct i x) (X.c (j + 1)) q
            = H' (Loop.face (X.c (j + 1)) q) - H' (Loop.face (X.c (j + 1)) (q - 1)) :=
          flowZ_stream (X := exch X) hH' hm
        have hC : X.C (edgeOf (X.c (j + 1)) q).2 (edgeOf (X.c (j + 1)) q).1 = 0 := by
          by_contra hne
          obtain ⟨i, hi, h⟩ := ((h_arc X hX).2.1 _ _).1 hne
          have : OnArc X (X.c (j + 1)) q := ⟨i, hi, h⟩
          rw [onArc_iff hX (Nat.succ_pos j) hj] at this
          rcases this with h | h
          · exact hqo h
          · exact hqr h
        have c : flowZ X.Ct (X.c (j + 1)) q = 0 := by
          have := hX.ctEq _ hm
          rw [hC] at this
          rw [flowZ_congr (G := fun _ _ => 0) this]
          unfold flowZ
          split_ifs <;> simp
        rw [flowZ_sub, c, sub_zero, a] at b
        show H _ - H' _ = H _ - H' _
        omega)
    simp only [e] at key
    simp only [hRdef, hR'def]
    omega
  have heq : rightVar X H = leftVar (exch X) H' := by
    have h1 : rightVar X H = ∑ j ∈ Finset.range (X.n - 1), |R' (j + 1) - R' j| := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact congrArg _ (step_eq j (by omega))
    have hface : ∀ j < X.n, H' (Loop.face ((exch X).c j) ((exch X).d j)) = R' (X.n - 1 - j) := by
      intro j hj
      have h := hX.next (X.n - 1 - j) (by omega)
      rw [show X.n - 1 - j + 1 = X.n - j by omega] at h
      show H' (Loop.face (X.c (X.n - j)) (X.d (X.n - 1 - j) + 2)) = _
      rw [h, face_rev]
    rw [h1, ← Finset.sum_range_reflect (fun j => |R' (j + 1) - R' j|) (X.n - 1)]
    show _ = ∑ j ∈ Finset.range (X.n - 1), _
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hface j (by omega), hface (j + 1) (by omega), abs_sub_comm,
      show X.n - 1 - 1 - j + 1 = X.n - 1 - j by omega, show X.n - 1 - 1 - j = X.n - 1 - (j + 1) by omega]
  omega

end J2g

/-- The variation of the left list. -/
theorem variationLeft_of (h_pair : pairing) (h_runs : leftRuns) (h_in : disk_inside) (h_cr : disk_crossed)
    (h_arc : disk_arc) : variationLeft := fun _ hX _ hH hR =>
  J2g.leftVar_le h_pair h_runs h_in h_cr h_arc hX hH hR

/-- The variation of the right list, by the exchange. -/
theorem variationRight_of (h_left : variationLeft) (h_st : streamRange) (h_cr : disk_crossed)
    (h_arc : disk_arc) : variationRight := fun _ hX _ hH hR =>
  J2g.rightVar_le h_left h_st h_cr h_arc hX hH hR

#print axioms variationLeft_of
#print axioms variationRight_of

end FinalRotors
