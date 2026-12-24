/-
`FiniteRangePiece` (line 93 of the text): the range is at most the number of sites which receive a
particle at the start plus the number of jumps, and almost surely a finite range forces a finite
number of jumps, for all added particles and sleepers at once.
-/
import LongRange.StageBModelPieces

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

namespace FiniteRange

/-- A move at another site which does not deliver to `x` leaves the state of `x`. -/
private lemma move_other {V : Type} [DecidableEq V] {a x : V} (m : Move V) (C : Conf V)
    (hax : x ≠ a) (hm : m ≠ some (some x)) : move a m C x = C x := by
  rcases m with _ | _ | j
  · simp [move, attempt, Function.update_of_ne hax]
  · simp [move, leave, Function.update_of_ne hax]
  · have hj : x ≠ j := by
      rintro rfl; exact hm rfl
    simp [move, jump, leave, Function.update_of_ne hax, Function.update_of_ne hj]

/-- A site with no active particle keeps its state until a particle is delivered to it. -/
private lemma unreached (hRun : RunPiece) {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V)
    (x : V) (hx : actives (η x) = 0) (l : List V) :
    TLegal (fun _ => 1) s η l → (∀ y j, j < l.count y → s y j ≠ some (some x)) →
      (mrun s η l).1 x = η x := by
  obtain ⟨-, hstep, hleg, -, -⟩ := hRun V s η
  induction l using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton l a ih =>
    intro hl hno
    obtain ⟨hl1, ha⟩ := (hleg _ l a).1 hl
    have h := ih hl1 fun y j hj => hno y j
      (hj.trans_le (by rw [List.count_append]; exact Nat.le_add_right _ _))
    have hax : x ≠ a := by
      rintro rfl
      rw [h, hx] at ha
      exact absurd ha (by simp)
    have hm : s a (l.count a) ≠ some (some x) := hno a _ (by simp)
    rw [hstep, ← h]
    exact move_other _ _ hax hm

/-- The range is at most the number of seeded sites plus the number of jumps. -/
private lemma range_le (hRun : RunPiece) (hCmp : ComparisonPiece) (hExt : ExtendPiece)
    (hBr : BridgePiece) (d : ℕ) (ins : Site d → ℕ → Step d) (a : Site d → Bool)
    (β : Site d →₀ ℕ) :
    range (addInit β a) ins ≤ (β.support.card : ℕ∞) + jumps (addInit β a) ins := by
  classical
  set η := addInit β a with hη
  obtain ⟨-, hleg, -, hrange⟩ := hBr d η ins
  rw [hrange]
  set s := ofSteps ins with hs
  have merge : ∀ F : Finset (Site d), (∀ x ∈ F, x ∈ visitedSites (fun _ => 1) s η) →
      ∃ L : List (Site d), TLegal (fun _ => 1) s η L ∧
        ∀ x ∈ F, β x = 0 → ∃ y j, j < L.count y ∧ s y j = some (some x) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      exact fun _ => ⟨[], fun k h => absurd h (Nat.not_lt_zero k), by simp⟩
    | insert x F _ ih =>
      intro hF
      obtain ⟨L, hL, hFL⟩ := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
      obtain ⟨l, hl, hact⟩ := hF x (Finset.mem_insert_self _ _)
      obtain ⟨m, hm, -, hcount⟩ := hExt hRun hCmp (Site d) (fun _ => 1) (fun _ => 1) s s η η l L
        (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => Or.inl rfl) (fun _ => le_rfl) hl hL
      refine ⟨L ++ m, hm, fun z hz hb => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · have hx : actives (η z) = 0 := by
          simp only [hη, addInit, ite_eq_left hb]
          split <;> rfl
        have h : ∃ y j, j < l.count y ∧ s y j = some (some z) := by
          by_contra h
          push Not at h
          rw [unreached hRun s η z hx l hl h, hx] at hact
          exact lt_irrefl 0 hact
        obtain ⟨y, j, hj, e⟩ := h
        exact ⟨y, j, hj.trans_le (hcount y), e⟩
      · obtain ⟨y, j, hj, e⟩ := hFL z hz hb
        exact ⟨y, j, hj.trans_le (by rw [List.count_append]; exact Nat.le_add_right _ _), e⟩
  refine ENat.forall_natCast_le_iff_le.1 fun n hn => ?_
  obtain ⟨t, ht, htn⟩ := Set.exists_subset_encard_eq hn
  have htf : t.Finite := Set.finite_of_encard_eq_coe htn
  obtain ⟨L, hL, hF⟩ := merge htf.toFinset fun x hx => ht (htf.mem_toFinset.1 hx)
  set T : Finset (Site d) := L.toFinset.biUnion fun y =>
    ((Finset.range (L.count y)).filter fun j => ins y j ≠ none).image
      fun j => y + (ins y j).getD 0 with hTdef
  have hT : T.card ≤ jumpCount ins L :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hsub : htf.toFinset ⊆ β.support ∪ T := by
    intro x hx
    rw [Finset.mem_union, Finsupp.mem_support_iff]
    by_cases hb : β x = 0
    · right
      obtain ⟨y, j, hj, e⟩ := hF x hx hb
      obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 e
      have hy : y ∈ L := List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) hj)
      refine Finset.mem_biUnion.2 ⟨y, List.mem_toFinset.2 hy, Finset.mem_image.2
        ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, by rw [hz]; simp⟩, ?_⟩⟩
      rw [hz]
      exact Option.some_injective _ hz'
    · exact Or.inl hb
  calc (n : ℕ∞) = t.encard := htn.symm
    _ = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    _ ≤ ((β.support.card + jumpCount ins L : ℕ) : ℕ∞) := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hT _))
    _ = (β.support.card : ℕ∞) + (jumpCount ins L : ℕ∞) := by push_cast; rfl
    _ ≤ (β.support.card : ℕ∞) + jumps η ins := by
      gcongr
      exact le_iSup₂ (f := fun l (_ : Legal η ins l) => (jumpCount ins l : ℕ∞)) L ((hleg L).2 hL)

end FiniteRange

open FiniteRange in
theorem FiniteRangePiece_holds : FiniteRangePiece := by
  intro hRun hCmp hExt hLA hBox hBr hW hLO
  refine ⟨range_le hRun hCmp hExt hBr, ?_⟩
  intro d lam α r hd hlam hα hr
  filter_upwards [hLO hW d lam α r hd hlam hα hr] with ω hω a β hR
  classical
  set η := addInit β a
  obtain ⟨-, hleg, -, hrange⟩ := hBr d η ω.2
  rw [hrange, Ne, Set.encard_eq_top_iff, Set.not_infinite] at hR
  set W : Finset (Site d) := hR.toFinset with hWdef
  set s := ofSteps ω.2 with hs
  have hin : ∀ l, TLegal (fun _ => 1) s η l → TLegal (inside ↑W fun _ => 1) s η l := by
    intro l hl k hk
    have hpre : TLegal (fun _ => 1) s η (l.take k) := by
      intro j hj
      have hj' : j < k := lt_of_lt_of_le hj (List.length_take_le _ _)
      have := hl j (hj'.trans hk)
      simpa only [List.getElem_take, List.take_take, min_eq_left hj'.le] using this
    have hmem : l[k] ∈ W := by
      rw [hWdef, Set.Finite.mem_toFinset]
      refine ⟨l.take k, hpre, ?_⟩
      have h : (1 : ℕ∞) ≤ (actives ((mrun s η (l.take k)).1 l[k]) : ℕ∞) := hl k hk
      exact Nat.one_le_cast.1 h
    unfold inside
    rw [ite_eq_left (Finset.mem_coe.2 hmem)]
    exact hl k hk
  have hinf : ∀ x ∈ W, {j : ℕ | s x j ≠ none ∧ ∀ y ∈ W, s x j ≠ some (some y)}.Infinite := by
    intro x hx
    refine (hω W x hx).mono ?_
    rintro j ⟨y, e, hy⟩
    have h : s x j = some (some (x + y)) := by
      simp [hs, ofSteps, e]
    refine ⟨by rw [h]; simp, fun z hz h' => hy ?_⟩
    rw [h] at h'
    rwa [Option.some_injective _ (Option.some_injective _ h')]
  obtain ⟨L, -, -, hodo⟩ :=
    hBox hRun hCmp hLA (Site d) (fun _ => 1) W s η (fun _ => le_rfl) hinf
  have hle : jumps η ω.2 ≤ (jumpCount ω.2 L : ℕ∞) := by
    refine iSup₂_le fun l hl => ?_
    have hc : ∀ x, l.count x ≤ L.count x := fun x => by
      have h : (l.count x : ℕ∞) ≤ odometer (inside ↑W fun _ => 1) s η x :=
        le_iSup₂ (f := fun l (_ : TLegal (inside ↑W fun _ => 1) s η l) => (l.count x : ℕ∞)) l
          (hin l ((hleg l).1 hl))
      rw [hodo x] at h
      exact_mod_cast h
    have hsub : l.toFinset ⊆ L.toFinset := fun x hx => by
      rw [List.mem_toFinset] at hx ⊢
      exact List.count_pos_iff.1 ((List.count_pos_iff.2 hx).trans_le (hc x))
    have h : jumpCount ω.2 l ≤ jumpCount ω.2 L :=
      (Finset.sum_le_sum fun x _ => Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (hc x)))).trans
        (Finset.sum_le_sum_of_subset hsub)
    exact_mod_cast h
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

end ArwLongrange
