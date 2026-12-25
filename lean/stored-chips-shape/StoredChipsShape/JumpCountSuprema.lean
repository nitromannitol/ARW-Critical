import StoredChipsShape.Claims
import StoredChipsThreshold.LegalListSupremum

/-!
Three forms of the jump counts on the whole lattice (S l.46, 54, 329): the supremum along the
centred cubes, over all finite sets, and over all legal lists.

A list that is legal in a finite set is legal on the lattice, since a site that is not in the list
has made no jump and sends nothing. A list that is legal on the lattice is legal in every finite set
that holds its sites, hence in a large cube. So the three suprema bound each other in turn.
-/

open scoped Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ}

/-- Every finite set of sites lies in a centred cube. -/
theorem exists_subset_centred (S : Finset (Site d)) : ∃ n : ℕ, S ⊆ centred 0 n := by
  refine ⟨(S.sup fun y => Finset.univ.sup fun i => (y i).natAbs) + 1, fun y hy => ?_⟩
  simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo, Pi.zero_apply]
  intro i
  have h1 : (y i).natAbs ≤ Finset.univ.sup fun i => (y i).natAbs :=
    Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun i => (y i).natAbs) ≤
      S.sup fun y => Finset.univ.sup fun i => (y i).natAbs :=
    Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun i => (y i).natAbs) hy
  omega

/-- Sites that are not in the list send nothing. -/
private lemma deliver_list {W : Finset (Site d)} {l : List (Site d)} (hl : l.toFinset ⊆ W)
    (e : DirSt d) (k : ℕ) (x : Site d) :
    deliver l.toFinset e (fun y => (l.take k).count y) x =
      deliver W e (fun y => (l.take k).count y) x := by
  unfold Threshold.deliver
  refine Finset.sum_subset hl fun y _ hy => ?_
  have h0 : (l.take k).count y = 0 :=
    List.count_eq_zero.2 fun h => hy (List.mem_toFinset.2 (List.mem_of_mem_take h))
  simp [h0, sentTo]

/-- In a finite set that holds the sites of a list, legal means the same as on the lattice. -/
theorem legalList_iff_freeLegal {W : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {l : List (Site d)} (hl : l.toFinset ⊆ W) :
    LegalList W t e b l ↔ FreeLegal t e b l := by
  refine ⟨fun h k hk => ?_, fun h k hk => ⟨hl (List.mem_toFinset.2 (List.getElem_mem hk)), ?_⟩⟩
  · rw [deliver_list hl]
    exact (h k hk).2
  · rw [← deliver_list hl]
    exact h k hk

private lemma sites_subset {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {l : List (Site d)} (h : LegalList V t e b l) :
    l.toFinset ⊆ V := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hy)
  exact (h k hk).1

/-- `JumpCountSuprema`. Neither premise in `ShapeFromClaims.lean` is needed: `LegalListSupremum` is
proved in its own file, and `JumpCountEquation` is not used. -/
theorem jumpCountSuprema_holds : JumpCountSuprema := by
  intro R d _ t e b x
  have h1 : (⨆ V : Finset (Site d), jumps V t e b x) ≤
      ⨆ (l : List (Site d)) (_ : FreeLegal t e b l), (l.count x : ℕ∞) := iSup_le fun V => by
    rw [(legalListSupremum_holds R d V t e b).1 x]
    exact iSup₂_le fun l hl =>
      le_iSup₂_of_le l ((legalList_iff_freeLegal (sites_subset hl)).1 hl) le_rfl
  have h2 : (⨆ (l : List (Site d)) (_ : FreeLegal t e b l), (l.count x : ℕ∞)) ≤
      limJumps t (e, b) x := iSup₂_le fun l hl => by
    obtain ⟨n, hn⟩ := exists_subset_centred l.toFinset
    refine le_trans ?_ (le_iSup (fun n : ℕ => jumps (centred 0 n) t e b x) n)
    change _ ≤ jumps (centred 0 n) t e b x
    rw [(legalListSupremum_holds R d (centred 0 n) t e b).1 x]
    exact le_iSup₂_of_le l ((legalList_iff_freeLegal hn).2 hl) le_rfl
  have h3 : limJumps t (e, b) x ≤ ⨆ V : Finset (Site d), jumps V t e b x :=
    iSup_le fun n => le_iSup (fun V : Finset (Site d) => jumps V t e b x) (centred 0 n)
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm h2 (h3.trans h1)⟩

end HeightStacks.Shape
