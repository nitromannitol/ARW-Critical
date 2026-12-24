/-
The sets of used sites are those of the local rewards and those with two far sites: a set whose
sites are pairwise near lies in one tree, and is the set of sites of one set of new vertices of
diameter at most `L`.
-/
import LongRange.StageBFar
import LongRange.Forest.State
import LongRange.Forest.VDist

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

namespace SplitSets

omit [Fintype G] [DecidableEq G] in
/-- In a `Good` tree two new vertices are at different sites. -/
lemma newV_inj {H m n : ℕ} {E : Finset G} {T : ℕ → TCell G} (hg : Good H E m T) (hn : n = m)
    {i j : ℕ} (hi : i ∈ newV n T) (hj : j ∈ newV n T) (h : posOf T i = posOf T j) : i = j := by
  subst hn
  rw [newV, Finset.mem_filter, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd h ((hg.2.2.1 j hj.1 hj.2.1).1 hj.2.2 i hlt hi.2.1)
  · exact heq
  · exact absurd h.symm ((hg.2.2.1 i hi.1 hi.2.1).1 hi.2.2 j hlt hj.2.1)

omit [Fintype G] in
lemma treeSites_subset_sitesOf {e : Epoch G} {l : List (Epoch G)} (h : e ∈ l) :
    treeSites e ⊆ sitesOf l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change treeSites e ⊆ treeSites a ∪ sitesOf l
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

/-- The identity for a finished state whose trees have disjoint sites. -/
lemma split_state (H L : ℕ) (σ : PState G) (hg : GoodState H σ) (hcur : σ.cur = none)
    (hdisj : ∀ (k l : ℕ) (e e' : Epoch G) (i j : ℕ), (allTrees σ)[k]? = some e →
      (allTrees σ)[l]? = some e' → i < e.next → Present e.tree i → j < e'.next →
      Present e'.tree j → e.root + posOf e.tree i = e'.root + posOf e'.tree j → k = l)
    (hself : ∀ i, vdist i i = 0) (c : Finset G → ℝ)
    (htr : ∀ (A : Finset G) (z : G), c (A.image (· + z)) = c A)
    (hsmall : ∀ A : Finset G, A.card < 2 → c A = 0) :
    ∑ A ∈ σ.used.powerset, c A = localSum H L c σ + farSets H L c σ := by
  classical
  set n := numBound H (Fintype.card G) with hn
  have hall : allTrees σ = σ.done := by simp [allTrees, hcur]
  -- the `k`-th tree, its new vertices and their sites
  let e : Fin σ.done.length → Epoch G := fun k => σ.done[k.1]
  let V : Fin σ.done.length → Finset ℕ := fun k => newV n (e k).tree
  let site : Fin σ.done.length → ℕ → G := fun k i => (e k).root + posOf (e k).tree i
  have hmem : ∀ k, e k ∈ σ.done := fun k => List.getElem_mem _
  have hnext : ∀ k, (e k).next = n := fun k => hg.2.2.2.1 _ (hmem k)
  have hV : ∀ k, ∀ i ∈ V k, i < (e k).next ∧ Present (e k).tree i := by
    intro k i hi
    simp only [V, newV, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨(hnext k).symm ▸ hi.1, hi.2.1⟩
  have inj : ∀ k, ∀ i ∈ V k, ∀ j ∈ V k, site k i = site k j → i = j := by
    intro k i hi j hj h
    have hgood := (hg.2.2.1 (e k) (hall.symm ▸ hmem k)).2.2
    exact newV_inj hgood (hnext k).symm hi hj (add_left_cancel h)
  have uniq : ∀ k l, ∀ i ∈ V k, ∀ j ∈ V l, site k i = site l j → k = l ∧ i = j := by
    intro k l i hi j hj h
    have hkl : k = l := by
      refine Fin.ext (hdisj k.1 l.1 (e k) (e l) i j ?_ ?_ (hV k i hi).1 (hV k i hi).2
        (hV l j hj).1 (hV l j hj).2 h) <;> rw [hall] <;> exact List.getElem?_eq_getElem _
    subst hkl
    exact ⟨rfl, inj k i hi j hj h⟩
  have hused : ∀ k, ∀ i ∈ V k, site k i ∈ σ.used := by
    intro k i hi
    rw [hg.1, hall]
    refine treeSites_subset_sitesOf (hmem k) (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hV k i hi).1, (hV k i hi).2⟩
  -- near pairs, in terms of the numbering of the trees
  have near_iff : ∀ x y, Near H L σ x y ↔
      ∃ k, ∃ i ∈ V k, ∃ j ∈ V k, site k i = x ∧ site k j = y ∧ vdist i j ≤ L := by
    intro x y
    constructor
    · rintro ⟨e', he', h⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he'
      exact ⟨⟨k, hk⟩, h⟩
    · rintro ⟨k, h⟩
      exact ⟨e k, hmem k, h⟩
  let far : Finset G → Prop := fun A => ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ Near H L σ x y
  have hfar : farSets H L c σ = ∑ A ∈ σ.used.powerset.filter far, c A := by
    rw [farSets, Finset.sum_filter]
  let S : Fin σ.done.length → Finset (Finset ℕ) := fun k =>
    (V k).powerset.filter fun B => 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L
  have hloc : localSum H L c σ
      = ∑ x ∈ Finset.univ.sigma S, c (x.2.image (posOf (e x.1).tree)) := by
    rw [localSum, ← Fin.sum_univ_fun_getElem, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [S, Finset.sum_filter]
    exact Finset.sum_congr rfl fun B _ => by congr
  have hnear : ∑ A ∈ σ.used.powerset.filter (fun A => ¬ far A), c A = localSum H L c σ := by
    rw [hloc, ← Finset.sum_filter_of_ne (p := fun A : Finset G => 2 ≤ A.card)
      (fun A _ h => not_lt.1 fun hA => h (hsmall A hA))]
    symm
    have hS : ∀ x ∈ Finset.univ.sigma S, x.2 ⊆ V x.1 ∧ 2 ≤ x.2.card ∧
        ∀ i ∈ x.2, ∀ j ∈ x.2, vdist i j ≤ L := by
      intro x hx
      have := (Finset.mem_sigma.1 hx).2
      simpa only [S, Finset.mem_filter, Finset.mem_powerset] using this
    have hcard : ∀ k (B : Finset ℕ), B ⊆ V k → (B.image (site k)).card = B.card := fun k B hB =>
      Finset.card_image_of_injOn fun i hi j hj h => inj k i (hB hi) j (hB hj) h
    refine Finset.sum_bij (fun x _ => x.2.image (site x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hsub, h2, hd⟩ := hS x hx
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, (hcard _ _ hsub).symm ▸ h2⟩
      · exact Finset.image_subset_iff.2 fun i hi => hused _ i (hsub hi)
      · rintro ⟨a, ha, b, hb, -, hab⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
        exact hab ((near_iff _ _).2 ⟨x.1, i, hsub hi, j, hsub hj, rfl, rfl, hd i hi j hj⟩)
    · rintro ⟨k, B⟩ hx ⟨l, B'⟩ hy h
      obtain ⟨hsub, h2, -⟩ := hS _ hx
      obtain ⟨hsub', -, -⟩ := hS _ hy
      dsimp only at h hsub hsub' h2
      have key : ∀ i ∈ B, k = l ∧ i ∈ B' := by
        intro i hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem (site k) hi)
        obtain ⟨hkl, hij⟩ := uniq k l i (hsub hi) j (hsub' hj) hji.symm
        exact ⟨hkl, hij.symm ▸ hj⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < B.card by omega)
      obtain rfl := (key i hi).1
      have hBB : B = B' := by
        refine Finset.Subset.antisymm (fun i hi => (key i hi).2) fun j hj => ?_
        obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 (h.symm ▸ Finset.mem_image_of_mem (site k) hj)
        exact inj k i (hsub hi) j (hsub' hj) hij ▸ hi
      rw [hBB]
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      obtain ⟨⟨-, hnf⟩, h2⟩ := hA
      have hN : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Near H L σ a b := fun a ha b hb hab =>
        not_not.1 fun h => hnf ⟨a, ha, b, hb, hab, h⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
      obtain ⟨k, i, hi, -, -, hia, -, -⟩ := (near_iff _ _).1 (hN a ha b hb hab)
      set B := (V k).filter fun j => site k j ∈ A with hB
      have hsub : B ⊆ V k := Finset.filter_subset _ _
      have himg : B.image (site k) = A := by
        refine Finset.Subset.antisymm
          (Finset.image_subset_iff.2 fun j hj => (Finset.mem_filter.1 hj).2) fun z hz => ?_
        refine Finset.mem_image.2 ?_
        by_cases haz : a = z
        · exact ⟨i, Finset.mem_filter.2 ⟨hi, hia.symm ▸ ha⟩, hia.trans haz⟩
        · obtain ⟨l, i', hi', j', hj', hia', hjz, -⟩ := (near_iff _ _).1 (hN a ha z hz haz)
          obtain ⟨rfl, -⟩ := uniq l k i' hi' i hi (hia'.trans hia.symm)
          exact ⟨j', Finset.mem_filter.2 ⟨hj', hjz.symm ▸ hz⟩, hjz⟩
      have hd : ∀ i₁ ∈ B, ∀ i₂ ∈ B, vdist i₁ i₂ ≤ L := by
        intro i₁ h₁ i₂ h₂
        rcases eq_or_ne i₁ i₂ with rfl | hne
        · simp [hself]
        have hs : site k i₁ ≠ site k i₂ := fun h => hne (inj k i₁ (hsub h₁) i₂ (hsub h₂) h)
        obtain ⟨l, i', hi', j', hj', e1, e2, hd⟩ := (near_iff _ _).1
          (hN _ (Finset.mem_filter.1 h₁).2 _ (Finset.mem_filter.1 h₂).2 hs)
        obtain ⟨rfl, rfl⟩ := uniq l k i' hi' i₁ (hsub h₁) e1
        obtain rfl := inj l j' hj' i₂ (hsub h₂) e2
        exact hd
      refine ⟨⟨k, B⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, ?_⟩, himg⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, ?_, hd⟩
      rw [← hcard k B hsub, himg]
      exact h2
    · intro x _
      have himg : x.2.image (site x.1)
          = (x.2.image (posOf (e x.1).tree)).image (· + (e x.1).root) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ => add_comm _ _
      rw [himg, htr]
  rw [hfar, ← hnear, add_comm, Finset.sum_filter_add_sum_filter_not]

end SplitSets

/-- `SplitSetsPiece` from `vdist i i = 0`. -/
theorem splitSets_of (hself : ∀ i, vdist i i = 0) : SplitSetsPiece := by
  intro d N _ lam α r p _ H L _ β c htr hsmall ω hdone
  have hg : GoodState H (proc H β ω) := by
    unfold proc final
    split_ifs
    · exact LinkGoodPiece_holds _ H _ _ _ _
    · exact LinkGoodPiece_holds _ H (torusMoves ω) _ _ 0
  exact SplitSets.split_state H L _ hg (Option.isNone_iff_eq_none.1 hdone.1)
    (NewVertexPiece_holds _ H _ hg).2.2 hself c htr hsmall

theorem SplitSetsPiece_holds : SplitSetsPiece := splitSets_of vdist_self

end Forest
end ArwLongrange
