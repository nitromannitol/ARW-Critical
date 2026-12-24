/-
The first bound of `eq:far`, lines 251 and 256: each pair of distinct used sites is counted at
the first visit of the later one.
-/
import LongRange.Forest.StateVisit
import LongRange.Forest.NewUnique
import LongRange.Forest.StateKeep
import LongRange.Forest.VDist

namespace ArwLongrange
namespace Forest

open ArwMonotonicity ArwDensity StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [DecidableEq G] in
lemma near_comm (H L : ℕ) (σ : PState G) (x y : G) : Near H L σ x y ↔ Near H L σ y x := by
  have key : ∀ x y : G, Near H L σ x y → Near H L σ y x := by
    rintro x y ⟨e, he, i, hi, j, hj, hx, hy, hd⟩
    exact ⟨e, he, j, hj, i, hi, hy, hx, vdist_comm i j ▸ hd⟩
  exact ⟨key x y, key y x⟩

/-- At the first visit of `y`, being near `y` at the end is being near the new vertex. -/
lemma near_iff_nearNew (keepPos : KeepPosBound) (keep : KeepBound) (newsite : NewSiteBound)
    (good : LinkGoodPiece) (new : NewVertexPiece) (H L : ℕ) (s : MStacks G) (a : G → Bool)
    (β : G → ℕ) (n n₀ : ℕ) (hn : n < n₀) (hdone : Done (stateSeq H s a β n₀)) {x y : G}
    (hy : newSite H (stateSeq H s a β n) = some y) (hx : x ∈ (stateSeq H s a β n).used) :
    Near H L (stateSeq H s a β n₀) x y ↔ NearNew L (stateSeq H s a β n) x := by
  have hg : ∀ m, GoodState H (stateSeq H s a β m) := fun m => good G H s a β m
  obtain ⟨-, e', hcur', hdone', hnext, hroot, hm, hmy, -⟩ := newsite G H s a β n y hy
  set σ := stateSeq H s a β n with hσ
  set τ := stateSeq H s a β n₀ with hτ
  set k := σ.done.length with hk
  have hall : allTrees τ = τ.done := by
    have : τ.cur = none := Option.isNone_iff_eq_none.1 hdone.1
    simp [allTrees, this]
  have hfin : ∀ (l : ℕ) (e : Epoch G), (allTrees τ)[l]? = some e →
      e.next = numBound H (Fintype.card G) := fun l e h =>
    (hg n₀).2.2.2.1 e (hall ▸ List.mem_iff_getElem?.2 ⟨l, h⟩)
  -- a new vertex of a tree of state `m` is one of the same tree at the end
  have later : ∀ m ≤ n₀, ∀ (l : ℕ) (e : Epoch G),
      (allTrees (stateSeq H s a β m))[l]? = some e →
      ∃ f, (allTrees τ)[l]? = some f ∧ ∀ i ∈ newV e.next e.tree,
        i ∈ newV f.next f.tree ∧ f.root + posOf f.tree i = e.root + posOf e.tree i := by
    intro m hm l e he
    obtain ⟨f, hf, hK⟩ := (keep G H s a β m n₀ hm).2.2 l e he
    obtain ⟨hpos, hnewV⟩ := keepPos G e f hK
    refine ⟨f, hf, fun i hi => ?_⟩
    have hlt : i < e.next := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    refine ⟨?_, by rw [hK.1, hpos i hlt]⟩
    rw [← hnewV] at hi
    exact Finset.filter_subset_filter _ (Finset.range_mono hK.2.2.1) hi
  have hk' : (allTrees (stateSeq H s a β (n + 1)))[k]? = some e' := by
    simp [allTrees, hcur', hdone', hk]
  obtain ⟨f, hf, hfv⟩ := later (n + 1) hn k e' hk'
  obtain ⟨hmf, hmfy⟩ := hfv _ hm
  rw [hmy] at hmfy
  -- the number of the new vertex, in the current tree
  have hcurk : ∀ e, σ.cur = some e → (allTrees σ)[k]? = some e := fun e he => by
    simp [allTrees, he, hk]
  constructor
  · rintro ⟨e₂, he₂, i, hi, j, hj, hix, hjy, hd⟩
    obtain ⟨l₂, hl₂⟩ := List.mem_iff_getElem?.1 (hall.symm ▸ he₂ : e₂ ∈ allTrees τ)
    have hn₂ := hfin l₂ e₂ hl₂
    rw [← hn₂] at hi hj
    obtain ⟨-, rfl, rfl⟩ := newVertex_unique new (hg n₀) hl₂ hf hj hmf (hjy.trans hmfy.symm)
    obtain ⟨l, e₁, i₀, hl, hi₀, hi₀x⟩ := exists_newVertex new (hg n) hx
    obtain ⟨f₁, hf₁, hf₁v⟩ := later n hn.le l e₁ hl
    obtain ⟨h1, h2⟩ := hf₁v i₀ hi₀
    obtain ⟨hlk, -, rfl⟩ :=
      newVertex_unique new (hg n₀) hf₁ hf h1 hi (h2.trans (hi₀x.trans hix.symm))
    have hlt : l < (allTrees σ).length := (List.getElem?_eq_some_iff.1 hl).1
    cases hc : σ.cur with
    | none => simp [allTrees, hc, hlk, hk] at hlt
    | some e =>
      have he : e₁ = e := by
        rw [hlk, hcurk e hc] at hl
        exact (Option.some.inj hl).symm
      subst he
      refine ⟨e₁, hc, i₀, hi₀, hi₀x, ?_⟩
      have := hnext e₁ hc
      rwa [this, Nat.add_sub_cancel] at hd
  · rintro ⟨e, hc, i, hi, hix, hd⟩
    obtain ⟨f₁, hf₁, hf₁v⟩ := later n hn.le k e (hcurk e hc)
    have hff : f₁ = f := by
      rw [hf] at hf₁
      exact (Option.some.inj hf₁).symm
    subst hff
    obtain ⟨h1, h2⟩ := hf₁v i hi
    have hnf := hfin k f₁ hf
    refine ⟨f₁, hall ▸ List.mem_iff_getElem?.2 ⟨k, hf⟩, i, hnf ▸ h1, e'.next - 1, hnf ▸ hmf,
      h2.trans hix, hmfy, ?_⟩
    rwa [hnext e hc, Nat.add_sub_cancel]

/-- `FirstSplitPiece`, from the lemmas on later states. -/
theorem firstSplit_of_keep (keepPos : KeepPosBound) (keep : KeepBound) (used : StepUsedBound)
    (newsite : NewSiteBound) : FirstSplitPiece := by
  intro good new G _ _ _ H L s a β n₀ _ hdone K hK
  classical
  set τ := stateSeq H s a β n₀ with hτ
  set g : G → G → ℝ := fun x y => if x ≠ y ∧ ¬ Near H L τ x y then K (x - y) else 0 with hg
  have hsymm : ∀ x y, g x y = g y x := by
    intro x y
    have h1 : K (x - y) = K (y - x) := by rw [← hK, neg_sub]
    simp only [hg, h1, near_comm H L τ x y, ne_comm]
  have key : ∀ n ≤ n₀,
      ∑ x ∈ (stateSeq H s a β n).used, ∑ y ∈ (stateSeq H s a β n).used, g x y
        = 2 * moments H L s a β n fun _ x y => K (y - x) := by
    intro n
    induction n with
    | zero =>
      intro _
      have : (stateSeq H s a β 0).used = ∅ := rfl
      simp [moments, this]
    | succ n ih =>
      intro hn
      have hm : moments H L s a β (n + 1) (fun _ x y => K (y - x))
          = moments H L s a β n (fun _ x y => K (y - x))
            + (newSite H (stateSeq H s a β n)).elim 0 fun y =>
                ∑ x ∈ (stateSeq H s a β n).used,
                  if NearNew L (stateSeq H s a β n) x then 0 else K (y - x) :=
        Finset.sum_range_succ _ _
      rw [hm, mul_add, ← ih (by omega), used G H s a β n]
      cases hy : newSite H (stateSeq H s a β n) with
      | none => simp
      | some y =>
        have hyU : y ∉ (stateSeq H s a β n).used := (newsite G H s a β n y hy).1
        have hrow : ∑ x ∈ (stateSeq H s a β n).used, g x y
            = ∑ x ∈ (stateSeq H s a β n).used,
                if NearNew L (stateSeq H s a β n) x then 0 else K (y - x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxy : x ≠ y := fun h => hyU (h ▸ hx)
          have hiff := near_iff_nearNew keepPos keep newsite good new H L s a β n n₀
            (by omega) hdone hy hx
          have h1 : K (x - y) = K (y - x) := by rw [← hK, neg_sub]
          rw [← hτ] at hiff
          simp only [hg, hxy, ne_eq, not_false_eq_true, true_and, hiff, ite_not, h1]
        have hyy : g y y = 0 := by simp [hg]
        have hcol : ∑ x ∈ (stateSeq H s a β n).used, g y x
            = ∑ x ∈ (stateSeq H s a β n).used, g x y :=
          Finset.sum_congr rfl fun x _ => hsymm y x
        rw [Option.toFinset_some, Finset.union_comm, ← Finset.insert_eq, Option.elim_some,
          ← hrow]
        simp only [Finset.sum_insert hyU, Finset.sum_add_distrib, hyy, hcol]
        ring
  exact key n₀ le_rfl

theorem FirstSplitPiece_holds : FirstSplitPiece :=
  firstSplit_of_keep KeepPosBound_holds KeepBound_holds StepUsedBound_holds NewSiteBound_holds

end Forest
end ArwLongrange
