/-
The first bound of `eq:far`, lines 251 and 256: in the first case a found site of the ball which
is not near `x` makes a far pair with `x` at the end.
-/
import LongRange.Forest.FirstSplitPiece
import LongRange.Forest.StateVisit

namespace ArwLongrange
namespace Forest

open ArwMonotonicity ArwDensity StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- A number which is not below `i` is one step further from `i` than its parent. -/
lemma vdist_parent {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vdist i j = vdist i (j / 2) + 1 := by
  have hj : 1 ≤ j / 2 := by omega
  have hl : Nat.log2 (j / 2) = Nat.log2 j - 1 := by simpa using log2_div_pow j 1
  have hl1 : 1 ≤ Nat.log2 j := (Nat.le_log2 (by omega)).2 (by simp only [pow_one]; omega)
  have hlij : Nat.log2 i ≤ Nat.log2 j := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hij.le
  have hanc : ∀ k ≤ Nat.log2 j - 1, anc (j / 2) k = anc j k := by
    intro k hk
    unfold anc
    rw [hl, Nat.div_div_eq_div_mul, ← pow_succ']
    congr 2
    omega
  have hlt : meet i j ≤ Nat.log2 j - 1 := by
    by_contra h
    have h1 := meet_le_left i j
    have h2 := meet_le_right i j
    obtain ⟨-, -, h3⟩ := (le_meet_iff hi (by omega : 1 ≤ j)).1 (le_refl (meet i j))
    rw [anc_of_le (by omega), anc_of_le (by omega)] at h3
    omega
  have hmeet : meet i j = meet i (j / 2) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨h1, -, h3⟩ := (le_meet_iff hi (by omega : 1 ≤ j)).1 (le_refl (meet i j))
      exact (le_meet_iff hi hj).2 ⟨h1, by omega, by rw [hanc _ hlt]; exact h3⟩
    · obtain ⟨h1, h2, h3⟩ := (le_meet_iff hi hj).1 (le_refl (meet i (j / 2)))
      rw [hl] at h2
      exact (le_meet_iff hi (by omega : 1 ≤ j)).2 ⟨h1, by omega, by rw [← hanc _ h2]; exact h3⟩
  have h1 := meet_le_left i j
  unfold vdist
  rw [← hmeet, hl]
  omega

/-- The new sites of the steps before `m` are the used sites of state `m`, each once. -/
lemma sum_newSite (used : StepUsedBound) (newsite : NewSiteBound) (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (f : G → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, (newSite H (stateSeq H s a β n)).elim 0 f
      = ∑ y ∈ (stateSeq H s a β m).used, f y := by
  induction m with
  | zero =>
    have : (stateSeq H s a β 0).used = ∅ := rfl
    simp [this]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, used G H s a β m]
    cases hy : newSite H (stateSeq H s a β m) with
    | none => simp
    | some y =>
      have hyU := (newsite G H s a β m y hy).1
      rw [Option.toFinset_some, Finset.sum_union (Finset.disjoint_singleton_right.2 hyU),
        Finset.sum_singleton, Option.elim_some]

/-- A found site `w` which is `y`, or is not near `x`, is far from `x` at the end. -/
lemma far_of_found (keepPos : KeepPosBound) (keep : KeepBound) (pending : PendingBound)
    (visit : VisitOfTodoBound) (used : StepUsedBound) (newsite : NewSiteBound)
    (good : LinkGoodPiece) (new : NewVertexPiece) (H L : ℕ) (s : MStacks G) (a : G → Bool)
    (β : G → ℕ) (n n₀ : ℕ) (hH : 1 ≤ H) (hn : n < n₀) (hdone : Done (stateSeq H s a β n₀))
    {x y w : G} (hy : newSite H (stateSeq H s a β n) = some y)
    (hx : x ∈ (stateSeq H s a β n).used) (hnew : ¬ NearNew L (stateSeq H s a β n) x)
    (hfound : Found (stateSeq H s a β n) y w)
    (hw : w = y ∨ ¬ NearFound L (stateSeq H s a β n) x w) :
    w ∈ (stateSeq H s a β n₀).used ∧ ¬ Near H L (stateSeq H s a β n₀) x w := by
  have hg : ∀ m, GoodState H (stateSeq H s a β m) := fun m => good G H s a β m
  have hmono : ∀ m ≤ n₀, (stateSeq H s a β m).used ⊆ (stateSeq H s a β n₀).used :=
    fun m hm => (keep G H s a β m n₀ hm).1
  have hyτ : y ∈ (stateSeq H s a β n₀).used := by
    refine hmono (n + 1) hn ?_
    rw [used G H s a β n, hy]
    simp
  have hfary : ¬ Near H L (stateSeq H s a β n₀) x y := fun h =>
    hnew ((near_iff_nearNew keepPos keep newsite good new H L s a β n n₀ hn hdone hy hx).1 h)
  by_cases hwy : w = y
  · exact hwy ▸ ⟨hyτ, hfary⟩
  have hfar : ¬ NearFound L (stateSeq H s a β n) x w := hw.resolve_left hwy
  set σ := stateSeq H s a β n with hσ
  set τ := stateSeq H s a β n₀ with hτ
  have hwτ : w ∈ τ.used := by
    rcases hfound with h | h | h
    · exact hmono n hn.le h
    · exact absurd h hwy
    · exact (pending G H s a β hH).2 n₀ hdone n w h
  refine ⟨hwτ, fun hnear => hfar ?_⟩
  have hall : allTrees τ = τ.done := by
    have : τ.cur = none := Option.isNone_iff_eq_none.1 hdone.1
    simp [allTrees, this]
  have hfin : ∀ (l : ℕ) (e : Epoch G), (allTrees τ)[l]? = some e →
      e.next = numBound H (Fintype.card G) := fun l e h =>
    (hg n₀).2.2.2.1 e (hall ▸ List.mem_iff_getElem?.2 ⟨l, h⟩)
  obtain ⟨e₂, he₂, i, hi, j, hj, hix, hjw, hd⟩ := hnear
  obtain ⟨l₂, hl₂⟩ := List.mem_iff_getElem?.1 (hall.symm ▸ he₂ : e₂ ∈ allTrees τ)
  rw [← hfin l₂ e₂ hl₂] at hi hj
  -- the vertex of `x` in state `n` is the one of `x` at the end
  obtain ⟨l, e₁, i₀, hl, hi₀, hi₀x⟩ := exists_newVertex new (hg n) hx
  obtain ⟨f₁, hf₁, hK⟩ := (keep G H s a β n n₀ hn.le).2.2 l e₁ hl
  obtain ⟨hpos, hnewV⟩ := keepPos G e₁ f₁ hK
  have hi₀lt : i₀ < e₁.next := Finset.mem_range.1 (Finset.mem_filter.1 hi₀).1
  have hi₀f : i₀ ∈ newV f₁.next f₁.tree := by
    rw [← hnewV] at hi₀
    exact Finset.filter_subset_filter _ (Finset.range_mono hK.2.2.1) hi₀
  obtain ⟨hll, hfe, hii⟩ := newVertex_unique new (hg n₀) hf₁ hl₂ hi₀f hi
    (by rw [hK.1, hpos i₀ hi₀lt, hi₀x, hix])
  subst hii
  by_cases hwU : w ∈ σ.used
  · -- `w` is used already: both vertices are in state `n`
    obtain ⟨m, e₃, j₀, hm, hj₀, hj₀w⟩ := exists_newVertex new (hg n) hwU
    obtain ⟨f₃, hf₃, hK₃⟩ := (keep G H s a β n n₀ hn.le).2.2 m e₃ hm
    obtain ⟨hpos₃, hnewV₃⟩ := keepPos G e₃ f₃ hK₃
    have hj₀lt : j₀ < e₃.next := Finset.mem_range.1 (Finset.mem_filter.1 hj₀).1
    have hj₀f : j₀ ∈ newV f₃.next f₃.tree := by
      rw [← hnewV₃] at hj₀
      exact Finset.filter_subset_filter _ (Finset.range_mono hK₃.2.2.1) hj₀
    obtain ⟨hmm, -, hjj⟩ := newVertex_unique new (hg n₀) hf₃ hl₂ hj₀f hj
      (by rw [hK₃.1, hpos₃ j₀ hj₀lt, hj₀w, hjw])
    have he : e₃ = e₁ := by
      rw [hmm, ← hll, hl] at hm
      exact (Option.some.inj hm).symm
    subst he
    exact Or.inl ⟨e₃, List.mem_iff_getElem?.2 ⟨l, hl⟩, i₀, hi₀, j₀, hj₀, hi₀x, hj₀w, hjj ▸ hd⟩
  · have hwT : w ∈ curTodo σ := (hfound.resolve_left hwU).resolve_left hwy
    obtain ⟨e, hc, p, hp, hwp⟩ : ∃ e, σ.cur = some e ∧ ∃ p < e.next, w ∈ e.todo p := by
      unfold curTodo at hwT
      cases hc : σ.cur with
      | none => simp [hc] at hwT
      | some e =>
        rw [hc, Option.elim_some, List.mem_flatMap] at hwT
        obtain ⟨p, hp, hwp⟩ := hwT
        exact ⟨e, rfl, p, List.mem_range.1 hp, hwp⟩
    obtain ⟨e', he', j', hj', hlo, hhi, hwj, hpos'⟩ :=
      visit G H s a β n₀ hH hdone n e p w hc hp hwp hwU
    have hj'lt : j' < e'.next := Finset.mem_range.1 (Finset.mem_filter.1 hj').1
    obtain ⟨hkl, -, hjj⟩ := newVertex_unique new (hg n₀) he' hl₂ hj' hj (by rw [hpos', hjw])
    have he : e₁ = e := by
      have hk : (allTrees σ)[σ.done.length]? = some e := by simp [allTrees, hc]
      rw [hll, ← hkl, hk] at hl
      exact (Option.some.inj hl).symm
    subst he
    have hi₀1 : 1 ≤ i₀ := (Finset.mem_filter.1 hi₀).2.1.1
    refine Or.inr ⟨hwU, e₁, hc, i₀, hi₀, hi₀x, j' / 2, by omega, hwj, ?_⟩
    rw [← vdist_parent hi₀1 (by omega : i₀ < j'), hjj]
    exact hd

/-- `FirstNearPiece`, from the lemmas on later states. -/
theorem firstNear_of_keep (keepPos : KeepPosBound) (keep : KeepBound) (pending : PendingBound)
    (visit : VisitOfTodoBound) (used : StepUsedBound) (newsite : NewSiteBound) :
    FirstNearPiece := by
  intro good new _ G _ _ _ H L s a β n₀ hH hdone R h0 hsym K hK hK1
  classical
  set τ := stateSeq H s a β n₀ with hτ
  set P : G → G → ℝ := fun x w =>
    if x ≠ w ∧ ¬ Near H L τ x w then (if x - w ∈ R then 1 else 0) else 0 with hP
  have hP0 : ∀ x w, 0 ≤ P x w := by
    intro x w
    simp only [hP]
    split_ifs <;> norm_num
  set e : ℕ → G → ℝ := fun n x =>
    (newSite H (stateSeq H s a β n)).elim 0 fun y => K (y - x) with he
  have step : ∀ n < n₀, ((newSite H (stateSeq H s a β n)).elim 0 fun y =>
      ∑ x ∈ (stateSeq H s a β n).used,
        if NearNew L (stateSeq H s a β n) x then 0
        else if Case2 L R (stateSeq H s a β n) x y then 0 else K (y - x))
      ≤ ∑ x ∈ τ.used, ∑ w ∈ τ.used, P x w * e n x := by
    intro n hn
    cases hy : newSite H (stateSeq H s a β n) with
    | none => simp [he, hy]
    | some y =>
      have hen : ∀ x, e n x = K (y - x) := fun x => by simp [he, hy]
      simp only [Option.elim_some, hen, ← Finset.sum_mul]
      have hnn : ∀ x, 0 ≤ (∑ w ∈ τ.used, P x w) * K (y - x) := fun x =>
        mul_nonneg (Finset.sum_nonneg fun w _ => hP0 x w) (hK _)
      refine le_trans (Finset.sum_le_sum fun x hx => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg ((keep G H s a β n n₀ hn.le).1)
          fun x _ _ => hnn x)
      split_ifs with h1 h2
      · exact hnn x
      · exact hnn x
      obtain ⟨z, hzR, hfound, hbad⟩ : ∃ z ∈ R, Found (stateSeq H s a β n) y (x + z) ∧
          (x + z = y ∨ ¬ NearFound L (stateSeq H s a β n) x (x + z)) := by
        by_contra h
        refine h2 fun z hz hf => ?_
        by_contra hc
        exact h ⟨z, hz, hf, by tauto⟩
      obtain ⟨hwτ, hfar⟩ := far_of_found keepPos keep pending visit used newsite good new H L
        s a β n n₀ hH hn hdone hy hx h1 hfound hbad
      have hxw : x ≠ x + z := fun h => h0 (left_eq_add.1 h ▸ hzR)
      have h1w : P x (x + z) = 1 := by
        have : x - (x + z) ∈ R := by
          rw [sub_add_cancel_left]
          exact hsym z hzR
        rw [hP]
        exact (ite_eq_left ⟨hxw, hfar⟩).trans (ite_eq_left this)
      refine le_mul_of_one_le_left (hK _) ?_
      rw [← h1w]
      exact Finset.single_le_sum (fun w _ => hP0 x w) hwτ
  have hone : ∀ x, ∑ n ∈ Finset.range n₀, e n x ≤ 1 := by
    intro x
    rw [sum_newSite used newsite H s a β (fun y => K (y - x))]
    refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun y => hK _) ?_
    exact (Equiv.sum_comp (Equiv.subRight x) K).le.trans hK1
  refine (Finset.sum_le_sum fun n hn => step n (Finset.mem_range.1 hn)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hP0 x w) (hone x)

theorem FirstNearPiece_holds : FirstNearPiece :=
  firstNear_of_keep KeepPosBound_holds KeepBound_holds PendingBound_holds VisitOfTodoBound_holds
    StepUsedBound_holds NewSiteBound_holds

end Forest
end ArwLongrange
