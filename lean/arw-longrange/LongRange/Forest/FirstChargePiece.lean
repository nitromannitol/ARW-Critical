/-
The second case of the first bound of `eq:far`: the first kept jump of the new site to the chosen
site makes a pair of used sites which are far apart, and each such pair is made at one time only.
-/
import LongRange.Forest.StateVisit
import LongRange.Forest.VDist

namespace ArwLongrange
namespace Forest

open StageB ArwMonotonicity ArwDensity

namespace FirstCharge

/-- The way from a child of `m` to an earlier number passes through `m`. -/
lemma vdist_le_vdist_child {i m c : ℕ} (hi : 1 ≤ i) (him : i < m) (hc : c < 2) :
    vdist i m ≤ vdist i (2 * m + c) := by
  have hm : 1 ≤ m := by omega
  have hl : Nat.log2 (2 * m + c) = Nat.log2 m + 1 := by
    rw [Nat.log2_def, ite_eq_left (by omega), show (2 * m + c) / 2 = m by omega]
  have hj : 1 ≤ 2 * m + c := by omega
  obtain ⟨h1, h2, h3⟩ := (le_meet_iff hi hj).1 (le_refl (meet i (2 * m + c)))
  have hk : meet i (2 * m + c) ≤ Nat.log2 m := by
    by_contra h
    have he : meet i (2 * m + c) = Nat.log2 (2 * m + c) := by omega
    have h4 : anc (2 * m + c) (meet i (2 * m + c)) = 2 * m + c := anc_of_le he.ge
    have h5 : anc i (meet i (2 * m + c)) ≤ i := Nat.div_le_self _ _
    omega
  have h6 : anc (2 * m + c) (meet i (2 * m + c)) = anc m (meet i (2 * m + c)) := by
    unfold anc
    rw [hl, show Nat.log2 m + 1 - meet i (2 * m + c)
        = (Nat.log2 m - meet i (2 * m + c)) + 1 by omega, pow_succ',
      ← Nat.div_div_eq_div_mul, show (2 * m + c) / 2 = m by omega]
  have h7 : meet i (2 * m + c) ≤ meet i m :=
    (le_meet_iff hi hm).2 ⟨h1, hk, h3.trans h6⟩
  have h8 := meet_le_left i m
  have h9 := meet_le_right i m
  unfold vdist
  omega

/-- One tree has one new vertex at each of its sites. -/
lemma new_unique {G : Type} [AddCommGroup G] [DecidableEq G] {H : ℕ} {E : Finset G} {n : ℕ}
    {T : ℕ → TCell G} (hg : Good H E n T) {i j : ℕ} (hi : i ∈ newV n T) (hj : j ∈ newV n T)
    (h : posOf T i = posOf T j) : i = j := by
  simp only [newV, Finset.mem_filter, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact absurd h ((hg.2.2.1 j hj.1 hj.2.1).1 hj.2.2 i hlt hi.2.1)
  · rfl
  · exact absurd h.symm ((hg.2.2.1 i hi.1 hi.2.1).1 hi.2.2 j hlt hj.2.1)

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [DecidableEq G] [Fintype G] in
lemma pick_spec [DecidableEq G] {R : Finset G} {σ : PState G} {x y w : G} (h : pick R σ x y = some w) :
    (∃ z ∈ R, x + z = w) ∧ ¬ Found σ y w := by
  classical
  unfold pick at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  rw [List.mem_map] at h1
  obtain ⟨z, hz, rfl⟩ := h1
  exact ⟨⟨z, Finset.mem_toList.1 hz, rfl⟩, of_decide_eq_true h2⟩

/-- The pair made at time `n` is far apart at the end, and `w` becomes a pending target at `n`. -/
lemma charge (hUsed : StepUsedBound) (hSite : NewSiteBound) (hVisit : VisitOfTodoBound)
    (hPos : KeepPosBound) (hKeep : KeepBound) (hPend : PendingBound) (hGood : LinkGoodPiece)
    (hNew : NewVertexPiece) {H L : ℕ} {s : MStacks G} {a : G → Bool} {β : G → ℕ} {n n₀ : ℕ}
    (hH : 1 ≤ H) (hD : Done (stateSeq H s a β n₀)) (hn : n < n₀) {R : Finset G}
    (h0 : (0 : G) ∉ R) (hsym : ∀ z ∈ R, -z ∈ R) {x y w : G}
    (hy : newSite H (stateSeq H s a β n) = some y) (hx : x ∈ (stateSeq H s a β n).used)
    (hnear : ¬ NearNew L (stateSeq H s a β n) x)
    (hw : pick R (stateSeq H s a β n) x y = some w) (hkept : FirstKept s a y w) :
    (x ∈ (stateSeq H s a β n₀).used ∧ w ∈ (stateSeq H s a β n₀).used) ∧
      (x ≠ w ∧ ¬ Near H L (stateSeq H s a β n₀) x w ∧ x - w ∈ R) ∧
      (w ∉ (stateSeq H s a β n).used ∧ w ∉ curTodo (stateSeq H s a β n) ∧
        w ∈ curTodo (stateSeq H s a β (n + 1))) := by
  obtain ⟨⟨z, hzR, hzw⟩, hF⟩ := pick_spec hw
  have hwu : w ∉ (stateSeq H s a β n).used := fun h => hF (Or.inl h)
  have hwy : w ≠ y := fun h => hF (Or.inr (Or.inl h))
  have hwt : w ∉ curTodo (stateSeq H s a β n) := fun h => hF (Or.inr (Or.inr h))
  obtain ⟨-, e', hcur', hdone', hnext, hnext0, hlast, -, htodo⟩ := hSite G H s a β n y hy
  set p := e'.next - 1 with hp
  have hplt : p < e'.next := by
    have := Finset.mem_range.1 (Finset.mem_filter.1 hlast).1
    exact this
  have hwp : w ∈ e'.todo p := by
    rw [htodo, List.mem_filterMap]
    exact ⟨some w, List.mem_of_mem_head? hkept, rfl⟩
  have hwt' : w ∈ curTodo (stateSeq H s a β (n + 1)) := by
    simp only [curTodo, hcur', Option.elim_some, List.mem_flatMap, List.mem_range]
    exact ⟨p, hplt, hwp⟩
  have hwu' : w ∉ (stateSeq H s a β (n + 1)).used := by
    rw [hUsed G H s a β n, hy]
    simp [hwu, hwy]
  have hwfin : w ∈ (stateSeq H s a β n₀).used := (hPend G H s a β hH).2 n₀ hD (n + 1) w hwt'
  have hxfin : x ∈ (stateSeq H s a β n₀).used := (hKeep G H s a β n n₀ hn.le).1 hx
  have hxz : x - w = -z := by rw [← hzw]; abel
  have hxw : x ≠ w := by
    intro h
    have : z = 0 := by
      have h' := hxz
      rw [h, sub_self] at h'
      exact neg_eq_zero.1 h'.symm
    exact h0 (this ▸ hzR)
  refine ⟨⟨hxfin, hwfin⟩, ⟨hxw, ?_, hxz ▸ hsym z hzR⟩, hwu, hwt, hwt'⟩
  rintro ⟨E, hE, i, hi, j', hj', hix, hjw, hdist⟩
  -- the first visit of `w` is a child of the new vertex `p`
  obtain ⟨F, hF', j, hj, hje, hjp, hwj, hjw'⟩ :=
    hVisit G H s a β n₀ hH hD (n + 1) e' p w hcur' hplt hwp hwu'
  rw [hdone'] at hF'
  have hjp2 : j / 2 = p := by
    cases hc : (stateSeq H s a β n).cur with
    | none =>
      have := hnext0 hc
      omega
    | some e =>
      have he := hnext e hc
      by_contra hne
      have hlt : j / 2 < e.next := by omega
      have hk : (allTrees (stateSeq H s a β n))[(stateSeq H s a β n).done.length]? = some e := by
        simp [allTrees, hc]
      obtain ⟨e'', he'', hK⟩ := (hKeep G H s a β n (n + 1) (Nat.le_succ n)).2.2 _ e hk
      have : e'' = e' := by
        have h' : (allTrees (stateSeq H s a β (n + 1)))[(stateSeq H s a β n).done.length]?
            = some e' := by simp [allTrees, hcur', hdone']
        exact Option.some.inj (he''.symm.trans h')
      subst this
      apply hwt
      simp only [curTodo, hc, Option.elim_some, List.mem_flatMap, List.mem_range]
      exact ⟨j / 2, hlt, (hK.2.2.2 (j / 2) hlt).2.2.2.2.subset hwj⟩
  have hjc : j = 2 * p + j % 2 := by omega
  -- the trees of the final state
  have hgood : GoodState H (stateSeq H s a β n₀) := hGood G H s a β n₀
  have hcurD : (stateSeq H s a β n₀).cur = none := Option.isNone_iff_eq_none.1 hD.1
  have hall : allTrees (stateSeq H s a β n₀) = (stateSeq H s a β n₀).done := by
    simp [allTrees, hcurD]
  have huniq := (hNew G H _ hgood).2.2
  have hfull : ∀ T ∈ allTrees (stateSeq H s a β n₀), T.next = numBound H (Fintype.card G) :=
    fun T hT => hgood.2.2.2.1 T (hall ▸ hT)
  have hFmem : F ∈ allTrees (stateSeq H s a β n₀) := List.mem_of_getElem? hF'
  have hEmem : E ∈ allTrees (stateSeq H s a β n₀) := hall ▸ hE
  rw [← hfull E hEmem] at hi hj'
  have newOK : ∀ (T : Epoch G) (v : ℕ), v ∈ newV T.next T.tree →
      v < T.next ∧ Present T.tree v := by
    intro T v hv
    simp only [newV, Finset.mem_filter, Finset.mem_range] at hv
    exact ⟨hv.1, hv.2.1⟩
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hEmem
  have hlk : l = (stateSeq H s a β n).done.length :=
    huniq l _ E F j' j hl hF' (newOK E j' hj').1 (newOK E j' hj').2 (newOK F j hj).1
      (newOK F j hj).2 (hjw.trans hjw'.symm)
  obtain rfl : E = F := by
    rw [hlk] at hl
    exact Option.some.inj (hl.symm.trans hF')
  have hgE : Good H E.seen E.next E.tree := (hgood.2.2.1 E hEmem).2.2
  obtain rfl : j' = j := new_unique hgE hj' hj (add_left_cancel (hjw.trans hjw'.symm))
  -- the vertex of `x` at time `n`
  have hgoodn : GoodState H (stateSeq H s a β n) := hGood G H s a β n
  have hex : ∃ (k₀ : ℕ) (e₀ : Epoch G), (allTrees (stateSeq H s a β n))[k₀]? = some e₀ ∧
      ∃ i₀ ∈ newV e₀.next e₀.tree, e₀.root + posOf e₀.tree i₀ = x := by
    by_contra hno
    have hsum := (hNew G H _ hgoodn).2.1 fun v => if v = x then 1 else 0
    rw [Finset.sum_ite_eq' (stateSeq H s a β n).used x, ite_eq_left hx] at hsum
    have hz : ((allTrees (stateSeq H s a β n)).map fun e =>
        ∑ v ∈ newV e.next e.tree,
          (if e.root + posOf e.tree v = x then (1 : ℝ) else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro r hr
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hr
      refine Finset.sum_eq_zero fun v hv => ite_eq_right fun h => hno ?_
      obtain ⟨k₀, hk₀⟩ := List.mem_iff_getElem?.1 he₀
      exact ⟨k₀, e₀, hk₀, v, hv, h⟩
    rw [hz] at hsum
    exact one_ne_zero hsum
  obtain ⟨k₀, e₀, hk₀, i₀, hi₀, hi₀x⟩ := hex
  obtain ⟨G₀, hG₀, hK⟩ := (hKeep G H s a β n n₀ hn.le).2.2 k₀ e₀ hk₀
  obtain ⟨hpos, hnewV⟩ := hPos G e₀ G₀ hK
  have hi₀' : i₀ ∈ newV G₀.next G₀.tree := by
    have h1 : i₀ ∈ newV e₀.next G₀.tree := hnewV ▸ hi₀
    simp only [newV, Finset.mem_filter, Finset.mem_range] at h1 ⊢
    exact ⟨lt_of_lt_of_le h1.1 hK.2.2.1, h1.2⟩
  have hG₀x : G₀.root + posOf G₀.tree i₀ = x := by
    rw [hK.1, hpos i₀ (newOK e₀ i₀ hi₀).1]
    exact hi₀x
  have hk : k₀ = (stateSeq H s a β n).done.length :=
    huniq k₀ _ G₀ E i₀ i hG₀ hF' (newOK G₀ i₀ hi₀').1 (newOK G₀ i₀ hi₀').2 (newOK E i hi).1
      (newOK E i hi).2 (hG₀x.trans hix.symm)
  obtain rfl : G₀ = E := by
    rw [hk] at hG₀
    exact Option.some.inj (hG₀.symm.trans hF')
  obtain rfl : i₀ = i := new_unique hgE hi₀' hi (add_left_cancel (hG₀x.trans hix.symm))
  cases hc : (stateSeq H s a β n).cur with
  | none =>
    have hlen : (allTrees (stateSeq H s a β n)).length = k₀ := by simp [allTrees, hc, hk]
    rw [List.getElem?_eq_none hlen.le] at hk₀
    exact Option.some_ne_none _ hk₀.symm
  | some e =>
    have he : e₀ = e := by
      have h' : (allTrees (stateSeq H s a β n))[k₀]? = some e := by simp [allTrees, hc, hk]
      exact Option.some.inj (hk₀.symm.trans h')
    subst he
    refine hnear ⟨e₀, hc, i₀, hi₀, hi₀x, ?_⟩
    have hpe : p = e₀.next := by
      have := hnext e₀ hc
      omega
    have h1 : 1 ≤ i₀ := (newOK e₀ i₀ hi₀).2.1
    have h2 := vdist_le_vdist_child (c := j' % 2) h1 (newOK e₀ i₀ hi₀).1 (Nat.mod_lt _ (by norm_num))
    rw [← hpe, ← hjc] at h2
    rw [← hpe]
    exact h2.trans hdist

/-- The bound, from the facts on later states. -/
theorem of_keep (hUsed : StepUsedBound) (hSite : NewSiteBound) (hVisit : VisitOfTodoBound)
    (hPos : KeepPosBound) (hKeep : KeepBound) (hPend : PendingBound) : FirstChargePiece := by
  classical
  intro hGood hNew _ G _ _ _ H L s a β n₀ hH hD R h0 hsym
  set U := (stateSeq H s a β n₀).used with hU
  set F : G → G → Prop := fun x w =>
    x ≠ w ∧ ¬ Near H L (stateSeq H s a β n₀) x w ∧ x - w ∈ R with hFdef
  set Q : ℕ → G → Prop := fun n w =>
    w ∉ (stateSeq H s a β n).used ∧ w ∉ curTodo (stateSeq H s a β n) ∧
      w ∈ curTodo (stateSeq H s a β (n + 1)) with hQ
  have hfar : farPairs H L (fun z => if z ∈ R then (1 : ℝ) else 0) (stateSeq H s a β n₀)
      = ∑ x ∈ U, ∑ w ∈ U, if F x w then (1 : ℝ) else 0 := by
    unfold farPairs
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    by_cases h1 : x ≠ w ∧ ¬ Near H L (stateSeq H s a β n₀) x w
    · by_cases h2 : x - w ∈ R
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (show F x w from ⟨h1.1, h1.2, h2⟩)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (show ¬ F x w from fun h => h2 h.2.2)]
    · rw [ite_eq_right h1, ite_eq_right (show ¬ F x w from fun h => h1 ⟨h.1, h.2.1⟩)]
  have hone : ∀ x w : G, (∑ n ∈ Finset.range n₀, if F x w ∧ Q n w then (1 : ℝ) else 0)
      ≤ if F x w then 1 else 0 := by
    intro x w
    by_cases hf : F x w
    · rw [ite_eq_left hf, Finset.sum_boole]
      have key : ∀ m n : ℕ, m < n → Q m w → Q n w → False := by
        intro m n hmn hm hn
        rcases (hPend G H s a β hH).1 (m + 1) n hmn w hm.2.2 with h | h
        · exact hn.1 h
        · exact hn.2.1 h
      have hcard : ((Finset.range n₀).filter fun n => F x w ∧ Q n w).card ≤ 1 := by
        refine Finset.card_le_one.2 fun m hm n hn => ?_
        rw [Finset.mem_filter] at hm hn
        rcases lt_trichotomy m n with h | h | h
        · exact (key m n h hm.2.2 hn.2.2).elim
        · exact h
        · exact (key n m h hn.2.2 hm.2.2).elim
      exact_mod_cast hcard
    · rw [ite_eq_right hf]
      exact (Finset.sum_eq_zero fun n _ => ite_eq_right fun h => hf h.1).le
  have hnonneg : ∀ (n : ℕ) (x : G), (0 : ℝ) ≤ ∑ w ∈ U, if F x w ∧ Q n w then (1 : ℝ) else 0 :=
    fun n x => Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
  rw [hfar]
  unfold moments
  refine le_trans (Finset.sum_le_sum (g := fun n =>
    ∑ x ∈ U, ∑ w ∈ U, if F x w ∧ Q n w then (1 : ℝ) else 0) fun n hn => ?_) ?_
  · cases hy : newSite H (stateSeq H s a β n) with
    | none => exact Finset.sum_nonneg fun x _ => hnonneg n x
    | some y =>
      rw [Option.elim_some]
      refine le_trans (Finset.sum_le_sum fun x hx => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg
          (hKeep G H s a β n n₀ (Finset.mem_range.1 hn).le).1 fun x _ _ => hnonneg n x)
      dsimp only
      split_ifs with hnear hc
      · exact hnonneg n x
      · obtain ⟨-, w, hw, hkept⟩ := hc
        obtain ⟨⟨-, hwU⟩, hf, hq⟩ := charge hUsed hSite hVisit hPos hKeep hPend hGood hNew hH hD
          (Finset.mem_range.1 hn) h0 hsym hy hx hnear hw hkept
        refine le_trans ?_ (Finset.single_le_sum (fun v _ => by split_ifs <;> norm_num) hwU)
        rw [ite_eq_left (show F x w ∧ Q n w from ⟨hf, hq⟩)]
      · exact hnonneg n x
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hone x w

end FirstCharge

theorem FirstChargePiece_holds : FirstChargePiece :=
  FirstCharge.of_keep StepUsedBound_holds NewSiteBound_holds VisitOfTodoBound_holds
    KeepPosBound_holds KeepBound_holds PendingBound_holds

end Forest
end ArwLongrange
