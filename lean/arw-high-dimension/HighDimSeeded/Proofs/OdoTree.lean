/-
The tree read from the walk has the least number of jumps, and if that number is finite the
positions of the tree are the sites at which something arrives.
-/
import HighDimSeeded.Proofs.WalkMatch
import HighDimSeeded.Proofs.OdoStack

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ} (seed : Bool) (κ : KEnv d) (ω' : Marks d)

/-- The vertex `k` of the walk, if it is processed: position and emitted jumps. -/
noncomputable def nodeW (k : ℕ) : Option (Site d × List (Site d × Bool)) :=
  (walkAfter seed κ ω' (k + 1)).node k

/-- The number of jumps used at `y` before the vertex `K`. -/
noncomputable def usedW (K : ℕ) (y : Site d) : ℕ := (walkAfter seed κ ω' K).used y

/-- The vertices below `K` which are processed at `y`. -/
noncomputable def atW (K : ℕ) (y : Site d) : Finset ℕ :=
  (Finset.range K).filter fun j => (nodeW seed κ ω' j).map Prod.fst = some y

lemma mem_atW {K : ℕ} {y : Site d} {j : ℕ} :
    j ∈ atW seed κ ω' K y ↔ j < K ∧ ∃ l, nodeW seed κ ω' j = some (y, l) := by
  simp [atW]

/-- What one step of the walk does. -/
lemma step_cases (K : ℕ) :
    (nodeW seed κ ω' K = none ∧
      (walkAfter seed κ ω' (K + 1)).used = (walkAfter seed κ ω' K).used ∧
      (walkAfter seed κ ω' (K + 1)).bit = (walkAfter seed κ ω' K).bit) ∨
    ∃ y e keep, intoW ω' (walkAfter seed κ ω' K) K = some (y, e, keep) ∧
      (K = 0 ∨ keep = true) ∧
      walkAfter seed κ ω' (K + 1) = procW seed κ ω' (walkAfter seed κ ω' K) K y e keep ∧
      nodeW seed κ ω' K = some (y, listW seed κ (walkAfter seed κ ω' K) y K) := by
  have hnone := walkAfter_node_none seed κ ω' (le_refl K)
  rcases hinto : intoW ω' (walkAfter seed κ ω' K) K with _ | ⟨y, e, keep⟩
  · left
    have hS := walkStep_none seed κ ω' _ K hinto
    rw [← walkAfter_succ] at hS
    unfold nodeW
    rw [hS]
    exact ⟨hnone, rfl, rfl⟩
  · by_cases hk : K = 0 ∨ keep = true
    · right
      have hS := walkStep_proc seed κ ω' _ K _ _ _ hinto hk
      rw [← walkAfter_succ] at hS
      refine ⟨y, e, keep, rfl, hk, hS, ?_⟩
      unfold nodeW
      rw [hS]
      simp [procW]
    · left
      have hS := walkStep_kill seed κ ω' _ K _ _ _ hinto hk
      rw [← walkAfter_succ] at hS
      unfold nodeW
      rw [hS]
      exact ⟨hnone, rfl, rfl⟩

lemma node_eq_nodeW {j K : ℕ} (h : j < K) :
    (walkAfter seed κ ω' K).node j = nodeW seed κ ω' j :=
  (walkAfter_stable seed κ ω' h).1

lemma root_node : ∃ l, nodeW seed κ ω' 0 = some (0, l) := by
  rcases step_cases seed κ ω' 0 with h | ⟨y, e, keep, hinto, -, -, hn⟩
  · have hinto : intoW ω' (walkAfter seed κ ω' 0) 0 = some (0, (ω' 0).1, (ω' 0).2.2.2) := by
      simp [intoW]
    have hS := walkStep_proc seed κ ω' _ 0 _ _ _ hinto (Or.inl rfl)
    rw [← walkAfter_succ] at hS
    have := h.1
    unfold nodeW at this
    rw [hS] at this
    simp [procW] at this
  · have hy : y = 0 := by
      rw [intoW, ite_eq_left rfl] at hinto
      exact (Prod.mk.inj (Option.some.inj hinto)).1.symm
    subst hy
    exact ⟨_, hn⟩

lemma atW_succ (K : ℕ) (y : Site d) :
    atW seed κ ω' (K + 1) y =
      if (nodeW seed κ ω' K).map Prod.fst = some y then insert K (atW seed κ ω' K y)
      else atW seed κ ω' K y := by
  unfold atW
  rw [Finset.range_add_one, Finset.filter_insert]

lemma card_atW_succ (K : ℕ) (y : Site d) :
    (atW seed κ ω' (K + 1) y).card =
      (atW seed κ ω' K y).card + if (nodeW seed κ ω' K).map Prod.fst = some y then 1 else 0 := by
  rw [atW_succ]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [atW])]
  · rfl

/-- The jumps used and the stored bit are determined by the number of arrivals. -/
lemma used_bit (K : ℕ) (y : Site d) :
    usedW seed κ ω' K y = siteJumps seed κ y (atW seed κ ω' K y).card ∧
      (walkAfter seed κ ω' K).bit y =
        if (atW seed κ ω' K y).card = 0 then none
        else some (gapBit (κ.1.2 y) ((atW seed κ ω' K y).card +
          ((seedEnv seed κ).1.1 y).toNat - 1)) := by
  induction K generalizing y with
  | zero => simp [usedW, walkAfter, atW, siteJumps]
  | succ K ih =>
    rcases step_cases seed κ ω' K with ⟨hn, hu, hb⟩ | ⟨z, e, keep, -, -, hS, hn⟩
    · have hc : (atW seed κ ω' (K + 1) y).card = (atW seed κ ω' K y).card := by
        rw [card_atW_succ, hn]
        simp
      unfold usedW
      rw [hu, hb, hc]
      exact ih y
    · have hc : (atW seed κ ω' (K + 1) y).card
          = (atW seed κ ω' K y).card + if z = y then 1 else 0 := by
        rw [card_atW_succ, hn]
        simp
      unfold usedW
      rw [hS, hc]
      by_cases hz : z = y
      swap
      · rw [ite_eq_right hz, add_zero]
        simp only [procW, Function.update_of_ne (Ne.symm hz)]
        exact ih y
      subst hz
      rw [ite_eq_left rfl]
      obtain ⟨hu, hb⟩ := ih z
      set v := (atW seed κ ω' K z).card with hv
      set a := ((seedEnv seed κ).1.1 z).toNat with ha
      have ha1 : a ≤ 1 := Bool.toNat_le _
      have hold : (oldW seed κ (walkAfter seed κ ω' K) z K).toNat
          = if v = 0 then a else (gapBit (κ.1.2 z) (v + a - 1)).toNat := by
        unfold oldW
        rw [hb]
        split_ifs with h0 hs
        · -- the first visit
          have hKz : K = 0 ↔ z = 0 := by
            constructor
            · rintro rfl
              obtain ⟨l, hl⟩ := root_node seed κ ω'
              rw [hn] at hl
              exact (Prod.mk.inj (Option.some.inj hl)).1
            · rintro rfl
              by_contra hK
              obtain ⟨l, hl⟩ := root_node seed κ ω'
              have : (0 : ℕ) ∈ atW seed κ ω' K 0 :=
                (mem_atW seed κ ω').2 ⟨Nat.pos_of_ne_zero hK, l, hl⟩
              rw [hv, Finset.card_eq_zero] at h0
              rw [h0] at this
              exact absurd this (by simp)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          rw [ha]
          simp [seedEnv, hs.1, hKz.1 hs.2]
        · have hKz : seed = true → K ≠ 0 → z ≠ 0 := by
            rintro - hK rfl
            obtain ⟨l, hl⟩ := root_node seed κ ω'
            have : (0 : ℕ) ∈ atW seed κ ω' K 0 :=
              (mem_atW seed κ ω').2 ⟨Nat.pos_of_ne_zero hK, l, hl⟩
            rw [hv, Finset.card_eq_zero] at h0
            rw [h0] at this
            exact absurd this (by simp)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hs
          rw [ha, Option.getD_none]
          unfold seedEnv
          cases hseed : seed
          · simp
          · have hK := hs hseed
            simp [Function.update_of_ne (hKz hseed hK)]
        all_goals simp
      have hused : (walkAfter seed κ ω' K).used z = siteJumps seed κ z v := hu
      have hsum : (walkAfter seed κ ω' K).used z
          + (oldW seed κ (walkAfter seed κ ω' K) z K).toNat = v + a := by
        rw [hused, hold]
        unfold siteJumps
        rw [← ha]
        split_ifs with h0
        · omega
        · have := Bool.toNat_le (gapBit (κ.1.2 z) (v + a - 1))
          omega
      have hfresh : freshW seed κ (walkAfter seed κ ω' K) z K = gapBit (κ.1.2 z) (v + a) := by
        unfold freshW
        rw [hsum]
      constructor
      · simp only [procW, Function.update_self]
        rw [hsum, hfresh]
        unfold siteJumps
        rw [← ha, ite_eq_right (by omega), show v + 1 + a - 1 = v + a by omega]
        cases gapBit (κ.1.2 z) (v + a) <;> first | (simp; done) | (simp; omega)
      · simp only [procW, Function.update_self]
        rw [hfresh, ite_eq_right (by omega), show v + 1 + a - 1 = v + a by omega]

/-- The jumps of a processed vertex are the next ones of its site. -/
lemma node_list {k : ℕ} {y : Site d} {l : List (Site d × Bool)}
    (h : nodeW seed κ ω' k = some (y, l)) :
    usedW seed κ ω' (k + 1) y = usedW seed κ ω' k y + l.length ∧
      ∀ c, c < l.length → l[c]? = some (outW κ y (usedW seed κ ω' k y + c)) := by
  rcases step_cases seed κ ω' k with ⟨hn, -, -⟩ | ⟨z, e, keep, -, -, hS, hn⟩
  · rw [hn] at h
    exact absurd h (by simp)
  rw [hn] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  unfold usedW
  rw [hS]
  simp only [procW, Function.update_self, listW]
  cases oldW seed κ (walkAfter seed κ ω' k) z k <;>
    cases freshW seed κ (walkAfter seed κ ω' k) z k
  all_goals
    refine ⟨by simp [add_assoc], fun c hc => ?_⟩
    rcases c with _ | _ | c <;> simp at hc ⊢

lemma usedW_mono (y : Site d) : Monotone fun K => usedW seed κ ω' K y := by
  refine monotone_nat_of_le_succ fun K => ?_
  rcases step_cases seed κ ω' K with ⟨-, hu, -⟩ | ⟨z, e, keep, -, -, hS, -⟩
  · unfold usedW
    rw [hu]
  · unfold usedW
    rw [hS]
    by_cases hy : y = z
    · subst hy
      simp only [procW, Function.update_self]
      omega
    · simp [procW, Function.update_of_ne hy]

/-- A processed vertex other than the root comes from a retained jump of its parent. -/
lemma node_source {k : ℕ} (hk : k ≠ 0) {y : Site d} {l : List (Site d × Bool)}
    (h : nodeW seed κ ω' k = some (y, l)) :
    ∃ z lz, nodeW seed κ ω' (parent k) = some (z, lz) ∧ childNo k < lz.length ∧
      z + jumpDir (κ.1.2 z) (usedW seed κ ω' (parent k) z + childNo k) = y ∧
      κ.2 z (jumpAt (κ.1.2 z) (usedW seed κ ω' (parent k) z + childNo k)) = true := by
  have hpk : parent k < k := by unfold parent; omega
  rcases step_cases seed κ ω' k with ⟨hn, -, -⟩ | ⟨w, e, keep, hinto, hkeep, -, hn⟩
  · rw [hn] at h
    exact absurd h (by simp)
  rw [hn] at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
  rw [intoW, ite_eq_right hk, node_eq_nodeW seed κ ω' hpk] at hinto
  obtain ⟨⟨z, lz⟩, hz, h2⟩ := Option.bind_eq_some_iff.1 hinto
  obtain ⟨⟨e1, e2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨hy, -, hkp⟩ := h4
  obtain ⟨hc, -⟩ := List.getElem?_eq_some_iff.1 h3
  rw [(node_list seed κ ω' hz).2 _ hc] at h3
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h3)
  refine ⟨z, lz, hz, hc, ?_, ?_⟩
  · rw [h5]
    exact hy
  · rw [h6, hkp]
    exact hkeep.resolve_left hk

/-- A retained jump of a processed vertex gives a processed child. -/
lemma node_child {p : ℕ} {z : Site d} {lz : List (Site d × Bool)}
    (hz : nodeW seed κ ω' p = some (z, lz)) {c : ℕ} (hc : c < lz.length) (hc2 : c < 2)
    (hk : κ.2 z (jumpAt (κ.1.2 z) (usedW seed κ ω' p z + c)) = true) :
    ∃ l, nodeW seed κ ω' (2 * p + 1 + c) =
      some (z + jumpDir (κ.1.2 z) (usedW seed κ ω' p z + c), l) := by
  set k := 2 * p + 1 + c with hkdef
  have hpar : parent k = p := by unfold parent; omega
  have hch : childNo k = c := by unfold childNo; omega
  have hinto : intoW ω' (walkAfter seed κ ω' k) k =
      some (z + jumpDir (κ.1.2 z) (usedW seed κ ω' p z + c),
        jumpDir (κ.1.2 z) (usedW seed κ ω' p z + c), true) := by
    rw [intoW, ite_eq_right (by omega), hpar, node_eq_nodeW seed κ ω' (show p < k by omega), hz,
      Option.bind_some, hch]
    change (lz[c]?).map _ = _
    rw [(node_list seed κ ω' hz).2 c hc]
    simp [outW, hk]
  have hS := walkStep_proc seed κ ω' _ k _ _ _ hinto (Or.inr rfl)
  rw [← walkAfter_succ] at hS
  refine ⟨listW seed κ (walkAfter seed κ ω' k)
    (z + jumpDir (κ.1.2 z) (usedW seed κ ω' p z + c)) k, ?_⟩
  unfold nodeW
  rw [hS]
  simp only [procW, Function.update_self]

/-! ## The counts of jumps as a finite function -/

/-- The position of the vertex `j`, and the origin if it is not processed. -/
noncomputable def siteW (j : ℕ) : Site d := ((nodeW seed κ ω' j).map Prod.fst).getD 0

/-- The numbers of jumps of the sites before the vertex `K`. -/
noncomputable def odoW (K : ℕ) : Site d →₀ ℕ :=
  Finsupp.onFinset ((Finset.range K).image (siteW seed κ ω')) (usedW seed κ ω' K) fun y hy => by
    rw [(used_bit seed κ ω' K y).1] at hy
    have h : (atW seed κ ω' K y).card ≠ 0 := fun h => hy (by simp [h, siteJumps])
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h
    obtain ⟨hjK, l, hl⟩ := (mem_atW seed κ ω').1 hj
    exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjK, by simp [siteW, hl]⟩

@[simp] lemma odoW_apply (K : ℕ) (y : Site d) : odoW seed κ ω' K y = usedW seed κ ω' K y := rfl

/-- The number of jumps of the vertex `k`. -/
noncomputable def lenW (k : ℕ) : ℕ := (nodeW seed κ ω' k).elim 0 fun n => n.2.length

lemma sum_odoW (K : ℕ) :
    ((odoW seed κ ω' K).sum fun _ n => n) = ∑ k ∈ Finset.range K, lenW seed κ ω' k := by
  induction K with
  | zero =>
    have : odoW seed κ ω' 0 = 0 := by
      ext y
      simp [usedW, walkAfter]
    simp [this]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases hn : nodeW seed κ ω' K with _ | ⟨y, l⟩
    · have h : odoW seed κ ω' (K + 1) = odoW seed κ ω' K := by
        ext z
        rcases step_cases seed κ ω' K with ⟨-, hu, -⟩ | ⟨y, e, keep, -, -, -, hn'⟩
        · simp only [odoW_apply, usedW, hu]
        · rw [hn] at hn'
          exact absurd hn' (by simp)
      simp [h, lenW, hn]
    · have h : odoW seed κ ω' (K + 1) = odoW seed κ ω' K + Finsupp.single y l.length := by
        ext z
        rw [Finsupp.add_apply, Finsupp.single_apply, odoW_apply, odoW_apply]
        by_cases hz : y = z
        · subst hz
          rw [ite_eq_left rfl]
          exact (node_list seed κ ω' hn).1
        · rw [ite_eq_right hz, add_zero]
          rcases step_cases seed κ ω' K with ⟨hn', -, -⟩ | ⟨w, e, keep, -, -, hS, hn'⟩
          · rw [hn] at hn'
            exact absurd hn' (by simp)
          · rw [hn] at hn'
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hn')
            unfold usedW
            rw [hS]
            exact Function.update_of_ne (Ne.symm hz) _ _
      rw [h, Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl]
      simp [lenW, hn]

/-! ## Arrivals -/

/-- Distinct processed vertices come from distinct retained jumps. -/
lemma card_atW_le (K : ℕ) (y : Site d) :
    (atW seed κ ω' (K + 1) y).card ≤ inflow κ (odoW seed κ ω' K) y := by
  classical
  set u := odoW seed κ ω' K with hu
  set J : Finset (Σ _ : Site d, ℕ) := u.support.sigma fun z => (Finset.range (u z)).filter fun i =>
    z + jumpDir (κ.1.2 z) i = y ∧ κ.2 z (jumpAt (κ.1.2 z) i) = true with hJ
  have h1 : inflow κ u y = (if y = 0 then 1 else 0) + J.card := by
    rw [hJ, Finset.card_sigma]
    rfl
  let f : ℕ → Option (Σ _ : Site d, ℕ) := fun j =>
    if j = 0 then none
    else some ⟨siteW seed κ ω' (parent j),
      usedW seed κ ω' (parent j) (siteW seed κ ω' (parent j)) + childNo j⟩
  have hsrc : ∀ j ∈ atW seed κ ω' (K + 1) y, j ≠ 0 →
      ∃ z lz, nodeW seed κ ω' (parent j) = some (z, lz) ∧ childNo j < lz.length ∧
        siteW seed κ ω' (parent j) = z ∧ parent j < K ∧
        usedW seed κ ω' (parent j) z + childNo j < usedW seed κ ω' (parent j + 1) z ∧
        (⟨z, usedW seed κ ω' (parent j) z + childNo j⟩ : Σ _ : Site d, ℕ) ∈ J := by
    intro j hj h0
    obtain ⟨hjK, l, hl⟩ := (mem_atW seed κ ω').1 hj
    obtain ⟨z, lz, hz, hc, hpos, hkeep⟩ := node_source seed κ ω' h0 hl
    have hp : parent j < K := by unfold parent; omega
    have hlt : usedW seed κ ω' (parent j) z + childNo j < usedW seed κ ω' (parent j + 1) z := by
      rw [(node_list seed κ ω' hz).1]
      omega
    have hlt' : usedW seed κ ω' (parent j) z + childNo j < u z := by
      rw [hu, odoW_apply]
      exact hlt.trans_le (usedW_mono seed κ ω' z (by omega))
    refine ⟨z, lz, hz, hc, by simp [siteW, hz], hp, hlt, ?_⟩
    rw [hJ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    exact ⟨Finsupp.mem_support_iff.2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt')), hlt', hpos, hkeep⟩
  have h2 : (atW seed κ ω' (K + 1) y).card ≤
      ((if y = 0 then {none} else ∅) ∪ J.image some).card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_union]
      by_cases h0 : j = 0
      · left
        obtain ⟨-, l, hl⟩ := (mem_atW seed κ ω').1 hj
        obtain ⟨l', hl'⟩ := root_node seed κ ω'
        rw [h0, hl'] at hl
        have hy : y = 0 := (Prod.mk.inj (Option.some.inj hl)).1.symm
        simp [f, h0, hy]
      · right
        obtain ⟨z, lz, -, -, hs, -, -, hmem⟩ := hsrc j hj h0
        refine Finset.mem_image.2 ⟨_, hmem, ?_⟩
        simp [f, h0, hs]
    · intro j hj j' hj' h
      by_cases h0 : j = 0
      · by_cases h0' : j' = 0
        · rw [h0, h0']
        · simp [f, h0, h0'] at h
      by_cases h0' : j' = 0
      · simp [f, h0, h0'] at h
      obtain ⟨z, lz, -, -, hs, -, hlt, -⟩ := hsrc j hj h0
      obtain ⟨z', lz', -, -, hs', -, hlt', -⟩ := hsrc j' hj' h0'
      simp only [f, ite_eq_right h0, ite_eq_right h0', Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, hs,
        hs'] at h
      obtain ⟨rfl, hi⟩ := h
      have hpp : parent j = parent j' := by
        rcases lt_trichotomy (parent j) (parent j') with hp | hp | hp
        · have : usedW seed κ ω' (parent j + 1) z ≤ usedW seed κ ω' (parent j') z :=
            usedW_mono seed κ ω' z (by omega)
          omega
        · exact hp
        · have : usedW seed κ ω' (parent j' + 1) z ≤ usedW seed κ ω' (parent j) z :=
            usedW_mono seed κ ω' z (by omega)
          omega
      have hcc : childNo j = childNo j' := by
        rw [hpp] at hi
        omega
      unfold parent at hpp
      unfold childNo at hcc
      omega
  refine h2.trans ?_
  rw [h1]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
  split_ifs <;> simp

lemma usedW_le_solution (u : Site d →₀ ℕ) (hu : IsOdo seed κ u) (K : ℕ) (y : Site d) :
    usedW seed κ ω' K y ≤ u y := by
  induction K generalizing y with
  | zero => simp [usedW, walkAfter]
  | succ K ih =>
    rw [(used_bit seed κ ω' (K + 1) y).1, hu y]
    exact siteJumps_mono seed κ y ((card_atW_le seed κ ω' K y).trans
      (inflow_mono κ (u := odoW seed κ ω' K) ih y))

/-! ## The finite case -/

/-- If the walk emits finitely many jumps, it processes finitely many vertices. -/
lemma nodes_finite (N : ℕ) (hN : ∀ K, ∑ k ∈ Finset.range K, lenW seed κ ω' k ≤ N) :
    ∃ K₀, ∀ k, K₀ ≤ k → nodeW seed κ ω' k = none := by
  classical
  have hfin : {k | nodeW seed κ ω' k ≠ none}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 2)
    set K := s.sup id + 1 with hK
    -- every processed vertex other than the root has its own jump
    have h1 : s.card ≤ 1 + ∑ k ∈ Finset.range K, lenW seed κ ω' k := by
      let g : ℕ → Finset ℕ := fun p => (Finset.range (lenW seed κ ω' p)).image fun c =>
        2 * p + 1 + c
      have hsub : s ⊆ insert 0 ((Finset.range K).biUnion g) := by
        intro k hk
        rw [Finset.mem_insert]
        by_cases h0 : k = 0
        · exact Or.inl h0
        right
        obtain ⟨⟨y, l⟩, hl⟩ := Option.ne_none_iff_exists'.1 (hs hk)
        obtain ⟨z, lz, hz, hc, -⟩ := node_source seed κ ω' h0 hl
        have hkK : k < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
        refine Finset.mem_biUnion.2 ⟨parent k, Finset.mem_range.2 ?_, ?_⟩
        · unfold parent
          omega
        refine Finset.mem_image.2 ⟨childNo k, Finset.mem_range.2 ?_, ?_⟩
        · simpa [lenW, hz] using hc
        · unfold parent childNo
          omega
      refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
      rw [add_comm]
      exact Nat.add_le_add_left (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (by simp))) _
    have := hN K
    omega
  obtain ⟨b, hb⟩ := hfin.bddAbove
  refine ⟨b + 1, fun k hk => ?_⟩
  by_contra h
  have : k ≤ b := hb h
  omega

/-- With finitely many processed vertices, the counts of the walk solve the equations. -/
lemma solution_of_finite (K₀ : ℕ) (h0 : ∀ k, K₀ ≤ k → nodeW seed κ ω' k = none) :
    IsOdo seed κ (odoW seed κ ω' (2 * K₀ + 2)) ∧
      ∀ x, inflow κ (odoW seed κ ω' (2 * K₀ + 2)) x = (atW seed κ ω' (2 * K₀ + 2) x).card := by
  classical
  set M := 2 * K₀ + 2 with hM
  set u := odoW seed κ ω' M with hu
  have hlt : ∀ k, nodeW seed κ ω' k ≠ none → k < K₀ := fun k hk => by
    by_contra h
    exact hk (h0 k (by omega))
  have harr : ∀ x, inflow κ u x = (atW seed κ ω' M x).card := by
    intro x
    refine le_antisymm ?_ ?_
    swap
    · refine (Finset.card_le_card ?_).trans (card_atW_le seed κ ω' M x)
      intro j hj
      obtain ⟨hjM, hl⟩ := (mem_atW seed κ ω').1 hj
      exact (mem_atW seed κ ω').2 ⟨by omega, hl⟩
    -- every retained jump into `x` gives a processed vertex at `x`
    set J : Finset (Σ _ : Site d, ℕ) := u.support.sigma fun z =>
      (Finset.range (u z)).filter fun i =>
        z + jumpDir (κ.1.2 z) i = x ∧ κ.2 z (jumpAt (κ.1.2 z) i) = true with hJ
    have h1 : inflow κ u x = (if x = 0 then 1 else 0) + J.card := by
      rw [hJ, Finset.card_sigma]
      rfl
    have hfind : ∀ z i K, i < usedW seed κ ω' K z →
        ∃ p c l, nodeW seed κ ω' p = some (z, l) ∧ c < l.length ∧ c < 2 ∧
          usedW seed κ ω' p z + c = i := by
      intro z i K
      induction K with
      | zero => simp [usedW, walkAfter]
      | succ K ih =>
        intro hi
        by_cases hlt' : i < usedW seed κ ω' K z
        · exact ih hlt'
        rcases step_cases seed κ ω' K with ⟨-, hu', -⟩ | ⟨y, e, keep, -, -, hS, hn⟩
        · unfold usedW at hi hlt'
          rw [hu'] at hi
          exact absurd hi hlt'
        have hyz : y = z := by
          by_contra h
          unfold usedW at hi hlt'
          rw [hS] at hi
          simp only [procW, Function.update_of_ne (Ne.symm h)] at hi
          exact hlt' hi
        subst hyz
        have h2 := (node_list seed κ ω' hn).1
        have h3 : (listW seed κ (walkAfter seed κ ω' K) y K).length ≤ 2 := by
          unfold listW
          split_ifs <;> simp
        exact ⟨K, i - usedW seed κ ω' K y, _, hn, by omega, by omega, by omega⟩
    have hchild : ∀ q ∈ J, ∃ k ∈ atW seed κ ω' M x, k ≠ 0 ∧
        (⟨siteW seed κ ω' (parent k),
          usedW seed κ ω' (parent k) (siteW seed κ ω' (parent k)) + childNo k⟩ :
            Σ _ : Site d, ℕ) = q := by
      rintro ⟨z, i⟩ hq
      rw [hJ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨-, hi, hpos, hkeep⟩ := hq
      obtain ⟨p, c, l, hn, hc, hc2, hpc⟩ := hfind z i M hi
      dsimp only at hpos hkeep
      rw [← hpc] at hpos hkeep
      obtain ⟨l', hl'⟩ := node_child seed κ ω' hn hc hc2 hkeep
      rw [hpos] at hl'
      have hpar : parent (2 * p + 1 + c) = p := by unfold parent; omega
      have hch : childNo (2 * p + 1 + c) = c := by unfold childNo; omega
      have hk : 2 * p + 1 + c < K₀ := hlt _ (by rw [hl']; simp)
      refine ⟨2 * p + 1 + c, (mem_atW seed κ ω').2 ⟨by omega, l', hl'⟩, by omega, ?_⟩
      have hs : siteW seed κ ω' p = z := by simp [siteW, hn]
      rw [hpar, hch, hs, hpc]
    let f : ℕ → Option (Σ _ : Site d, ℕ) := fun j =>
      if j = 0 then none
      else some ⟨siteW seed κ ω' (parent j),
        usedW seed κ ω' (parent j) (siteW seed κ ω' (parent j)) + childNo j⟩
    have h2 : ((if x = 0 then {none} else ∅) ∪ J.image some) ⊆
        (atW seed κ ω' M x).image f := by
      intro o ho
      rw [Finset.mem_union] at ho
      rw [Finset.mem_image]
      rcases ho with ho | ho
      · split_ifs at ho with hx
        · obtain ⟨l, hl⟩ := root_node seed κ ω'
          refine ⟨0, (mem_atW seed κ ω').2 ⟨by omega, l, by rw [hx]; exact hl⟩, ?_⟩
          simp [f, Finset.mem_singleton.1 ho]
        · exact absurd ho (by simp)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ho
        obtain ⟨k, hk, hk0, hkq⟩ := hchild q hq
        exact ⟨k, hk, by simp only [f, ite_eq_right hk0, hkq]⟩
    have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Option.some_injective _)]
      at h3
    · rw [h1]
      refine le_trans (Nat.add_le_add_right ?_ _) h3
      split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro o ho ho'
      split_ifs at ho
      · rw [Finset.mem_singleton] at ho
        obtain ⟨q, -, hq⟩ := Finset.mem_image.1 ho'
        rw [ho] at hq
        exact Option.some_ne_none q hq
      · exact absurd ho (by simp)
  refine ⟨fun x => ?_, harr⟩
  rw [harr x, hu, odoW_apply]
  exact (used_bit seed κ ω' M x).1

/-! ## The theorem -/

open scoped Classical in
lemma jumpTotal_eq (hW : WalkMatchStmt) :
    jumpTotal seed ⊤ (walkMarks seed κ ω') = ∑' k, (lenW seed κ ω' k : ℝ≥0∞) := by
  unfold jumpTotal
  refine tsum_congr fun k => ?_
  obtain ⟨h1, h2⟩ := hW d seed κ ω' k
  change _ ↔ (nodeW seed κ ω' k).isSome = true at h1
  change ∀ y l, nodeW seed κ ω' k = some (y, l) → _ at h2
  rcases hn : nodeW seed κ ω' k with _ | ⟨y, l⟩
  · rw [hn] at h1
    have h3 : ¬ Alive seed ⊤ (walkMarks seed κ ω') k := by simpa using h1
    rw [ite_eq_right h3]
    simp [lenW, hn]
  · rw [hn] at h1
    have h3 : Alive seed ⊤ (walkMarks seed κ ω') k := h1.2 rfl
    rw [ite_eq_left h3, (h2 y l hn).2]
    simp [lenW, hn]

theorem OdoTreeStmt_holds : OdoTreeStmt := by
  intro hW d seed κ ω'
  have htot := jumpTotal_eq seed κ ω' hW
  have hsum : ∀ K, ∑ k ∈ Finset.range K, (lenW seed κ ω' k : ℝ≥0∞)
      = (((odoW seed κ ω' K).sum fun _ n => n : ℕ) : ℝ≥0∞) := by
    intro K
    rw [sum_odoW, Nat.cast_sum]
  have hupper : jumpTotal seed ⊤ (walkMarks seed κ ω') ≤ minJumps seed κ := by
    refine le_iInf₂ fun u hu => ?_
    rw [htot, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K => ?_
    rw [hsum]
    exact_mod_cast sum_mono (usedW_le_solution seed κ ω' u hu K)
  have hfin : jumpTotal seed ⊤ (walkMarks seed κ ω') ≠ ⊤ → ∃ K₀,
      (∀ k, K₀ ≤ k → nodeW seed κ ω' k = none) := by
    intro htop
    obtain ⟨N, hN⟩ : ∃ N : ℕ, jumpTotal seed ⊤ (walkMarks seed κ ω') ≤ N := by
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt htop
      exact ⟨N, hN.le⟩
    refine nodes_finite seed κ ω' N fun K => ?_
    have h1 : ∑ k ∈ Finset.range K, (lenW seed κ ω' k : ℝ≥0∞) ≤ N :=
      le_trans (ENNReal.sum_le_tsum _) (htot ▸ hN)
    exact_mod_cast h1
  have hle : ∀ K, (((odoW seed κ ω' K).sum fun _ n => n : ℕ) : ℝ≥0∞)
      ≤ jumpTotal seed ⊤ (walkMarks seed κ ω') := by
    intro K
    rw [← hsum, htot]
    exact ENNReal.sum_le_tsum _
  have heq : jumpTotal seed ⊤ (walkMarks seed κ ω') = minJumps seed κ := by
    refine le_antisymm hupper ?_
    by_cases htop : jumpTotal seed ⊤ (walkMarks seed κ ω') = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨K₀, h0⟩ := hfin htop
    exact (iInf₂_le _ (solution_of_finite seed κ ω' K₀ h0).1).trans (hle _)
  refine ⟨heq, fun htop => ?_⟩
  obtain ⟨K₀, h0⟩ := hfin (heq ▸ htop)
  obtain ⟨hodo, harr⟩ := solution_of_finite seed κ ω' K₀ h0
  refine ⟨_, hodo, le_antisymm (heq ▸ hle _) (iInf₂_le (f := fun (u : Site d →₀ ℕ)
    (_ : IsOdo seed κ u) => ((u.sum fun _ n => n : ℕ) : ℝ≥0∞)) _ hodo), fun x => ?_⟩
  rw [harr x, Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨-, l, hl⟩ := (mem_atW seed κ ω').1 hj
    obtain ⟨h1, h2⟩ := hW d seed κ ω' j
    change _ ↔ (nodeW seed κ ω' j).isSome = true at h1
    change ∀ y l, nodeW seed κ ω' j = some (y, l) → _ at h2
    exact ⟨j, h1.2 (by rw [hl]; rfl), (h2 x l hl).1⟩
  · rintro ⟨k, hk, hp⟩
    obtain ⟨h1, h2⟩ := hW d seed κ ω' k
    change _ ↔ (nodeW seed κ ω' k).isSome = true at h1
    change ∀ y l, nodeW seed κ ω' k = some (y, l) → _ at h2
    obtain ⟨⟨y, l⟩, hl⟩ := Option.isSome_iff_exists.1 (h1.1 hk)
    have hy : y = x := (h2 y l hl).1.symm.trans hp
    have hkK : k < K₀ := by
      by_contra h
      rw [h0 k (by omega)] at hl
      exact absurd hl (by simp)
    exact ⟨k, (mem_atW seed κ ω').2 ⟨by omega, l, hy ▸ hl⟩⟩

end ArwHighDim.Seeded
