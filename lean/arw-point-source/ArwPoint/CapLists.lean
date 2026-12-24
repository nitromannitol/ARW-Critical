/-
The truncated stabilization: a site which has made `K` jumps freezes. After a legal list the state
of a site is given by its number of uses and its number of particles, so activity is monotone in
the particles which arrive. This gives the abelian property and the monotonicity of the truncated
stabilization.
-/
import ArwPoint.PiecesB
import ArwPoint.Toppling

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

variable {d : ℕ}

/-! ### The state after a legal list -/

/-- The last of the first `n` instructions at `x` is a sleep. -/
def Slept (ω : Stacks d) (x : Site d) (n : ℕ) : Prop := ∃ m, n = m + 1 ∧ ω.2 x m = none

/-- After the uses `u` the site `x` holds an active particle. -/
def Act (ω : Stacks d) (u : Site d → ℕ) (x : Site d) : Prop :=
  0 < partCount d ω u x ∧ ¬ (Slept ω x (u x) ∧ partCount d ω u x = 1)

private lemma slept_state {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) (x : Site d) :
    (Slept ω x (l.count x) → (runList d ω l).1 x = none ∨
      ∃ k, 2 ≤ k ∧ (runList d ω l).1 x = some k) ∧
      (¬ Slept ω x (l.count x) → (runList d ω l).1 x ≠ none) := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp [Slept, runList]
  | append_singleton l a ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    have hs : (runList d ω (l ++ [a])).1 =
        useInstr d a (ω.2 a (l.count a)) (runList d ω l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    obtain ⟨k, hk, hk0⟩ : ∃ k, (runList d ω l).1 a = some k ∧ 0 < k := by
      cases h : (runList d ω l).1 a with
      | none => simp [h, actives] at ha
      | some k => exact ⟨k, rfl, by simpa [h, actives] using ha⟩
    have hc : ∀ y, y ≠ a → (l ++ [a]).count y = l.count y := fun y hy => by
      simp [Ne.symm hy]
    have hca : (l ++ [a]).count a = l.count a + 1 := by simp
    have hsl : Slept ω a (l.count a + 1) ↔ ω.2 a (l.count a) = none :=
      ⟨fun ⟨m, hm, h⟩ => by rwa [Nat.add_right_cancel hm], fun h => ⟨_, rfl, h⟩⟩
    rw [hs]
    cases hins : ω.2 a (l.count a) with
    | none =>
      simp only [useInstr]
      by_cases hx : x = a
      · subst hx
        rw [Function.update_self, hca, hsl, hk]
        refine ⟨fun _ => ?_, fun h => absurd hins h⟩
        match k, hk0 with
        | 1, _ => exact Or.inl rfl
        | n + 2, _ => exact Or.inr ⟨n + 2, by omega, rfl⟩
      · rw [Function.update_of_ne hx, hc x hx]
        exact ih x
    | some p =>
      have hne : nbr a p ≠ a := nbr_ne a p
      simp only [useInstr]
      by_cases hz : x = nbr a p
      · subst hz
        rw [Function.update_self, Function.update_of_ne hne, hc _ hne]
        refine ⟨fun h => Or.inr ?_, fun _ => ?_⟩
        · rcases (ih (nbr a p)).1 h with h' | ⟨n, hn, h'⟩
          · exact ⟨2, le_rfl, by rw [h']; rfl⟩
          · exact ⟨n + 1, by omega, by rw [h']; rfl⟩
        · cases (runList d ω l).1 (nbr a p) <;> simp [arrive]
      · rw [Function.update_of_ne hz]
        by_cases hx : x = a
        · subst hx
          rw [Function.update_self, hca, hsl]
          exact ⟨fun h => by simp [hins] at h, fun _ => by simp⟩
        · rw [Function.update_of_ne hx, hc x hx]
          exact ih x

lemma active_iff {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) (x : Site d) :
    0 < actives ((runList d ω l).1 x) ↔ Act ω (fun y => l.count y) x := by
  have hp : partCount d ω (fun y => l.count y) x = count ((runList d ω l).1 x) := by
    have := count_add_jumpsOut V ω l hl x
    simp only [partCount]
    omega
  have h := slept_state hl x
  unfold Act
  rw [hp]
  cases hx : (runList d ω l).1 x with
  | none =>
    have hs : Slept ω x (l.count x) := by_contra fun c => h.2 c hx
    simp [actives, count, hs]
  | some k =>
    simp only [actives, Option.getD_some, count]
    refine ⟨fun hk => ⟨hk, fun ⟨hs, h1⟩ => ?_⟩, fun hk => hk.1⟩
    rcases h.1 hs with h' | ⟨n, hn, h'⟩
    · rw [hx] at h'
      cases h'
    · rw [hx] at h'
      cases h'
      omega

lemma Act.mono {h h' : Site d → ℕ} {ins : Site d → ℕ → Instr d} {u u' : Site d → ℕ}
    {x : Site d} (hh : h x ≤ h' x) (hx : u x = u' x) (hu : ∀ y, u y ≤ u' y)
    (ha : Act (h, ins) u x) : Act (h', ins) u' x := by
  have hp : partCount d (h, ins) u x ≤ partCount d (h', ins) u' x := by
    unfold partCount
    rw [← hx]
    exact Nat.sub_le_sub_right (Nat.add_le_add hh
      (Finset.sum_le_sum fun y _ => jumpsTo_mono (h, ins) y x (hu y))) _
  refine ⟨lt_of_lt_of_le ha.1 hp, fun ⟨hs, h1⟩ => ha.2 ?_⟩
  have h0 := ha.1
  refine ⟨?_, by omega⟩
  rw [hx]
  exact hs

/-! ### Capped lists -/

lemma capLegal_nil (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) : CapLegal d V K ω [] :=
  ⟨legal_nil V ω, fun k h => by simp at h⟩

lemma capLegal_snoc (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) (l : List (Site d))
    (a : Site d) :
    CapLegal d V K ω (l ++ [a]) ↔ CapLegal d V K ω l ∧ a ∈ V ∧
      0 < actives ((runList d ω l).1 a) ∧ jumpsOut d ω a (l.count a) < K := by
  have key : (∀ (k : ℕ) (h : k < (l ++ [a]).length),
        jumpsOut d ω (l ++ [a])[k] (((l ++ [a]).take k).count (l ++ [a])[k]) < K) ↔
      (∀ (k : ℕ) (h : k < l.length), jumpsOut d ω l[k] ((l.take k).count l[k]) < K) ∧
        jumpsOut d ω a (l.count a) < K := by
    constructor
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := h k (by rw [List.length_append]; omega)
        rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
      · have := h l.length (by simp)
        simpa using this
    · rintro ⟨h, ha⟩ k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
        exact h k hk'
      · simpa using ha
  unfold CapLegal
  rw [legal_snoc, key]
  tauto

/-- A capped list for more particles on a larger set can be extended to cover any capped list. -/
lemma cap_join {V W : Finset (Site d)} (hVW : V ⊆ W) {K : ℕ} {h h' : Site d → ℕ}
    (hh : ∀ x, h x ≤ h' x) {ins : Site d → ℕ → Instr d} {l₁ l₂ : List (Site d)}
    (h1 : CapLegal d W K (h', ins) l₁) (h2 : CapLegal d V K (h, ins) l₂) :
    ∃ m, CapLegal d W K (h', ins) (l₁ ++ m) ∧ ∀ x, l₂.count x ≤ (l₁ ++ m).count x := by
  induction l₂ using List.reverseRecOn with
  | nil => exact ⟨[], by rwa [List.append_nil], fun x => by simp⟩
  | append_singleton p a ih =>
    rw [capLegal_snoc] at h2
    obtain ⟨hp, haV, ha, haK⟩ := h2
    obtain ⟨m, hm, hc⟩ := ih hp
    have hsnoc : ∀ x, (p ++ [a]).count x = p.count x + if x = a then 1 else 0 := by
      intro x
      rw [List.count_append, List.count_singleton]
      by_cases hx : x = a
      · subst hx
        simp
      · simp [hx, Ne.symm hx]
    by_cases hlt : p.count a < (l₁ ++ m).count a
    · refine ⟨m, hm, fun x => ?_⟩
      rw [hsnoc x]
      split_ifs with hx
      · subst hx
        omega
      · simpa using hc x
    · have hca : p.count a = (l₁ ++ m).count a := le_antisymm (hc a) (not_lt.1 hlt)
      refine ⟨m ++ [a], ?_, fun x => ?_⟩
      · rw [← List.append_assoc, capLegal_snoc]
        refine ⟨hm, hVW haV, ?_, hca ▸ haK⟩
        rw [active_iff hm.1]
        exact ((active_iff hp.1 a).1 ha).mono (hh a) hca hc
      · rw [← List.append_assoc, hsnoc x, List.count_append, List.count_singleton]
        have := hc x
        by_cases hx : x = a
        · subst hx
          simp only [beq_self_eq_true, ite_true]
          omega
        · simp only [hx, ite_false, add_zero]
          omega

lemma cap_count_le {V : Finset (Site d)} {K : ℕ} {ω : Stacks d} {l : List (Site d)}
    (hl : CapLegal d V K ω l) {x : Site d} {N : ℕ} (hN : K ≤ jumpsOut d ω x N) :
    l.count x ≤ N := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [capLegal_snoc] at hl
    obtain ⟨hl, -, -, hK⟩ := hl
    have := ih hl
    rw [List.count_append, List.count_singleton]
    by_cases hx : a = x
    · subst hx
      have : l.count a < N := by
        by_contra c
        have mono : jumpsOut d ω a N ≤ jumpsOut d ω a (l.count a) :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (not_lt.1 c)))
        omega
      simp only [beq_self_eq_true, ite_true]
      omega
    · simpa [hx] using this

lemma cap_jumps_le {V : Finset (Site d)} {K : ℕ} {ω : Stacks d} {l : List (Site d)}
    (hl : CapLegal d V K ω l) (x : Site d) : jumpsOut d ω x (l.count x) ≤ K := by
  induction l using List.reverseRecOn with
  | nil => simp [jumpsOut]
  | append_singleton l a ih =>
    rw [capLegal_snoc] at hl
    obtain ⟨hl, -, -, hK⟩ := hl
    by_cases hx : x = a
    · subst hx
      rw [List.count_append, List.count_singleton_self, jumpsOut_succ]
      split_ifs <;> omega
    · simpa [Ne.symm hx] using ih hl

lemma exists_jumps {ω : Stacks d} {x : Site d} (hx : {j | ω.2 x j ≠ none}.Infinite) (K : ℕ) :
    ∃ N, K ≤ jumpsOut d ω x N := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨j, hj, hNj⟩ := hx.exists_gt N
    refine ⟨j + 1, ?_⟩
    have mono : jumpsOut d ω x N ≤ jumpsOut d ω x j :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hNj.le))
    rw [jumpsOut_succ, ite_eq_left (show ω.2 x j ≠ none from hj)]
    omega

/-- A capped list after which no site can act uses every site the most. -/
lemma capCount_of_stable {V : Finset (Site d)} {K : ℕ} {h : Site d → ℕ}
    {ins : Site d → ℕ → Instr d} {l : List (Site d)} (hl : CapLegal d V K (h, ins) l)
    (hs : ∀ a ∈ V, 0 < actives ((runList d (h, ins) l).1 a) →
      K ≤ jumpsOut d (h, ins) a (l.count a)) (x : Site d) :
    capCount d V K (h, ins) x = (l.count x : ℕ∞) := by
  refine le_antisymm (iSup₂_le fun l' hl' => ?_)
    (le_iSup₂ (f := fun (l : List (Site d)) (_ : CapLegal d V K (h, ins) l) =>
      (l.count x : ℕ∞)) l hl)
  obtain ⟨m, hm, hc⟩ := cap_join subset_rfl (fun _ => le_rfl) hl hl'
  cases m with
  | nil => exact_mod_cast (by simpa using hc x)
  | cons a m =>
    have h1 : CapLegal d V K (h, ins) (l ++ [a]) := by
      rw [show l ++ a :: m = l ++ [a] ++ m by simp] at hm
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have := hm.1 k (by rw [List.length_append]; omega)
        rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
      · have := hm.2 k (by rw [List.length_append]; omega)
        rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    obtain ⟨-, haV, ha, haK⟩ := (capLegal_snoc _ _ _ _ _).1 h1
    exact absurd (hs a haV ha) (not_le.2 haK)

lemma exists_capCount {V : Finset (Site d)} {K : ℕ} {h : Site d → ℕ}
    {ins : Site d → ℕ → Instr d} (hinf : ∀ y, {j | ins y j ≠ none}.Infinite) :
    ∃ l, CapLegal d V K (h, ins) l ∧ ∀ x, capCount d V K (h, ins) x = (l.count x : ℕ∞) := by
  choose N hN using fun x => exists_jumps (ω := (h, ins)) (hinf x) K
  set S : Set ℕ := {n | ∃ l, CapLegal d V K (h, ins) l ∧ l.length = n} with hS
  have hne : S.Nonempty := ⟨0, [], capLegal_nil _ _ _, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨∑ x ∈ V, N x, ?_⟩
    rintro n ⟨l, hl, rfl⟩
    rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := V)]
    · exact Finset.sum_le_sum fun x _ => by
        rw [Multiset.coe_count]
        exact cap_count_le hl (hN x)
    · exact fun a ha => legal_mem hl.1 a (Multiset.mem_coe.1 ha)
  obtain ⟨l, hl, hlen⟩ := Nat.sSup_mem hne hbd
  refine ⟨l, hl, capCount_of_stable hl fun a haV ha => ?_⟩
  by_contra c
  have h1 : (l ++ [a]).length ∈ S :=
    ⟨_, (capLegal_snoc _ _ _ _ _).2 ⟨hl, haV, ha, not_le.1 c⟩, rfl⟩
  have := le_csSup hbd h1
  rw [List.length_append, List.length_singleton, ← hlen] at this
  omega

end ArwPoint
