/-
Part 1 of `le:inverse`: the exploration.

The counts never pass `M`, a positive count is at most the number of particles of its site, every
step raises the sum of the counts by one, and every set of sites which is closed under the last
letters has a site with a particle left.
-/
import ArwStacks.InvCut

open scoped Classical

namespace ArwStacks

universe u v

namespace InvE

open ArwStacks.Inv

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v} [∀ i, Fintype (L i)]

omit [∀ i, Fintype (L i)] in
lemma arrF_mono (net : Net W L) (f : Fut L) {r r' : W → ℕ} (h : ∀ i, r i ≤ r' i) (j : W) :
    arrF net f r j ≤ arrF net f r' j :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (h i)) fun _ _ _ => by split <;> norm_num

omit [∀ i, Fintype (L i)] in
lemma arrF_update (net : Net W L) (f : Fut L) (r : W → ℕ) (i j : W) :
    arrF net f (Function.update r i (r i + 1)) j
      = arrF net f r j + if net.head i (f i (r i)) = some j then 1 else 0 := by
  have h : ∀ l, ∑ k ∈ Finset.range (Function.update r i (r i + 1) l),
        (if net.head l (f l k) = some j then (1 : ℤ) else 0)
      = ∑ k ∈ Finset.range (r l), (if net.head l (f l k) = some j then (1 : ℤ) else 0)
        + if l = i then (if net.head i (f i (r i)) = some j then 1 else 0) else 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, Finset.sum_range_succ, ite_eq_left (rfl : l = l)]
    · rw [Function.update_of_ne hl, ite_eq_right hl, add_zero]
  unfold arrF
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [∀ i, Fintype (L i)] in
lemma adapted_rule (net : Net W L) (w : W → ℤ) (M : ℕ) : Adapted (rule net w M) := by
  intro f f' r h
  have e : arrF net f r = arrF net f' r := funext fun j =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => by
      rw [h i k (Finset.mem_range.1 hk)]
  unfold rule
  simp only [e]

omit [∀ i, Fintype (L i)] in
lemma of_rule_some {net : Net W L} {w : W → ℤ} {M : ℕ} {f : Fut L} {r : W → ℕ} {i : W}
    (h : rule net w M f r = some i) : r i < M ∧ (r i : ℤ) < w i + arrF net f r i := by
  unfold rule at h
  split at h
  · rename_i hc
    have e := Option.some.inj h
    subst e
    exact ⟨hc.1 _, hc.2.choose_spec⟩
  · exact (Option.some_ne_none i h.symm).elim

omit [∀ i, Fintype (L i)] in
lemma of_rule_none {net : Net W L} {w : W → ℤ} {M : ℕ} {f : Fut L} {r : W → ℕ}
    (h : rule net w M f r = none) :
    (∃ i, M ≤ r i) ∨ ∀ i, w i + arrF net f r i ≤ r i := by
  by_cases hM : ∀ i, r i < M
  · refine Or.inr fun i => not_lt.1 fun hi => ?_
    unfold rule at h
    rw [dite_eq_left ⟨hM, i, hi⟩] at h
    exact Option.some_ne_none _ h
  · obtain ⟨i, hi⟩ := not_forall.1 hM
    exact Or.inl ⟨i, not_lt.1 hi⟩

omit [Fintype W] [∀ i, Fintype (L i)] in
lemma run_none {s : Rule L} {f : Fut L} {n : ℕ} (h : s f (run s f n) = none) :
    run s f (n + 1) = run s f n := by
  change (s f (run s f n)).elim (run s f n) _ = _
  rw [h]
  rfl

omit [Fintype W] [∀ i, Fintype (L i)] in
lemma run_some {s : Rule L} {f : Fut L} {n : ℕ} {i : W} (h : s f (run s f n) = some i) :
    run s f (n + 1) = Function.update (run s f n) i (run s f n i + 1) := by
  change (s f (run s f n)).elim (run s f n) _ = _
  rw [h]
  rfl

omit [∀ i, Fintype (L i)] in
/-- The invariants of the exploration. -/
lemma invariant (net : Net W L) (w : W → ℤ) (M : ℕ) (f : Fut L) (n : ℕ) :
    let r := run (rule net w M) f n
    (∀ i, r i ≤ M) ∧
    (∀ i, 0 < r i → (r i : ℤ) ≤ w i + arrF net f r i) ∧
    (rule net w M f r = none ∨ ∑ i, r i = n) ∧
    ∀ C : Finset W, C.Nonempty → (∀ i ∈ C, 0 < r i) →
      (∀ i ∈ C, ∃ j ∈ C, net.head i (f i (r i - 1)) = some j) →
      ∃ j ∈ C, (r j : ℤ) < w j + arrF net f r j := by
  induction n with
  | zero =>
    refine ⟨fun i => Nat.zero_le _, fun i hi => absurd hi (lt_irrefl 0),
      Or.inr (by simp [run]), fun C hC hpos _ => ?_⟩
    obtain ⟨i, hi⟩ := hC
    exact absurd (hpos i hi) (lt_irrefl 0)
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨hM, hle, hsum, hcyc⟩ := ih
    cases hs : rule net w M f (run (rule net w M) f n) with
    | none =>
      rw [run_none hs]
      exact ⟨hM, hle, Or.inl hs, hcyc⟩
    | some i =>
      have hstep := run_some hs
      obtain ⟨hiM, hiw⟩ := of_rule_some hs
      replace hsum : ∑ l, run (rule net w M) f n l = n :=
        hsum.resolve_left (by rw [hs]; exact Option.some_ne_none i)
      rw [hstep]
      set r := run (rule net w M) f n with hr
      set r' := Function.update r i (r i + 1) with hr'
      have hmono : ∀ l, r l ≤ r' l := fun l => by
        rw [hr', Function.update_apply]
        split
        · rename_i h
          rw [h]
          omega
        · exact le_rfl
      have hself : r' i = r i + 1 := Function.update_self ..
      have hother : ∀ l, l ≠ i → r' l = r l := fun l hl => Function.update_of_ne hl ..
      have harr := arrF_update net f r i
      rw [← hr'] at harr
      refine ⟨fun l => ?_, fun l hl => ?_, Or.inr ?_, fun C hC hpos hclosed => ?_⟩
      · by_cases h : l = i
        · rw [h, hself]
          omega
        · rw [hother l h]
          exact hM l
      · have hm := arrF_mono net f hmono l
        by_cases h : l = i
        · subst h
          rw [hself, harr l]
          have := arrF_mono net f hmono l
          rw [harr l] at this
          push_cast
          have h0 : (0 : ℤ) ≤ if net.head l (f l (r l)) = some l then 1 else 0 := by
            split <;> norm_num
          -- the particle which jumps was there before
          omega
        · rw [hother l h] at hl ⊢
          exact (hle l hl).trans (add_le_add le_rfl hm)
      · have : ∀ l, r' l = r l + if l = i then 1 else 0 := by
          intro l
          by_cases h : l = i
          · rw [h, hself, ite_eq_left rfl]
          · rw [hother l h, ite_eq_right h, add_zero]
        simp only [this, Finset.sum_add_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      · by_cases hiC : i ∈ C
        · obtain ⟨j, hj, hij⟩ := hclosed i hiC
          rw [hself, Nat.add_sub_cancel] at hij
          refine ⟨j, hj, ?_⟩
          rw [harr j, ite_eq_left hij]
          by_cases h : j = i
          · rw [h, hself]
            push_cast
            omega
          · have h1 := hpos j hj
            rw [hother j h] at h1 ⊢
            have := hle j h1
            omega
        · have hne : ∀ l ∈ C, l ≠ i := fun l hl h => hiC (h ▸ hl)
          obtain ⟨j, hj, h⟩ := hcyc C hC (fun l hl => by
              rw [← hother l (hne l hl)]
              exact hpos l hl) fun l hl => by
            rw [← hother l (hne l hl)]
            exact hclosed l hl
          refine ⟨j, hj, ?_⟩
          rw [hother j (hne j hj)]
          exact h.trans_le (add_le_add le_rfl (arrF_mono net f hmono j))

end InvE

open InvE ArwStacks.Inv in
theorem InvExplore_holds : InvExplore.{u, v} := by
  intro W _ _ L _ net w M
  refine ⟨adapted_rule net w M, fun f => ⟨fun n i => (invariant net w M f n).1 i, ?_⟩⟩
  have h := invariant net w M f (Fintype.card W * M)
  dsimp only at h ⊢
  obtain ⟨hM, hle, hsum, hcyc⟩ := h
  refine ⟨hle, ?_, fun hsol C hC => ?_⟩
  · rcases hsum with hs | hs
    · rcases of_rule_none hs with ⟨i, hi⟩ | h
      · exact Or.inr ⟨i, le_antisymm (hM i) hi⟩
      · exact Or.inl h
    · by_cases h : ∃ i, stop net w M f i = M
      · exact Or.inr h
      · refine Or.inl fun i => ?_
        have hlt : ∀ l, run (rule net w M) f (Fintype.card W * M) l < M := fun l =>
          lt_of_le_of_ne (hM l) fun e => h ⟨l, e⟩
        have := Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun l _ => hlt l
        rw [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
        exact absurd this (lt_irrefl _)
  · by_contra hno
    have hclosed : ∀ i ∈ C, ∃ j ∈ C,
        net.head i (f i (stop net w M f i - 1)) = some j := by
      intro i hi
      by_contra h
      exact hno ⟨i, hi, fun j hj e => h ⟨j, hj, e⟩⟩
    obtain ⟨j, -, hj⟩ := hcyc C hC (fun i _ => (hsol i).2) hclosed
    exact absurd (hsol j).1 (ne_of_gt hj)

end ArwStacks
