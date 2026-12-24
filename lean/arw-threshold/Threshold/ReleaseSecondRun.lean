/-
Runs which are continued after a prefix: least action from the state reached, and the return of
the particle which jumped from a site held with two particles.
-/
import Threshold.WeakRunProof
import Threshold.RunFacts
import ArwDensity.BoxPush
import ArwDensity.Conservation

open ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ} {ω : Env d} {b th : Site d → ℕ∞}

/-! ### Sleeping sites -/

/-- After a sleep as the last letter used, or on the initial sleeper, a site holds neither no
particle nor exactly one active particle. -/
lemma release_dozing (hb : ∀ x, 1 ≤ b x) {l : List (Site d)} (hl : LegalFor b ω l) (x : Site d)
    (h : if l.count x = 0 then initState ω.1 x = none else ω.2 x (l.count x - 1) = none) :
    ∀ k ≤ 1, (runList ω l).1 x ≠ some k := by
  induction l using List.reverseRecOn with
  | nil =>
    intro k _
    rw [List.count_nil, ite_eq_left rfl] at h
    rw [runList_nil]
    simp [h]
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalFor_snoc b ω l a).1 hl
    intro k hk
    rw [runList_snoc_fst]
    by_cases hx : x = a
    · subst hx
      have hc : (l ++ [x]).count x = l.count x + 1 := by simp
      rw [hc, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at h
      have h1 : 1 ≤ actives ((runList ω l).1 x) := by exact_mod_cast (hb x).trans ha
      rw [h]
      simp only [useInstr, Function.update_self]
      cases e : (runList ω l).1 x with
      | none => simp [e, actives] at h1
      | some j =>
        rcases j with _ | _ | j
        · simp [e, actives] at h1
        · simp [sleepTry]
        · simp only [sleepTry, ne_eq, Option.some.injEq]
          omega
    · have hc : (l ++ [a]).count x = l.count x := by simp [Ne.symm hx]
      rw [hc] at h
      have ih := ih hl' h
      cases e : ω.2 a (l.count a) with
      | none => simpa [useInstr, Function.update_of_ne hx] using ih k hk
      | some r =>
        by_cases hr : nbr a r = x
        · subst hr
          simp only [useInstr, Function.update_self, Function.update_of_ne hx]
          cases e' : (runList ω l).1 (nbr a r) with
          | none =>
            simp only [arrive, ne_eq, Option.some.injEq]
            omega
          | some j =>
            have h0 : j ≠ 0 := fun h0 => ih 0 (by omega) (by rw [e', h0])
            simp only [arrive, ne_eq, Option.some.injEq]
            omega
        · simpa [useInstr, Function.update_of_ne (Ne.symm hr), Function.update_of_ne hx]
            using ih k hk

/-- A sleeper was left by the last letter used, or is the initial one. -/
lemma release_asleep (l : List (Site d)) (x : Site d) (h : (runList ω l).1 x = none) :
    if l.count x = 0 then initState ω.1 x = none else ω.2 x (l.count x - 1) = none := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.count_nil, ite_eq_left rfl]
    exact h
  | append_singleton l a ih =>
    rw [runList_snoc_fst] at h
    by_cases hx : x = a
    · subst hx
      have hc : (l ++ [x]).count x = l.count x + 1 := by simp
      rw [hc, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      cases e : ω.2 x (l.count x) with
      | none => rfl
      | some r =>
        rw [e] at h
        simp [useInstr, Function.update_of_ne (nbr_ne_self x r).symm] at h
    · have hc : (l ++ [a]).count x = l.count x := by simp [Ne.symm hx]
      rw [hc]
      refine ih ?_
      cases e : ω.2 a (l.count a) with
      | none => simpa [e, useInstr, Function.update_of_ne hx] using h
      | some r =>
        rw [e] at h
        by_cases hr : nbr a r = x
        · subst hr
          simp only [useInstr, Function.update_self, Function.update_of_ne hx] at h
          cases e' : (runList ω l).1 (nbr a r) <;> simp [e', arrive] at h
        · simpa [useInstr, Function.update_of_ne (Ne.symm hr), Function.update_of_ne hx] using h

/-! ### Least action after a prefix -/

/-- A continuation of `P` by topplings legal for `th` uses no site more often than a continuation
which ends stable for `th`. The prefix need only be legal for the smaller thresholds `b`. -/
lemma release_suffix_le (hb : ∀ x, 1 ≤ b x) (hbth : ∀ x, b x ≤ th x) {P m m' : List (Site d)}
    (hm : LegalFor b ω (P ++ m)) (hs : StableFor th ω (P ++ m))
    (hm' : ∀ (i : ℕ) (h : i < m'.length),
      th m'[i] ≤ (actives ((runList ω (P ++ m'.take i)).1 m'[i]) : ℕ∞)) :
    ∀ x, (P ++ m').count x ≤ (P ++ m).count x := by
  induction m' using List.reverseRecOn with
  | nil =>
    intro x
    simp [List.count_append]
  | append_singleton m' a ih =>
    have hstep : ∀ (i : ℕ) (h : i < m'.length),
        th m'[i] ≤ (actives ((runList ω (P ++ m'.take i)).1 m'[i]) : ℕ∞) := by
      intro i hi
      have := hm' i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at this
    have ih := ih hstep
    have ha : th a ≤ (actives ((runList ω (P ++ m')).1 a) : ℕ∞) := by
      have := hm' m'.length (by simp)
      simpa using this
    have hl : LegalFor b ω (P ++ m') :=
      legalFor_append.2 ⟨hm.of_append, fun i hi => (hbth _).trans (hstep i hi)⟩
    intro x
    rw [← List.append_assoc, List.count_append, List.count_singleton]
    by_cases hx : x = a
    swap
    · simpa [Ne.symm hx] using ih x
    subst hx
    simp only [beq_self_eq_true, ite_true]
    refine Nat.succ_le_of_lt (lt_of_le_of_ne (ih x) fun hk => ?_)
    have h1 : 1 ≤ actives ((runList ω (P ++ m')).1 x) := by
      exact_mod_cast ((hb x).trans (hbth x)).trans ha
    obtain ⟨j, ej⟩ : ∃ j, (runList ω (P ++ m')).1 x = some j := by
      cases e : (runList ω (P ++ m')).1 x with
      | none => simp [e, actives] at h1
      | some j => exact ⟨j, rfl⟩
    rw [ej] at ha h1
    change th x ≤ (j : ℕ∞) at ha
    change 1 ≤ j at h1
    have hc : j ≤ ArwMonotonicity.count ((runList ω (P ++ m)).1 x) := by
      have e1 := count_runList hb hl x
      have e2 := count_runList hb hm x
      have e3 : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x ((P ++ m').count y)
          ≤ ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x ((P ++ m).count y) :=
        Finset.sum_le_sum fun y _ => jumpsTo_mono _ _ _ (ih y)
      have e4 : ArwMonotonicity.count (some j) = j := rfl
      rw [ej, hk, e4] at e1
      omega
    have hsx := hs x
    cases e : (runList ω (P ++ m)).1 x with
    | some i =>
      rw [e] at hc hsx
      change (i : ℕ∞) < th x at hsx
      change j ≤ i at hc
      have : (i : ℕ∞) < (i : ℕ∞) := hsx.trans_le (ha.trans (by exact_mod_cast hc))
      exact lt_irrefl _ this
    | none =>
      rw [e] at hc
      change j ≤ 1 at hc
      have hd := release_asleep _ x e
      rw [← hk] at hd
      exact release_dozing hb hl x hd j hc ej

/-- A site which is toppled only with two particles keeps an active particle in a continuation. -/
lemma release_keeps {P m : List (Site d)} {v : Site d} (hv : 2 ≤ th v)
    (hm : ∀ (i : ℕ) (h : i < m.length),
      th m[i] ≤ (actives ((runList ω (P ++ m.take i)).1 m[i]) : ℕ∞))
    (h0 : 0 < actives ((runList ω P).1 v)) : 0 < actives ((runList ω (P ++ m)).1 v) := by
  induction m using List.reverseRecOn with
  | nil => simpa using h0
  | append_singleton m a ih =>
    have ih := ih fun i hi => by
      have := hm i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at this
    have ha : th a ≤ (actives ((runList ω (P ++ m)).1 a) : ℕ∞) := by
      have := hm m.length (by simp)
      simpa using this
    rw [← List.append_assoc, runList_snoc_fst]
    obtain ⟨j, ej⟩ : ∃ j, (runList ω (P ++ m)).1 v = some j := by
      cases e : (runList ω (P ++ m)).1 v with
      | none => simp [e, actives] at ih
      | some j => exact ⟨j, rfl⟩
    by_cases hva : v = a
    · subst hva
      have h2 : 2 ≤ j := by
        rw [ej] at ha
        exact_mod_cast hv.trans ha
      cases e : ω.2 v ((P ++ m).count v) with
      | none =>
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
        simp [useInstr, ej, sleepTry, actives]
      | some r =>
        simp [useInstr, ej, Function.update_of_ne (nbr_ne_self v r).symm, actives]
        omega
    · cases e : ω.2 a ((P ++ m).count a) with
      | none => simpa [useInstr, Function.update_of_ne hva] using ih
      | some r =>
        by_cases hr : nbr a r = v
        · subst hr
          simp [useInstr, Function.update_of_ne hva, ej, arrive, actives]
        · simpa [useInstr, Function.update_of_ne (Ne.symm hr), Function.update_of_ne hva] using ih

end ArwThreshold
