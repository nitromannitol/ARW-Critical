/-
The letters of a neighbour which send the particle back to a site held with two particles, and
the list which brings it back.
-/
import Threshold.ReleaseCut
import Threshold.ReleaseSecondRun

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ} {ω : Env d}

/-! ## The letters which send the particle back -/

/-- The letters `a` of a neighbour in the state `o` send the particle back in the direction `q`
after `k` topplings of the neighbour. -/
def releaseSteps (q : Fin d × Bool) (o : Option ℕ) (a : ℕ → Instr d) (k : ℕ) : Prop :=
  (o = some 0 ∧ a 0 = some q ∧ k = 1) ∨
    (o = none ∧ ∃ n, (∀ i < n, a i = none) ∧
      ((a n = some q ∧ k = n + 1) ∨
        ∃ r, r ≠ q ∧ a n = some r ∧ a (n + 1) = some q ∧ k = n + 2))

lemma releaseSteps_of_back {q : Fin d × Bool} {o : Option ℕ} {a : ℕ → Instr d}
    (h : releaseBack q o a) : ∃ k, releaseSteps q o a k := by
  rcases h with ⟨ho, h0⟩ | ⟨ho, n, hn, h | ⟨r, hr, h1, h2⟩⟩
  · exact ⟨1, Or.inl ⟨ho, h0, rfl⟩⟩
  · exact ⟨n + 1, Or.inr ⟨ho, n, hn, Or.inl ⟨h, rfl⟩⟩⟩
  · exact ⟨n + 2, Or.inr ⟨ho, n, hn, Or.inr ⟨r, hr, h1, h2, rfl⟩⟩⟩

lemma releaseBack_of_steps {q : Fin d × Bool} {o : Option ℕ} {a : ℕ → Instr d} {k : ℕ}
    (h : releaseSteps q o a k) : releaseBack q o a := by
  rcases h with ⟨ho, h0, -⟩ | ⟨ho, n, hn, ⟨h, -⟩ | ⟨r, hr, h1, h2, -⟩⟩
  · exact Or.inl ⟨ho, h0⟩
  · exact Or.inr ⟨ho, n, hn, Or.inl h⟩
  · exact Or.inr ⟨ho, n, hn, Or.inr ⟨r, hr, h1, h2⟩⟩

lemma releaseSteps_unique {q : Fin d × Bool} {o : Option ℕ} {a : ℕ → Instr d} {k k' : ℕ}
    (h : releaseSteps q o a k) (h' : releaseSteps q o a k') : k = k' := by
  rcases h with ⟨ho, -, hk⟩ | ⟨ho, n, hn, h⟩
  · rcases h' with ⟨-, -, hk'⟩ | ⟨ho', -⟩
    · rw [hk, hk']
    · rw [ho] at ho'; simp at ho'
  rcases h' with ⟨ho', -⟩ | ⟨-, n', hn', h'⟩
  · rw [ho] at ho'; simp at ho'
  have first : ∀ m, (a m = some q ∧ k = m + 1) ∨
      (∃ r, r ≠ q ∧ a m = some r ∧ a (m + 1) = some q ∧ k = m + 2) → a m ≠ none := by
    rintro m (⟨h, -⟩ | ⟨r, -, h, -⟩) <;> simp [h]
  have e : n = n' := by
    have h1 : a n ≠ none := first n h
    have h2 : a n' ≠ none := by
      rcases h' with ⟨h, -⟩ | ⟨r, -, h, -⟩ <;> simp [h]
    rcases lt_trichotomy n n' with hlt | he | hlt
    · exact absurd (hn' n hlt) h1
    · exact he
    · exact absurd (hn n' hlt) h2
  subst e
  rcases h with ⟨h, hk⟩ | ⟨r, hr, h1, -, hk⟩
  · rcases h' with ⟨-, hk'⟩ | ⟨r, hr, h1, -⟩
    · rw [hk, hk']
    · rw [h] at h1
      exact absurd (Option.some.inj h1).symm hr
  · rcases h' with ⟨h, -⟩ | ⟨-, -, -, -, hk'⟩
    · rw [h] at h1
      exact absurd (Option.some.inj h1).symm hr
    · rw [hk, hk']

lemma releaseSteps_congr {q : Fin d × Bool} {o : Option ℕ} {a a' : ℕ → Instr d} {k : ℕ}
    (h : releaseSteps q o a k) (ha : ∀ j < k, a j = a' j) : releaseSteps q o a' k := by
  rcases h with ⟨ho, h0, hk⟩ | ⟨ho, n, hn, ⟨h, hk⟩ | ⟨r, hr, h1, h2, hk⟩⟩
  · exact Or.inl ⟨ho, by rw [← ha 0 (by omega), h0], hk⟩
  · refine Or.inr ⟨ho, n, fun i hi => ?_, Or.inl ⟨?_, hk⟩⟩
    · rw [← ha i (by omega), hn i hi]
    · rw [← ha n (by omega), h]
  · refine Or.inr ⟨ho, n, fun i hi => ?_, Or.inr ⟨r, hr, ?_, ?_, hk⟩⟩
    · rw [← ha i (by omega), hn i hi]
    · rw [← ha n (by omega), h1]
    · rw [← ha (n + 1) (by omega), h2]

/-! ## The return -/

/-- A jump: what it does at the site left, at the site reached and elsewhere. -/
private lemma release_jump {l : List (Site d)} {a : Site d} {r : Fin d × Bool}
    (h : ω.2 a (l.count a) = some r) :
    (runList ω (l ++ [a])).1 a = some (actives ((runList ω l).1 a) - 1) ∧
      (runList ω (l ++ [a])).1 (nbr a r) = arrive ((runList ω l).1 (nbr a r)) ∧
      ∀ x, x ≠ a → x ≠ nbr a r → (runList ω (l ++ [a])).1 x = (runList ω l).1 x := by
  rw [runList_snoc_fst, h]
  have hne : nbr a r ≠ a := nbr_ne_self a r
  refine ⟨?_, ?_, fun x h1 h2 => ?_⟩
  · simp [useInstr, Function.update_of_ne hne.symm]
  · simp [useInstr, Function.update_of_ne hne]
  · simp [useInstr, Function.update_of_ne h1, Function.update_of_ne h2]

/-- A neighbour which was asleep and now holds two particles does nothing on a sleep. -/
private lemma release_sleeps {K : Finset (Site d)} {l : List (Site d)} {w : Site d} (hw : w ∈ K)
    (hl : LegalFor (thr K ∅) ω l) (h2 : (runList ω l).1 w = some 2) (n : ℕ)
    (hn : ∀ i < n, ω.2 w (l.count w + i) = none) :
    LegalFor (thr K ∅) ω (l ++ List.replicate n w) ∧
      (runList ω (l ++ List.replicate n w)).1 = (runList ω l).1 := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    obtain ⟨h1, e⟩ := ih fun i hi => hn i (by omega)
    rw [List.replicate_succ', ← List.append_assoc]
    have hth : thr K ∅ w = 1 := by simp [thr, hw]
    refine ⟨(legalFor_snoc _ _ _ _).2 ⟨h1, by rw [e, h2, hth]; simp [actives]⟩, ?_⟩
    have hc : (l ++ List.replicate n w).count w = l.count w + n := by simp
    rw [runList_snoc_fst, hc, hn n (by omega), e]
    simp only [useInstr, h2, sleepTry]
    rw [← h2, Function.update_eq_self]

/-- The list which topples `v` once and then `k` times its neighbour in the direction `p`. -/
def releasePre (v : Site d) (p : Fin d × Bool) (L : List (Site d)) (k : ℕ) : List (Site d) :=
  L ++ [v] ++ List.replicate k (nbr v p)

/-- The particle comes back: the list is legal and `v` holds one particle again. -/
lemma release_back_run {K : Finset (Site d)} {v : Site d} {p : Fin d × Bool}
    (hv : v ∈ K) (hw : nbr v p ∈ K) {L : List (Site d)} {k : ℕ} (hL : LegalFor (thr K ∅) ω L)
    (h1 : (runList ω L).1 v = some 1) (hp : ω.2 v (L.count v) = some p)
    (hk : releaseSteps (p.1, !p.2) ((runList ω L).1 (nbr v p))
      (fun j => ω.2 (nbr v p) (L.count (nbr v p) + j)) k) :
    LegalFor (thr K ∅) ω (releasePre v p L k) ∧
      (runList ω (releasePre v p L k)).1 v = some 1 := by
  set w := nbr v p with hwdef
  set q : Fin d × Bool := (p.1, !p.2) with hqdef
  have hwv : w ≠ v := nbr_ne_self v p
  have hq : nbr w q = v := nbr_nbr_not v p
  have thv : thr K ∅ v = 1 := by simp [thr, hv]
  have thw : thr K ∅ w = 1 := by simp [thr, hw]
  have hV : LegalFor (thr K ∅) ω (L ++ [v]) :=
    (legalFor_snoc _ _ _ _).2 ⟨hL, by rw [h1, thv]; simp [actives]⟩
  obtain ⟨jv, jw, -⟩ := release_jump hp
  have ev : (runList ω (L ++ [v])).1 v = some 0 := by rw [jv, h1]; rfl
  have ew : (runList ω (L ++ [v])).1 w = arrive ((runList ω L).1 w) := jw
  have hc : (L ++ [v]).count w = L.count w := by simp [Ne.symm hwv]
  have last : ∀ (l : List (Site d)) (j : ℕ), LegalFor (thr K ∅) ω l →
      (runList ω l).1 v = some 0 → (runList ω l).1 w = some j → 1 ≤ j →
      ω.2 w (l.count w) = some q →
      LegalFor (thr K ∅) ω (l ++ [w]) ∧ (runList ω (l ++ [w])).1 v = some 1 := by
    intro l j hl e1 e2 hj he
    refine ⟨(legalFor_snoc _ _ _ _).2 ⟨hl, ?_⟩, ?_⟩
    · rw [e2, thw]
      exact_mod_cast hj
    · have h := (release_jump he).2.1
      rw [hq] at h
      rw [h, e1]
      rfl
  unfold releasePre
  rw [← hwdef]
  rcases hk with ⟨ho, h0, rfl⟩ | ⟨ho, n, hn, hk⟩
  · simp only [Nat.add_zero] at h0
    exact last _ 1 hV ev (by rw [ew, ho]; rfl) le_rfl (by rw [hc]; exact h0)
  have e2 : (runList ω (L ++ [v])).1 w = some 2 := by rw [ew, ho]; rfl
  obtain ⟨hS, eS⟩ := release_sleeps hw hV e2 n fun i hi => by rw [hc]; exact hn i hi
  have hcS : (L ++ [v] ++ List.replicate n w).count w = L.count w + n := by
    rw [List.count_append, hc, List.count_replicate_self]
  rcases hk with ⟨ha, rfl⟩ | ⟨r, hr, ha, hb, rfl⟩
  · rw [List.replicate_succ', ← List.append_assoc]
    exact last _ 2 hS (by rw [eS, ev]) (by rw [eS, e2]) (by omega) (by rw [hcS]; exact ha)
  · rw [List.replicate_succ', List.replicate_succ', ← List.append_assoc, ← List.append_assoc]
    set S := L ++ [v] ++ List.replicate n w with hSdef
    have ha' : ω.2 w (S.count w) = some r := by rw [hcS]; exact ha
    obtain ⟨o1, -, o3⟩ := release_jump ha'
    have hrv : v ≠ nbr w r := fun h => hr (nbr_injective w (h.symm.trans hq.symm))
    have hS' : LegalFor (thr K ∅) ω (S ++ [w]) :=
      (legalFor_snoc _ _ _ _).2 ⟨hS, by rw [eS, e2, thw]; simp [actives]⟩
    refine last _ 1 hS' ?_ ?_ le_rfl ?_
    · rw [o3 v (Ne.symm hwv) hrv, eS, ev]
    · rw [o1, eS, e2]; rfl
    · have : (S ++ [w]).count w = L.count w + (n + 1) := by
        rw [List.count_append, hcS]
        simp [Nat.add_assoc]
      rw [this]
      exact hb

end ArwThreshold
