/-
Lemmas on deleting the sleeps at some sites: the environment stays good, a run with the sleeps at
one site deleted is a run with them kept if that site is toppled only with two particles, and a site
toppled only with two particles which ends empty does not see its initial sleeper.
-/
import Threshold.DisableCut
import Threshold.WeakRunProof
import Threshold.SleeperMean

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace Disable

variable {d : ℕ}

/-! ## Deleting sleeps -/

lemma good_noSleep (W : Finset (Site d)) {ω : Env d} (h : Good ω) : Good (noSleep W ω) := by
  classical
  intro x p
  by_cases hx : x ∈ W
  · have hP : ∀ i ∈ {j | ω.2 x j = some p}, ω.2 x i ≠ none := by
      intro i hi
      rw [Set.mem_ofPred_eq] at hi
      simp [hi]
    have hinj : Set.InjOn (Nat.count fun i => ω.2 x i ≠ none) {j | ω.2 x j = some p} := by
      intro a ha b hb e
      have := congrArg (Nat.nth fun i => ω.2 x i ≠ none) e
      rwa [Nat.nth_count (p := fun i => ω.2 x i ≠ none) (hP a ha),
        Nat.nth_count (p := fun i => ω.2 x i ≠ none) (hP b hb)] at this
    refine ((h x p).image hinj).mono ?_
    rintro j ⟨i, hi, rfl⟩
    show (if x ∈ W then nthJump ω x _ else ω.2 x _) = some p
    rw [ite_eq_left hx]
    unfold nthJump
    rw [Nat.nth_count (p := fun i => ω.2 x i ≠ none) (hP i hi)]
    exact hi
  · have e : (noSleep W ω).2 x = ω.2 x := funext fun j => ite_eq_right hx
    rw [e]
    exact h x p

lemma noSleep_insert (W : Finset (Site d)) (w : Site d) (hw : w ∉ W) (ω : Env d) :
    noSleep {w} (noSleep W ω) = noSleep (insert w W) ω := by
  refine Prod.ext rfl (funext fun x => funext fun j => ?_)
  show (if x ∈ ({w} : Finset (Site d)) then nthJump (noSleep W ω) x j else (noSleep W ω).2 x j)
    = if x ∈ insert w W then nthJump ω x j else ω.2 x j
  rcases eq_or_ne x w with rfl | hx
  · have e : (noSleep W ω).2 x = ω.2 x := funext fun i => ite_eq_right hw
    have e2 : nthJump (noSleep W ω) x j = nthJump ω x j := by
      unfold nthJump
      rw [e]
    rw [ite_eq_left (Finset.mem_singleton_self x), ite_eq_left (Finset.mem_insert_self x W), e2]
  · rw [ite_eq_right (by simpa using hx)]
    show (if x ∈ W then nthJump ω x j else ω.2 x j) = _
    simp only [Finset.mem_insert, hx, false_or]

/-! ## Lifting a run past the deleted sleeps -/

/-- The sleeps before the next jump at a site with enough particles do nothing. -/
lemma idle_sleeps {ζ : Env d} {th : Site d → ℕ∞} {w : Site d} {l : List (Site d)}
    (hl : LegalFor th ζ l) (hth : 2 ≤ th w)
    (hw : th w ≤ (actives ((runList ζ l).1 w) : ℕ∞)) (n : ℕ)
    (hs : ∀ k < n, ζ.2 w (l.count w + k) = none) :
    LegalFor th ζ (l ++ List.replicate n w) ∧
      (runList ζ (l ++ List.replicate n w)).1 = (runList ζ l).1 := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hs k (hk.trans n.lt_succ_self)
    rw [List.replicate_succ', ← List.append_assoc]
    refine ⟨(Weak.legalFor_append_one _ _ _ _).2 ⟨h1, by rw [h2]; exact hw⟩, ?_⟩
    have hc : (l ++ List.replicate n w).count w = l.count w + n := by simp
    have h2a : 2 ≤ actives ((runList ζ l).1 w) := by exact_mod_cast hth.trans hw
    have hsl : sleepTry ((runList ζ l).1 w) = (runList ζ l).1 w := by
      unfold sleepTry
      split
      · next e => simp [e, actives] at h2a
      · rfl
    rw [Weak.state_append_one, h2, hc, hs n n.lt_succ_self]
    show Function.update (runList ζ l).1 w (sleepTry ((runList ζ l).1 w)) = _
    rw [hsl, Function.update_eq_self]

/-- A run with the sleeps at `w` deleted is a run with the sleeps kept, if `w` is toppled only
with two particles. The last conjunct says how many instructions are used at `w`. -/
lemma lift_sleeps {ζ : Env d} (hg : Good ζ) (hd : 1 ≤ d) {w : Site d} {th : Site d → ℕ∞}
    (hth : 2 ≤ th w) {l : List (Site d)} (hl : LegalFor th (noSleep {w} ζ) l) :
    ∃ l', LegalFor th ζ l' ∧ (runList ζ l').1 = (runList (noSleep {w} ζ) l).1 ∧
      (∀ x, x ≠ w → l'.count x = l.count x) ∧
      l'.count w = if l.count w = 0 then 0
        else Nat.nth (fun i => ζ.2 w i ≠ none) (l.count w - 1) + 1 := by
  classical
  have hinf : {i | ζ.2 w i ≠ none}.Infinite := by
    exact (hg w (⟨0, hd⟩, true)).mono fun i (hi : ζ.2 w i = some (⟨0, hd⟩, true)) =>
      show ζ.2 w i ≠ none by simp [hi]
  have hmono := Nat.nth_strictMono hinf
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], fun k hk => by simp at hk, rfl, fun _ _ => rfl, rfl⟩
  | append_singleton l a ih =>
    obtain ⟨hl1, ha⟩ := (Weak.legalFor_append_one _ _ _ _).1 hl
    obtain ⟨l', h1, h2, h3, h4⟩ := ih hl1
    rcases eq_or_ne a w with rfl | haw
    · set c := l.count a with hc
      set p := if c = 0 then 0 else Nat.nth (fun i => ζ.2 a i ≠ none) (c - 1) + 1 with hp
      set q := Nat.nth (fun i => ζ.2 a i ≠ none) c with hq
      have hpq : p ≤ q := by
        rw [hp]
        split
        · exact Nat.zero_le _
        · exact hmono (by omega)
      have hsl : ∀ k < q - p, ζ.2 a (l'.count a + k) = none := by
        intro k hk
        rw [h4]
        by_contra hne
        have e := Nat.nth_count (p := fun i => ζ.2 a i ≠ none) hne
        have hlt : Nat.count (fun i => ζ.2 a i ≠ none) (p + k) < c := by
          apply hmono.lt_iff_lt.1
          rw [e, ← hq]
          omega
        have hc0 : c ≠ 0 := by omega
        have hle := hmono.monotone (Nat.le_sub_one_of_lt hlt)
        rw [e] at hle
        rw [ite_eq_right hc0] at hp
        omega
      have hact : th a ≤ (actives ((runList ζ l').1 a) : ℕ∞) := by
        rw [h2]
        exact ha
      obtain ⟨hm1, hm2⟩ := idle_sleeps h1 hth hact (q - p) hsl
      have hcount : (l' ++ List.replicate (q - p) a).count a = q := by
        rw [List.count_append, List.count_replicate_self, h4]
        omega
      have hins : ζ.2 a q = (noSleep {a} ζ).2 a c := by
        show _ = if a ∈ ({a} : Finset (Site d)) then nthJump ζ a c else ζ.2 a c
        rw [ite_eq_left (Finset.mem_singleton_self a)]
        rfl
      refine ⟨l' ++ List.replicate (q - p) a ++ [a],
        (Weak.legalFor_append_one _ _ _ _).2 ⟨hm1, by rw [hm2]; exact hact⟩, ?_, ?_, ?_⟩
      · rw [Weak.state_append_one, Weak.state_append_one, hm2, h2, hcount, hins]
      · intro x hx
        have h0 : (List.replicate (q - p) a).count x = 0 := by
          simp [List.count_replicate, hx.symm]
        rw [List.count_append, List.count_append, List.count_append, h0, add_zero, h3 x hx]
      · have e : (l ++ [a]).count a = c + 1 := by simp [hc]
        rw [List.count_append, hcount, e, ite_eq_right (Nat.succ_ne_zero c)]
        simp [hq]
    · have hca : l'.count a = l.count a := h3 a haw
      have hins : ζ.2 a (l.count a) = (noSleep {w} ζ).2 a (l.count a) := by
        show _ = if a ∈ ({w} : Finset (Site d)) then nthJump ζ a _ else ζ.2 a _
        rw [ite_eq_right (by simpa using haw)]
      refine ⟨l' ++ [a], (Weak.legalFor_append_one _ _ _ _).2 ⟨h1, by rw [h2]; exact ha⟩,
        ?_, ?_, ?_⟩
      · rw [Weak.state_append_one, Weak.state_append_one, h2, hca, hins]
      · intro x hx
        rw [List.count_append, List.count_append, h3 x hx]
      · have e : (l ++ [a]).count w = l.count w := by simp [haw]
        have e' : (l' ++ [a]).count w = l'.count w := by simp [haw]
        rw [e, e', h4]

/-! ## A site which ends without an active particle -/

lemma mem_visK_iff (K : Finset (Site d)) (ω : Env d) (v : Site d) :
    v ∈ visK K ω ↔
      v ∈ K ∧ ∃ l, LegalFor (thr K ∅) ω l ∧ 0 < actives ((runList ω l).1 v) := by
  classical
  exact Finset.mem_filter

lemma actives_initState {a : Site d → Bool} {w : Site d} (hw : w ≠ 0) :
    actives (initState a w) = 0 := by
  unfold initState
  rw [ite_eq_right hw]
  split <;> rfl

/-- If a site toppled only with two particles ends without an active particle when it starts
empty, then the run does not see the sleeper there. -/
lemma other_bit {ζ : Env d} {w : Site d} (hw0 : w ≠ 0) {th : Site d → ℕ∞} (hw : 2 ≤ th w)
    (b : Bool) {l : List (Site d)}
    (hl : LegalFor th (Function.update ζ.1 w false, ζ.2) l)
    (h0 : actives ((runList (Function.update ζ.1 w false, ζ.2) l).1 w) = 0) :
    LegalFor th (Function.update ζ.1 w b, ζ.2) l ∧
      (runList (Function.update ζ.1 w b, ζ.2) l).1
        = Function.update (runList (Function.update ζ.1 w false, ζ.2) l).1 w
            (initState (Function.update ζ.1 w b) w) := by
  obtain ⟨-, -, -, hstay, hunv, -⟩ := WeakRunPiece_holds
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun k hk => by simp at hk, funext fun x => ?_⟩
    show initState (Function.update ζ.1 w b) x
      = Function.update (initState (Function.update ζ.1 w false)) w _ x
    rcases eq_or_ne x w with rfl | hx
    · rw [Function.update_self]
    · rw [Function.update_of_ne hx]
      unfold initState
      rw [Function.update_of_ne hx, Function.update_of_ne hx]
  | append_singleton l a ih =>
    set ω0 : Env d := (Function.update ζ.1 w false, ζ.2) with hω0
    obtain ⟨hl1, ha⟩ := (Weak.legalFor_append_one _ _ _ _).1 hl
    have h01 : actives ((runList ω0 l).1 w) = 0 := by
      by_contra h
      have := hstay d th ω0 l [a] w hw hl (Nat.pos_of_ne_zero h)
      omega
    obtain ⟨ih1, ih2⟩ := ih hl1 h01
    have haw : a ≠ w := by
      rintro rfl
      have := (hunv d th ω0 (l ++ [a]) a hw hl h0).1
      simp at this
    have hsend : ∀ p, ζ.2 a (l.count a) = some p → nbr a p ≠ w := by
      intro p hp hn
      have := SleeperMean.actives_useInstr_target w a p (runList ω0 l).1 hn
      have e : ω0.2 a (l.count a) = some p := hp
      rw [Weak.state_append_one, e] at h0
      omega
    have hact : th a ≤ (actives ((runList (Function.update ζ.1 w b, ζ.2) l).1 a) : ℕ∞) := by
      rw [ih2, Function.update_of_ne haw]
      exact ha
    refine ⟨(Weak.legalFor_append_one _ _ _ _).2 ⟨ih1, hact⟩, ?_⟩
    rw [Weak.state_append_one, Weak.state_append_one, ih2]
    exact SleeperMean.useInstr_update w a _ _ _ haw hsend

end Disable

end ArwThreshold
