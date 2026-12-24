/-
The shared facts on the stabilization of a finite set: the chosen list, the state after it and
the run in which some sites are toppled only with two particles.
-/
import Threshold.WeakRunOuts

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

open Weak

variable {d : ℕ}

/-! ## A site which is toppled only with two particles -/

private lemma actives_arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

/-- Using an instruction at another site changes a site only by the arrival of a particle. -/
private lemma useInstr_other {a w : Site d} (h : w ≠ a) (i : Instr d) (η : Site d → Option ℕ) :
    useInstr d a i η w = η w ∨ useInstr d a i η w = arrive (η w) := by
  cases i with
  | none => exact Or.inl (by simp [useInstr, h])
  | some p =>
    by_cases hw : w = nbr a p
    · subst hw
      exact Or.inr (by simp [useInstr, h])
    · exact Or.inl (by simp [useInstr, h, hw])

/-- A site with two active particles still has one after it has been toppled. -/
private lemma useInstr_self_pos {a : Site d} {η : Site d → Option ℕ} (h : 2 ≤ actives (η a))
    (i : Instr d) : 0 < actives (useInstr d a i η a) := by
  obtain ⟨n, hn⟩ : ∃ n, η a = some (n + 2) := by
    cases e : η a with
    | none => simp [e, actives] at h
    | some k =>
      simp [e, actives] at h
      exact ⟨k - 2, by congr 1; omega⟩
  cases i with
  | none => simp [useInstr, hn, sleepTry, actives]
  | some p => simp [useInstr, hn, (nbr_ne a p).symm, actives]

private lemma occupied_stays {th : Site d → ℕ∞} {ω : Env d} {l m : List (Site d)} {w : Site d}
    (hw : 2 ≤ th w) (hl : LegalFor th ω (l ++ m)) (h : 0 < actives ((runList ω l).1 w)) :
    0 < actives ((runList ω (l ++ m)).1 w) := by
  induction m using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton m a ih =>
    rw [← List.append_assoc] at hl ⊢
    obtain ⟨hl', ha⟩ := (legalFor_append_one _ _ _ _).1 hl
    have ih' := ih hl'
    rw [state_append_one]
    rcases eq_or_ne w a with rfl | hwa
    · exact useInstr_self_pos (by exact_mod_cast hw.trans ha) _
    · rcases useInstr_other hwa (ω.2 a ((l ++ m).count a)) (runList ω (l ++ m)).1 with e | e
      · rwa [e]
      · rw [e]
        exact actives_arrive_pos _

private lemma unvisited {th : Site d → ℕ∞} {ω : Env d} {w : Site d} (hw : 2 ≤ th w)
    {l : List (Site d)} (hl : LegalFor th ω l) (h : actives ((runList ω l).1 w) = 0) :
    l.count w = 0 ∧ (runList ω l).1 w = initState ω.1 w := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalFor_append_one _ _ _ _).1 hl
    rw [state_append_one] at h ⊢
    rcases eq_or_ne w a with rfl | hwa
    · have := useInstr_self_pos (η := (runList ω l).1) (a := w) (by exact_mod_cast hw.trans ha)
        (ω.2 w (l.count w))
      omega
    · rcases useInstr_other hwa (ω.2 a (l.count a)) (runList ω l).1 with e | e
      · rw [e] at h ⊢
        obtain ⟨h1, h2⟩ := ih hl' h
        exact ⟨by simp [h1, hwa.symm], h2⟩
      · have := actives_arrive_pos ((runList ω l).1 w)
        rw [e] at h
        omega

private lemma visK_weak (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hd : 1 ≤ d)
    {K : Finset (Site d)} {ω : Env d} {v : Site d} (hg : Good ω) (hv : v ∈ K) :
    v ∈ visK K ω ↔ final (thr K {v}) ω v = some 1 := by
  classical
  obtain ⟨hm, hms⟩ := stab_spec (hBS d hd K {v} ω hg)
  set m := stabList (thr K {v}) ω with hmdef
  have hf : final (thr K {v}) ω = (runList ω m).1 := rfl
  have h2 : thr K {v} v = 2 := by simp [thr, hv]
  have hm0 : LegalFor (thr K ∅) ω m := legalFor_mono (thr_empty_le K {v}) hm
  rw [hf, visK, Finset.mem_filter]
  constructor
  · rintro ⟨_, l, hl, hpos⟩
    have hlt : actives ((runList ω m).1 v) < 2 := by
      have := hms v
      rw [h2] at this
      exact_mod_cast this
    by_cases h0 : actives ((runList ω m).1 v) = 0
    · exfalso
      have hc := (unvisited h2.ge hm h0).1
      have hstab : StableFor (thr K ∅) ω m := by
        intro x
        rcases eq_or_ne x v with rfl | hx
        · rw [h0]
          simp [thr, hv]
        · have e : thr K ∅ x = thr K {v} x := by simp [thr, hx]
          rw [e]
          exact hms x
      have hl' : LegalFor (thr K ∅) ω (l ++ [v]) := by
        refine (legalFor_append_one _ _ _ _).2 ⟨hl, ?_⟩
        have e : thr K ∅ v = 1 := by simp [thr, hv]
        rw [e]
        exact_mod_cast hpos
      have := (hLA d _ ω (one_le_thr K ∅) _ m hl' hm0 hstab).1 v
      simp [hc] at this
    · have h1 : actives ((runList ω m).1 v) = 1 := by omega
      cases e : (runList ω m).1 v with
      | none => simp [e, actives] at h1
      | some k =>
        simp [e, actives] at h1
        rw [h1]
  · intro h
    exact ⟨hv, m, hm0, by rw [h]; simp [actives]⟩

/-! ## Continuing a legal list -/

private lemma extend (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hd : 1 ≤ d)
    {K : Finset (Site d)} {th : Site d → ℕ∞} {ω : Env d} (hg : Good ω)
    (hth : ∀ x, thr K ∅ x ≤ th x) {l : List (Site d)} (hl : LegalFor (thr K ∅) ω l) :
    ∃ m : List (Site d), LegalFor (thr K ∅) ω (l ++ m) ∧
      (∀ (k : ℕ) (h : k < m.length),
        th m[k] ≤ (actives ((runList ω (l ++ m.take k)).1 m[k]) : ℕ∞)) ∧
      StableFor th ω (l ++ m) := by
  classical
  obtain ⟨s, hs, hss⟩ := hBS d hd K ∅ ω hg
  have len : ∀ l', LegalFor (thr K ∅) ω l' → l'.length ≤ s.length := fun l' hl' =>
    (List.subperm_ext_iff.2 fun x _ =>
      (hLA d _ ω (one_le_thr K ∅) l' s hl' hs hss).1 x).length_le
  induction hn : s.length - l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hst : StableFor th ω l
    · exact ⟨[], by simpa using hl, by simp, by simpa using hst⟩
    · obtain ⟨x, hx⟩ := not_forall.1 hst
      rw [not_lt] at hx
      have hl' : LegalFor (thr K ∅) ω (l ++ [x]) :=
        (legalFor_append_one _ _ _ _).2 ⟨hl, (hth x).trans hx⟩
      have hlen := len _ hl'
      simp at hlen
      obtain ⟨m, hm, hmth, hmst⟩ := ih (s.length - (l ++ [x]).length)
        (by simp; omega) hl' rfl
      refine ⟨x :: m, by simpa using hm, fun k hk => ?_, by simpa using hmst⟩
      cases k with
      | zero => simpa using hx
      | succ k => simpa using hmth k (by simpa using hk)

/-! ## What a run reads -/

private lemma run_congr {ω ω' : Env d} (h1 : ω.1 = ω'.1) (l : List (Site d))
    (h2 : ∀ x j, j < l.count x → ω.2 x j = ω'.2 x j) : runList ω' l = runList ω l := by
  induction l using List.reverseRecOn with
  | nil => simp [runList, h1]
  | append_singleton l a ih =>
    have ih' := ih fun x j hj => h2 x j (hj.trans_le (by simp))
    have ha : ω.2 a (l.count a) = ω'.2 a (l.count a) := h2 a _ (by simp)
    rw [runList_append_one, runList_append_one, ih']
    unfold toppleAt
    rw [runList_uses]
    simp only [stk, ha]

private lemma read_below {ω ω' : Env d} {l : List (Site d)} (h1 : ω.1 = ω'.1)
    (h2 : ∀ x j, j < l.count x → ω.2 x j = ω'.2 x j) :
    runList ω' l = runList ω l ∧ ∀ th : Site d → ℕ∞, LegalFor th ω l → LegalFor th ω' l := by
  refine ⟨run_congr h1 l h2, fun th hl k hk => ?_⟩
  rw [run_congr h1 (l.take k) fun x j hj => h2 x j (hj.trans_le
    ((List.take_sublist k l).count_le x))]
  exact hl k hk

theorem WeakRunPiece_holds : WeakRunPiece := by
  refine ⟨fun d K H x => one_le_thr K H x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hBS d hd K H ω hg => stab_spec (hBS d hd K H ω hg)
  · exact fun hLA d th ω h1 l hl hs => final_eq hLA h1 hl hs
  · exact fun d th ω l m w hw hl h => occupied_stays hw hl h
  · exact fun d th ω l w hw hl h => unvisited hw hl h
  · exact fun hLA hBS d hd K ω v hg hv => visK_weak hLA hBS hd hg hv
  · exact fun hLA hBS d hd K th ω hg hth l hl => extend hLA hBS hd hg hth hl
  · exact fun d ω ω' l h1 h2 => read_below h1 h2
  · exact fun d K ω v => Weak.outK_le K ω v

end ArwThreshold
