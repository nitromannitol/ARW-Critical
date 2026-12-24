/-
Lemmas on visits in a box: a first visit of a site does not read the initial bit of that site,
and the event that a site is visited is measurable.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace SleeperMean

variable {d : ℕ}

/-! ## A visit does not read the bit of the visited site -/

lemma legalFor_take {th : Site d → ℕ∞} {ω : Env d} {l : List (Site d)}
    (h : LegalFor th ω l) (n : ℕ) : LegalFor th ω (l.take n) := by
  intro k hk
  have h1 : k < n ∧ k < l.length := by
    rw [List.length_take] at hk
    omega
  rw [List.getElem_take, List.take_take, min_eq_left h1.1.le]
  exact h k h1.2

lemma one_le_thr (K H : Finset (Site d)) (y : Site d) : (1 : ℕ∞) ≤ thr K H y := by
  unfold thr
  split_ifs <;> norm_num

lemma runList_take_succ (ω : Env d) (l : List (Site d)) (k : ℕ) (hk : k < l.length) :
    runList ω (l.take (k + 1)) = toppleAt d (stk ω) (runList ω (l.take k)) l[k] := by
  unfold runList
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

/-- An instruction used elsewhere, which does not send a particle to `x`, leaves `x` alone. -/
lemma useInstr_apply_of_ne (x y : Site d) (ins : Instr d) (η : Site d → Option ℕ)
    (hy : y ≠ x) (h : ∀ p, ins = some p → nbr y p ≠ x) : useInstr d y ins η x = η x := by
  cases ins with
  | none => simp only [useInstr, Function.update_of_ne hy.symm]
  | some p =>
    simp only [useInstr, Function.update_of_ne (h p rfl).symm, Function.update_of_ne hy.symm]

lemma useInstr_update (x y : Site d) (ins : Instr d) (η : Site d → Option ℕ) (v : Option ℕ)
    (hy : y ≠ x) (h : ∀ p, ins = some p → nbr y p ≠ x) :
    useInstr d y ins (Function.update η x v) = Function.update (useInstr d y ins η) x v := by
  cases ins with
  | none =>
    simp only [useInstr, Function.update_of_ne hy]
    exact Function.update_comm hy.symm _ _ _
  | some p =>
    have hn := h p rfl
    simp only [useInstr, Function.update_of_ne hy]
    rw [Function.update_comm hy.symm, Function.update_of_ne hn]
    exact Function.update_comm hn.symm _ _ _

/-- A particle sent to `x` makes `x` active. -/
lemma actives_useInstr_target (x y : Site d) (p : Fin d × Bool) (η : Site d → Option ℕ)
    (h : nbr y p = x) : 0 < actives (useInstr d y (some p) η x) := by
  subst h
  simp only [useInstr, Function.update_self]
  generalize Function.update η y (some (actives (η y) - 1)) (nbr y p) = o
  cases o <;> simp [arrive, actives]

/-- A site other than the origin which can be made active can be made active whatever its
initial bit is. -/
lemma active_other_bit (ω : Env d) (x : Site d) (hx : x ≠ 0) (b : Bool) (K : Finset (Site d))
    (h : ∃ l, LegalFor (thr K ∅) ω l ∧ 0 < actives ((runList ω l).1 x)) :
    ∃ l, LegalFor (thr K ∅) (Function.update ω.1 x b, ω.2) l ∧
      0 < actives ((runList (Function.update ω.1 x b, ω.2) l).1 x) := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List (Site d), l.length = n ∧
    LegalFor (thr K ∅) ω l ∧ 0 < actives ((runList ω l).1 x)
  have hP : ∃ n, P n := by
    obtain ⟨l, h1, h2⟩ := h
    exact ⟨_, l, rfl, h1, h2⟩
  obtain ⟨l, hlen, hl, hact⟩ := Nat.find_spec hP
  set ω' : Env d := (Function.update ω.1 x b, ω.2) with hω'
  have h0 : ∀ a : Site d → Bool, actives (initState a x) = 0 := by
    intro a
    simp only [initState, ite_eq_right hx]
    split_ifs <;> rfl
  have quiet : ∀ k < l.length, ¬ 0 < actives ((runList ω (l.take k)).1 x) := by
    intro k hk hpos
    refine Nat.find_min hP (hlen ▸ hk) ⟨l.take k, ?_, legalFor_take hl k, hpos⟩
    rw [List.length_take]
    omega
  have hne : ∀ (k : ℕ) (hk : k < l.length), l[k] ≠ x := by
    intro k hk he
    have h1 := (one_le_thr K ∅ l[k]).trans (hl k hk)
    rw [Nat.one_le_cast, he] at h1
    exact quiet k hk h1
  have inv : ∀ k < l.length,
      runList ω' (l.take k)
          = (Function.update (runList ω (l.take k)).1 x (initState ω'.1 x),
              (runList ω (l.take k)).2) ∧
        (runList ω (l.take k)).1 x = initState ω.1 x := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Prod.ext (funext fun z => ?_) rfl, rfl⟩
      change initState ω'.1 z = Function.update (initState ω.1) x (initState ω'.1 x) z
      by_cases hz : z = x
      · subst hz
        rw [Function.update_self]
      · rw [Function.update_of_ne hz]
        simp only [initState, hω', Function.update_of_ne hz]
    | succ k ih =>
      intro hk
      have hk' : k < l.length := by omega
      obtain ⟨e, ex⟩ := ih hk'
      have hq := quiet (k + 1) hk
      rw [runList_take_succ ω l k hk'] at hq ⊢
      rw [runList_take_succ ω' l k hk', e]
      have hins : ∀ p, ω.2 l[k] ((runList ω (l.take k)).2 l[k]) = some p → nbr l[k] p ≠ x := by
        intro p hp he
        apply hq
        change 0 < actives (useInstr d l[k] (ω.2 l[k] ((runList ω (l.take k)).2 l[k]))
          (runList ω (l.take k)).1 x)
        rw [hp]
        exact actives_useInstr_target x _ p _ he
      refine ⟨Prod.ext ?_ rfl, ?_⟩
      · exact useInstr_update x _ _ _ _ (hne k hk') hins
      · exact (useInstr_apply_of_ne x _ _ _ (hne k hk') hins).trans ex
  refine ⟨l, fun k hk => ?_, ?_⟩
  · rw [(inv k hk).1]
    simp only [Function.update_of_ne (hne k hk)]
    exact hl k hk
  · have hpos : l.length ≠ 0 := by
      intro hz
      rw [List.length_eq_zero_iff] at hz
      rw [hz] at hact
      exact (h0 ω.1 ▸ hact : (0 : ℕ) < 0).false
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hn' : n < l.length := by omega
    have hall : l.take (n + 1) = l := List.take_of_length_le (by omega)
    obtain ⟨e, ex⟩ := inv n hn'
    rw [← hall, runList_take_succ ω l n hn'] at hact
    rw [← hall, runList_take_succ ω' l n hn', e]
    change 0 < actives (useInstr d l[n] (ω.2 l[n] ((runList ω (l.take n)).2 l[n]))
      (runList ω (l.take n)).1 x) at hact
    change 0 < actives (useInstr d l[n] (ω.2 l[n] ((runList ω (l.take n)).2 l[n]))
      (Function.update (runList ω (l.take n)).1 x (initState ω'.1 x)) x)
    by_cases hins : ∀ p, ω.2 l[n] ((runList ω (l.take n)).2 l[n]) = some p → nbr l[n] p ≠ x
    · rw [useInstr_apply_of_ne x _ _ _ (hne n hn') hins, ex, h0] at hact
      exact absurd hact (lt_irrefl 0)
    · push Not at hins
      obtain ⟨p, hp, he⟩ := hins
      rw [hp]
      exact actives_useInstr_target x _ p _ he

lemma mem_visK_update (K : Finset (Site d)) (ω : Env d) (x : Site d) (hx : x ≠ 0) (b : Bool) :
    x ∈ visK K (Function.update ω.1 x b, ω.2) ↔ x ∈ visK K ω := by
  classical
  simp only [visK, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ?_, active_other_bit ω x hx b K⟩
  have h' := active_other_bit (Function.update ω.1 x b, ω.2) x hx (ω.1 x) K h
  simpa only [Function.update_idem, Function.update_eq_self, Prod.mk.eta] using h'

lemma zero_mem_visK (K : Finset (Site d)) (h0 : (0 : Site d) ∈ K) (ω : Env d) :
    (0 : Site d) ∈ visK K ω := by
  classical
  refine Finset.mem_filter.2 ⟨h0, [], fun k hk => ?_, ?_⟩
  · simp at hk
  · simp [runList, initState, actives]

/-! ## Measurability -/

lemma measurableSet_visK
    (hm : ∀ (l : List (Site d)) (x : Site d) (o : Option ℕ),
      MeasurableSet {ω : Env d | (runList ω l).1 x = o})
    (K : Finset (Site d)) (x : Site d) : MeasurableSet {ω : Env d | x ∈ visK K ω} := by
  classical
  have hp : ∀ (l : List (Site d)) (y : Site d) (Q : ℕ → Prop),
      MeasurableSet {ω : Env d | Q (actives ((runList ω l).1 y))} := by
    intro l y Q
    have e : {ω : Env d | Q (actives ((runList ω l).1 y))}
        = ⋃ o ∈ {o : Option ℕ | Q (actives o)}, {ω : Env d | (runList ω l).1 y = o} := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun o _ => hm l y o
  by_cases hx : x ∈ K
  · have e : {ω : Env d | x ∈ visK K ω} = ⋃ l : List (Site d),
        (⋂ k, ⋂ h : k < l.length,
          {ω : Env d | thr K ∅ l[k] ≤ (actives ((runList ω (l.take k)).1 l[k]) : ℕ∞)})
          ∩ {ω : Env d | 0 < actives ((runList ω l).1 x)} := by
      ext ω
      have h : x ∈ visK K ω
          ↔ ∃ l, LegalFor (thr K ∅) ω l ∧ 0 < actives ((runList ω l).1 x) := by
        classical
        exact Finset.mem_filter.trans (and_iff_right hx)
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact h
    rw [e]
    exact MeasurableSet.iUnion fun l => (MeasurableSet.iInter fun k => MeasurableSet.iInter
      fun _ => hp _ _ fun n => thr K ∅ l[k] ≤ (n : ℕ∞)).inter (hp l x (0 < ·))
  · have e : {ω : Env d | x ∈ visK K ω} = ∅ := by
      ext ω
      simp [visK, hx]
    rw [e]
    exact MeasurableSet.empty

end SleeperMean

end ArwThreshold
