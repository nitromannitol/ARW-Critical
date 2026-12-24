/-
The particles in a finite set are conserved up to the jumps out of it, so the number of jumps out
of it from one site is at most its size.
-/
import Threshold.WeakRunBase

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

open Weak

variable {d : ℕ}

/-! ## The jumps out of a finite set -/

/-- The jumps out of `K` among the first `n` instructions at `v`. -/
private noncomputable def outs (K : Finset (Site d)) (ω : Env d) (v : Site d) (n : ℕ) : ℕ :=
  open Classical in
  ((Finset.range n).filter fun j => ∃ p, ω.2 v j = some p ∧ nbr v p ∉ K).card

private lemma outs_succ (K : Finset (Site d)) (ω : Env d) (v : Site d) (n : ℕ) :
    open Classical in
    outs K ω v (n + 1)
      = outs K ω v n + if ∃ p, ω.2 v n = some p ∧ nbr v p ∉ K then 1 else 0 := by
  classical
  unfold outs
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The particles in `K` after one instruction at a site `a` of `K`: one is lost exactly when the
instruction is a jump out of `K`. -/
private lemma sum_useInstr {K : Finset (Site d)} {a : Site d} (ha : a ∈ K)
    {η : Site d → Option ℕ} (h : 0 < actives (η a)) (i : Instr d) :
    open Classical in
    (∑ x ∈ K, ArwMonotonicity.count (useInstr d a i η x))
        + (if ∃ p, i = some p ∧ nbr a p ∉ K then 1 else 0)
      = ∑ x ∈ K, ArwMonotonicity.count (η x) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, η a = some (n + 1) := by
    cases e : η a with
    | none => simp [e, actives] at h
    | some k =>
      simp [e, actives] at h
      exact ⟨k - 1, by congr 1; omega⟩
  cases i with
  | none =>
    have e : ∀ x ∈ K, ArwMonotonicity.count (useInstr d a none η x)
        = ArwMonotonicity.count (η x) := by
      intro x _
      rcases eq_or_ne x a with rfl | hx
      · cases n <;> simp [useInstr, hn, sleepTry, ArwMonotonicity.count]
      · simp [useInstr, hx]
    simp [Finset.sum_congr rfl e]
  | some p =>
    have hb : nbr a p ≠ a := nbr_ne a p
    set η' := Function.update η a (some (actives (η a) - 1)) with hη'
    have h1 : ∑ x ∈ K, ArwMonotonicity.count (η' x) + 1
        = ∑ x ∈ K, ArwMonotonicity.count (η x) := by
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha,
        Finset.sum_congr rfl fun x hx => by
          rw [hη', Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
      simp [hη', hn, actives, ArwMonotonicity.count]
      omega
    have h2 : useInstr d a (some p) η = Function.update η' (nbr a p) (arrive (η' (nbr a p))) :=
      rfl
    rw [h2]
    by_cases hbK : nbr a p ∈ K
    · have h3 : ∑ x ∈ K, ArwMonotonicity.count
            (Function.update η' (nbr a p) (arrive (η' (nbr a p))) x)
          = ∑ x ∈ K, ArwMonotonicity.count (η' x) + 1 := by
        rw [← Finset.add_sum_erase _ _ hbK, ← Finset.add_sum_erase _ _ hbK,
          Finset.sum_congr rfl fun x hx => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
        have : ArwMonotonicity.count (arrive (η' (nbr a p)))
            = ArwMonotonicity.count (η' (nbr a p)) + 1 := by
          cases η' (nbr a p) <;> simp [arrive, ArwMonotonicity.count]
        rw [Function.update_self, this]
        omega
      simp [hbK, h3, h1]
    · have h3 : ∀ x ∈ K, ArwMonotonicity.count
            (Function.update η' (nbr a p) (arrive (η' (nbr a p))) x)
          = ArwMonotonicity.count (η' x) := fun x hx => by
        rw [Function.update_of_ne (fun e : x = nbr a p => hbK (e ▸ hx))]
      simp [hbK, Finset.sum_congr rfl h3, h1]

private lemma particles_balance (K : Finset (Site d)) (ω : Env d) (l : List (Site d))
    (hl : LegalFor (thr K ∅) ω l) :
    (∑ x ∈ K, ArwMonotonicity.count ((runList ω l).1 x)) + ∑ v ∈ K, outs K ω v (l.count v)
      = ∑ x ∈ K, ArwMonotonicity.count (initState ω.1 x) := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [outs, runList]
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalFor_append_one _ _ _ _).1 hl
    have haK : a ∈ K := mem_of_legal_thr ha
    have hpos : 0 < actives ((runList ω l).1 a) := by
      have : thr K ∅ a = 1 := by simp [thr, haK]
      rw [this] at ha
      exact_mod_cast ha
    have h1 := sum_useInstr haK hpos (ω.2 a (l.count a))
    have h2 : ∑ v ∈ K, outs K ω v ((l ++ [a]).count v)
        = ∑ v ∈ K, outs K ω v (l.count v)
          + if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p ∉ K then 1 else 0 := by
      rw [← Finset.add_sum_erase _ _ haK, ← Finset.add_sum_erase _ _ haK,
        Finset.sum_congr rfl fun v hv => by
          rw [show (l ++ [a]).count v = l.count v by simp [(Finset.ne_of_mem_erase hv).symm]]]
      rw [show (l ++ [a]).count a = l.count a + 1 by simp, outs_succ]
      omega
    rw [state_append_one, h2, ← ih hl']
    omega

lemma Weak.outK_le (K : Finset (Site d)) (ω : Env d) (v : Site d) : outK K ω v ≤ K.card := by
  classical
  by_cases h : ∃ l, LegalFor (thr K ∅) ω l ∧ StableFor (thr K ∅) ω l
  swap
  · simp [outK, stabList, h]
  obtain ⟨hl, _⟩ := stab_spec h
  change outs K ω v ((stabList (thr K ∅) ω).count v) ≤ K.card
  by_cases hv : v ∈ K
  swap
  · have : (stabList (thr K ∅) ω).count v = 0 := by
      refine List.count_eq_zero.2 fun hmem => hv ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
      exact mem_of_legal_thr (hl k hk)
    simp [this, outs]
  refine (Finset.single_le_sum (f := fun w => outs K ω w ((stabList (thr K ∅) ω).count w))
    (fun _ _ => Nat.zero_le _) hv).trans ?_
  have hb := particles_balance K ω _ hl
  have hi : ∑ x ∈ K, ArwMonotonicity.count (initState ω.1 x) ≤ K.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold initState
    split_ifs <;> simp [ArwMonotonicity.count]
  omega

end ArwThreshold
