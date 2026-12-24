/-
A finite set with thresholds can be stabilized by a legal list when every direction occurs
infinitely often in every stack.
-/
import Threshold.Pieces
import ArwDensity.Conservation

open ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

private lemma state_append (ω : Env d) (l : List (Site d)) (a : Site d) :
    (runList ω (l ++ [a])).1 = useInstr d a (ω.2 a (l.count a)) (runList ω l).1 := by
  have h : ∀ (l : List (Site d)) (z : Site d), (runList ω l).2 z = l.count z := by
    intro l z
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      have e : (runList ω (l ++ [a])).2 =
          Function.update (runList ω l).2 a ((runList ω l).2 a + 1) := by
        simp [runList, List.foldl_append, toppleAt]
      rw [e, List.count_append, List.count_singleton]
      by_cases hz : z = a
      · subst hz; simp [ih]
      · simp [Function.update_of_ne hz, ih, Ne.symm hz]
  rw [← h l a]
  simp [runList, List.foldl_append, toppleAt, stk]

private lemma legalFor_append {th : Site d → ℕ∞} {ω : Env d} {l : List (Site d)} {a : Site d}
    (h : LegalFor th ω l) (ha : th a ≤ (actives ((runList ω l).1 a) : ℕ∞)) :
    LegalFor th ω (l ++ [a]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
  · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
    exact h k hk'
  · simpa using ha

private lemma of_legalFor_append {th : Site d → ℕ∞} {ω : Env d} {l : List (Site d)}
    {a : Site d} (h : LegalFor th ω (l ++ [a])) :
    LegalFor th ω l ∧ th a ≤ (actives ((runList ω l).1 a) : ℕ∞) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
  · have := h l.length (by simp)
    simpa using this

/-- A legal list topples only sites of `K`, each with an active particle. -/
private lemma of_legalFor_thr {K H : Finset (Site d)} {ω : Env d} {l : List (Site d)}
    {a : Site d} (h : LegalFor (thr K H) ω (l ++ [a])) :
    a ∈ K ∧ 0 < actives ((runList ω l).1 a) := by
  have h1 := (of_legalFor_append h).2
  unfold thr at h1
  split at h1
  · rename_i hK
    refine ⟨hK, ?_⟩
    split at h1
    · have : 2 ≤ actives ((runList ω l).1 a) := by exact_mod_cast h1
      omega
    · have : 1 ≤ actives ((runList ω l).1 a) := by exact_mod_cast h1
      omega
  · exact absurd h1 (by simp)

/-- A toppling in `S` does not increase the number of particles in `S`. -/
private lemma sum_count_le (S : Finset (Site d)) {a : Site d} (haS : a ∈ S) (ins : Instr d)
    (η : Site d → Option ℕ) (ha : 0 < actives (η a)) :
    ∑ y ∈ S, ArwMonotonicity.count (useInstr d a ins η y)
      ≤ ∑ y ∈ S, ArwMonotonicity.count (η y) := by
  cases ins with
  | none =>
    refine (Finset.sum_congr rfl fun y _ => ?_).le
    by_cases hy : y = a
    · subst hy; simp [useInstr, count_sleepTry]
    · simp [useInstr, Function.update_of_ne hy]
  | some p =>
    have key : ∀ y, ArwMonotonicity.count (useInstr d a (some p) η y)
        + (if y = a then 1 else 0)
        = ArwMonotonicity.count (η y) + (if y = nbr a p then 1 else 0) := by
      intro y
      by_cases hy : y = a
      · subst hy
        have e : useInstr d y (some p) η y = some (actives (η y) - 1) := by
          simp [useInstr, Function.update_of_ne (nbr_ne y p).symm]
        rw [e, ite_eq_left rfl, ite_eq_right (nbr_ne y p).symm]
        cases hη : η y with
        | none => rw [hη] at ha; simp [actives] at ha
        | some k =>
          rw [hη] at ha
          simp only [ArwMonotonicity.count, actives, Option.getD_some] at ha ⊢
          omega
      · by_cases hn : y = nbr a p
        · subst hn
          simp [useInstr, count_arrive', hy]
        · simp [useInstr, hy, hn]
    have h := Finset.sum_congr (s₁ := S) rfl fun y _ => key y
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left haS] at h
    split at h <;> omega

private lemma particles_le {K H S : Finset (Site d)} (hKS : K ⊆ S) (ω : Env d)
    (l : List (Site d)) (hl : LegalFor (thr K H) ω l) :
    ∑ y ∈ S, ArwMonotonicity.count ((runList ω l).1 y)
      ≤ ∑ y ∈ S, ArwMonotonicity.count (initState ω.1 y) := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l a ih =>
    have h := of_legalFor_thr hl
    rw [state_append]
    exact (sum_count_le S (hKS h.1) _ _ h.2).trans (ih (of_legalFor_append hl).1)

/-- The jumps from `x` to `y` are still at `y`, or were followed by topplings at `y`. -/
private lemma jumps_le {K H : Finset (Site d)} (ω : Env d) {x y : Site d} (hxy : x ≠ y)
    (l : List (Site d)) (hl : LegalFor (thr K H) ω l) :
    jumpsTo d (stk ω) x y (l.count x)
      ≤ ArwMonotonicity.count ((runList ω l).1 y) + l.count y := by
  induction l using List.reverseRecOn with
  | nil => simp [jumpsTo]
  | append_singleton l a ih =>
    have ha := (of_legalFor_thr hl).2
    have ih := ih (of_legalFor_append hl).1
    rw [state_append, List.count_append, List.count_append, List.count_singleton,
      List.count_singleton]
    by_cases hax : a = x
    · subst hax
      have h1 := count_useInstr_of_ne hxy.symm (ω.2 a (l.count a)) (runList ω l).1
      have hs : (stk ω).2 a (l.count a) = ω.2 a (l.count a) := rfl
      simp only [beq_self_eq_true, ite_true, beq_iff_eq, ite_eq_right hxy, add_zero,
        jumpsTo_succ, hs]
      omega
    · by_cases hay : a = y
      · subst hay
        have h1 := count_useInstr_self (ω.2 a (l.count a)) (runList ω l).1 ha
        simp only [beq_iff_eq, ite_eq_right hax, add_zero, beq_self_eq_true, ite_true]
        omega
      · have h1 := count_useInstr_of_ne (Ne.symm hay) (ω.2 a (l.count a)) (runList ω l).1
        simp only [beq_iff_eq, ite_eq_right hax, ite_eq_right hay, add_zero]
        omega

private lemma many_jumps {ω : Env d} (hω : Good ω) (x : Site d) (p : Fin d × Bool) (M : ℕ) :
    ∃ k, M ≤ jumpsTo d (stk ω) x (nbr x p) k := by
  obtain ⟨t, ht, htc⟩ := (hω x p).exists_subset_card_eq M
  refine ⟨t.sup id + 1, htc ▸ Finset.card_le_card fun j hj => ?_⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, p, ht hj, rfl⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)

theorem BoxStablePiece_holds : BoxStablePiece := by
  intro d hd K H ω hω
  by_contra hcon
  push Not at hcon
  have step : ∀ l, LegalFor (thr K H) ω l → ∃ a, LegalFor (thr K H) ω (l ++ [a]) := by
    intro l hl
    have h := hcon l hl
    simp only [StableFor, not_forall, not_lt] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, legalFor_append hl ha⟩
  choose next hnext using step
  let f : ℕ → {l : List (Site d) // LegalFor (thr K H) ω l} := fun n =>
    n.rec ⟨[], fun k hk => by simp at hk⟩ fun _ l => ⟨l.1 ++ [next l.1 l.2], hnext l.1 l.2⟩
  have hf : ∀ n, (f (n + 1)).1 = (f n).1 ++ [next (f n).1 (f n).2] := fun _ => rfl
  have hmem : ∀ n, ∀ z ∈ (f n).1, z ∈ K := by
    intro n
    induction n with
    | zero => intro z hz; simp [f] at hz
    | succ n ih =>
      intro z hz
      rw [hf, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact ih z hz
      · exact (of_legalFor_thr (hnext (f n).1 (f n).2)).1
  have hlen : ∀ n, ∑ z ∈ K, (f n).1.count z = n := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have hK := (of_legalFor_thr (hnext (f n).1 (f n).2)).1
      simp only [hf, List.count_append, List.count_singleton, beq_iff_eq,
        Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hK, ih]
  let U : Site d → Prop := fun x => ∀ N, ∃ n, N ≤ (f n).1.count x
  have hUK : ∀ x, U x → x ∈ K := by
    intro x hx
    obtain ⟨n, hn⟩ := hx 1
    exact hmem n x (List.count_pos_iff.1 hn)
  have hne : ∃ x, U x := by
    by_contra h
    simp only [U, not_exists, not_forall] at h
    choose N hN using h
    have h1 := Finset.sum_le_sum (s := K) fun x _ => (not_le.1 (hN x (∑ z ∈ K, N z + 1))).le
    have h2 := hlen (∑ z ∈ K, N z + 1)
    omega
  have hstep : ∀ x, U x → ∀ p, U (nbr x p) := by
    intro x hx p N
    set y := nbr x p with hy
    set B := ∑ z ∈ insert y K, ArwMonotonicity.count (initState ω.1 z) with hB
    obtain ⟨k, hk⟩ := many_jumps hω x p (N + B)
    obtain ⟨n, hn⟩ := hx k
    refine ⟨n, ?_⟩
    have h1 := jumps_le ω (nbr_ne x p).symm (f n).1 (f n).2
    have h2 := jumpsTo_mono (stk ω) x y hn
    have h3 : ArwMonotonicity.count ((runList ω (f n).1).1 y) ≤ B :=
      le_trans
        (Finset.single_le_sum (f := fun z => ArwMonotonicity.count ((runList ω (f n).1).1 z))
          (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self y K))
        (particles_le (Finset.subset_insert y K) ω (f n).1 (f n).2)
    rw [← hy] at hk h1
    omega
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (K.filter U) (fun x => x ⟨0, hd⟩)
    ⟨x₀, Finset.mem_filter.2 ⟨hUK x₀ hx₀, hx₀⟩⟩
  have hU := hstep x (Finset.mem_filter.1 hx).2 (⟨0, hd⟩, true)
  have := hmax _ (Finset.mem_filter.2 ⟨hUK _ hU, hU⟩)
  simp [nbr] at this

end ArwThreshold
