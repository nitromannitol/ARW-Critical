/-
What the exploration has discovered stays discovered, and each used site is processed for the first
time exactly once; its first vertex is the one processed then.
-/
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma acc_step (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) :
    E.acc <+: (Exp.step κ H E).acc := by
  classical
  exact explo_step_cases κ H E (fun E' => E.acc <+: E'.acc)
    (fun _ _ _ _ _ _ => List.prefix_append _ _) (fun _ _ _ _ _ _ => List.prefix_rfl)
    (fun _ _ _ _ _ => List.prefix_rfl) (fun _ _ => List.prefix_rfl) (fun _ _ _ => List.prefix_rfl)
    (fun _ _ _ => List.prefix_rfl)

private lemma acc_run (κ : KEnvV (Torus d n) d) (H : ℕ) (α : Torus d n →₀ ℕ) {N M : ℕ}
    (h : N ≤ M) : (propRun α H κ N).acc <+: (propRun α H κ M).acc := by
  induction M, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ M _ ih =>
    refine ih.trans ?_
    rw [show propRun α H κ (M + 1) = Exp.step κ H (propRun α H κ M) from
      exploRun_succ κ H α M]
    exact acc_step κ H _

private lemma used_of_prefix {E E' : Exp d n} (h : E.acc <+: E'.acc) {x : Torus d n}
    (hx : E.used x) : E'.used x := by
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, h.subset hv⟩

private lemma first_of_prefix {E E' : Exp d n} (h : E.acc <+: E'.acc) {x : Torus d n} {v : Vtx}
    (hx : E.first x = some v) : E'.first x = some v := by
  classical
  obtain ⟨l, hl⟩ := h
  unfold Exp.first at hx ⊢
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hx
  rw [← hl, List.find?_append, hq]
  rfl

private lemma seen_step (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (I : ExploInv H E)
    (z : Torus d n) (h : propSeen E z) : propSeen (Exp.step κ H E) z := by
  classical
  have hu : E.used z → propSeen (Exp.step κ H E) z := fun hz =>
    Or.inl (used_of_prefix (acc_step κ H E) hz)
  rcases h with h | ⟨b, hb⟩
  · exact hu h
  refine explo_step_cases κ H E (fun E' => E' = Exp.step κ H E → propSeen E' z)
    ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · intro y w rest hq _ _ _
    rw [hq, List.mem_cons] at hb
    rcases hb with hb | hb
    · exact Or.inl ⟨w, List.mem_append_right _
        (List.mem_singleton.2 (by rw [(Prod.mk.inj hb).1]))⟩
    · exact Or.inr ⟨b, List.mem_append_left _ hb⟩
  · intro y w rest hq _ ha _
    rw [hq, List.mem_cons] at hb
    rcases hb with hb | hb
    · refine Or.inl ?_
      change E.used z
      rw [(Prod.mk.inj hb).1]
      by_contra hc
      exact ha fun w' hw => absurd ⟨w', hw⟩ hc
    · exact Or.inr ⟨b, hb⟩
  · intro y w rest hq hf _
    rw [hq, List.mem_cons] at hb
    rcases hb with hb | hb
    · refine Or.inl ?_
      change E.used z
      rw [(Prod.mk.inj hb).1]
      exact I.used_late hf (y, w) (by rw [hq]; exact List.mem_cons_self)
    · exact Or.inr ⟨b, List.mem_append_left _ hb⟩
  · intro hq _ _
    rw [hq] at hb
    exact absurd hb List.not_mem_nil
  · intro _ _ _ _
    exact Or.inr ⟨b, hb⟩
  · intro hq _ _ _
    rw [hq] at hb
    exact absurd hb List.not_mem_nil

private lemma first_at (κ : KEnvV (Torus d n) d) (H : ℕ) (α : Torus d n →₀ ℕ) (N : ℕ)
    (y : Torus d n) (a : Vtx) (h : propFirstAt (propRun α H κ N) y a) :
    (propRun α H κ (N + 1)).first y = some a := by
  classical
  rw [show propRun α H κ (N + 1) = Exp.step κ H (propRun α H κ N) from exploRun_succ κ H α N]
  set E := propRun α H κ N with hE
  obtain ⟨hf, hh, hu⟩ := h
  obtain ⟨rest, hq⟩ := List.head?_eq_some_iff.1 hh
  have no : ∀ {P : Prop}, E.queue = [] → P := fun h => by
    rw [hq] at h
    exact absurd h (List.cons_ne_nil _ _)
  have hacc : E.accepts H y a := fun w' hw => absurd ⟨w', hw⟩ hu
  refine explo_step_cases κ H E (fun E' => E'.first y = some a)
    ?_ ?_ ?_ (fun h _ => no h) (fun h _ _ => no h) (fun h _ _ => no h)
  · intro y' w rest' hq' _ _
    rw [hq] at hq'
    obtain ⟨e, -⟩ := List.cons.inj hq'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hn : E.acc.find? (fun q => decide (q.1 = y)) = none := by
      refine List.find?_eq_none.2 fun q hq hc => hu ⟨q.2, ?_⟩
      have e : q.1 = y := of_decide_eq_true hc
      exact e ▸ hq
    unfold Exp.first
    change ((E.acc ++ [(y, a)]).find? fun q => decide (q.1 = y)).map Prod.snd = some a
    rw [List.find?_append, hn]
    simp
  · intro y' w rest' hq' _ ha
    rw [hq] at hq'
    obtain ⟨e, -⟩ := List.cons.inj hq'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact absurd hacc ha
  · intro _ _ _ _ hf'
    rw [hf] at hf'
    exact absurd hf' (by decide)

private lemma used_new (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (y : Torus d n)
    (hu : ¬ E.used y) (h : (Exp.step κ H E).used y) : ∃ a, propFirstAt E y a := by
  classical
  revert h
  refine explo_step_cases κ H E (fun E' => E'.used y → ∃ a, propFirstAt E y a)
    ?_ (fun _ _ _ _ _ _ h => absurd h hu) (fun _ _ _ _ _ h => absurd h hu)
    (fun _ _ h => absurd h hu) (fun _ _ _ h => absurd h hu) (fun _ _ _ h => absurd h hu)
  intro y' w rest hq hf _ ⟨v, hv⟩
  change (y, v) ∈ E.acc ++ [(y', w)] at hv
  rcases List.mem_append.1 hv with hv | hv
  · exact absurd ⟨v, hv⟩ hu
  · rw [List.mem_singleton] at hv
    refine ⟨w, hf, ?_, hu⟩
    rw [hq, (Prod.mk.inj hv).1]
    rfl

theorem PropSeenStmt_holds : PropSeenStmt := by
  classical
  intro d n H κ α
  have hs : ∀ M, propRun α H κ (M + 1) = Exp.step κ H (propRun α H κ M) := fun M =>
    exploRun_succ κ H α M
  have inv : ∀ M, ExploInv H (propRun α H κ M) := fun M => exploInv_run κ H α M
  have seen : ∀ N M w, N ≤ M → propSeen (propRun α H κ N) w → propSeen (propRun α H κ M) w := by
    intro N M w h hw
    induction M, h using Nat.le_induction with
    | base => exact hw
    | succ M _ ih =>
      rw [hs]
      exact seen_step κ H _ (inv M) w ih
  have first : ∀ N M x v, N ≤ M → (propRun α H κ N).first x = some v →
      (propRun α H κ M).first x = some v := fun N M x v h =>
    first_of_prefix (acc_run κ H α h)
  refine ⟨seen, first, fun N y a => first_at κ H α N y a, ?_, ?_⟩
  · intro N M y a b h1 h2
    have no : ∀ N M a b, N < M → propFirstAt (propRun α H κ N) y a →
        ¬ propFirstAt (propRun α H κ M) y b := by
      intro N M a b h h1 h2
      exact h2.2.2 (used_of_prefix (acc_run κ H α (Nat.succ_le_of_lt h))
        (used_of_first (first_at κ H α N y a h1)))
    rcases lt_trichotomy N M with h | h | h
    · exact absurd h2 (no N M a b h h1)
    · exact h
    · exact absurd h1 (no M N b a h h2)
  · intro hdone
    set m := Nat.find (p := fun N => (propRun α H κ N).done) hdone with hm
    have hd : (propRun α H κ m).done := Nat.find_spec (p := fun N => (propRun α H κ N).done) hdone
    have he : explo α H κ = propRun α H κ m := by
      unfold explo
      rw [dite_eq_left (show ∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done from hdone)]
      rfl
    have fix : ∀ E : Exp d n, E.done → Exp.step κ H E = E := by
      intro E ⟨h1, h2, h3⟩
      have no : ∀ {P : Prop} y w rest, E.queue = (y, w) :: rest → P := fun _ _ _ h => by
        rw [h1] at h
        exact absurd h.symm (List.cons_ne_nil _ _)
      exact explo_step_cases κ H E (fun E' => E' = E)
        (fun y w rest h _ _ => no y w rest h) (fun y w rest h _ _ => no y w rest h)
        (fun y w rest h _ => no y w rest h) (fun _ h => absurd (h2.symm.trans h) (by decide))
        (fun _ _ _ => rfl) (fun _ _ h => absurd h3 h)
    have stay : ∀ M, m ≤ M → propRun α H κ M = propRun α H κ m := by
      intro M h
      induction M, h using Nat.le_induction with
      | base => rfl
      | succ M _ ih => rw [hs, ih, fix _ hd]
    refine ⟨fun N x v h => ?_, fun N w h => ?_, fun y h => ?_⟩
    · have := first N (max N m) x v (le_max_left _ _) h
      rwa [stay _ (le_max_right _ _), ← he] at this
    · have := seen N (max N m) w (le_max_left _ _) h
      rw [stay _ (le_max_right _ _), ← he] at this
      rcases this with h | ⟨a, h⟩
      · exact h
      · rw [he, hd.1] at h
        exact absurd h List.not_mem_nil
    · rw [he] at h
      have late : ∀ M, (propRun α H κ M).used y →
          ∃ N a, propFirstAt (propRun α H κ N) y a := by
        intro M
        induction M with
        | zero =>
          rintro ⟨v, hv⟩
          exact absurd hv List.not_mem_nil
        | succ M ih =>
          intro hu
          by_cases hM : (propRun α H κ M).used y
          · exact ih hM
          · rw [hs] at hu
            obtain ⟨a, ha⟩ := used_new κ H _ y hM hu
            exact ⟨M, a, ha⟩
      exact late m h

end ArwHighDim.Seeded.Lower.LowerCut
