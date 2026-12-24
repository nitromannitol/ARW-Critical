/-
A retained jump by the first instruction of a new site to an undiscovered site creates the first
vertex of that site, as a child of the vertex being processed. The child waits in the queue, which
is first in first out, until it is processed.
-/
import HighDimSeeded.Lower.Proofs.PropSeen
import HighDimSeeded.Lower.Proofs.Shared.EmitStops

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma emit_pre (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    q.2 <+: (emitW tstep κ y q).2 := by
  unfold emitW
  dsimp only
  split
  · exact List.prefix_rfl
  · dsimp only
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_rfl

private lemma iter_pre (κ : KEnvV (Torus d n) d) (y : Torus d n) (m : ℕ)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    q.2 <+: ((emitW tstep κ y)^[m] q).2 := by
  induction m generalizing q with
  | zero => exact List.prefix_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (emit_pre κ y q).trans (ih _)

/-- A first instruction which is a retained jump is the first emission. -/
private lemma emit_head (κ : KEnvV (Torus d n) d) (hj : ExploJumps κ) (E : Exp d n)
    (y : Torus d n) (e : Fin d × Bool) (hc : E.cnt y = 0) (he : κ.1.2 y 0 = some e)
    (hb : κ.2 y 0 = true) : ∃ l, (exploT κ E y).2 = tstep y e :: l := by
  classical
  set s : Conf (Torus d n) × (Torus d n → ℕ) :=
    (Function.update E.conf y (arrive (E.conf y)), E.cnt) with hs
  have hk : keepsW (∅ : Set (Torus d n)) y = 0 := by simp [keepsW]
  have hex : ∃ m, actives (((emitW tstep κ y)^[m] (s, [])).1.1 y)
      ≤ keepsW (∅ : Set (Torus d n)) y := by
    obtain ⟨m, hm⟩ := emit_stops κ hj y (s, [])
    exact ⟨m, hm.le.trans (Nat.zero_le _)⟩
  have ht : exploT κ E y = (emitW tstep κ y)^[Nat.find hex] (s, []) := by
    unfold exploT localW
    rw [dite_eq_left hex]
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have h1 := Nat.find_spec hex
    rw [h, hk] at h1
    change actives (Function.update E.conf y (arrive (E.conf y)) y) ≤ 0 at h1
    rw [Function.update_self] at h1
    cases hE : E.conf y <;> simp [hE, arrive, actives] at h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have first : (emitW tstep κ y (s, [])).2 = [tstep y e] := by
    have hsc : s.2 y = 0 := hc
    unfold emitW
    simp only [hsc, he, hb, ite_true, List.nil_append]
  rw [ht, hm, Function.iterate_succ_apply]
  obtain ⟨l, hl⟩ := iter_pre κ y m (emitW tstep κ y (s, []))
  rw [first] at hl
  exact ⟨l, hl.symm⟩

/-- A waiting first delivery to an unused site is processed in the end. -/
private lemma waits (κ : KEnvV (Torus d n) d) (H : ℕ) (α : Torus d n →₀ ℕ) (z : Torus d n)
    (c : Vtx) (pre : List (Torus d n × Vtx)) :
    ∀ (N : ℕ) (post : List (Torus d n × Vtx)), (propRun α H κ N).forest = true →
      (propRun α H κ N).queue = pre ++ (z, c) :: post → (∀ q ∈ pre, q.1 ≠ z) →
      ¬ (propRun α H κ N).used z → ∃ M, (propRun α H κ M).first z = some c := by
  classical
  induction pre with
  | nil =>
    intro N post hf hq _ hu
    refine ⟨N + 1, (PropSeenStmt_holds d n H κ α).2.2.1 N z c ⟨hf, ?_, hu⟩⟩
    rw [hq]
    rfl
  | cons q₀ pre ih =>
    intro N post hf hq hne hu
    have hne' : ∀ q ∈ pre, q.1 ≠ z := fun q h => hne q (List.mem_cons_of_mem _ h)
    have hs : propRun α H κ (N + 1) = Exp.step κ H (propRun α H κ N) := exploRun_succ κ H α N
    set E := propRun α H κ N with hE
    have no : ∀ {P : Prop}, E.queue = [] → P := fun h => by
      rw [hq] at h
      exact absurd h (List.cons_ne_nil _ _)
    have key : ∀ E' : Exp d n, E' = Exp.step κ H E → E'.forest = true ∧
        (∃ post', E'.queue = pre ++ (z, c) :: post') ∧ ¬ E'.used z := by
      intro E' hE'
      rw [hE']
      refine explo_step_cases κ H E (fun E' => E'.forest = true ∧
        (∃ post', E'.queue = pre ++ (z, c) :: post') ∧ ¬ E'.used z)
        ?_ ?_ ?_ (fun h _ => no h) (fun h _ _ => no h) (fun h _ _ => no h)
      · intro y w rest hq' _ _
        rw [hq, List.cons_append] at hq'
        obtain ⟨e, hr⟩ := List.cons.inj hq'
        refine ⟨hf, ⟨post ++ (exploT κ E y).2.mapIdx fun i x => (x, (w.1, w.2 ++ [i])), ?_⟩, ?_⟩
        · change rest ++ _ = _
          rw [← hr, List.append_assoc, List.cons_append]
        · rintro ⟨v, hv⟩
          change (z, v) ∈ E.acc ++ [(y, w)] at hv
          rcases List.mem_append.1 hv with hv | hv
          · exact hu ⟨v, hv⟩
          · rw [List.mem_singleton] at hv
            refine hne q₀ List.mem_cons_self ?_
            rw [e]
            exact ((Prod.mk.inj hv).1).symm
      · intro y w rest hq' _ _
        rw [hq, List.cons_append] at hq'
        obtain ⟨-, hr⟩ := List.cons.inj hq'
        exact ⟨hf, ⟨post, hr.symm⟩, hu⟩
      · intro _ _ _ _ hf'
        rw [hf] at hf'
        exact absurd hf' (by decide)
    obtain ⟨h1, ⟨post', h2⟩, h3⟩ := key _ hs
    exact ih (N + 1) post' h1 h2 hne' h3

theorem PropChildStmt_holds : PropChildStmt := by
  classical
  intro d n H lam r p hd hlam hr _ α
  filter_upwards [explo_jumps_ae (p := p) n hd hlam hr] with κ hj
  intro hdone N y a e ⟨hf, hh, hu⟩ he hb hz
  set z := tstep y e with hzd
  have hs : propRun α H κ (N + 1) = Exp.step κ H (propRun α H κ N) := exploRun_succ κ H α N
  have I : ExploInv H (propRun α H κ N) := exploInv_run κ H α N
  set E := propRun α H κ N with hE
  obtain ⟨rest, hq⟩ := List.head?_eq_some_iff.1 hh
  have hc : E.cnt y = 0 := by
    by_contra h
    exact hu (I.cnt_used y h)
  obtain ⟨l, hl⟩ := emit_head κ hj E y e hc he hb
  have hzu : ¬ E.used z := fun h => hz (Or.inl h)
  have hzq : ∀ q ∈ E.queue, q.1 ≠ z := fun q h e' => hz (Or.inr ⟨q.2, e' ▸ h⟩)
  have hzy : y ≠ z := hzq (y, a) (by rw [hq]; exact List.mem_cons_self)
  set c : Vtx := (a.1, a.2 ++ [0]) with hcd
  have key : ∀ E' : Exp d n, E' = Exp.step κ H E → E'.forest = true ∧
      (∃ post, E'.queue = rest ++ (z, c) :: post) ∧ ¬ E'.used z := by
    intro E' hE'
    rw [hE']
    have no : ∀ {P : Prop}, E.queue = [] → P := fun h => by
      rw [hq] at h
      exact absurd h (List.cons_ne_nil _ _)
    have hacc : E.accepts H y a := fun w' hw => absurd ⟨w', hw⟩ hu
    refine explo_step_cases κ H E (fun E' => E'.forest = true ∧
      (∃ post, E'.queue = rest ++ (z, c) :: post) ∧ ¬ E'.used z)
      ?_ ?_ ?_ (fun h _ => no h) (fun h _ _ => no h) (fun h _ _ => no h)
    · intro y' w rest' hq' _ _
      rw [hq] at hq'
      obtain ⟨e1, e2⟩ := List.cons.inj hq'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      subst e2
      refine ⟨hf, ⟨l.mapIdx fun i x => (x, (a.1, a.2 ++ [i + 1])), ?_⟩, ?_⟩
      · change rest ++ _ = _
        rw [hl, List.mapIdx_cons]
      · rintro ⟨v, hv⟩
        change (z, v) ∈ E.acc ++ [(y, a)] at hv
        rcases List.mem_append.1 hv with hv | hv
        · exact hzu ⟨v, hv⟩
        · rw [List.mem_singleton] at hv
          exact hzy ((Prod.mk.inj hv).1).symm
    · intro y' w rest' hq' _ ha
      rw [hq] at hq'
      obtain ⟨e1, -⟩ := List.cons.inj hq'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      exact absurd hacc ha
    · intro _ _ _ _ hf'
      rw [hf] at hf'
      exact absurd hf' (by decide)
  obtain ⟨h1, ⟨post, h2⟩, h3⟩ := key _ hs
  refine ⟨Or.inr ⟨c, by rw [h2]; exact List.mem_append_right _ List.mem_cons_self⟩, ?_⟩
  have hrest : ∀ q ∈ rest, q.1 ≠ z := fun q h => hzq q (by rw [hq]; exact List.mem_cons_of_mem _ h)
  obtain ⟨M, hM⟩ := waits κ H α z c rest (N + 1) post h1 h2 hrest h3
  exact ((PropSeenStmt_holds d n H κ α).2.2.2.2 hdone).1 M z c hM

end ArwHighDim.Seeded.Lower.LowerCut
