import LongRange.Seed.BoxReadOnce

/-!
The box trial on the marks by site is the box exploration of the marks by address which the
reading writes down.
-/

open MeasureTheory ArwMonotonicity

namespace ArwLongrange.StageB.BoxRead

open ArwLongrange.Forest (readOut readVal)
open ArwLongrange.Forest.AdaptRead

variable {d : ℕ}

/-! ## The bits of the state -/

/-- The start bit of a site in the fields. -/
def startOf (x₀ : Site d) (A : Site d → Bool) (x : Site d) : Bool :=
  if x = x₀ then false else A x

/-- The bits held by the state are those of the fields. -/
structure Vals (x₀ : Site d) (A : Site d → Bool) (B : Site d → ℕ → Bool) (σ : SchedState d) :
    Prop where
  start : ∀ p ∈ σ.2, p.2 = startOf x₀ A p.1
  last : ∀ y u, σ.1.1.find? (fun u => decide (u.pos = y)) = some u →
    u.bit = B y (visits y σ - 1 + (startOf x₀ A y).toNat)

/-- Moving the exploration so that the root site is the origin. -/
def shiftExp (x₀ : Site d) (e : Exploration d) : Exploration d :=
  (e.1.map fun u => ⟨u.addr, u.pos - x₀, u.bit⟩, e.2.map fun q => (q.1, q.2 - x₀))

lemma shift_lists (x₀ x : Site d) (m : ℕ) (c : ℕ → List (Fin 2)) (M : ℕ → TrialMark d)
    (ω : List (Fin 2) → BoxMark d) (J : List (Fin 2) → Site d)
    (h : ∀ t < m, (ω (c t)).2.2 = (M t).1 ∧ J (c t) = (M t).2) :
    ((((List.range m).map c).filter fun a => decide ((ω a).2.2.1 = 0)).map
          fun a => (a, x - x₀ + (ω a).2.2.2))
        = ((((List.range m).map fun t => (c t, M t)).filter fun p => decide (p.2.1.1 = 0)).map
            fun p => (p.1, x + p.2.1.2)).map (fun q => (q.1, q.2 - x₀)) ∧
      (((List.range m).map c).filter fun a => decide ((ω a).2.2.1 = 1)).map J
        = (((List.range m).map fun t => (c t, M t)).filter fun p => decide (p.2.1.1 = 1)).map
            fun p => p.2.2 := by
  have hf : ∀ k : Fin 3, (List.range m).filter ((fun a => decide ((ω a).2.2.1 = k)) ∘ c)
      = (List.range m).filter ((fun p : List (Fin 2) × TrialMark d => decide (p.2.1.1 = k))
        ∘ fun t => (c t, M t)) := by
    intro k
    refine List.filter_congr fun t ht => ?_
    simp only [Function.comp, (h t (List.mem_range.1 ht)).1]
  constructor
  · rw [List.filter_map, List.filter_map, List.map_map, List.map_map, List.map_map, hf 0]
    refine List.map_congr_left fun t ht => ?_
    have ht' := h t (List.mem_range.1 (List.mem_of_mem_filter ht))
    simp only [Function.comp, ht'.1, Prod.mk.injEq, true_and]
    abel
  · rw [List.filter_map, List.filter_map, List.map_map, List.map_map, hf 1]
    refine List.map_congr_left fun t ht => ?_
    exact (h t (List.mem_range.1 (List.mem_of_mem_filter ht))).2

lemma oldBit_eq (x₀ : Site d) (A : Site d → Bool) (B : Site d → ℕ → Bool) (σ : SchedState d)
    (x : Site d) (r : Fin 4 → ReadVal d) (hV : Vals x₀ A B σ)
    (hs : startBit x₀ x σ r = startOf x₀ A x) :
    oldBit x₀ x σ r
      = if visits x σ = 0 then startOf x₀ A x
        else B x (visits x σ - 1 + (startOf x₀ A x).toNat) := by
  unfold oldBit
  rcases hf : σ.1.1.find? fun u => decide (u.pos = x) with _ | u
  · have h0 : visits x σ = 0 := by
      by_contra hc
      obtain ⟨u, hu, hux⟩ := (visits_pos x σ).1 (Nat.pos_of_ne_zero hc)
      exact absurd (decide_eq_true hux) (List.find?_eq_none.1 hf u hu)
    simp only [hf]
    rw [ite_eq_left h0]
    exact hs
  · have h0 : visits x σ ≠ 0 := by
      have := (visits_pos x σ).2 ⟨u, List.mem_of_find?_eq_some hf,
        of_decide_eq_true (List.find?_some (p := fun u : Visit d => decide (u.pos = x)) hf)⟩
      omega
    simp only [hf]
    rw [ite_eq_right h0]
    exact hV.last x u hf

/-- One step of the box exploration, with the bit found at the site given. -/
lemma boxStepL_cons (ω : List (Fin 2) → BoxMark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) (l : List (List (Fin 2))) (o : Bool)
    (h1 : ∀ u, done.find? (fun v => decide (v.pos = x)) = some u → u.bit = o)
    (h2 : done.find? (fun v => decide (v.pos = x)) = none →
      (if w = [] then false else (ω w).1) = o) :
    boxStepL ω ((done, (w, x) :: rest), l)
      = ((⟨w, x, (ω w).2.1⟩ :: done,
          rest ++ (((List.range (1 + o.toNat - ((ω w).2.1).toNat)).map
              fun i => w ++ [Fin.ofNat 2 i]).filter fun a => decide ((ω a).2.2.1 = 0)).map
            fun a => (a, x + (ω a).2.2.2)),
        l ++ ((List.range (1 + o.toNat - ((ω w).2.1).toNat)).map
              fun i => w ++ [Fin.ofNat 2 i]).filter fun a => decide ((ω a).2.2.1 = 1)) := by
  rcases hf : done.find? fun v => decide (v.pos = x) with _ | u
  · simp only [boxStepL, hf, h2 hf]
  · simp only [boxStepL, hf, h1 u hf]

/-- One step of the trial on the fields, of the box exploration on the marks by address, and of the
reading. -/
lemma step_box (x₀ : Site d) (ξ : Place d → ReadVal d) (η : Spot → ReadVal d) (σ : SchedState d)
    (r : Fin 4 → ReadVal d) (l : List (List (Fin 2))) (hG : Good x₀ σ)
    (hV : Vals x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 σ)
    (hr : ∀ t < 4, ∀ p k, schedRead x₀ σ r t = some (p, k) →
      r (Fin.ofNat 4 t) = ξ p ∧ η k = ξ p) :
    ∃ l' : List (List (Fin 2)),
      fieldStep x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (fieldsOf ξ).2.2 (σ.1, l.map (jumpsOf η))
          = ((schedStep x₀ r σ).1, l'.map (jumpsOf η)) ∧
      boxStepL (boxMarksOf η) (shiftExp x₀ σ.1, l) = (shiftExp x₀ (schedStep x₀ r σ).1, l') ∧
      Vals x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (schedStep x₀ r σ) := by
  set A := (fieldsOf ξ).1 with hA
  set B := (fieldsOf ξ).2.1 with hB
  set K := (fieldsOf ξ).2.2 with hK
  rcases hq : σ.1.2 with _ | ⟨⟨w, x⟩, rest⟩
  · have h1 : σ.1 = (σ.1.1, []) := Prod.ext rfl hq
    refine ⟨l, ?_, ?_, ?_⟩
    · rw [schedStep_nil x₀ r σ hq, h1]
      rfl
    · rw [schedStep_nil x₀ r σ hq, h1]
      rfl
    · rwa [schedStep_nil x₀ r σ hq]
  have hkeys : (∃ p ∈ σ.2, p.1 = x) ↔ ∃ u ∈ σ.1.1, u.pos = x := hG.keys x
  have hfirst : visits x σ = 0 → x ≠ x₀ → (r 0).1 = A x ∧ (η (w, 0)).1 = A x := by
    intro hn hx
    obtain ⟨h1, h2⟩ := hr 0 (by omega) _ _ (read_first x₀ x w rest σ r hq hn hx)
    have e : (Fin.ofNat 4 0 : Fin 4) = 0 := rfl
    rw [e] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  have hs : startBit x₀ x σ r = startOf x₀ A x := by
    unfold startBit startOf
    split_ifs with hx
    · rfl
    rcases hf : σ.2.find? fun p => decide (p.1 = x) with _ | p
    · have hn : visits x σ = 0 := by
        by_contra hc
        obtain ⟨p, hp, hpx⟩ := hkeys.2 ((visits_pos x σ).1 (Nat.pos_of_ne_zero hc))
        exact absurd (decide_eq_true hpx) (List.find?_eq_none.1 hf p hp)
      simp only [hf]
      exact (hfirst hn hx).1
    · have hpx : p.1 = x :=
        of_decide_eq_true (List.find?_some (p := fun p : Site d × Bool => decide (p.1 = x)) hf)
      simp only [hf]
      change p.2 = A x
      rw [hV.start p (List.mem_of_find?_eq_some hf), hpx]
      exact ite_eq_right hx
  have hold := oldBit_eq x₀ A B σ x r hV hs
  have hnew : (r 1).2.1 = B x (visits x σ + (startOf x₀ A x).toNat) ∧
      (η (w, 1)).2.1 = (r 1).2.1 := by
    obtain ⟨h1, h2⟩ := hr 1 (by omega) _ _ (read_bit x₀ x w rest σ r hq)
    have e : (Fin.ofNat 4 1 : Fin 4) = 1 := rfl
    rw [e] at h1
    rw [h2, h1, ← hs]
    exact ⟨rfl, rfl⟩
  have hgap : gapCount (B x) (startOf x₀ A x) (visits x σ) = nextFree x₀ x σ r := by
    unfold gapCount nextFree
    rw [hs, hold]
    split_ifs with h0
    · rfl
    · congr 3
      omega
  have hkid : ∀ t < kids x₀ x σ r,
      (r (Fin.ofNat 4 (2 + t))).2.2 = K x (nextFree x₀ x σ r + t) ∧
      (boxMarksOf η (w ++ [Fin.ofNat 2 t])).2.2 = (K x (nextFree x₀ x σ r + t)).1 ∧
      jumpsOf η (w ++ [Fin.ofNat 2 t]) = (K x (nextFree x₀ x σ r + t)).2 := by
    intro t ht
    have := kids_le x₀ x σ r
    obtain ⟨h1, h2⟩ := hr (2 + t) (by omega) _ _ (read_kid x₀ x w rest σ r hq t ht)
    refine ⟨congrArg (fun z : ReadVal d => z.2.2) h1, ?_, ?_⟩
    · exact congrArg (fun z : ReadVal d => z.2.2.1) h2
    · exact congrArg (fun z : ReadVal d => z.2.2.2) h2
  have hm : 1 + (oldBit x₀ x σ r).toNat - ((r 1).2.1).toNat = kids x₀ x σ r := rfl
  have hout : (List.range (kids x₀ x σ r)).map
        (fun t => (w ++ [Fin.ofNat 2 t], K x (nextFree x₀ x σ r + t)))
      = outList x₀ x w σ r := by
    unfold outList
    refine List.map_congr_left fun t ht => ?_
    rw [(hkid t (List.mem_range.1 ht)).1]
  have hsh := shift_lists x₀ x (kids x₀ x σ r) (fun t => w ++ [Fin.ofNat 2 t])
    (fun t => K x (nextFree x₀ x σ r + t)) (boxMarksOf η) (jumpsOf η)
    (fun t ht => (hkid t ht).2)
  rw [hout] at hsh
  set ch := (List.range (kids x₀ x σ r)).map fun t => w ++ [Fin.ofNat 2 t] with hch
  have hstep := schedStep_cons x₀ x w rest r σ hq
  refine ⟨l ++ ch.filter fun a => decide ((boxMarksOf η a).2.2.1 = 1), ?_, ?_, ?_⟩
  · have h1 : σ.1 = (σ.1.1, (w, x) :: rest) := Prod.ext rfl hq
    rw [hstep, h1, List.map_append, hsh.2]
    dsimp only [fieldStep]
    have e1 : (if x = x₀ then false else A x) = startOf x₀ A x := rfl
    have e2 : (σ.1.1.filter fun v => decide (v.pos = x)).length = visits x σ := rfl
    rw [e1, e2, ← hold, ← hnew.1, hgap, hm, hout]
  · have hfind : (shiftExp x₀ σ.1).1.find? (fun u => decide (u.pos = x - x₀))
        = (σ.1.1.find? fun u => decide (u.pos = x)).map
            fun u => ⟨u.addr, u.pos - x₀, u.bit⟩ := by
      unfold shiftExp
      dsimp only
      rw [List.find?_map]
      congr 2
      funext u
      simp [Function.comp]
    have hsome : ∀ u, (shiftExp x₀ σ.1).1.find? (fun u => decide (u.pos = x - x₀)) = some u →
        u.bit = oldBit x₀ x σ r := by
      intro u hu
      rw [hfind] at hu
      unfold oldBit
      rcases hf : σ.1.1.find? fun u => decide (u.pos = x) with _ | u'
      · rw [hf] at hu
        simp at hu
      · rw [hf, Option.map_some, Option.some.injEq] at hu
        subst hu
        simp only [hf]
    have hnone : (shiftExp x₀ σ.1).1.find? (fun u => decide (u.pos = x - x₀)) = none →
        (if w = [] then false else (boxMarksOf η w).1) = oldBit x₀ x σ r := by
      intro hu
      rw [hfind, Option.map_eq_none_iff] at hu
      have hn : visits x σ = 0 := by
        by_contra hc
        obtain ⟨u, hum, hux⟩ := (visits_pos x σ).1 (Nat.pos_of_ne_zero hc)
        exact absurd (decide_eq_true hux) (List.find?_eq_none.1 hu u hum)
      have hw : w = [] ↔ x = x₀ := by
        rcases hG.root with ⟨-, h0⟩ | ⟨⟨u, hum, hux⟩, h1⟩
        · rw [hq] at h0
          have := Prod.mk.inj (List.cons.inj h0).1
          exact ⟨fun _ => this.2, fun _ => this.1⟩
        · refine ⟨fun h => absurd h (h1 (w, x) (by rw [hq]; exact List.mem_cons_self)),
            fun h => ?_⟩
          exact absurd (decide_eq_true (hux.trans h.symm)) (List.find?_eq_none.1 hu u hum)
      have ho : oldBit x₀ x σ r = startBit x₀ x σ r := by
        unfold oldBit
        simp only [hu]
      rw [ho, hs]
      unfold startOf
      by_cases hx : x = x₀
      · rw [ite_eq_left hx, ite_eq_left (hw.2 hx)]
      · rw [ite_eq_right hx, ite_eq_right (mt hw.1 hx)]
        exact (hfirst hn hx).2
    have h1 : shiftExp x₀ σ.1
        = ((shiftExp x₀ σ.1).1, (w, x - x₀) :: rest.map fun q => (q.1, q.2 - x₀)) := by
      refine Prod.ext rfl ?_
      unfold shiftExp
      dsimp only
      rw [hq, List.map_cons]
    have hnewG : (boxMarksOf η w).2.1 = (r 1).2.1 := hnew.2
    rw [h1, boxStepL_cons (boxMarksOf η) _ w (x - x₀) _ l _ hsome hnone]
    rw [hnewG, hm, ← hch, hsh.1, hstep]
    unfold shiftExp
    dsimp only
    rw [List.map_cons, List.map_append]
  · rw [hstep]
    constructor
    · intro p hp
      dsimp only at hp
      split_ifs at hp
      · exact hV.start p hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hs
        · exact hV.start p hp
    · intro y u hu
      dsimp only at hu
      have hv : visits y (schedStep x₀ r σ) = visits y σ + if x = y then 1 else 0 :=
        visits_step x₀ x y w rest r σ hq
      rw [hstep] at hv
      rw [hv]
      by_cases hxy : x = y
      · subst hxy
        rw [List.find?_cons_of_pos (by simp)] at hu
        obtain rfl := Option.some.inj hu
        rw [ite_eq_left rfl, Nat.add_sub_cancel]
        exact hnew.1
      · rw [List.find?_cons_of_neg (by simpa using hxy)] at hu
        rw [ite_eq_right hxy, Nat.add_zero]
        exact hV.last y u hu

/-! ## 7. The trial is the box exploration of what was read -/

theorem fieldStep_eq_box (x₀ : Site d) (ξ : Place d → ReadVal d) (η₀ : Spot → ReadVal d) (n : ℕ) :
    let η := readOut (boxSched x₀) (ξ, η₀)
    let F := (fieldStep x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (fieldsOf ξ).2.2)^[n]
      (([], [([], x₀)]), [])
    let G := (boxStepL (boxMarksOf η))^[n] (([], [([], (0 : Site d))]), [])
    F.1.1.length = G.1.1.length ∧ F.2 = G.2.map (jumpsOf η) := by
  intro η F G
  have hread : ∀ m (p : Place d) (k : Spot),
      boxSched x₀ m (fun j => readVal (boxSched x₀) ξ j.val) = some (p, k) →
      readVal (boxSched x₀) ξ m = ξ p ∧ η k = ξ p := by
    intro m p k h
    have h1 : readVal (boxSched x₀) ξ m = ξ p := by
      rw [readVal_eq, h]
      rfl
    exact ⟨h1, (readOut_of_named _ (boxSched_once x₀) ξ η₀ h).trans h1⟩
  set v := readVal (boxSched x₀) ξ with hv
  have main : ∀ s, ∃ l : List (List (Fin 2)),
      (fieldStep x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (fieldsOf ξ).2.2)^[s] (([], [([], x₀)]), [])
          = ((schedState x₀ v s).1, l.map (jumpsOf η)) ∧
      (boxStepL (boxMarksOf η))^[s] (([], [([], (0 : Site d))]), [])
          = (shiftExp x₀ (schedState x₀ v s).1, l) ∧
      Vals x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (schedState x₀ v s) := by
    intro s
    induction s with
    | zero =>
      refine ⟨[], rfl, ?_, ⟨by simp [schedState], by simp [schedState]⟩⟩
      simp [schedState, shiftExp]
    | succ s ih =>
      obtain ⟨l, hF, hGs, hV⟩ := ih
      have hr : ∀ t < 4, ∀ p k,
          schedRead x₀ (schedState x₀ v s) (fun j => v (4 * s + j.val)) t = some (p, k) →
          (fun j : Fin 4 => v (4 * s + j.val)) (Fin.ofNat 4 t) = ξ p ∧ η k = ξ p := by
        intro t ht p k h
        rw [← boxSched_at x₀ v s t ht] at h
        have e : (fun j : Fin 4 => v (4 * s + j.val)) (Fin.ofNat 4 t) = v (4 * s + t) := by
          dsimp only
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt ht]
        rw [e]
        exact hread _ _ _ h
      obtain ⟨l', h1, h2, h3⟩ := step_box x₀ ξ η _ _ l (good_state x₀ v s) hV hr
      refine ⟨l', ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hF, schedState_succ, h1]
      · rw [Function.iterate_succ_apply', hGs, schedState_succ, h2]
      · rw [schedState_succ]
        exact h3
  obtain ⟨l, hF, hGs, -⟩ := main n
  change F = _ at hF
  change G = _ at hGs
  rw [hF, hGs]
  exact ⟨(List.length_map _).symm, rfl⟩

end ArwLongrange.StageB.BoxRead
