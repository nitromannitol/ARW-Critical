/-
The marks of the proposal tree which are made from the jumps read by the process have the law of
the proposal tree. With the sleepers and the pattern of jumps fixed, the values at the places of
the stacks are read at places chosen from the earlier values, so the adaptive reading applies.
-/
import LongRange.StageBFarCut
import LongRange.MarkLaws
import LongRange.Model.TorusDominatePiece
import LongRange.Forest.MeasurablePiece
import LongRange.Forest.DomReadsPiece

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest
namespace DomLaw

open StageB

section Reads

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [Inhabited G]

/-- The stacks with pattern of jumps `b` and values (keep, step) `c`. -/
def fillStacks (b : G × ℕ → Bool) (c : G × ℕ → Bool × G) : MStacks G := fun y i =>
  if b (y, i) then some (if (c (y, i)).1 then some (y + (c (y, i)).2) else none) else none

omit [DecidableEq G] [Fintype G] [Inhabited G] in
lemma fillStacks_isSome (b : G × ℕ → Bool) (c : G × ℕ → Bool × G) (y : G) (i : ℕ) :
    (fillStacks b c y i).isSome = b (y, i) := by
  unfold fillStacks
  split <;> simp [*]

omit [Inhabited G] in
lemma readsAt_prefix (H : ℕ) (s : MStacks G) (a : G → Bool) {n n' : ℕ} (h : n ≤ n') :
    readsAt H s a n <+: readsAt H s a n' := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    refine ih.trans ?_
    unfold readsAt
    rw [labRun_succ]
    change (labRun H s a m).2.reads <+: (labStep H s _ _).reads
    unfold labStep
    dsimp only
    repeat' split
    all_goals first
      | exact List.prefix_refl _
      | exact List.prefix_append _ _

/-- The `m`-th jump read, if there are so many. -/
noncomputable def nthRead (H : ℕ) (s : MStacks G) (a : G → Bool) (m : ℕ) :
    Option (List (Fin 2) × G × ℕ) :=
  open Classical in
  if h : ∃ n, m < (readsAt H s a n).length then (readsAt H s a (Nat.find h))[m]? else none

omit [Inhabited G] in
lemma nthRead_of_lt (H : ℕ) (s : MStacks G) (a : G → Bool) {m n : ℕ}
    (h : m < (readsAt H s a n).length) : nthRead H s a m = (readsAt H s a n)[m]? := by
  classical
  have he : ∃ n, m < (readsAt H s a n).length := ⟨n, h⟩
  rw [nthRead, dite_eq_left he]
  obtain ⟨t, ht⟩ := readsAt_prefix H s a (Nat.find_le (h := he) h)
  rw [← ht, List.getElem?_append_left (Nat.find_spec he)]

omit [Inhabited G] in
lemma exists_of_nthRead {H : ℕ} {s : MStacks G} {a : G → Bool} {m : ℕ}
    {q : List (Fin 2) × G × ℕ} (h : nthRead H s a m = some q) :
    ∃ n, m < (readsAt H s a n).length ∧ (readsAt H s a n)[m]? = some q := by
  classical
  unfold nthRead at h
  split at h
  · rename_i he
    exact ⟨_, Nat.find_spec he, h⟩
  · exact absurd h (by simp)

omit [Inhabited G] in
lemma exists_mem_readsAt (H : ℕ) (s : MStacks G) (a : G → Bool) (q : List (Fin 2) × G × ℕ) :
    (∃ n, q ∈ readsAt H s a n) ↔ ∃ m, nthRead H s a m = some q := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hn
    exact ⟨m, (nthRead_of_lt H s a (List.getElem?_eq_some_iff.1 hm).1).trans hm⟩
  · rintro ⟨m, hm⟩
    obtain ⟨n, _, h⟩ := exists_of_nthRead hm
    exact ⟨n, List.mem_of_getElem? h⟩

omit [Inhabited G] in
lemma nthRead_congr (hC : DomCausalBound) (H : ℕ) (s s' : MStacks G) (a : G → Bool)
    (hpat : ∀ y i, (s' y i).isSome = (s y i).isSome) (m : ℕ)
    (h : ∀ k < m, ∀ q, nthRead H s a k = some q → s' q.2.1 q.2.2 = s q.2.1 q.2.2) :
    nthRead H s' a m = nthRead H s a m := by
  classical
  have key : ∀ n, (readsAt H s a n).length ≤ m →
      readsAt H s' a (n + 1) = readsAt H s a (n + 1) := by
    intro n hn
    refine (hC G H s s' a hpat n fun q hq => ?_).2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
    have hkl := (List.getElem?_eq_some_iff.1 hk).1
    exact h k (by omega) q ((nthRead_of_lt H s a hkl).trans hk)
  have h0 : ∀ t : MStacks G, readsAt H t a 0 = [] := fun _ => rfl
  by_cases he : ∃ n, m < (readsAt H s a n).length
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find he = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      have := Nat.find_spec he
      rw [h, h0] at this
      exact absurd this (by simp)
    have hlt : m < (readsAt H s a (k + 1)).length := hk ▸ Nat.find_spec he
    have hle : (readsAt H s a k).length ≤ m :=
      not_lt.1 (Nat.find_min he (hk ▸ k.lt_succ_self))
    rw [nthRead_of_lt H s a hlt, ← key k hle, ← nthRead_of_lt H s' a (by rwa [key k hle])]
  · have hle : ∀ n, (readsAt H s a n).length ≤ m := fun n => not_lt.1 fun h => he ⟨n, h⟩
    have he' : ¬ ∃ n, m < (readsAt H s' a n).length := by
      rintro ⟨_ | n, hn⟩
      · rw [h0] at hn
        exact absurd hn (by simp)
      · rw [key n (hle n)] at hn
        exact he ⟨_, hn⟩
    rw [nthRead, nthRead, dite_eq_right he, dite_eq_right he']

omit [Inhabited G] in
/-- No address and no place is read twice. -/
lemma nthRead_once (hR : DomReadsBound) {H : ℕ} (hH : 1 ≤ H) (s : MStacks G) (a : G → Bool)
    {m n : ℕ} {q q' : List (Fin 2) × G × ℕ} (hm : nthRead H s a m = some q)
    (hn : nthRead H s a n = some q') :
    (s q.2.1 q.2.2).isSome ∧ (m ≠ n → q.1 ≠ q'.1 ∧ q.2 ≠ q'.2) ∧ (q.1 = q'.1 → q = q') := by
  obtain ⟨k, hk, hkq⟩ := exists_of_nthRead hm
  obtain ⟨l, hl, hlq⟩ := exists_of_nthRead hn
  have hmN := hk.trans_le (readsAt_prefix H s a (le_max_left k l)).length_le
  have hnN := hl.trans_le (readsAt_prefix H s a (le_max_right k l)).length_le
  have em := (nthRead_of_lt H s a hmN).symm.trans hm
  have en := (nthRead_of_lt H s a hnN).symm.trans hn
  obtain ⟨_, _, _, _, _, _, hfst, hsnd, hread, _⟩ := hR G H s a (max k l) hH
  have hne : m ≠ n → q.1 ≠ q'.1 ∧ q.2 ≠ q'.2 := by
    intro h
    constructor
    · intro e
      refine h ((hfst.getElem?_inj (by rwa [List.length_map]) (j := n)).1 ?_)
      simp only [List.getElem?_map]
      change ((readsAt H s a _)[m]?).map Prod.fst = ((readsAt H s a _)[n]?).map Prod.fst
      rw [em, en]
      exact congrArg some e
    · intro e
      refine h ((hsnd.getElem?_inj (by rwa [List.length_map]) (j := n)).1 ?_)
      simp only [List.getElem?_map]
      change ((readsAt H s a _)[m]?).map Prod.snd = ((readsAt H s a _)[n]?).map Prod.snd
      rw [em, en]
      exact congrArg some e
  refine ⟨(hread q (List.mem_of_getElem? em)).1, hne, fun e => ?_⟩
  rcases eq_or_ne m n with h | h
  · exact Option.some_injective _ (hm.symm.trans (h ▸ hn))
  · exact absurd e (hne h).1

/-- The values at the places of the stacks after `k` reads, which gave the values `v`. -/
noncomputable def seenVals (H : ℕ) (a : G → Bool) (b : G × ℕ → Bool) (v : ℕ → Bool × G) :
    ℕ → (G × ℕ → Bool × G)
  | 0 => fun _ => default
  | k + 1 => (nthRead H (fillStacks b (seenVals H a b v k)) a k).elim (seenVals H a b v k)
      fun q => Function.update (seenVals H a b v k) q.2 (v k)

lemma seenVals_congr (H : ℕ) (a : G → Bool) (b : G × ℕ → Bool) (v v' : ℕ → Bool × G) (n : ℕ)
    (h : ∀ k < n, v k = v' k) : seenVals H a b v n = seenVals H a b v' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seenVals]
    rw [ih fun k hk => h k (hk.trans n.lt_succ_self), h n n.lt_succ_self]

lemma seenVals_stable (hC : DomCausalBound) (hR : DomReadsBound) {H : ℕ} (hH : 1 ≤ H)
    (a : G → Bool) (b : G × ℕ → Bool) (v : ℕ → Bool × G) {j k : ℕ} (h : j < k) :
    nthRead H (fillStacks b (seenVals H a b v k)) a j
        = nthRead H (fillStacks b (seenVals H a b v j)) a j ∧
      ∀ q, nthRead H (fillStacks b (seenVals H a b v j)) a j = some q →
        seenVals H a b v k q.2 = v j := by
  induction k generalizing j with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    set c := seenVals H a b v k with hc
    -- the places read before the `k`-th read are not the place of the `k`-th
    have other : ∀ i < k, ∀ q q', nthRead H (fillStacks b c) a i = some q →
        nthRead H (fillStacks b c) a k = some q' → q.2 ≠ q'.2 := fun i hi q q' hq hq' =>
      ((nthRead_once hR hH _ a hq hq').2.1 hi.ne).2
    have old : ∀ i < k, ∀ q, nthRead H (fillStacks b c) a i = some q →
        seenVals H a b v (k + 1) q.2 = c q.2 := by
      intro i hi q hq
      simp only [seenVals, ← hc]
      cases hk : nthRead H (fillStacks b c) a k with
      | none => rfl
      | some q' => exact Function.update_of_ne (other i hi q q' hq hk) _ _
    have same : ∀ m ≤ k, nthRead H (fillStacks b (seenVals H a b v (k + 1))) a m
        = nthRead H (fillStacks b c) a m := by
      intro m hm
      refine nthRead_congr hC H _ _ a (fun y i => by simp only [fillStacks_isSome]) m
        fun i hi q hq => ?_
      have e : seenVals H a b v (k + 1) (q.2.1, q.2.2) = c (q.2.1, q.2.2) :=
        old i (hi.trans_le hm) q hq
      unfold fillStacks
      rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hj | rfl
    · obtain ⟨h1, h2⟩ := ih hj
      refine ⟨(same j hj.le).trans h1, fun q hq => ?_⟩
      rw [old j hj q (h1.trans hq)]
      exact h2 q hq
    · refine ⟨same j le_rfl, fun q hq => ?_⟩
      simp only [seenVals, ← hc]
      rw [hq]
      exact Function.update_self _ _ _

/-- The place and address of the `n`-th read, from the earlier values. -/
noncomputable def namer (H : ℕ) (a : G → Bool) (b : G × ℕ → Bool) (n : ℕ)
    (v : Fin n → Bool × G) : Option ((G × ℕ) × List (Fin 2)) :=
  (nthRead H (fillStacks b
    (seenVals H a b (fun k => if h : k < n then v ⟨k, h⟩ else default) n)) a n).map
      fun q => (q.2, q.1)

lemma namer_apply (H : ℕ) (a : G → Bool) (b : G × ℕ → Bool) (v : ℕ → Bool × G) (n : ℕ) :
    namer H a b n (fun j => v j.val)
      = (nthRead H (fillStacks b (seenVals H a b v n)) a n).map fun q => (q.2, q.1) := by
  unfold namer
  rw [seenVals_congr H a b _ v n fun k hk => dite_eq_left hk]

lemma namer_once (hC : DomCausalBound) (hR : DomReadsBound) {H : ℕ} (hH : 1 ≤ H)
    (a : G → Bool) (b : G × ℕ → Bool) (v : ℕ → Bool × G) (n n' : ℕ)
    (q q' : (G × ℕ) × List (Fin 2)) (hne : n ≠ n')
    (hn : namer H a b n (fun j => v j.val) = some q)
    (hn' : namer H a b n' (fun j => v j.val) = some q') : q.1 ≠ q'.1 ∧ q.2 ≠ q'.2 := by
  wlog hlt : n < n' generalizing n n' q q'
  · have := this n' n q' q hne.symm hn' hn (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  rw [namer_apply, Option.map_eq_some_iff] at hn hn'
  obtain ⟨r, hr, rfl⟩ := hn
  obtain ⟨r', hr', rfl⟩ := hn'
  rw [← (seenVals_stable hC hR hH a b v hlt).1] at hr
  have := (nthRead_once hR hH _ a hr hr').2.1 hne
  exact ⟨this.2, this.1⟩

lemma namer_readVal (hC : DomCausalBound) (hR : DomReadsBound) {H : ℕ} (hH : 1 ≤ H)
    (a : G → Bool) (b : G × ℕ → Bool) (c : G × ℕ → Bool × G) (n : ℕ) :
    namer H a b n (fun j => readVal (namer H a b) c j.val)
      = (nthRead H (fillStacks b c) a n).map fun q => (q.2, q.1) := by
  set v := readVal (namer H a b) c with hv
  rw [namer_apply]
  refine congrArg _ (nthRead_congr hC H _ _ a (fun y i => by simp only [fillStacks_isSome]) n
    fun k hk q hq => ?_).symm
  obtain ⟨h1, h2⟩ := seenVals_stable hC hR hH a b v hk
  have hq' := h1.symm.trans hq
  have e : v k = c q.2 := by
    rw [hv, readVal]
    rw [← hv, namer_apply, hq']
    rfl
  have e' : c (q.2.1, q.2.2) = seenVals H a b v n (q.2.1, q.2.2) :=
    e.symm.trans (h2 q hq').symm
  unfold fillStacks
  rw [e']

end Reads

def glueEnv {d N : ℕ} (z : (Torus d N → Bool) × (Torus d N × ℕ → Bool)
    × (Torus d N × ℕ → Bool × Torus d N)) : TorusEnv d N :=
  (z.1, fun y i => if z.2.1 (y, i) then some (z.2.2 (y, i)).2 else none,
    fun y i => (z.2.2 (y, i)).1)

lemma torusMoves_glueEnv {d N : ℕ} [NeZero N] (a : Torus d N → Bool) (b : Torus d N × ℕ → Bool)
    (c : Torus d N × ℕ → Bool × Torus d N) : torusMoves (glueEnv (a, b, c)) = fillStacks b c := by
  funext y i
  cases hb : b (y, i) <;> cases hc : (c (y, i)).1 <;>
    simp [torusMoves, glueEnv, thin, ofSteps, fillStacks, hb, hc]

lemma domMarks_glueEnv (hC : DomCausalBound) (hR : DomReadsBound) {d N : ℕ} [NeZero N] {H : ℕ}
    (hH : 1 ≤ H) (a : Torus d N → Bool) (b : Torus d N × ℕ → Bool)
    (c : Torus d N × ℕ → Bool × Torus d N) (ξ : PropMarks (Torus d N)) :
    domMarks H (glueEnv (a, b, c)) ξ = readOut (namer H a b) (c, ξ) := by
  classical
  funext w
  have ha : (glueEnv (a, b, c)).1 = a := rfl
  have hmem : ∀ q : List (Fin 2) × Torus d N × ℕ,
      (∃ n, q ∈ readsAt H (fillStacks b c) a n) ↔
        ∃ n, namer H a b n (fun j => readVal (namer H a b) c j.val) = some (q.2, q.1) := by
    intro q
    rw [exists_mem_readsAt]
    refine exists_congr fun n => ?_
    rw [namer_readVal hC hR hH, Option.map_eq_some_iff]
    refine ⟨fun h => ⟨q, h, rfl⟩, ?_⟩
    rintro ⟨r, hr, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rwa [show q = r from Prod.ext e2.symm e1.symm]
  unfold domMarks readOut
  simp only [torusMoves_glueEnv, ha]
  split_ifs with h1 h2 h2
  · obtain ⟨hq, hw⟩ := h1.choose_spec
    have hspec := h2.choose_spec.choose_spec
    set q := h1.choose
    set i := h2.choose_spec.choose
    obtain ⟨n, hn⟩ := (exists_mem_readsAt H _ a q).1 hq
    rw [namer_readVal hC hR hH, Option.map_eq_some_iff] at hspec
    obtain ⟨r, hr, e⟩ := hspec
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hqr : q = r := (nthRead_once hR hH _ a hn hr).2.2 (hw.trans e2.symm)
    have hsome := (nthRead_once hR hH _ a hn hr).1
    rw [fillStacks_isSome] at hsome
    have hi : i = q.2 := e1.symm.trans (congrArg Prod.snd hqr).symm
    have hb : b q.2 = true := hsome
    rw [hi]
    change ((c q.2).1, (if b q.2 then some (c q.2).2 else none).getD 0) = c q.2
    rw [hb]
    rfl
  · obtain ⟨hq, hw⟩ := h1.choose_spec
    obtain ⟨n, hn⟩ := (hmem _).1 hq
    exact absurd ⟨n, _, hw ▸ hn⟩ h2
  · obtain ⟨n, i, hn⟩ := h2
    exact absurd ⟨(w, i), (hmem (w, i)).2 ⟨n, hn⟩, rfl⟩ h1
  · rfl

section Measurability

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {Ω : Type*} [MeasurableSpace Ω] {s : Ω → MStacks G}

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma countValued_readsOf (hs : ∀ y i, CountValued fun ω => s ω y i) (y : G) (i m : ℕ)
    (w : List (Fin 2)) : CountValued fun ω => readsOf (s ω) y i m w := by
  have h : CountValued fun ω => (List.range m).filter fun k => (s ω y (i + k)).isSome := by
    induction m with
    | zero => exact .const _
    | succ m ih =>
      simp only [List.range_succ, List.filter_append, List.filter_singleton]
      exact (ih.prod (hs y (i + m))).comp fun x => x.1 ++ bif x.2.isSome then [m] else []
  exact h.comp fun l => l.zipIdx.map fun q => (w ++ [Fin.ofNat 2 q.2], y, i + q.1)

lemma countValued_labStep (hs : ∀ y i, CountValued fun ω => s ω y i) (H : ℕ) (σ : PState G)
    (l : Lab G) : CountValued fun ω => labStep H (s ω) σ l := by
  have pair : ∀ (y : G) (w : List (Fin 2)), CountValued fun ω =>
      (visitAt (s ω) y (σ.log.count y) (σ.bit y),
        readsOf (s ω) y (σ.log.count y) (visitAt (s ω) y (σ.log.count y) (σ.bit y)).1 w) :=
    fun y w => (countValued_visitAt hs y _ _).bind
      (g := fun v ω => (v, readsOf (s ω) y (σ.log.count y) v.1 w))
      fun v => (countValued_readsOf hs y _ _ w).comp (Prod.mk v)
  rcases hc : σ.cur with _ | e
  · rcases hq : σ.queue with _ | ⟨y, q⟩
    · rcases hw : σ.waiting with _ | ⟨x, r⟩
      · simp only [labStep, hc, hq, hw]
        exact .const _
      · refine (pair x (l.waiting.headD [])).of_eq fun ω ω' h => ?_
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        simp only [labStep, hc, hq, hw]
        rw [h2, h1]
    · refine (pair y (l.queue.headD [])).of_eq fun ω ω' h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [labStep, hc, hq, visitSite]
      rw [h2, h1]
  · by_cases h0 : numBound H (Fintype.card G) ≤ e.next ∨ ¬ Present e.tree e.next
    · simp only [labStep, hc, ite_eq_left h0]
      exact .const _
    rcases ht : e.todo (e.next / 2) with _ | ⟨z, r⟩
    · simp only [labStep, hc, ite_eq_right h0, ht]
      exact .const _
    · refine (pair z ((l.todo (e.next / 2)).headD [])).of_eq fun ω ω' h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [labStep, hc, ite_eq_right h0, ht]
      rw [h2, h1]

lemma countValued_readsAt (hs : ∀ y i, CountValued fun ω => s ω y i) (H : ℕ) {a : Ω → G → Bool}
    (ha : CountValued a) (n : ℕ) : CountValued fun ω => readsAt H (s ω) (a ω) n := by
  have h : CountValued fun ω => labRun H (s ω) (a ω) n := by
    induction n with
    | zero => exact ha.comp fun a => (start a (Pi.single 0 1), labStart)
    | succ n ih =>
      simp only [labRun_succ]
      exact ih.bind (g := fun x ω => (step H (s ω) x.1, labStep H (s ω) x.1 x.2))
        fun x => (countValued_step hs H x.1).prod (countValued_labStep hs H x.1 x.2)
  exact h.comp fun x => x.2.reads

end Measurability

lemma measurable_domMarks (hR : DomReadsBound) (d N : ℕ) [NeZero N] {H : ℕ} (hH : 1 ≤ H) :
    Measurable fun z : TorusEnv d N × PropMarks (Torus d N) => domMarks H z.1 z.2 := by
  classical
  refine Measurable.of_eval fun w => measurable_to_countable' fun x => ?_
  let R : Torus d N × ℕ → Set (TorusEnv d N) := fun i =>
    {ω | ∃ n, (w, i) ∈ readsAt H (torusMoves ω) ω.1 n}
  let v : Torus d N × ℕ → TorusEnv d N → Bool × Torus d N := fun i ω =>
    (ω.2.2 i.1 i.2, (ω.2.1 i.1 i.2).getD 0)
  have ha : CountValued fun ω : TorusEnv d N => ω.1 :=
    .of_countable fun u => measurable_fst (MeasurableSet.singleton u)
  have hRm : ∀ i, MeasurableSet (R i) := fun i => by
    simp only [R, Set.ofPred_exists]
    exact .iUnion fun n =>
      (countValued_readsAt countValued_torusMoves H ha n).measurableSet fun l => (w, i) ∈ l
  have hvm : ∀ i, Measurable (v i) := fun i => by
    have h1 : Measurable fun ω : TorusEnv d N => ω.2.2 i.1 i.2 :=
      (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp
        (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun ω : TorusEnv d N => ω.2.1 i.1 i.2 :=
      (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp
        (measurable_fst.comp measurable_snd))
    exact h1.prodMk ((measurable_from_top (f := fun t : Option (Torus d N) => t.getD 0)).comp h2)
  have uniq : ∀ ω i j, ω ∈ R i → ω ∈ R j → i = j := by
    intro ω i j hi hj
    obtain ⟨m, hm⟩ := (exists_mem_readsAt H _ _ _).1 hi
    obtain ⟨n, hn⟩ := (exists_mem_readsAt H _ _ _).1 hj
    exact congrArg Prod.snd ((nthRead_once hR hH _ _ hm hn).2.2 rfl)
  have val : ∀ (z : TorusEnv d N × PropMarks (Torus d N)) i, z.1 ∈ R i →
      domMarks H z.1 z.2 w = v i z.1 := by
    intro z i hi
    have h : ∃ q : List (Fin 2) × Torus d N × ℕ,
        (∃ n, q ∈ readsAt H (torusMoves z.1) z.1.1 n) ∧ q.1 = w := ⟨(w, i), hi, rfl⟩
    have e : h.choose.2 = i := by
      obtain ⟨hq, hw⟩ := h.choose_spec
      refine uniq z.1 _ _ ?_ hi
      change ∃ n, (w, h.choose.2) ∈ _
      rwa [show (w, h.choose.2) = h.choose from Prod.ext hw.symm rfl]
    unfold domMarks
    rw [dite_eq_left h, e]
  have none : ∀ z : TorusEnv d N × PropMarks (Torus d N), (∀ i, z.1 ∉ R i) →
      domMarks H z.1 z.2 w = z.2 w := by
    intro z hz
    unfold domMarks
    refine dite_eq_right fun ⟨q, hq, hw⟩ => hz q.2 ?_
    change ∃ n, (w, q.2) ∈ _
    rwa [← hw]
  have e : (fun z : TorusEnv d N × PropMarks (Torus d N) => domMarks H z.1 z.2 w) ⁻¹' {x}
      = (⋃ i, Prod.fst ⁻¹' (R i ∩ v i ⁻¹' {x}))
        ∪ ((⋂ i, Prod.fst ⁻¹' (R i)ᶜ)
          ∩ (fun z : TorusEnv d N × PropMarks (Torus d N) => z.2 w) ⁻¹' {x}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    by_cases hz : ∃ i, z.1 ∈ R i
    · obtain ⟨i, hi⟩ := hz
      rw [val z i hi]
      refine ⟨fun h => .inl ⟨i, hi, h⟩, ?_⟩
      rintro (⟨j, hj, h⟩ | ⟨h, _⟩)
      · rwa [uniq z.1 i j hi hj]
      · exact absurd hi (h i)
    · have hz' : ∀ i, z.1 ∉ R i := fun i hi => hz ⟨i, hi⟩
      rw [none z hz']
      exact ⟨fun h => .inr ⟨hz', h⟩, fun h => h.elim (fun ⟨i, hi, _⟩ => absurd hi (hz' i))
        fun h => h.2⟩
  rw [e]
  refine .union (.iUnion fun i => measurable_fst ((hRm i).inter (hvm i (.singleton x)))) ?_
  exact .inter (.iInter fun i => measurable_fst (hRm i).compl)
    (((measurable_pi_apply w).comp measurable_snd) (.singleton x))

section Law

variable {G : Type} [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableSpace (Option G)] [MeasurableSingletonClass (Option G)]

omit [MeasurableSingletonClass (Option G)] in
lemma sleepLaw_eq_map (P : Measure G) [IsProbabilityMeasure P] {lam : ℝ} :
    ((coin (uOf lam)).prod P).map (fun q => if q.1 then some q.2 else none)
      = sleepLaw P lam := by
  have hf : Measurable fun q : Bool × G => if q.1 then some q.2 else none :=
    measurable_of_countable _
  rw [coin, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
    Measure.dirac_prod, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
    Measure.map_map hf (by fun_prop), Measure.map_map hf (by fun_prop),
    show 1 - uOf lam = sOf lam by unfold uOf; ring, sleepLaw, add_comm]
  congr 2
  change P.map (fun _ => none) = Measure.dirac none
  rw [Measure.map_const, measure_univ, one_smul]
  all_goals exact hf.aemeasurable

omit [MeasurableSingletonClass (Option G)] in
lemma placeLaw (P : Measure G) [IsProbabilityMeasure P] {lam p : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((coin (uOf lam)).prod ((coin p).prod P)).map
        (fun q => ((if q.1 then some q.2.2 else none), q.2.1))
      = (sleepLaw P lam).prod (coin p) := by
  have h0 := Short.MarkLaws.sOf_nonneg hlam
  have h1 := Short.MarkLaws.sOf_lt_one hlam
  have := Short.MarkLaws.coin_prob hp.1 hp.2
  have := Short.MarkLaws.coin_prob (p := uOf lam)
    (by unfold uOf; linarith) (by unfold uOf; linarith)
  have hf : Measurable fun q : Bool × G => if q.1 then some q.2 else none :=
    measurable_of_countable _
  have hsw : ((coin p).prod P).map Prod.swap = P.prod (coin p) := Measure.prod_swap
  rw [← sleepLaw_eq_map P, show coin p = (coin p).map id from Measure.map_id.symm,
    Measure.map_prod_map _ _ hf measurable_id, Measure.map_id,
    ← (measurePreserving_prodAssoc (coin (uOf lam)) P (coin p)).symm.map_eq, ← hsw,
    show (coin (uOf lam)).prod (((coin p).prod P).map Prod.swap)
      = ((coin (uOf lam)).prod ((coin p).prod P)).map (Prod.map id Prod.swap) by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id],
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end Law

lemma measurable_glueEnv (d N : ℕ) [NeZero N] : Measurable (glueEnv (d := d) (N := N)) := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ ?_) <;>
    refine Measurable.of_eval fun y => Measurable.of_eval fun i => ?_
  · have h1 : Measurable fun z : (Torus d N → Bool) × (Torus d N × ℕ → Bool)
        × (Torus d N × ℕ → Bool × Torus d N) => (z.2.1 (y, i), z.2.2 (y, i)) :=
      ((measurable_pi_apply (y, i)).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply (y, i)).comp (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun x : Bool × Bool × Torus d N =>
        (if x.1 then some x.2.2 else none : TorusInstr d N) := measurable_of_countable _
    exact h2.comp h1
  · exact measurable_fst.comp
      ((measurable_pi_apply (y, i)).comp (measurable_snd.comp measurable_snd))

lemma torusLaw_eq_map (d N : ℕ) [NeZero N] (lam α r p : ℝ) (h : ModelOK d N lam α r p)
    (hP : IsProbabilityMeasure (torusStepLaw d N α)) :
    ((Measure.infinitePi fun _ : Torus d N => coin r).prod
        ((Measure.infinitePi fun _ : Torus d N × ℕ => coin (uOf lam)).prod
          (Measure.infinitePi fun _ : Torus d N × ℕ => (coin p).prod (torusStepLaw d N α)))).map
        glueEnv
      = torusLaw d N lam α r p := by
  obtain ⟨_, _, hlam, _, hr, hp⟩ := h
  have h0 := Short.MarkLaws.sOf_nonneg hlam
  have h1 := Short.MarkLaws.sOf_lt_one hlam
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob hp.1 hp.2.le
  have := Short.MarkLaws.coin_prob (p := uOf lam)
    (by unfold uOf; linarith) (by unfold uOf; linarith)
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) :=
    TorusDominate.sleepLaw_prob _ (measurable_of_countable _) hlam
  let f : Bool × Bool × Torus d N → Option (Torus d N) × Bool := fun q =>
    (if q.1 then some q.2.2 else none, q.2.1)
  have hf : Measurable f := measurable_of_countable _
  let c₁ := MeasurableEquiv.curry (Torus d N) ℕ (Option (Torus d N))
  let c₂ := MeasurableEquiv.curry (Torus d N) ℕ Bool
  let G : (Torus d N × ℕ → Bool) × (Torus d N × ℕ → Bool × Torus d N) →
      (Torus d N → ℕ → Option (Torus d N)) × (Torus d N → ℕ → Bool) :=
    Prod.map c₁ c₂ ∘ (fun x => (fun i => (x i).1, fun i => (x i).2)) ∘
      (fun x i => f (x i)) ∘ fun q i => (q.1 i, q.2 i)
  have hG : ((Measure.infinitePi fun _ : Torus d N × ℕ => coin (uOf lam)).prod
      (Measure.infinitePi fun _ : Torus d N × ℕ => (coin p).prod (torusStepLaw d N α))).map G
      = (Measure.infinitePi fun _ : Torus d N =>
          Measure.infinitePi fun _ : ℕ => sleepLaw (torusStepLaw d N α) lam).prod
        (keepLaw (Torus d N) p) := by
    have m1 : Measurable (Prod.map c₁ c₂) := c₁.measurable.prodMap c₂.measurable
    dsimp only [G]
    rw [← Measure.map_map m1 (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), Short.MarkLaws.infinitePi_zip,
      Measure.infinitePi_map_pi _ (f := fun _ => f) fun _ => hf]
    simp only [f, placeLaw (torusStepLaw d N α) hlam ⟨hp.1, hp.2.le⟩]
    rw [Short.MarkLaws.infinitePi_unzip, ← Measure.map_prod_map _ _ c₁.measurable c₂.measurable]
    simp only [c₁, c₂, keepLaw]
    rw [Measure.infinitePi_map_curry
        (fun (_ : Torus d N) (_ : ℕ) => sleepLaw (torusStepLaw d N α) lam),
      Measure.infinitePi_map_curry (fun (_ : Torus d N) (_ : ℕ) => coin p)]
  have hg : glueEnv (d := d) (N := N) = Prod.map id G := by
    funext z
    rfl
  have mG : Measurable G := by
    change Measurable fun q => (glueEnv ((fun _ => false), q)).2
    exact measurable_snd.comp
      ((measurable_glueEnv d N).comp (measurable_const.prodMk measurable_id))
  unfold torusLaw
  rw [hg, ← Measure.map_prod_map _ _ measurable_id mG, Measure.map_id, hG]

end DomLaw

open DomLaw StageB in
theorem DomLawPiece_holds : DomLawPiece := by
  intro hA hR hC hT d N _ lam α r p h H hH
  have hm := measurable_domMarks hR d N hH
  refine ⟨hm, ?_⟩
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := h
  have hP := (hT d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩).1
  have h0 := Short.MarkLaws.sOf_nonneg hlam
  have h1 := Short.MarkLaws.sOf_lt_one hlam
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob hp.1 hp.2.le
  have := Short.MarkLaws.coin_prob (p := uOf lam)
    (by unfold uOf; linarith) (by unfold uOf; linarith)
  set A := Measure.infinitePi fun _ : Torus d N => coin r
  set B := Measure.infinitePi fun _ : Torus d N × ℕ => coin (uOf lam)
  set C := Measure.infinitePi fun _ : Torus d N × ℕ => (coin p).prod (torusStepLaw d N α)
  have hK : propLaw d N α p
      = Measure.infinitePi fun _ : List (Fin 2) => (coin p).prod (torusStepLaw d N α) := rfl
  set K := propLaw d N α p
  have : IsProbabilityMeasure K := by rw [hK]; infer_instance
  rw [← torusLaw_eq_map d N lam α r p ⟨hd, hN, hlam, hα, hr, hp⟩ hP]
  refine Measure.ext fun S hS => ?_
  have mg : Measurable (Prod.map (glueEnv (d := d) (N := N)) (id : PropMarks (Torus d N) → _)) :=
    (measurable_glueEnv d N).prodMap measurable_id
  rw [show K = K.map id from Measure.map_id.symm,
    Measure.map_prod_map _ _ (measurable_glueEnv d N) measurable_id, Measure.map_id,
    Measure.map_map hm mg, Measure.map_apply (hm.comp mg) hS, Measure.prod_apply (hm.comp mg hS),
    lintegral_prod _ (measurable_measure_prodMk_left (hm.comp mg hS)).aemeasurable]
  have inner : ∀ a, ∫⁻ q, K (Prod.mk (a, q) ⁻¹'
      (((fun z => domMarks H z.1 z.2) ∘ Prod.map glueEnv id) ⁻¹' S)) ∂B.prod C = K S := by
    intro a
    have hb : ∀ b, ∫⁻ c, K (Prod.mk (a, (b, c)) ⁻¹'
        (((fun z => domMarks H z.1 z.2) ∘ Prod.map glueEnv id) ⁻¹' S)) ∂C = K S := by
      intro b
      have e : readOut (namer H a b) = fun z => domMarks H (glueEnv (a, b, z.1)) z.2 :=
        funext fun z => (domMarks_glueEnv hC hR hH a b z.1 z.2).symm
      have mr : Measurable (readOut (namer H a b)) := by
        rw [e]
        have g : Measurable fun z : (Torus d N × ℕ → Bool × Torus d N) × PropMarks (Torus d N) =>
            (glueEnv (a, b, z.1), z.2) :=
          ((measurable_glueEnv d N).comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_fst))).prodMk measurable_snd
        have gm := hm.comp g
        exact gm
      have law : (C.prod K).map (readOut (namer H a b)) = K := by
        rw [hK]
        exact hA (Torus d N × ℕ) (List (Fin 2)) (Bool × Torus d N)
          ((coin p).prod (torusStepLaw d N α)) (namer H a b)
          fun v n n' q q' => namer_once hC hR hH a b v n n' q q'
      conv_rhs => rw [← law]
      rw [Measure.map_apply mr hS, Measure.prod_apply (mr hS)]
      refine lintegral_congr fun c => congrArg K ?_
      rw [e]
      rfl
    rw [lintegral_prod]
    · simp only [hb, lintegral_const, measure_univ, mul_one]
    · exact (measurable_measure_prodMk_left ((hm.comp mg).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS)).aemeasurable
  exact (lintegral_congr inner).trans (by rw [lintegral_const, measure_univ, mul_one])

end Forest
end ArwLongrange
