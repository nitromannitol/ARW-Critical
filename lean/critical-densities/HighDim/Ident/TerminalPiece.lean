/-
One particle at every site and independent fair parities stabilize to the stationary law of the
stochastic sandpile. The run of the finite network on the unread letters and bits is played, one
instruction after the other, on the woven instruction lists.
-/
import HighDim.Ident.Pieces
import ArwStacks.ChainStop
import ArwStacks.ChainLaw
import ArwStacks.SelectionProb
import ArwStacks.LeastExists
import ArwStacks.AllMeasurable
import ArwStacks.BitLawsStationary
import ArwStacks.BNet
import ArwStacks.GridRestrict
import ArwPoint.StackPattern
import ArwDensity.Conservation

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {d : ℕ}

/-! ### Positions in a woven list -/

/-- The position of the jump of number `J` in the list with parity `b`. -/
private def jpos (b : Bool) (J : ℕ) : ℕ := J + (J + 2 - b.toNat) / 2

private lemma card_busy (b : Bool) (n : ℕ) :
    ((Finset.range n).filter fun j => (j + if b then 2 else 0) % 3 ≠ 0).card
      = n - (n + 2 - b.toNat) / 3 := by
  generalize hc : (if b then 2 else 0) = c
  have e : c = 2 ∧ b.toNat = 1 ∨ c = 0 ∧ b.toNat = 0 := by cases b <;> simp_all
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.zero_sub]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

private lemma weaveSite_jpos (b : Bool) (a : ℕ → Fin d × Bool) (J : ℕ) :
    weaveSite b a (jpos b J) = some (a J) := by
  have h1 : (jpos b J + if b then 2 else 0) % 3 ≠ 0 := by
    cases b <;> simp [jpos] <;> omega
  have h2 : jpos b J - (jpos b J + 2 - b.toNat) / 3 = J := by
    cases b <;> simp [jpos] <;> omega
  unfold weaveSite
  rw [ite_eq_right h1, card_busy, h2]

private lemma weaveSite_sleep (b : Bool) (a : ℕ → Fin d × Bool) (J : ℕ) (h : J % 2 = b.toNat) :
    weaveSite b a (jpos b J - 1) = none := by
  unfold weaveSite
  refine ite_eq_left ?_
  cases b <;> simp [jpos] at h ⊢ <;> omega

private lemma jpos_pos (b : Bool) (J : ℕ) (h : J % 2 = b.toNat) : 1 ≤ jpos b J := by
  cases b <;> simp [jpos] at h ⊢ <;> omega

private lemma jpos_succ (b : Bool) (J : ℕ) :
    jpos b (J + 1) - (if (J + 1) % 2 = b.toNat then 1 else 0) = jpos b J + 1 := by
  cases b <;> simp [jpos] <;> split_ifs <;> omega

private lemma jpos_zero (b : Bool) : jpos b 0 - (if 0 % 2 = b.toNat then 1 else 0) = 0 := by
  cases b <;> simp [jpos]

/-! ### Runs of move lists -/

private lemma mrun_snoc {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (l : List V)
    (i : V) :
    mrun s η (l ++ [i])
      = (move i (s i ((mrun s η l).2 i)) (mrun s η l).1,
          Function.update (mrun s η l).2 i ((mrun s η l).2 i + 1)) := by
  simp [mrun, List.foldl_append]

private lemma mlegal_nil {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) :
    MLegal s η [] := by
  intro k hk
  simp at hk

private lemma mlegal_snoc {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (l : List V)
    (i : V) (hl : MLegal s η l) (hi : 0 < actives ((mrun s η l).1 i)) :
    MLegal s η (l ++ [i]) := by
  intro k hk
  rcases lt_or_ge k l.length with h | h
  · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
    exact hl k h
  · have hk' : k = l.length := by
      simp at hk
      omega
    subst hk'
    simpa using hi

/-! ### The network run and the woven lists -/

section Sim

variable [NeZero d] (V : Finset (Site d)) (h : V → Bool) (a : Site d → ℕ → Fin d × Bool)

/-- The bits of the sandpile with parities `h`, read from index one. -/
private def pbits (h : V → Bool) : V → ℕ → Bool :=
  fun i k => xor (h i) (decide (Odd ((k : ℤ) + 1)))

private noncomputable def woven : MStacks V :=
  boxMoves V (fun _ => 1, weave (extendBits V h) a)

private noncomputable def start : Conf V × Chain.Fwd (fun _ : V => Fin d × Bool) :=
  (fun _ => some 1, (fun i k => a i.1 k, pbits V h))

/-- The state `c` of the network run is the state of the woven lists after the legal list `l`;
`J` counts the jumps, `R` the arrivals beyond one particle, `s` the sleeps used since the last
jump. -/
private structure Sim (c : Conf V × Chain.Fwd (fun _ : V => Fin d × Bool)) (l : List V)
    (J R : V → ℕ) (s : V → Bool) : Prop where
  legal : MLegal (woven V h a) (fun _ => some 1) l
  conf : (mrun (woven V h a) (fun _ => some 1) l).1 = c.1
  used : ∀ i, (mrun (woven V h a) (fun _ => some 1) l).2 i
    = jpos (h i) (J i) - (if J i % 2 = (h i).toNat then 1 else 0) + (s i).toNat
  letters : ∀ (i : V) k, c.2.1 i k = a i.1 (J i + k)
  bits : ∀ i k, c.2.2 i k = pbits V h i (R i + k)
  slept : ∀ i, s i = true → J i % 2 = (h i).toNat ∧ (c.1 i = none ∨ 2 ≤ actives (c.1 i))
  asleep : ∀ i, c.1 i = none → s i = true ∧ J i = R i
  count : ∀ i k, c.1 i = some k → k + J i = 1 + R i

omit [NeZero d] in
private lemma sim_start : Sim V h a (start V h a) [] 0 0 (fun _ => false) where
  legal := mlegal_nil _ _
  conf := rfl
  used i := by
    simp only [mrun, List.foldl_nil, Pi.zero_apply, Bool.toNat_false, add_zero]
    exact (jpos_zero (h i)).symm
  letters i k := by simp [start]
  bits i k := by simp [start]
  slept i hi := by simp at hi
  asleep i hi := by simp [start] at hi
  count i k hk := by
    simp [start] at hk
    simp [← hk]

omit [NeZero d] in
private lemma woven_apply (i : V) (n : ℕ) :
    woven V h a i n = moveOf V i (weaveSite (h i) (a i.1) n) := by
  have e : extendBits V h i.1 = h i := by simp [extendBits]
  simp only [woven, boxMoves, weave, e]

omit [NeZero d] in
private lemma pbits_true (i : V) (R : ℕ) : pbits V h i R = true ↔ R % 2 = (h i).toNat := by
  have e : Odd ((R : ℤ) + 1) ↔ R % 2 = 0 := by
    rw [Int.odd_iff]
    omega
  unfold pbits
  cases h i <;> simp [e]

private lemma move_jump (η : Conf V) (i : V) (q : Fin d × Bool) :
    move i (moveOf V i (some q)) η = Chain.moveTo η i ((gridNet d V).head i q) := by
  by_cases hq : nbr (i : Site d) q ∈ V
  · simp [moveOf, gridNet, hq, move, Chain.moveTo]
  · simp [moveOf, gridNet, hq, move, Chain.moveTo]

private lemma head_ne (i : V) (q : Fin d × Bool) : (gridNet d V).head i q ≠ some i := by
  intro e
  simp only [gridNet] at e
  split_ifs at e with hq
  exact nbr_ne (i : Site d) q (congrArg Subtype.val (Option.some.inj e))

omit [NeZero d] in
/-- A lone particle which reads `true` sleeps: the woven list has a sleep here. -/
private lemma sim_sleep (c l J R s) (S : Sim V h a c l J R s) (i : V)
    (hc : actives (c.1 i) = 1 ∧ c.2.2 i 0 = true) :
    Sim V h a (attempt c.1 i, c.2) (l ++ [i]) J R (Function.update s i true) := by
  have hi : c.1 i = some 1 := by
    cases e : c.1 i with
    | none => simp [e, actives] at hc
    | some k =>
      have : k = 1 := by simpa [e, actives] using hc.1
      rw [this]
  have hR : J i = R i := by
    have := S.count i 1 hi
    omega
  have hpar : J i % 2 = (h i).toNat := by
    rw [hR]
    refine (pbits_true V h i (R i)).1 ?_
    rw [show pbits V h i (R i) = c.2.2 i 0 by rw [S.bits, add_zero]]
    exact hc.2
  have hs : s i = false := by
    by_contra hs
    rcases (S.slept i (by simpa using hs)).2 with h1 | h1
    · simp [hi] at h1
    · simp [hi, actives] at h1
  have hpos : 0 < actives ((mrun (woven V h a) (fun _ => some 1) l).1 i) := by
    rw [S.conf]
    omega
  have hins : woven V h a i ((mrun (woven V h a) (fun _ => some 1) l).2 i) = none := by
    rw [S.used i, hs, ite_eq_left hpar, Bool.toNat_false, add_zero, woven_apply,
      weaveSite_sleep _ _ _ hpar]
    rfl
  have hatt : attempt c.1 i = Function.update c.1 i none := by
    simp [attempt, hi, sleepTry]
  refine ⟨mlegal_snoc _ _ _ _ S.legal hpos, ?_, fun j => ?_, S.letters, S.bits, fun j hj => ?_,
    fun j hj => ?_, fun j k hk => ?_⟩
  · rw [mrun_snoc, hins, S.conf]
    rfl
  · rw [mrun_snoc]
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Bool.toNat_true]
      rw [S.used j, hs]
      simp
    · simp only [Function.update_of_ne hji]
      exact S.used j
  · rcases eq_or_ne j i with rfl | hji
    · exact ⟨hpar, Or.inl (by simp [hatt])⟩
    · simp only [hatt, Function.update_of_ne hji] at hj ⊢
      exact S.slept j hj
  · rcases eq_or_ne j i with rfl | hji
    · exact ⟨by simp, hR⟩
    · simp only [hatt, Function.update_of_ne hji] at hj ⊢
      exact S.asleep j hj
  · rcases eq_or_ne j i with rfl | hji
    · simp [hatt] at hk
    · simp only [hatt, Function.update_of_ne hji] at hk
      exact S.count j k hk

omit [NeZero d] in
/-- Before a jump the woven list may still hold a sleep which has no effect: use it. -/
private lemma sim_ready (c l J R s) (S : Sim V h a c l J R s) (i : V)
    (hi : 0 < actives (c.1 i)) (hc : ¬(actives (c.1 i) = 1 ∧ c.2.2 i 0 = true)) :
    ∃ l', MLegal (woven V h a) (fun _ => some 1) l' ∧
      (mrun (woven V h a) (fun _ => some 1) l').1 = c.1 ∧
      (mrun (woven V h a) (fun _ => some 1) l').2
        = Function.update (mrun (woven V h a) (fun _ => some 1) l).2 i (jpos (h i) (J i)) := by
  obtain ⟨k, hk⟩ : ∃ k, c.1 i = some k := by
    cases e : c.1 i with
    | none => simp [e, actives] at hi
    | some k => exact ⟨k, rfl⟩
  by_cases hp : J i % 2 = (h i).toNat ∧ s i = false
  · obtain ⟨hpar, hs⟩ := hp
    have hk2 : 2 ≤ k := by
      have hk0 : 0 < k := by simpa [hk, actives] using hi
      by_contra hcon
      have hk1 : k = 1 := by omega
      have hR : J i = R i := by
        have := S.count i k hk
        omega
      refine hc ⟨by simp [hk, hk1, actives], ?_⟩
      rw [S.bits, add_zero, pbits_true, ← hR]
      exact hpar
    have hused : (mrun (woven V h a) (fun _ => some 1) l).2 i = jpos (h i) (J i) - 1 := by
      rw [S.used i, hs, ite_eq_left hpar, Bool.toNat_false, add_zero]
    have hins : woven V h a i ((mrun (woven V h a) (fun _ => some 1) l).2 i) = none := by
      rw [hused, woven_apply, weaveSite_sleep _ _ _ hpar]
      rfl
    have hatt : attempt c.1 i = c.1 := by
      have e : sleepTry (c.1 i) = c.1 i := by
        rw [hk]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rfl
      rw [attempt, e, Function.update_eq_self]
    refine ⟨l ++ [i], mlegal_snoc _ _ _ _ S.legal (by rw [S.conf]; exact hi), ?_, ?_⟩
    · rw [mrun_snoc, hins, S.conf]
      exact hatt
    · rw [mrun_snoc]
      have := jpos_pos (h i) (J i) hpar
      dsimp only
      rw [hused, Nat.sub_add_cancel this]
  · refine ⟨l, S.legal, S.conf, ?_⟩
    have e : (mrun (woven V h a) (fun _ => some 1) l).2 i = jpos (h i) (J i) := by
      rw [S.used i]
      by_cases hpar : J i % 2 = (h i).toNat
      · have hs : s i = true := by
          by_contra hs
          exact hp ⟨hpar, by simpa using hs⟩
        have := jpos_pos (h i) (J i) hpar
        rw [ite_eq_left hpar, hs, Bool.toNat_true]
        omega
      · have hs : s i = false := by
          by_contra hs
          exact hpar (S.slept i (by simpa using hs)).1
        rw [ite_eq_right hpar, hs, Bool.toNat_false]
        omega
    rw [← e, Function.update_eq_self]

/-- A jump of the network is a jump of the woven lists. -/
private lemma sim_jump (c l J R s) (S : Sim V h a c l J R s) (i : V)
    (hi : 0 < actives (c.1 i)) (hc : ¬(actives (c.1 i) = 1 ∧ c.2.2 i 0 = true)) :
    ∃ l' J' R' s', Sim V h a
      (Chain.moveTo c.1 i ((gridNet d V).head i (c.2.1 i 0)),
        Chain.adv (gridNet d V) i (c.2.1 i 0) c.2) l' J' R' s' := by
  obtain ⟨k, hk⟩ : ∃ k, c.1 i = some k := by
    cases e : c.1 i with
    | none => simp [e, actives] at hi
    | some k => exact ⟨k, rfl⟩
  have hk0 : 0 < k := by simpa [hk, actives] using hi
  obtain ⟨l', hl', hc', ht'⟩ := sim_ready V h a c l J R s S i hi hc
  have ha : c.2.1 i 0 = a i.1 (J i) := by rw [S.letters, add_zero]
  set o := (gridNet d V).head i (c.2.1 i 0) with ho
  have hoi : o ≠ some i := head_ne V i _
  have hins : woven V h a i ((mrun (woven V h a) (fun _ => some 1) l').2 i)
      = moveOf V i (some (a i.1 (J i))) := by
    rw [ht', Function.update_self, woven_apply, weaveSite_jpos]
  have hle : ∀ j, leave c.1 i j = if j = i then some (k - 1) else c.1 j := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [leave, hk, actives]
    · simp [leave, hj]
  have hconf : ∀ j, Chain.moveTo c.1 i o j
      = if o = some j then arrive (c.1 j) else if j = i then some (k - 1) else c.1 j := by
    intro j
    rw [Chain.moveTo_apply]
    by_cases hoj : o = some j
    · have hji : j ≠ i := fun e => hoi (e ▸ hoj)
      rw [ite_eq_left hoj, ite_eq_left hoj, hle, ite_eq_right hji]
    · rw [ite_eq_right hoj, ite_eq_right hoj, hle]
  have harr : ∀ m : Option ℕ, arrive m ≠ none ∧ (m = none ∨ 2 ≤ actives m → 2 ≤ actives (arrive m)) := by
    intro m
    cases m with
    | none => simp [arrive, actives]
    | some n =>
      refine ⟨by simp [arrive], fun hn => ?_⟩
      simp [arrive, actives] at hn ⊢
      omega
  refine ⟨l' ++ [i], Function.update J i (J i + 1), fun j => R j + if o = some j then 1 else 0,
    Function.update s i false,
    mlegal_snoc _ _ _ _ hl' (by rw [hc']; exact hi), ?_, fun j => ?_, fun j m => ?_,
    fun j m => ?_, fun j hj => ?_, fun j hj => ?_, fun j m hm => ?_⟩
  · rw [mrun_snoc, hins, hc']
    dsimp only
    rw [move_jump, ← ha, ← ho]
  · rw [mrun_snoc]
    dsimp only
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Bool.toNat_false, add_zero]
      rw [ht', Function.update_self, jpos_succ]
    · simp only [Function.update_of_ne hji]
      rw [ht', Function.update_of_ne hji, S.used j]
  · change Chain.shiftAt (β := fun _ => Fin d × Bool) i c.2.1 j m = _
    rcases eq_or_ne j i with rfl | hji
    · simp only [Chain.shiftAt, Function.update_self]
      rw [S.letters, Nat.add_right_comm, Nat.add_assoc]
    · simp only [Chain.shiftAt, Function.update_of_ne hji]
      exact S.letters j m
  · have e : (Chain.adv (gridNet d V) i (c.2.1 i 0) c.2).2 j m
        = c.2.2 j (m + if o = some j then 1 else 0) := by
      have e' : (Chain.adv (gridNet d V) i (c.2.1 i 0) c.2).2
          = o.elim c.2.2 fun j => Chain.shiftAt (β := fun _ => Bool) j c.2.2 := rfl
      rw [e']
      cases hoc : o with
      | none => simp
      | some x =>
        rcases eq_or_ne j x with rfl | hjx
        · simp [Chain.shiftAt]
        · simp [Chain.shiftAt, hjx, hjx.symm]
    change (Chain.adv (gridNet d V) i (c.2.1 i 0) c.2).2 j m = _
    rw [e, S.bits]
    congr 1
    omega
  · have hji : j ≠ i := by
      rintro rfl
      simp at hj
    rw [Function.update_of_ne hji] at hj ⊢
    obtain ⟨h1, h2⟩ := S.slept j hj
    refine ⟨h1, ?_⟩
    change Chain.moveTo c.1 i o j = none ∨ 2 ≤ actives (Chain.moveTo c.1 i o j)
    rw [hconf, ite_eq_right hji]
    split_ifs with hoj
    · exact Or.inr ((harr _).2 h2)
    · exact h2
  · change Chain.moveTo c.1 i o j = none at hj
    rw [hconf] at hj
    split_ifs at hj with hoj hji
    · exact absurd hj (harr _).1
    · obtain ⟨h1, h2⟩ := S.asleep j hj
      rw [Function.update_of_ne hji, Function.update_of_ne hji, ite_eq_right hoj]
      exact ⟨h1, h2⟩
  · change Chain.moveTo c.1 i o j = some m at hm
    rw [hconf] at hm
    split_ifs at hm with hoj hji
    · have hji : j ≠ i := fun e => hoi (e ▸ hoj)
      rw [Function.update_of_ne hji, ite_eq_left hoj]
      cases hcj : c.1 j with
      | none =>
        rw [hcj] at hm
        have hm2 : m = 2 := by simpa [arrive] using hm.symm
        have := (S.asleep j hcj).2
        omega
      | some n =>
        rw [hcj] at hm
        have hmn : m = n + 1 := by simpa [arrive] using hm.symm
        have := S.count j n hcj
        omega
    · subst hji
      have hmk : m = k - 1 := by simpa using hm.symm
      have := S.count j k hk
      rw [Function.update_self, ite_eq_right hoj]
      omega
    · rw [Function.update_of_ne hji, ite_eq_right hoj]
      have := S.count j m hm
      omega

private lemma sim_next (c l J R s) (S : Sim V h a c l J R s) :
    ∃ l' J' R' s', Sim V h a (Chain.next (gridNet d V) c) l' J' R' s' := by
  by_cases hex : ∃ i, 0 < actives (c.1 i)
  swap
  · rw [show Chain.next (gridNet d V) c = c from dite_eq_right hex]
    exact ⟨l, J, R, s, S⟩
  have hnext : Chain.next (gridNet d V) c = Chain.act (gridNet d V) hex.choose c := dite_eq_left hex
  rw [hnext]
  have hi := hex.choose_spec
  generalize hex.choose = i at hi ⊢
  unfold Chain.act
  split_ifs with hc
  · exact ⟨_, _, _, _, sim_sleep V h a c l J R s S i hc⟩
  · exact sim_jump V h a c l J R s S i hi hc

private lemma sim_run (n : ℕ) :
    ∃ l J R s, Sim V h a ((Chain.next (gridNet d V))^[n] (start V h a)) l J R s := by
  induction n with
  | zero => exact ⟨_, _, _, _, sim_start V h a⟩
  | succ n ih =>
    obtain ⟨l, J, R, s, S⟩ := ih
    rw [Function.iterate_succ_apply']
    exact sim_next V h a _ l J R s S

/-- A stable state of the network run is the final occupation of the woven lists. -/
private lemma finalOcc_of_stable (n : ℕ) (x : V → Bool)
    (hs : Stable ((Chain.next (gridNet d V))^[n] (start V h a)).1)
    (hx : pattern ((Chain.next (gridNet d V))^[n] (start V h a)).1 = x) :
    (fun j : V => finalOcc d V (fun _ => 1, weave (extendBits V h) a) j) = x := by
  obtain ⟨l, J, R, s, S⟩ := sim_run V h a n
  funext v
  refine ex_finalOcc V (weave (extendBits V h) a) x ⟨l, S.legal, ?_, ?_⟩ v
  · change Stable (mrun (woven V h a) (fun _ => some 1) l).1
    rw [S.conf]
    exact hs
  · change pattern (mrun (woven V h a) (fun _ => some 1) l).1 = x
    rw [S.conf]
    exact hx

end Sim

/-! ### The laws -/

private lemma uniform_arrow (d : ℕ) [NeZero d] :
    (PMF.uniformOfFintype (Fin d × Bool)).toMeasure = arrowLaw d := by
  refine Measure.ext_of_singleton fun q => ?_
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q), PMF.uniformOfFintype_apply]
  unfold arrowLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single q]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton q), smul_eq_mul, mul_one,
      one_div, ENNReal.ofReal_inv_of_pos hd]
    congr 1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast]
    push_cast
    rw [ENNReal.ofReal_ofNat, mul_comm]
  · intro p _ hp
    simp [hp]
  · simp

private lemma coin_half (b : Bool) : (coin (1 / 2)).toMeasure {b} = 2⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  unfold coin
  rw [PMF.ofFintype_apply]
  cases b <;> simp [ENNReal.one_sub_inv_two]

/-- The letters and bits of positive index are independent of the event at index zero, for any
law of the bits. -/
private lemma fwd_law_any {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)) [IsProbabilityMeasure ν]
    (S : Set (Chain.Fwd A)) (hS : MeasurableSet S) :
    net.law ν (net.Fev ∩ Chain.fwd ⁻¹' S)
      = net.law ν net.Fev *
        ((Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure).prod
          (ν.map fun b i (k : ℕ) => b i (k + 1))) S := by
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  set fd : Dirs A → ∀ i, ℕ → A i := fun d i k => d i (k + 1) with hfd
  set fb : Bits V → V → ℕ → Bool := fun b i k => b i (k + 1) with hfb
  have hmd : Measurable fd := by fun_prop
  have hmb : Measurable fb := by fun_prop
  have hfwd : (Chain.fwd : Env A → Chain.Fwd A) = Prod.map fd fb := rfl
  set E : Set (Dirs A) := {d | net.Acyclic fun i => d i 0} with hE
  have hac := (Set.toFinite {a : ∀ i, A i | net.Acyclic a}).measurableSet
  have hmE : MeasurableSet E :=
    (show Measurable fun (d : Dirs A) i => d i 0 by fun_prop) hac
  have hFev : net.Fev = E ×ˢ (Set.univ : Set (Bits V)) := by
    ext ω
    simp [Net.Fev, hE]
  have hlaw : net.law ν net.Fev = net.dirLaw E := by
    rw [hFev, Net.law, Measure.prod_prod, measure_univ, mul_one]
  have hres : (net.law ν).restrict net.Fev = (net.dirLaw.restrict E).prod ν := by
    rw [hFev, Net.law, ← Measure.prod_restrict, Measure.restrict_univ]
  have hdirs : (net.dirLaw.restrict E).map fd = net.dirLaw E • net.dirLaw.map fd := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply hmd hT, Measure.restrict_apply (hmd hT), Measure.smul_apply,
      Measure.map_apply hmd hT, smul_eq_mul, mul_comm]
    have h := (indepFun_iff_measure_inter_preimage_eq_mul.1 (Fresh.indep_dirs net)) T
      {x : ∀ i, ℕ → A i | net.Acyclic fun i => x i 0} hT
      ((show Measurable fun (x : ∀ i, ℕ → A i) i => x i 0 by fun_prop) hac)
    have e : (fun (d : Dirs A) i (k : ℕ) => d i (-(k : ℤ))) ⁻¹'
        {x : ∀ i, ℕ → A i | net.Acyclic fun i => x i 0} = E := by
      ext d
      simp [hE]
    rw [e] at h
    exact h
  have hD : net.dirLaw.map fd
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure :=
    Chain.map_positive fun i => (net.p i).toMeasure
  have hmf : Measurable (Chain.fwd : Env A → Chain.Fwd A) := by
    rw [hfwd]
    exact hmd.prodMap hmb
  rw [hlaw, Set.inter_comm, ← Measure.restrict_apply (hmf hS), ← Measure.map_apply hmf hS, hres,
    hfwd, ← Measure.map_prod_map _ _ hmd hmb, hdirs, Measure.prod_smul_left, hD,
    Measure.smul_apply, smul_eq_mul]

theorem TerminalPiece_holds : TerminalPiece := by
  intro _ d _ _ V E
  set net := gridNet d V with hnet
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have htr : net.Transient := GridTransient_holds d V
  have : IsProbabilityMeasure (parityBits (V := V)) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law parityBits) := by unfold Net.law; infer_instance
  obtain ⟨hdet, hF, -⟩ := SelectionProb_holds (net := net) (ν := parityBits) hstat htr
  have h0 : net.law parityBits net.Fev ≠ 0 := by
    rw [hF]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have htop : net.law parityBits net.Fev ≠ ⊤ := measure_ne_top _ _
  have : IsProbabilityMeasure (arrowLaw d) := by
    rw [← uniform_arrow]
    infer_instance
  set D : Measure (V → ℕ → Fin d × Bool) :=
    Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => arrowLaw d with hD
  have hDnet : (Measure.infinitePi fun i : V =>
      Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure) = D := by
    have e : ∀ i : V, (net.p i).toMeasure = arrowLaw d := fun _ => uniform_arrow d
    simp only [e, hD]
  have : IsProbabilityMeasure (arrowMeasure d) := by unfold arrowMeasure; infer_instance
  have hres : Measurable fun (a : Site d → ℕ → Fin d × Bool) (i : V) => a i.1 :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hDmap : (arrowMeasure d).map (fun a (i : V) => a i.1) = D :=
    infinitePi_comp_inj (Measure.infinitePi fun _ : ℕ => arrowLaw d) Subtype.val
      Subtype.val_injective
  set π : Measure (V → Bool) :=
    Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure with hπ
  have hπ1 : ∀ h : V → Bool, π {h} = (2⁻¹ : ℝ≥0∞) ^ V.card := by
    intro h
    rw [hπ, Measure.infinitePi_singleton_of_fintype]
    simp only [coin_half]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hfb : Measurable fun (b : Bits V) i (k : ℕ) => b i (k + 1) := by fun_prop
  have hB : (parityBits (V := V)).map (fun b i (k : ℕ) => b i (k + 1)) = π.map (pbits V) := by
    have hP : Measurable fun (h : V → Bool) i (k : ℤ) => xor (h i) (decide (Odd k)) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_of_finite fun b : Bool => xor b (decide (Odd k))).comp (measurable_pi_apply i)
    unfold parityBits
    rw [Measure.map_map hfb hP]
    rfl
  have hpb : Measurable (pbits V) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_of_finite fun b : Bool => xor b (decide (Odd ((k : ℤ) + 1)))).comp
        (measurable_pi_apply i)
  have : IsProbabilityMeasure (π.map (pbits V)) :=
    (Measure.isProbabilityMeasure_map_iff hpb.aemeasurable).2 inferInstance
  -- the sets of unread letters and bits from which the run ends in a given pattern
  let R : ℕ → Chain.Fwd (fun _ : V => Fin d × Bool) → Conf V := fun n ω =>
    ((Chain.next net)^[n] (fun _ => some 1, ω)).1
  let S : (V → Bool) → Set (Chain.Fwd (fun _ : V => Fin d × Bool)) := fun c =>
    {ω | ∀ᶠ n in atTop, Stable (R n ω) ∧ pattern (R n ω) = c}
  have hm : ∀ c, MeasurableSet (S c) := fun c => by
    let _ : MeasurableSpace (Conf V) := ⊤
    have : DiscreteMeasurableSpace (Conf V) := ⟨fun _ => trivial⟩
    have h1 : ∀ n, MeasurableSet {ω | Stable (R n ω) ∧ pattern (R n ω) = c} := fun n => by
      have h2 := Chain.measurable_run net n (fun _ => some 1)
        (fun ζ => if Stable ζ ∧ pattern ζ = c then 1 else 0) (measurableSet_singleton 1)
      convert h2 using 1
      ext ω
      by_cases h : Stable (R n ω) ∧ pattern (R n ω) = c <;> simp_all [R]
    have e : S c = ⋃ m, ⋂ n, ⋂ (_ : m ≤ n), {ω | Stable (R n ω) ∧ pattern (R n ω) = c} := by
      ext ω
      simp [S, eventually_atTop]
    rw [e]
    exact .iUnion fun m => .iInter fun n => .iInter fun _ => h1 n
  have hTm : MeasurableSet (⋃ c, S c) := .iUnion hm
  have hSEm : MeasurableSet (⋃ c ∈ E, S c) :=
    .biUnion E.to_countable fun c _ => hm c
  have hae : ∀ᵐ ω ∂net.law parityBits, ω ∈ net.Fev →
      Chain.fwd ω ∈ (⋃ c, S c) ∧ (net.eta ω 1 ∈ E ↔ Chain.fwd ω ∈ ⋃ c ∈ E, S c) := by
    filter_upwards [LeastExists_holds (net := net) (ν := parityBits) hstat htr] with ω hω hmem
    have h1 := Chain.run_fwd net ω hmem (hω 1).1
    refine ⟨Set.mem_iUnion.2 ⟨_, h1⟩,
      fun h => Set.mem_iUnion₂.2 ⟨_, h, h1⟩, fun h => ?_⟩
    obtain ⟨c, hc, h2⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    rw [← hn1.2, hn2.2]
    exact hc
  have hlawE : net.law parityBits (net.Fev ∩ {ω | net.eta ω 1 ∈ E})
      = net.law parityBits net.Fev * (D.prod (π.map (pbits V))) (⋃ c ∈ E, S c) := by
    have e : net.law parityBits (net.Fev ∩ {ω | net.eta ω 1 ∈ E})
        = net.law parityBits (net.Fev ∩ Chain.fwd ⁻¹' (⋃ c ∈ E, S c)) := by
      refine measure_congr ?_
      filter_upwards [hae] with ω hω
      exact propext (and_congr_right fun h => (hω h).2)
    rw [e, fwd_law_any net parityBits _ hSEm, hDnet, hB]
  have hstab : (D.prod (π.map (pbits V))) (⋃ c, S c)ᶜ = 0 := by
    have e : net.law parityBits (net.Fev ∩ Chain.fwd ⁻¹' (⋃ c, S c))
        = net.law parityBits net.Fev := by
      refine measure_congr ?_
      filter_upwards [hae] with ω hω
      exact propext ⟨fun h => h.1, fun h => ⟨h, (hω h).1⟩⟩
    rw [fwd_law_any net parityBits _ hTm, hDnet, hB] at e
    have h1 : (D.prod (π.map (pbits V))) (⋃ c, S c) = 1 :=
      (ENNReal.mul_right_inj h0 htop).1 (by rw [e, mul_one])
    exact (prob_compl_eq_zero_iff hTm).2 h1
  have hsec : ∀ h : V → Bool, D ((fun x => (x, pbits V h)) ⁻¹' (⋃ c, S c)ᶜ) = 0 := by
    intro h
    rw [Measure.prod_apply_symm hTm.compl, lintegral_map (measurable_measure_prodMk_right hTm.compl)
      hpb, lintegral_fintype] at hstab
    have h1 := (Finset.sum_eq_zero_iff.1 hstab) h (Finset.mem_univ h)
    refine (mul_eq_zero.1 h1).resolve_right ?_
    rw [hπ1]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.ofNat_ne_top))
  have hfin : ∀ h : V → Bool, D ((fun x => (x, pbits V h)) ⁻¹' (⋃ c ∈ E, S c))
      = arrowMeasure d {a | (fun j : V =>
          (arwModel d 1).occ V (fun _ => 1) (weave (extendBits V h) a) j) ∈ E} := by
    intro h
    have hms : MeasurableSet ((fun x => (x, pbits V h)) ⁻¹' (⋃ c ∈ E, S c)) :=
      measurable_prodMk_right hSEm
    rw [← hDmap, Measure.map_apply hres hms]
    refine measure_congr ?_
    have h1 : ∀ᵐ x ∂D, (x, pbits V h) ∈ ⋃ c, S c := ae_iff.2 (hsec h)
    rw [← hDmap] at h1
    filter_upwards [ae_of_ae_map hres.aemeasurable h1] with a ha
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
    have key : ∀ c', ((fun i : V => a i.1), pbits V h) ∈ S c' →
        (fun j : V => finalOcc d V (fun _ => 1, weave (extendBits V h) a) j) = c' := by
      intro c' hc'
      obtain ⟨n, hn⟩ := Filter.Eventually.exists hc'
      exact finalOcc_of_stable V h a n c' hn.1 hn.2
    refine propext ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨c', hc'E, hc'⟩ := Set.mem_iUnion₂.1 hx
      change (fun j : V => finalOcc d V (fun _ => 1, weave (extendBits V h) a) j) ∈ E
      rw [key c' hc']
      exact hc'E
    · change (fun j : V => finalOcc d V (fun _ => 1, weave (extendBits V h) a) j) ∈ E at hx
      rw [key c hc] at hx
      exact Set.mem_iUnion₂.2 ⟨c, hx, hc⟩
  have hm1 : Measurable fun ω => net.eta ω 1 := by
    refine Measurable.of_eval fun i => ?_
    have he : Measurable fun q : (ℤ → Bool) × ℤ => q.1 q.2 :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact he.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp ((AllMeasurable_holds (net := net)).2.2.1 1)))
  have hstat' : net.stat parityBits E = (D.prod (π.map (pbits V))) (⋃ c ∈ E, S c) := by
    have hEm : MeasurableSet E := E.to_countable.measurableSet
    have hFm : MeasurableSet net.Fev := PopMeas.measurableSet_Fev net
    unfold Net.stat Net.lawF
    rw [Measure.map_apply hm1 hEm, cond_apply hFm]
    change _ * net.law parityBits (net.Fev ∩ {ω | net.eta ω 1 ∈ E}) = _
    rw [hlawE, ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
  rw [hstat', Measure.prod_apply_symm hSEm,
    lintegral_map (measurable_measure_prodMk_right hSEm) hpb, lintegral_fintype]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hfin, hπ1, mul_comm]

end ArwHighDim
