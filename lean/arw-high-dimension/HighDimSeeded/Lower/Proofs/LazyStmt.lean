/-
The exploration on the torus reads each instruction and each bit once (o.462-480). The stacks are
read jump by jump (`GapLawStmt`): a toppling at `y` reads one gap bit and at most two jumps of
`y`, at places which increase with the topplings of `y`. Hence the draws read along the run,
completed by independent ones where nothing is read, are independent draws, and the driven
exploration on them has the records of the exploration on the stacks.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Local
import HighDimSeeded.Lower.Cuts.Explo
import HighDimSeeded.Lower.Proofs.Shared.EmitStops
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Proofs.GapLaw
import HighDimSeeded.Proofs.AdaptiveRead

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## The stacks, jump by jump -/

/-- The first index after the jump `m - 1`. -/
private noncomputable def lazy_start (I : ℕ → Instr d) (m : ℕ) : ℕ :=
  if m = 0 then 0 else jumpAt I (m - 1) + 1

private lemma lazy_start_succ (I : ℕ → Instr d) (m : ℕ) :
    lazy_start I (m + 1) = jumpAt I m + 1 := by
  simp [lazy_start]

private lemma lazy_jump (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite) (m : ℕ) :
    I (jumpAt I m) ≠ none :=
  Nat.nth_mem_of_infinite hI m

private lemma lazy_start_le (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite) (m : ℕ) :
    lazy_start I m ≤ jumpAt I m := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [lazy_start_succ]
    exact Nat.nth_strictMono hI (Nat.lt_succ_self m)

/-- Between two jumps there are only sleep instructions. -/
private lemma lazy_sleeps (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite) (m i : ℕ)
    (h1 : lazy_start I m ≤ i) (h2 : i < jumpAt I m) : I i = none := by
  classical
  by_contra h
  have h3 : jumpAt I (Nat.count (fun j => I j ≠ none) i) = i :=
    Nat.nth_count (p := fun j => I j ≠ none) h
  set c := Nat.count (fun j => I j ≠ none) i with hc
  have h4 : c < m :=
    (Nat.nth_strictMono hI).lt_iff_lt.1 (show jumpAt I c < jumpAt I m by omega)
  cases m with
  | zero => omega
  | succ m =>
    rw [lazy_start_succ] at h1
    have h5 : jumpAt I c ≤ jumpAt I m := (Nat.nth_strictMono hI).monotone (by omega)
    omega

/-! ## One delivery -/

private abbrev lazy_St (d n : ℕ) := (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)

private lemma lazy_sleep_step (κ : KEnvV (Torus d n) d) (y : Torus d n) (C : Conf (Torus d n))
    (K : Torus d n → ℕ) (L : List (Torus d n)) (v : Option ℕ) (i : ℕ) (h : κ.1.2 y i = none) :
    emitW tstep κ y ((Function.update C y v, Function.update K y i), L)
      = ((Function.update C y (sleepTry v), Function.update K y (i + 1)), L) := by
  unfold emitW
  dsimp only
  rw [Function.update_self, h]
  simp [attempt]

private lemma lazy_jump_step (κ : KEnvV (Torus d n) d) (y : Torus d n) (C : Conf (Torus d n))
    (K : Torus d n → ℕ) (L : List (Torus d n)) (v : Option ℕ) (i : ℕ) (e : Fin d × Bool)
    (h : κ.1.2 y i = some e) :
    emitW tstep κ y ((Function.update C y v, Function.update K y i), L)
      = ((Function.update C y (some (actives v - 1)), Function.update K y (i + 1)),
          if κ.2 y i then L ++ [tstep y e] else L) := by
  unfold emitW
  dsimp only
  rw [Function.update_self, h]
  simp [leave]

/-- The retained jumps of one draw of a direction and a coin. -/
private def lazy_tg (y : Torus d n) (j : (Fin d × Bool) × Bool) : List (Torus d n) :=
  if j.2 then [tstep y j.1] else []

/-- The direction and the coin of the jump `m` at `y`. -/
private noncomputable def lazy_jd (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (m : ℕ) : (Fin d × Bool) × Bool :=
  ((κ.1.2 y (jumpAt (κ.1.2 y) m)).getD e₀, κ.2 y (jumpAt (κ.1.2 y) m))

/-- The jump `m` at `y`, used from one active particle or after the sleeps. -/
private lemma lazy_emit_jump (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (hI : {i | κ.1.2 y i ≠ none}.Infinite) (C : Conf (Torus d n)) (K : Torus d n → ℕ)
    (L : List (Torus d n)) (v : Option ℕ) (m : ℕ) :
    emitW tstep κ y ((Function.update C y v, Function.update K y (jumpAt (κ.1.2 y) m)), L)
      = ((Function.update C y (some (actives v - 1)),
          Function.update K y (lazy_start (κ.1.2 y) (m + 1))),
          L ++ lazy_tg y (lazy_jd e₀ κ y m)) := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (lazy_jump _ hI m)
  rw [lazy_jump_step κ y C K L v _ e he, lazy_start_succ]
  unfold lazy_tg lazy_jd
  rw [he]
  cases κ.2 y (jumpAt (κ.1.2 y) m) <;> simp

private lemma lazy_localW (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (s : Conf (Torus d n) × (Torus d n → ℕ)) (k : ℕ)
    (h0 : actives (((emitW tstep κ y)^[k] (s, [])).1.1 y) = 0)
    (h1 : ∀ j < k, actives (((emitW tstep κ y)^[j] (s, [])).1.1 y) ≠ 0) :
    localW tstep κ ∅ y s = (emitW tstep κ y)^[k] (s, []) := by
  classical
  have hk : keepsW (∅ : Set (Torus d n)) y = 0 := by simp [keepsW]
  have h : ∃ m, actives (((emitW tstep κ y)^[m] (s, [])).1.1 y)
      ≤ keepsW (∅ : Set (Torus d n)) y := ⟨k, h0.le.trans (Nat.zero_le _)⟩
  unfold localW
  rw [dite_eq_left h]
  have hf : Nat.find h = k := by
    rw [Nat.find_eq_iff]
    exact ⟨h0.le.trans (Nat.zero_le _), fun j hj hle => h1 j hj (by omega)⟩
  rw [hf]

/-- What `y` holds and where its counter is, between two topplings. -/
private def lazy_Site (I : ℕ → Instr d) (m s : ℕ) (c : Option ℕ) : Prop :=
  (c = none ∨ c = some 0) ∧ lazy_start I m ≤ s ∧ s ≤ jumpAt I m ∧
    (c = some 0 → s = lazy_start I m)

/-- One active particle: one instruction, the gap bit `m` says which. -/
private lemma lazy_one (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (hI : {i | κ.1.2 y i ≠ none}.Infinite) (C : Conf (Torus d n)) (K : Torus d n → ℕ)
    (L : List (Torus d n)) (m : ℕ) :
    ∃ s' : ℕ,
      emitW tstep κ y ((Function.update C y (some 1),
          Function.update K y (lazy_start (κ.1.2 y) m)), L)
        = ((Function.update C y (if gapBit (κ.1.2 y) m then none else some 0),
            Function.update K y s'),
            if gapBit (κ.1.2 y) m then L else L ++ lazy_tg y (lazy_jd e₀ κ y m)) ∧
      lazy_Site (κ.1.2 y) (if gapBit (κ.1.2 y) m then m else m + 1) s'
        (if gapBit (κ.1.2 y) m then none else some 0) := by
  have hle := lazy_start_le _ hI m
  by_cases h : lazy_start (κ.1.2 y) m < jumpAt (κ.1.2 y) m
  · have hg : gapBit (κ.1.2 y) m = true := decide_eq_true h
    refine ⟨lazy_start (κ.1.2 y) m + 1, ?_, ?_⟩
    · rw [hg, lazy_sleep_step κ y C K L _ _ (lazy_sleeps _ hI m _ le_rfl h)]
      rfl
    · rw [hg]
      exact ⟨Or.inl rfl, Nat.le_succ _, h, fun hc => by simp at hc⟩
  · have hg : gapBit (κ.1.2 y) m = false := decide_eq_false h
    have he : lazy_start (κ.1.2 y) m = jumpAt (κ.1.2 y) m := by omega
    refine ⟨lazy_start (κ.1.2 y) (m + 1), ?_, ?_⟩
    · rw [hg, he, lazy_emit_jump e₀ κ y hI]
      rfl
    · rw [hg]
      exact ⟨Or.inr rfl, le_rfl, lazy_start_le _ hI _, fun _ => rfl⟩

/-- A sleeper woken: the sleep instructions before the jump `m` do nothing. -/
private lemma lazy_wait (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (hI : {i | κ.1.2 y i ≠ none}.Infinite) (C : Conf (Torus d n)) (K : Torus d n → ℕ)
    (m s t : ℕ) (hs : lazy_start (κ.1.2 y) m ≤ s) (ht : s + t ≤ jumpAt (κ.1.2 y) m) :
    (emitW tstep κ y)^[t] ((Function.update C y (some 2), Function.update K y s), [])
      = ((Function.update C y (some 2), Function.update K y (s + t)), []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      lazy_sleep_step κ y C K [] _ _ (lazy_sleeps _ hI m _ (by omega) (by omega))]
    rfl

/-- One delivery to `y`: the new bit is the gap bit `m + old`, and the retained jumps are those
among the `1 + old - new` jumps from the jump `m` on. -/
private lemma lazy_delivery (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (hI : {i | κ.1.2 y i ≠ none}.Infinite) (C : Conf (Torus d n)) (K : Torus d n → ℕ) (m : ℕ)
    (h : lazy_Site (κ.1.2 y) m (K y) (C y)) (old b : Bool) (hold : old = decide (C y = none))
    (hb : b = gapBit (κ.1.2 y) (m + old.toNat)) :
    ∃ s' : ℕ,
      localW tstep κ ∅ y (Function.update C y (arrive (C y)), K)
        = ((Function.update C y (if b then none else some 0), Function.update K y s'),
            (List.range (1 + old.toNat - b.toNat)).flatMap
              fun i => lazy_tg y (lazy_jd e₀ κ y (m + i))) ∧
      lazy_Site (κ.1.2 y) (m + (1 + old.toNat - b.toNat)) s'
        (if b then none else some 0) := by
  obtain ⟨hc, h1, h2, h3⟩ := h
  have hK : K = Function.update K y (K y) := (Function.update_eq_self _ _).symm
  rcases hc with hc | hc
  · have ho : old = true := by rw [hold, hc]; rfl
    subst ho
    set I := κ.1.2 y with hIdef
    set t := jumpAt I m - K y with htdef
    have hw : ∀ j ≤ t, (emitW tstep κ y)^[j]
          ((Function.update C y (some 2), Function.update K y (K y)), [])
        = ((Function.update C y (some 2), Function.update K y (K y + j)), []) :=
      fun j hj => lazy_wait κ y hI C K m (K y) j h1 (by rw [← hIdef]; omega)
    have hj : (emitW tstep κ y)^[t + 1]
          ((Function.update C y (some 2), Function.update K y (K y)), [])
        = ((Function.update C y (some 1), Function.update K y (lazy_start I (m + 1))),
            lazy_tg y (lazy_jd e₀ κ y m)) := by
      rw [Function.iterate_succ_apply', hw t le_rfl, show K y + t = jumpAt I m by omega, hIdef,
        lazy_emit_jump e₀ κ y hI]
      rfl
    obtain ⟨s', hs', hsite⟩ := lazy_one e₀ κ y hI C K (lazy_tg y (lazy_jd e₀ κ y m)) (m + 1)
    rw [← hIdef] at hs' hsite
    have hb' : gapBit I (m + 1) = b := hb.symm
    rw [hb'] at hs' hsite
    have hlast : (emitW tstep κ y)^[t + 2]
          ((Function.update C y (some 2), Function.update K y (K y)), [])
        = ((Function.update C y (if b then none else some 0), Function.update K y s'),
            if b then lazy_tg y (lazy_jd e₀ κ y m)
            else lazy_tg y (lazy_jd e₀ κ y m) ++ lazy_tg y (lazy_jd e₀ κ y (m + 1))) := by
      rw [Function.iterate_succ_apply', hj, hs']
    have hloc : localW tstep κ ∅ y (Function.update C y (arrive (C y)), K)
        = (emitW tstep κ y)^[t + 2]
            ((Function.update C y (some 2), Function.update K y (K y)), []) := by
      rw [show arrive (C y) = some 2 by rw [hc]; rfl, ← hK]
      apply lazy_localW
      · rw [hK, hlast]
        cases b <;> simp [actives]
      · intro j hj'
        rw [hK]
        rcases Nat.lt_or_ge j (t + 1) with hjt | hjt
        · rw [hw j (by omega)]
          simp [actives]
        · obtain rfl : j = t + 1 := by omega
          rw [hj]
          simp [actives]
    refine ⟨s', ?_, ?_⟩
    · rw [hloc, hlast]
      cases b <;> simp [List.range_succ]
    · cases b <;> simpa using hsite
  · have ho : old = false := by rw [hold, hc]; rfl
    subst ho
    have hs : K y = lazy_start (κ.1.2 y) m := h3 hc
    obtain ⟨s', hs', hsite⟩ := lazy_one e₀ κ y hI C K [] m
    have hb' : gapBit (κ.1.2 y) m = b := hb.symm
    rw [hb', ← hs] at hs'
    rw [hb'] at hsite
    have hloc : localW tstep κ ∅ y (Function.update C y (arrive (C y)), K)
        = (emitW tstep κ y)^[1]
            ((Function.update C y (some 1), Function.update K y (K y)), []) := by
      rw [show arrive (C y) = some 1 by rw [hc]; rfl, ← hK]
      apply lazy_localW
      · rw [hK, Function.iterate_one, hs']
        cases b <;> simp [actives]
      · intro j hj'
        obtain rfl : j = 0 := by omega
        rw [hK]
        simp [actives]
    refine ⟨s', ?_, ?_⟩
    · rw [hloc, Function.iterate_one, hs']
      cases b <;> simp
    · cases b <;> simpa using hsite

/-! ## One move of the driven exploration, with the draws read from the stacks -/

/-- The driven exploration with the number of jumps read at each site. -/
private abbrev lazy_S (d n : ℕ) := (Exp d n × List (Rec d n)) × (Torus d n → ℕ)

/-- The number of topplings, which is the index of the next draw. -/
private def lazy_total (S : lazy_S d n) : ℕ := ∑ x, S.1.1.cnt x

private noncomputable def lazy_old (κ : KEnvV (Torus d n) d) (S : lazy_S d n) (y : Torus d n) :
    Bool :=
  if S.1.1.cnt y = 0 then κ.1.1 y else decide (S.1.1.conf y = none)

private noncomputable def lazy_bit (κ : KEnvV (Torus d n) d) (S : lazy_S d n) (y : Torus d n) :
    Bool :=
  gapBit (κ.1.2 y) (S.2 y + (lazy_old κ S y).toNat)

private noncomputable def lazy_len (κ : KEnvV (Torus d n) d) (S : lazy_S d n) (y : Torus d n) :
    ℕ :=
  1 + (lazy_old κ S y).toNat - (lazy_bit κ S y).toNat

/-- The draw read from the stacks at `y`, completed by the draw `u` where nothing is read. -/
private noncomputable def lazy_read (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (u : Drw d)
    (S : lazy_S d n) (y : Torus d n) : Drw d :=
  (if S.1.1.cnt y = 0 then κ.1.1 y else u.1, lazy_bit κ S y,
    fun i => if i.val < lazy_len κ S y then lazy_jd e₀ κ y (S.2 y + i.val) else u.2.2 i)

open scoped Classical in
/-- One move, with the draw of a toppling given by `c`. -/
private noncomputable def lazy_stepC (c : lazy_S d n → Torus d n → Drw d) (H : ℕ)
    (S : lazy_S d n) : lazy_S d n :=
  match S.1.1.queue with
  | (y, w) :: _ =>
    (dstep (fun _ => c S y) H S.1,
      if S.1.1.forest = true → S.1.1.accepts H y w then
        Function.update S.2 y (S.2 y + (dout (fun _ => c S y) S.1.1 y).2.2.length)
      else S.2)
  | [] => (dstep (fun _ => c S 0) H S.1, S.2)

private structure lazy_Inv (P : Exp d n × List (Rec d n)) : Prop where
  used : ∀ y, P.1.used y ↔ P.1.cnt y ≠ 0
  defq : P.1.forest = false → ∀ q ∈ P.1.queue, P.1.used q.1
  deff : P.1.forest = true → ∀ y ∈ P.1.dfr, P.1.used y ∨ ∃ w, (y, w) ∈ P.1.queue
  recs : P.1.acc = P.2.map fun q => (q.1, q.2.1)

/-- The configuration `C` and the counters `K` of the exploration on the stacks. -/
private structure lazy_Rel (κ : KEnvV (Torus d n) d) (C : Conf (Torus d n))
    (K : Torus d n → ℕ) (S : lazy_S d n) : Prop where
  site : ∀ y, lazy_Site (κ.1.2 y) (S.2 y) (K y) (C y)
  fresh : ∀ y, S.1.1.cnt y = 0 → C y = if κ.1.1 y then none else some 0
  seen : ∀ y, S.1.1.cnt y ≠ 0 → C y = S.1.1.conf y

private lemma lazy_take (k : ℕ) (hk : k ≤ 2) {β : Type*} (f : Fin 2 → β) (g : ℕ → β)
    (h : ∀ i : Fin 2, i.val < k → f i = g i.val) :
    ((List.finRange 2).take k).map f = (List.range k).map g := by
  interval_cases k
  · simp
  · simp [List.finRange_succ, List.range_succ, h 0 (by simp)]
  · simp [List.finRange_succ, List.range_succ, h 0 (by simp), h 1 (by simp)]

private lemma lazy_targets (y : Torus d n) (l : List ((Fin d × Bool) × Bool)) :
    (l.filter fun j => j.2).map (fun j => tstep y j.1) = l.flatMap (lazy_tg y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ← ih]
    unfold lazy_tg
    cases h : a.2 <;> simp [h]

private lemma lazy_infinite (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ) (y : Torus d n) :
    {i | κ.1.2 y i ≠ none}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => by
    obtain ⟨j, hj, h⟩ := hJ y (a + 1)
    exact ⟨j, h, by omega⟩

/-- The toppling of the draw read does not depend on the completing draw. -/
private lemma lazy_dout (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (u : Drw d)
    (S : lazy_S d n) (y : Torus d n) (hu : S.1.1.used y ↔ S.1.1.cnt y ≠ 0) :
    dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y
      = (lazy_old κ S y, lazy_bit κ S y,
          (List.range (lazy_len κ S y)).map fun i => lazy_jd e₀ κ y (S.2 y + i)) := by
  classical
  have ho1 : (dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y).1 = lazy_old κ S y := by
    unfold dout lazy_old
    by_cases h : S.1.1.cnt y = 0
    · have hn : ¬ S.1.1.used y := fun h' => hu.1 h' h
      simp [lazy_read, h, hn]
    · have hn : S.1.1.used y := hu.2 h
      simp [h, hn]
  have ho2 : (dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y).2.1 = lazy_bit κ S y := rfl
  have hlen : lazy_len κ S y ≤ 2 := by
    unfold lazy_len
    have := Bool.toNat_le (lazy_old κ S y)
    omega
  refine Prod.ext ho1 (Prod.ext ho2 ?_)
  have h1 : (dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y).2.2
      = ((List.finRange 2).take (1 + (dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y).1.toNat
          - (dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y).2.1.toNat)).map
        (lazy_read e₀ κ u S y).2.2 := rfl
  rw [h1, ho1, ho2]
  refine lazy_take _ hlen _ _ fun i hi => ?_
  exact ite_eq_left hi

/-- A toppling: the delivery on the stacks is the toppling of the draw which was read. -/
private lemma lazy_toppling (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ)
    (u : Drw d) (S : lazy_S d n) (y : Torus d n) (C : Conf (Torus d n)) (K : Torus d n → ℕ)
    (hR : lazy_Rel κ C K S) (hu : S.1.1.used y ↔ S.1.1.cnt y ≠ 0) (o : Out d)
    (ho : o = dout (fun _ => lazy_read e₀ κ u S y) S.1.1 y) :
    ∃ s' : ℕ,
      localW tstep κ ∅ y (Function.update C y (arrive (C y)), K)
        = ((Function.update C y (if o.2.1 then none else some 0), Function.update K y s'),
            targets y o) ∧
      lazy_Rel κ (Function.update C y (if o.2.1 then none else some 0))
        (Function.update K y s')
        (((({ S.1.1 with
            conf := Function.update S.1.1.conf y (if o.2.1 then none else some 0)
            cnt := Function.update S.1.1.cnt y (S.1.1.cnt y + 1) } : Exp d n), S.1.2),
          Function.update S.2 y (S.2 y + o.2.2.length))) := by
  classical
  have hold : lazy_old κ S y = decide (C y = none) := by
    unfold lazy_old
    split_ifs with h
    · rw [hR.fresh y h]
      cases κ.1.1 y <;> simp
    · rw [hR.seen y h]
  rw [lazy_dout e₀ κ u S y hu] at ho
  have ho2 : o.2.1 = lazy_bit κ S y := by rw [ho]
  have ho3 : o.2.2 = (List.range (lazy_len κ S y)).map
      fun i => lazy_jd e₀ κ y (S.2 y + i) := by rw [ho]
  obtain ⟨s', h1, h2⟩ := lazy_delivery e₀ κ y (lazy_infinite κ hJ y) C K (S.2 y) (hR.site y)
    (lazy_old κ S y) (lazy_bit κ S y) hold rfl
  change localW tstep κ ∅ y (Function.update C y (arrive (C y)), K)
      = ((Function.update C y (if lazy_bit κ S y then none else some 0),
            Function.update K y s'),
          (List.range (lazy_len κ S y)).flatMap
            fun i => lazy_tg y (lazy_jd e₀ κ y (S.2 y + i))) at h1
  change lazy_Site (κ.1.2 y) (S.2 y + lazy_len κ S y) s'
      (if lazy_bit κ S y then none else some 0) at h2
  have hl : o.2.2.length = lazy_len κ S y := by rw [ho3]; simp
  refine ⟨s', ?_, ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩⟩
  · rw [h1, ho2]
    unfold targets
    rw [lazy_targets, ho3, List.flatMap_map]
  · rw [ho2, hl]
    by_cases h : z = y
    · subst h
      simpa using h2
    · simpa [h] using hR.site z
  · have h : z ≠ y := by
      rintro rfl
      simp at hz
    simp only [Function.update_of_ne h] at hz ⊢
    exact hR.fresh z hz
  · by_cases h : z = y
    · subst h
      simp
    · simp only [Function.update_of_ne h] at hz ⊢
      exact hR.seen z hz

/-- The invariants are kept by every move, whatever the draws are. -/
private lemma lazy_inv_step (g : ℕ → Drw d) (H : ℕ) (Q : Exp d n × List (Rec d n))
    (hI : lazy_Inv Q) : lazy_Inv (dstep g H Q) := by
  classical
  obtain ⟨P, l⟩ := Q
  obtain ⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩ := P
  have hrec := hI.recs
  have hused := hI.used
  dsimp only at hrec hused
  cases queue with
  | nil =>
    cases forest with
    | true =>
      refine ⟨hI.used, fun _ q hq => ?_, fun h => (Bool.false_ne_true h).elim, hI.recs⟩
      change q ∈ dfr.map (fun y => (y, ((0, []) : Vtx))) at hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      obtain h | ⟨w, h⟩ := hI.deff rfl z hz
      · exact h
      · simp at h
    | false =>
      by_cases hb : bdry = []
      · subst hb
        exact hI
      · have h1 : dstep g H
              ((⟨conf, cnt, false, [], dfr, bdry, acc, defer, trees⟩ : Exp d n), l)
            = ((⟨conf, cnt, true, bdry.dedup.mapIdx fun i y => (y, (trees + i, [])),
                bdry.diff bdry.dedup, [], acc, defer, trees + bdry.dedup.length⟩
                    : Exp d n), l) := by
          simp [dstep, hb]
        rw [h1]
        refine ⟨hI.used, fun h => (Bool.false_ne_true h.symm).elim, fun _ z hz => Or.inr ?_,
          hI.recs⟩
        have hz' : z ∈ bdry.dedup := List.mem_dedup.2 (List.diff_subset _ _ hz)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz'
        exact ⟨(trees + i, []), List.mem_mapIdx.2 ⟨i, hi, rfl⟩⟩
  | cons q rest =>
    obtain ⟨y, w⟩ := q
    set P : Exp d n := ⟨conf, cnt, forest, (y, w) :: rest, dfr, bdry, acc, defer, trees⟩ with hP
    set o := dout g P y with ho
    cases hfo : forest with
    | true =>
      by_cases ha : P.accepts H y w
      · have hd : dstep g H (P, l)
            = ({ P with
                conf := Function.update conf y (if o.2.1 then none else some 0)
                cnt := Function.update cnt y (cnt y + 1)
                queue := rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
                acc := acc ++ [(y, w)] }, l ++ [(y, w, o)]) := by
          rw [hP, hfo] at ha
          simp only [ho, hP, hfo, dstep, ite_true, ite_eq_left ha]
        rw [hd]
        refine ⟨fun z => ?_, fun h => (Bool.false_ne_true (h.symm.trans hfo)).elim,
          fun _ z hz => ?_, ?_⟩
        · change (∃ w', (z, w') ∈ acc ++ [(y, w)]) ↔ Function.update cnt y (cnt y + 1) z ≠ 0
          by_cases h : z = y
          · subst h
            simp
          · have := hused z
            change (∃ w', (z, w') ∈ acc) ↔ cnt z ≠ 0 at this
            simpa [h] using this
        · change (∃ w', (z, w') ∈ acc ++ [(y, w)])
            ∨ ∃ w', (z, w') ∈ rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
          rcases hI.deff hfo z hz with ⟨w', h⟩ | ⟨w', h⟩
          · exact Or.inl ⟨w', List.mem_append_left _ h⟩
          · rcases List.mem_cons.1 h with h | h
            · rw [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact Or.inl ⟨w', by simp⟩
            · exact Or.inr ⟨w', List.mem_append_left _ h⟩
        · change acc ++ [(y, w)] = (l ++ [(y, w, o)]).map fun q => (q.1, q.2.1)
          rw [List.map_append, hrec]
          rfl
      · have hd : dstep g H (P, l)
            = ({ P with queue := rest, dfr := dfr ++ [y], defer := defer + 1 }, l) := by
          rw [hP, hfo] at ha
          simp only [hP, hfo, dstep, ite_true, ite_eq_right ha]
        rw [hd]
        refine ⟨hused, fun h => (Bool.false_ne_true (h.symm.trans hfo)).elim,
          fun _ z hz => ?_, hrec⟩
        change P.used z ∨ ∃ w', (z, w') ∈ rest
        have hy : P.used y := by
          by_contra h
          exact ha fun w' hw' => (h ⟨w', hw'⟩).elim
        rcases List.mem_append.1 hz with hz | hz
        · rcases hI.deff hfo z hz with h | ⟨w', h⟩
          · exact Or.inl h
          · rcases List.mem_cons.1 h with h | h
            · rw [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact Or.inl hy
            · exact Or.inr ⟨w', h⟩
        · rw [List.mem_singleton.1 hz]
          exact Or.inl hy
    | false =>
      have hd : dstep g H (P, l)
          = ({ P with
              conf := Function.update conf y (if o.2.1 then none else some 0)
              cnt := Function.update cnt y (cnt y + 1)
              queue := rest ++ ((targets y o).filter fun z => decide (P.used z)).map
                fun z => (z, w)
              bdry := bdry ++ (targets y o).filter fun z => !decide (P.used z) }, l) := by
        simp only [ho, hP, hfo, dstep, Bool.false_eq_true, ite_false]
      have hy : cnt y ≠ 0 := (hused y).1 (hI.defq hfo (y, w) List.mem_cons_self)
      rw [hd]
      refine ⟨fun z => ?_, fun _ q hq => ?_,
        fun h => (Bool.false_ne_true (hfo.symm.trans h)).elim, hrec⟩
      · change P.used z ↔ Function.update cnt y (cnt y + 1) z ≠ 0
        by_cases h : z = y
        · subst h
          simp only [Function.update_self, ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
            iff_true]
          exact (hused z).2 hy
        · simpa [h] using hused z
      · change P.used q.1
        rcases List.mem_append.1 hq with h | h
        · exact hI.defq hfo q (List.mem_cons_of_mem _ h)
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
          exact of_decide_eq_true (List.mem_filter.1 hz).2

/-! ## What a move does to the counters -/

open scoped Classical in
/-- The site which the next move topples. -/
private noncomputable def lazy_head (H : ℕ) (E : Exp d n) : Option (Torus d n) :=
  match E.queue with
  | (y, w) :: _ => if E.forest = true → E.accepts H y w then some y else none
  | [] => none

private lemma lazy_head_some (H : ℕ) (E : Exp d n) (y : Torus d n)
    (h : lazy_head H E = some y) :
    ∃ w rest, E.queue = (y, w) :: rest ∧ (E.forest = true → E.accepts H y w) := by
  classical
  unfold lazy_head at h
  split at h
  · rename_i z w rest hq
    split_ifs at h with hf
    cases h
    exact ⟨w, rest, hq, hf⟩
  · simp at h

/-- A move which topples no site changes neither a state nor a counter, whatever the draws. -/
private lemma lazy_stepC_none (c c' : lazy_S d n → Torus d n → Drw d) (H : ℕ) (S : lazy_S d n)
    (h : lazy_head H S.1.1 = none) :
    lazy_stepC c H S = lazy_stepC c' H S ∧ (lazy_stepC c H S).1.1.cnt = S.1.1.cnt ∧
      (lazy_stepC c H S).1.1.conf = S.1.1.conf ∧ (lazy_stepC c H S).2 = S.2 := by
  classical
  obtain ⟨⟨P, l⟩, M⟩ := S
  obtain ⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩ := P
  cases queue with
  | nil =>
    refine ⟨rfl, ?_⟩
    cases forest with
    | true => exact ⟨rfl, rfl, rfl⟩
    | false =>
      by_cases hb : bdry = []
      · subst hb
        exact ⟨rfl, rfl, rfl⟩
      · simp [lazy_stepC, dstep, hb]
  | cons q rest =>
    obtain ⟨y, w⟩ := q
    cases forest with
    | false => simp [lazy_head] at h
    | true =>
      have ha : ¬ Exp.accepts H (⟨conf, cnt, true, (y, w) :: rest, dfr, bdry, acc, defer,
          trees⟩ : Exp d n) y w := fun ha => by simp [lazy_head, ha] at h
      simp [lazy_stepC, dstep, ha]

/-- A toppling depends on its draw only, and changes `y` only. -/
private lemma lazy_stepC_some (c : lazy_S d n → Torus d n → Drw d) (H : ℕ) (S : lazy_S d n)
    (y : Torus d n) (h : lazy_head H S.1.1 = some y) (o : Out d)
    (ho : o = dout (fun _ => c S y) S.1.1 y) :
    (lazy_stepC c H S).1.1.cnt = Function.update S.1.1.cnt y (S.1.1.cnt y + 1) ∧
      (lazy_stepC c H S).1.1.conf
        = Function.update S.1.1.conf y (if o.2.1 then none else some 0) ∧
      (lazy_stepC c H S).2 = Function.update S.2 y (S.2 y + o.2.2.length) ∧
      ∀ c' : lazy_S d n → Torus d n → Drw d, c' S y = c S y →
        lazy_stepC c' H S = lazy_stepC c H S := by
  classical
  obtain ⟨w, rest, hq, hf⟩ := lazy_head_some H _ _ h
  obtain ⟨⟨P, l⟩, M⟩ := S
  obtain ⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩ := P
  dsimp only at hq hf ho ⊢
  subst hq
  refine ⟨?_, ?_, ?_, fun c' hc' => ?_⟩
  · cases forest with
    | false => simp [lazy_stepC, dstep]
    | true => simp [lazy_stepC, dstep, hf rfl]
  · subst ho
    cases forest with
    | false => simp [lazy_stepC, dstep]
    | true => simp [lazy_stepC, dstep, hf rfl]
  · subst ho
    exact ite_eq_left hf
  · simp only [lazy_stepC, hc']

/-- One move: the exploration on the stacks follows the driven one. -/
private lemma lazy_sim (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ)
    (H : ℕ) (u : Drw d) (c : lazy_S d n → Torus d n → Drw d) (S : lazy_S d n)
    (hc : ∀ y, lazy_head H S.1.1 = some y → c S y = lazy_read e₀ κ u S y)
    (C : Conf (Torus d n)) (K : Torus d n → ℕ) (hR : lazy_Rel κ C K S) (hI : lazy_Inv S.1) :
    ∃ C' K', Exp.step κ H { S.1.1 with conf := C, cnt := K }
        = { (lazy_stepC c H S).1.1 with conf := C', cnt := K' } ∧
      lazy_Rel κ C' K' (lazy_stepC c H S) := by
  classical
  obtain ⟨⟨P, l⟩, M⟩ := S
  obtain ⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩ := P
  have hused := hI.used
  dsimp only at hc hused
  cases queue with
  | nil =>
    cases forest with
    | true => exact ⟨C, K, rfl, ⟨hR.site, hR.fresh, hR.seen⟩⟩
    | false =>
      by_cases hb : bdry = []
      · subst hb
        exact ⟨C, K, rfl, ⟨hR.site, hR.fresh, hR.seen⟩⟩
      · have h1 : lazy_stepC c H ((⟨conf, cnt, false, [], dfr, bdry, acc, defer, trees⟩, l), M)
            = (((⟨conf, cnt, true, bdry.dedup.mapIdx fun i y => (y, (trees + i, [])),
                bdry.diff bdry.dedup, [], acc, defer, trees + bdry.dedup.length⟩ : Exp d n), l),
              M) := by
          simp [lazy_stepC, dstep, hb]
        have h2 : Exp.step κ H (⟨C, K, false, [], dfr, bdry, acc, defer, trees⟩ : Exp d n)
            = ⟨C, K, true, bdry.dedup.mapIdx fun i y => (y, (trees + i, [])),
                bdry.diff bdry.dedup, [], acc, defer, trees + bdry.dedup.length⟩ := by
          simp [Exp.step, hb]
        rw [h1]
        exact ⟨C, K, h2, ⟨hR.site, hR.fresh, hR.seen⟩⟩
  | cons q rest =>
    obtain ⟨y, w⟩ := q
    set P : Exp d n := ⟨conf, cnt, forest, (y, w) :: rest, dfr, bdry, acc, defer, trees⟩ with hP
    set D := c ((P, l), M) y with hD
    set o := dout (fun _ => D) P y with ho
    have hstep : lazy_stepC c H ((P, l), M)
        = (dstep (fun _ => D) H (P, l),
            if forest = true → P.accepts H y w then
              Function.update M y (M y + o.2.2.length) else M) := rfl
    by_cases hf : forest = true → P.accepts H y w
    · have hDr : D = lazy_read e₀ κ u ((P, l), M) y :=
        hc y (by simp only [hP, lazy_head]; exact ite_eq_left hf)
      obtain ⟨s', ht, hR'⟩ := lazy_toppling e₀ κ hJ u ((P, l), M) y C K hR (hused y) o
        (by rw [ho, hDr])
      rw [ite_eq_left hf] at hstep
      cases hfo : forest with
      | true =>
        have ha : P.accepts H y w := hf hfo
        have hd : dstep (fun _ => D) H (P, l)
            = ({ P with
                conf := Function.update conf y (if o.2.1 then none else some 0)
                cnt := Function.update cnt y (cnt y + 1)
                queue := rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
                acc := acc ++ [(y, w)] }, l ++ [(y, w, o)]) := by
          rw [hP, hfo] at ha
          simp only [ho, hP, hfo, dstep, ite_true, ite_eq_left ha]
        have he : Exp.step κ H { P with conf := C, cnt := K }
            = { P with
                conf := Function.update C y (if o.2.1 then none else some 0)
                cnt := Function.update K y s'
                queue := rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
                acc := acc ++ [(y, w)] } := by
          have ha' : Exp.accepts H (⟨C, K, true, (y, w) :: rest, dfr, bdry, acc, defer,
              trees⟩ : Exp d n) y w := by
            rw [hP, hfo] at ha
            exact ha
          simp only [hP, hfo, Exp.step, ite_true, ite_eq_left ha', ht]
        rw [hstep, hd]
        exact ⟨_, _, he, ⟨hR'.site, hR'.fresh, hR'.seen⟩⟩
      | false =>
        have hd : dstep (fun _ => D) H (P, l)
            = ({ P with
                conf := Function.update conf y (if o.2.1 then none else some 0)
                cnt := Function.update cnt y (cnt y + 1)
                queue := rest ++ ((targets y o).filter fun z => decide (P.used z)).map
                  fun z => (z, w)
                bdry := bdry ++ (targets y o).filter fun z => !decide (P.used z) }, l) := by
          simp only [ho, hP, hfo, dstep, Bool.false_eq_true, ite_false]
        have he : Exp.step κ H { P with conf := C, cnt := K }
            = { P with
                conf := Function.update C y (if o.2.1 then none else some 0)
                cnt := Function.update K y s'
                queue := rest ++ ((targets y o).filter fun z => decide (P.used z)).map
                  fun z => (z, w)
                bdry := bdry ++ (targets y o).filter fun z => !decide (P.used z) } := by
          simp only [hP, hfo, Exp.step, Bool.false_eq_true, ite_false, ht]
          rfl
        rw [hstep, hd]
        exact ⟨_, _, he, ⟨hR'.site, hR'.fresh, hR'.seen⟩⟩
    · have hfo : forest = true := by
        by_contra h
        exact hf fun h' => (h h').elim
      have ha : ¬ P.accepts H y w := fun h => hf fun _ => h
      rw [ite_eq_right hf] at hstep
      have hd : dstep (fun _ => D) H (P, l)
          = ({ P with queue := rest, dfr := dfr ++ [y], defer := defer + 1 }, l) := by
        rw [hP, hfo] at ha
        simp only [hP, hfo, dstep, ite_true, ite_eq_right ha]
      have he : Exp.step κ H { P with conf := C, cnt := K }
          = { P with conf := C, cnt := K, queue := rest, dfr := dfr ++ [y],
                     defer := defer + 1 } := by
        have ha' : ¬ Exp.accepts H (⟨C, K, true, (y, w) :: rest, dfr, bdry, acc, defer,
            trees⟩ : Exp d n) y w := by
          rw [hP, hfo] at ha
          exact ha
        simp only [hP, hfo, Exp.step, ite_true, ite_eq_right ha']
      rw [hstep, hd]
      exact ⟨C, K, he, ⟨hR.site, hR.fresh, hR.seen⟩⟩

/-! ## Runs -/

/-- The run with the draws of the topplings given by `c`. -/
private noncomputable def lazy_run (c : lazy_S d n → Torus d n → Drw d) (H : ℕ)
    (α : Torus d n →₀ ℕ) (m : ℕ) : lazy_S d n :=
  (lazy_stepC c H)^[m] (dstart α, fun _ => 0)

private lemma lazy_run_succ (c : lazy_S d n → Torus d n → Drw d) (H : ℕ) (α : Torus d n →₀ ℕ)
    (m : ℕ) : lazy_run c H α (m + 1) = lazy_stepC c H (lazy_run c H α m) :=
  Function.iterate_succ_apply' _ _ _

private lemma lazy_stepC_fst (c : lazy_S d n → Torus d n → Drw d) (H : ℕ) (S : lazy_S d n) :
    ∃ y : Torus d n, (lazy_stepC c H S).1 = dstep (fun _ => c S y) H S.1 := by
  obtain ⟨⟨P, l⟩, M⟩ := S
  obtain ⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩ := P
  cases queue with
  | nil => exact ⟨0, rfl⟩
  | cons q rest => exact ⟨q.1, rfl⟩

private lemma lazy_run_inv (c : lazy_S d n → Torus d n → Drw d) (H : ℕ) (α : Torus d n →₀ ℕ)
    (m : ℕ) : lazy_Inv (lazy_run c H α m).1 := by
  induction m with
  | zero =>
    refine ⟨fun y => ⟨fun ⟨_, h⟩ => absurd h List.not_mem_nil, fun h => (h rfl).elim⟩,
      fun _ q hq => absurd hq List.not_mem_nil, fun h => (Bool.false_ne_true h).elim, rfl⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := lazy_stepC_fst c H (lazy_run c H α m)
    rw [lazy_run_succ, hy]
    exact lazy_inv_step _ H _ ih

private lemma lazy_sum_update (f : Torus d n → ℕ) (y : Torus d n) :
    ∑ x, Function.update f y (f y + 1) x = ∑ x, f x + 1 := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ y), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ y)]
  omega

private lemma lazy_total_none (c : lazy_S d n → Torus d n → Drw d) (H : ℕ) (S : lazy_S d n)
    (h : lazy_head H S.1.1 = none) : lazy_total (lazy_stepC c H S) = lazy_total S := by
  unfold lazy_total
  rw [(lazy_stepC_none c c H S h).2.1]

private lemma lazy_total_some (c : lazy_S d n → Torus d n → Drw d) (H : ℕ) (S : lazy_S d n)
    (y : Torus d n) (h : lazy_head H S.1.1 = some y) :
    lazy_total (lazy_stepC c H S) = lazy_total S + 1 := by
  unfold lazy_total
  rw [(lazy_stepC_some c H S y h _ rfl).1, lazy_sum_update]

private lemma lazy_total_mono (c : lazy_S d n → Torus d n → Drw d) (H : ℕ)
    (α : Torus d n →₀ ℕ) : Monotone fun m => lazy_total (lazy_run c H α m) := by
  refine monotone_nat_of_le_succ fun m => ?_
  show lazy_total (lazy_run c H α m) ≤ lazy_total (lazy_run c H α (m + 1))
  rw [lazy_run_succ]
  cases h : lazy_head H (lazy_run c H α m).1.1 with
  | none => rw [lazy_total_none c H _ h]
  | some y => rw [lazy_total_some c H _ y h]; omega

/-- A later toppling has a larger index. -/
private lemma lazy_total_lt (c : lazy_S d n → Torus d n → Drw d) (H : ℕ)
    (α : Torus d n →₀ ℕ) (m m' : ℕ) (y : Torus d n)
    (h : lazy_head H (lazy_run c H α m).1.1 = some y) (hm : m < m') :
    lazy_total (lazy_run c H α m) < lazy_total (lazy_run c H α m') := by
  have h1 : lazy_total (lazy_run c H α (m + 1)) = lazy_total (lazy_run c H α m) + 1 := by
    rw [lazy_run_succ, lazy_total_some c H _ y h]
  have h2 := lazy_total_mono c H α (show m + 1 ≤ m' by omega)
  dsimp only at h2
  omega

/-- The move `q.1` topples `q.2` and reads the draw `k`. -/
private def lazy_At (H : ℕ) (r : ℕ → lazy_S d n) (k : ℕ) (q : ℕ × Torus d n) : Prop :=
  lazy_head H (r q.1).1.1 = some q.2 ∧ lazy_total (r q.1) = k

private lemma lazy_At_unique (c : lazy_S d n → Torus d n → Drw d) (H : ℕ)
    (α : Torus d n →₀ ℕ) (k : ℕ) (q q' : ℕ × Torus d n)
    (h : lazy_At H (lazy_run c H α) k q) (h' : lazy_At H (lazy_run c H α) k q') : q = q' := by
  have hm : q.1 = q'.1 := by
    rcases lt_trichotomy q.1 q'.1 with hlt | he | hlt
    · have := lazy_total_lt c H α _ _ _ h.1 hlt
      rw [h.2, h'.2] at this
      exact (lt_irrefl _ this).elim
    · exact he
    · have := lazy_total_lt c H α _ _ _ h'.1 hlt
      rw [h.2, h'.2] at this
      exact (lt_irrefl _ this).elim
  refine Prod.ext hm (Option.some.inj ?_)
  rw [← h.1, ← h'.1, hm]

/-- Two choices of draws which agree at the topplings below `N` give the same run so far. -/
private lemma lazy_agree (c₁ c₂ : lazy_S d n → Torus d n → Drw d) (H : ℕ)
    (α : Torus d n →₀ ℕ) (N : ℕ)
    (h : ∀ m y, lazy_head H (lazy_run c₁ H α m).1.1 = some y →
      lazy_total (lazy_run c₁ H α m) < N → lazy_run c₂ H α m = lazy_run c₁ H α m →
      c₂ (lazy_run c₁ H α m) y = c₁ (lazy_run c₁ H α m) y) :
    ∀ m, lazy_total (lazy_run c₁ H α m) ≤ N → lazy_run c₂ H α m = lazy_run c₁ H α m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hle := lazy_total_mono c₁ H α (Nat.le_succ m)
    dsimp only at hle
    have he := ih (hle.trans hm)
    rw [lazy_run_succ, lazy_run_succ, he]
    cases hh : lazy_head H (lazy_run c₁ H α m).1.1 with
    | none => exact (lazy_stepC_none c₂ c₁ H _ hh).1
    | some y =>
      rw [lazy_run_succ, lazy_total_some c₁ H _ y hh] at hm
      exact (lazy_stepC_some c₁ H _ y hh _ rfl).2.2.2 c₂ (h m y hh (by omega) he)

/-- The draws with the index of the topplings. -/
private noncomputable abbrev lazy_cg (g : ℕ → Drw d) : lazy_S d n → Torus d n → Drw d :=
  fun S _ => g (lazy_total S)

private noncomputable abbrev lazy_cr (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d)
    (ω : ℕ → Drw d) : lazy_S d n → Torus d n → Drw d :=
  fun S y => lazy_read e₀ κ (ω (lazy_total S)) S y

private lemma lazy_cg_run (g : ℕ → Drw d) (H : ℕ) (α : Torus d n →₀ ℕ) (m : ℕ) :
    (lazy_run (lazy_cg g) H α m).1 = (dstep g H)^[m] (dstart α) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lazy_run_succ, Function.iterate_succ_apply', ← ih]
    generalize lazy_run (lazy_cg g) H α m = S
    obtain ⟨⟨P, l⟩, M⟩ := S
    obtain ⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩ := P
    cases queue <;> rfl

/-- The draws read along the run `r`, completed by `ω`. -/
private noncomputable def lazy_pick (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (H : ℕ)
    (r : ℕ → lazy_S d n) (ω : ℕ → Drw d) (k : ℕ) : Drw d :=
  open scoped Classical in
  if h : ∃ q, lazy_At H r k q then lazy_read e₀ κ (ω k) (r h.choose.1) h.choose.2 else ω k

private lemma lazy_pick_at (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (H : ℕ)
    (c : lazy_S d n → Torus d n → Drw d) (α : Torus d n →₀ ℕ) (ω : ℕ → Drw d) (k : ℕ)
    (q : ℕ × Torus d n) (hq : lazy_At H (lazy_run c H α) k q) :
    lazy_pick e₀ κ H (lazy_run c H α) ω k
      = lazy_read e₀ κ (ω k) (lazy_run c H α q.1) q.2 := by
  have h : ∃ q, lazy_At H (lazy_run c H α) k q := ⟨q, hq⟩
  unfold lazy_pick
  rw [dite_eq_left h, lazy_At_unique c H α k _ _ h.choose_spec hq]

private lemma lazy_pick_not (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (H : ℕ)
    (r : ℕ → lazy_S d n) (ω : ℕ → Drw d) (k : ℕ) (h : ¬ ∃ q, lazy_At H r k q) :
    lazy_pick e₀ κ H r ω k = ω k := by
  unfold lazy_pick
  exact dite_eq_right h

/-- The draws of the run on the stacks. -/
private noncomputable def lazy_G (e₀ : Fin d × Bool) (H : ℕ) (α : Torus d n →₀ ℕ)
    (κ : KEnvV (Torus d n) d) (ω : ℕ → Drw d) : ℕ → Drw d :=
  lazy_pick e₀ κ H (lazy_run (lazy_cr e₀ κ ω) H α) ω

/-- The driven exploration on these draws is the run on the stacks. -/
private lemma lazy_G_run (e₀ : Fin d × Bool) (H : ℕ) (α : Torus d n →₀ ℕ)
    (κ : KEnvV (Torus d n) d) (ω : ℕ → Drw d) (m : ℕ) :
    (dstep (lazy_G e₀ H α κ ω) H)^[m] (dstart α) = (lazy_run (lazy_cr e₀ κ ω) H α m).1 := by
  rw [← lazy_cg_run]
  refine congrArg Prod.fst (lazy_agree (lazy_cr e₀ κ ω) (lazy_cg _) H α _ ?_ m le_rfl)
  intro m' y hh _ _
  exact lazy_pick_at e₀ κ H _ α ω _ (m', y) ⟨hh, rfl⟩

/-- The first `N` draws are `v` if and only if they are read as `v` along the run of `v`, which
does not depend on the stacks. -/
private lemma lazy_G_iff (e₀ : Fin d × Bool) (H : ℕ) (α : Torus d n →₀ ℕ)
    (κ : KEnvV (Torus d n) d) (ω v : ℕ → Drw d) (N : ℕ) :
    (∀ k < N, lazy_G e₀ H α κ ω k = v k) ↔
      ∀ k < N, lazy_pick e₀ κ H (lazy_run (lazy_cg v) H α) ω k = v k := by
  constructor
  · intro h k hk
    have hVR : ∀ m, lazy_total (lazy_run (lazy_cg v) H α m) ≤ N →
        lazy_run (lazy_cr e₀ κ ω) H α m = lazy_run (lazy_cg v) H α m := by
      refine lazy_agree _ _ H α N fun m y hh hlt he => ?_
      have h1 := h _ hlt
      unfold lazy_G at h1
      rw [lazy_pick_at e₀ κ H _ α ω _ (m, y) ⟨by rw [he]; exact hh, by rw [he]⟩, he] at h1
      exact h1
    have hRV : ∀ m, lazy_total (lazy_run (lazy_cr e₀ κ ω) H α m) ≤ N →
        lazy_run (lazy_cg v) H α m = lazy_run (lazy_cr e₀ κ ω) H α m := by
      refine lazy_agree _ _ H α N fun m y hh hlt _ => ?_
      exact (h _ hlt).symm.trans (lazy_pick_at e₀ κ H _ α ω _ (m, y) ⟨hh, rfl⟩)
    by_cases hV : ∃ q, lazy_At H (lazy_run (lazy_cg v) H α) k q
    · obtain ⟨⟨m, y⟩, hq⟩ := hV
      have he := hVR m (hq.2.le.trans hk.le)
      rw [lazy_pick_at e₀ κ H _ α ω k (m, y) hq]
      have h1 := h k hk
      unfold lazy_G at h1
      rwa [lazy_pick_at e₀ κ H _ α ω k (m, y) (by
        unfold lazy_At at hq ⊢
        rw [he]
        exact hq), he] at h1
    · rw [lazy_pick_not _ _ _ _ _ _ hV, ← h k hk]
      refine (lazy_pick_not _ _ _ _ _ _ fun ⟨q, hq⟩ => hV ⟨q, ?_⟩).symm
      have he := hRV q.1 (hq.2.le.trans hk.le)
      unfold lazy_At at hq ⊢
      rw [he]
      exact hq
  · intro h k hk
    have hVR : ∀ m, lazy_total (lazy_run (lazy_cg v) H α m) ≤ N →
        lazy_run (lazy_cr e₀ κ ω) H α m = lazy_run (lazy_cg v) H α m := by
      refine lazy_agree _ _ H α N fun m y hh hlt _ => ?_
      exact (lazy_pick_at e₀ κ H _ α ω _ (m, y) ⟨hh, rfl⟩).symm.trans (h _ hlt)
    have hRV : ∀ m, lazy_total (lazy_run (lazy_cr e₀ κ ω) H α m) ≤ N →
        lazy_run (lazy_cg v) H α m = lazy_run (lazy_cr e₀ κ ω) H α m := by
      refine lazy_agree _ _ H α N fun m y hh hlt he => ?_
      have h1 := h _ hlt
      rw [lazy_pick_at e₀ κ H _ α ω _ (m, y) ⟨by rw [he]; exact hh, by rw [he]⟩, he] at h1
      exact h1.symm
    unfold lazy_G
    by_cases hR : ∃ q, lazy_At H (lazy_run (lazy_cr e₀ κ ω) H α) k q
    · obtain ⟨⟨m, y⟩, hq⟩ := hR
      have he := hRV m (hq.2.le.trans hk.le)
      rw [lazy_pick_at e₀ κ H _ α ω k (m, y) hq]
      have h1 := h k hk
      rwa [lazy_pick_at e₀ κ H _ α ω k (m, y) (by
        unfold lazy_At at hq ⊢
        rw [he]
        exact hq), he] at h1
    · rw [lazy_pick_not _ _ _ _ _ _ hR, ← h k hk]
      refine (lazy_pick_not _ _ _ _ _ _ fun ⟨q, hq⟩ => hR ⟨q, ?_⟩).symm
      have he := hVR q.1 (hq.2.le.trans hk.le)
      unfold lazy_At at hq ⊢
      rw [he]
      exact hq

/-! ## The law of the stacks on the torus -/

/-- The law of one direction. -/
private noncomputable abbrev lazy_unif (d : ℕ) : Measure (Fin d × Bool) :=
  ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e

/-- The law of the gap bit of one jump, and of its direction and coin. -/
private noncomputable abbrev lazy_cell (d : ℕ) (lam p : ℝ) :
    Measure (Bool × ((Fin d × Bool) × Bool)) :=
  (coin (sOf lam)).prod ((lazy_unif d).prod (coin01 p))

private lemma lazy_nbr_inj : Function.Injective (nbr (0 : Site d)) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij
    cases s <;> cases t <;> simp [nbr] at h1 ⊢
  · cases s <;> simp [nbr, Function.update_of_ne hij] at h1

private noncomputable def lazy_dec (e₀ : Fin d × Bool) (x : Site d) : Fin d × Bool :=
  open scoped Classical in
  if h : ∃ e, nbr (0 : Site d) e = x then h.choose else e₀

private lemma lazy_dec_nbr (e₀ e : Fin d × Bool) : lazy_dec e₀ (nbr (0 : Site d) e) = e := by
  have h : ∃ e', nbr (0 : Site d) e' = nbr 0 e := ⟨e, rfl⟩
  unfold lazy_dec
  rw [dite_eq_left h]
  exact lazy_nbr_inj h.choose_spec

private lemma lazy_dec_dir (e₀ : Fin d × Bool) (I : ℕ → Instr d) (m : ℕ) :
    lazy_dec e₀ (jumpDir I m) = (I (jumpAt I m)).getD e₀ := by
  unfold jumpDir
  cases I (jumpAt I m) with
  | some e => exact lazy_dec_nbr e₀ e
  | none =>
    have h : ¬ ∃ e, nbr (0 : Site d) e = 0 := by
      rintro ⟨⟨i, s⟩, h⟩
      have h1 := congrFun h i
      cases s <;> simp [nbr] at h1
    exact dite_eq_right h

private lemma lazy_tau (hd : 0 < d) {lam p : ℝ} (hlam : 0 < lam) (e₀ : Fin d × Bool) :
    (Gap.tau d lam p).map (Prod.map id (Prod.map (lazy_dec e₀) id)) = lazy_cell d lam p := by
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have hm : Measurable (lazy_dec (d := d) e₀) := measurable_of_countable _
  have hstep : (stepLaw d).map (lazy_dec e₀) = lazy_unif d := by
    ext S hS
    rw [Measure.map_apply hm hS, stepLaw, ite_eq_left hd]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Measure.dirac_apply' _ (hS.preimage hm), Measure.dirac_apply' _ hS]
    have h1 : nbr 0 e ∈ lazy_dec e₀ ⁻¹' S ↔ e ∈ S := by rw [Set.mem_preimage, lazy_dec_nbr]
    by_cases h : e ∈ S
    · rw [Set.indicator_of_mem (h1.2 h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (mt h1.1 h), Set.indicator_of_notMem h]
  have : IsProbabilityMeasure (stepLaw d) := by
    have : IsProbabilityMeasure (lazy_unif d) := PointBound.unif_prob hd
    constructor
    have h1 : (stepLaw d).map (lazy_dec e₀) Set.univ = 1 := by rw [hstep, measure_univ]
    rwa [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ] at h1
  unfold Gap.tau lazy_cell
  rw [← TreeLaw.coin_eq_coin01 (TreeLaw.sOf_mem_Icc hlam), ← Measure.map_prod_map _ _ measurable_id
    (hm.prodMap measurable_id), Measure.map_id, ← Measure.map_prod_map _ _ hm measurable_id,
    hstep, Measure.map_id]

/-- The gap bit and the jump of every index at every site. -/
private noncomputable def lazy_F (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) :
    (Torus d n → Bool) × (Torus d n → ℕ → Bool × ((Fin d × Bool) × Bool)) :=
  (κ.1.1, fun y m => (gapBit (κ.1.2 y) m, lazy_jd e₀ κ y m))

private lemma lazy_F_law (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (e₀ : Fin d × Bool) :
    Measurable (lazy_F (n := n) e₀) ∧
    (lawT d n lam r p).map (lazy_F e₀)
      = (Measure.infinitePi fun _ : Torus d n => coin r).prod
        (Measure.infinitePi fun _ : Torus d n =>
          Measure.infinitePi fun _ : ℕ => lazy_cell d lam p) := by
  have := Gap.prob_instr (d := d) hd hlam
  have := Gap.prob_rho (p := p) hd hlam
  have := TreeLaw.isProbabilityMeasure_coin hr
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have : IsProbabilityMeasure (lazy_unif d) := PointBound.unif_prob hd
  have hm : Measurable (lazy_dec (d := d) e₀) := measurable_of_countable _
  have hzm : Measurable fun (w : (ℕ → Instr d) × (ℕ → Bool)) (i : ℕ) => (w.1 i, w.2 i) := by
    fun_prop
  have hψ : Measurable (Prod.map id (Prod.map (lazy_dec e₀) id) :
      Bool × Site d × Bool → Bool × (Fin d × Bool) × Bool) :=
    measurable_id.prodMap (hm.prodMap measurable_id)
  set f : (ℕ → Instr d) × (ℕ → Bool) → ℕ → Bool × (Fin d × Bool) × Bool := fun w m =>
    Prod.map id (Prod.map (lazy_dec e₀) id) (Gap.out (fun i => (w.1 i, w.2 i)) m) with hf
  have hfm : Measurable f := measurable_pi_iff.2 fun m =>
    hψ.comp ((measurable_pi_apply m).comp (Gap.measurable_out.comp hzm))
  have hsite : ((Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
      (Measure.infinitePi fun _ : ℕ => coin01 p)).map f
      = Measure.infinitePi fun _ : ℕ => lazy_cell d lam p := by
    have h1 : f = (fun z m => Prod.map id (Prod.map (lazy_dec e₀) id) (z m))
        ∘ (fun z m => Gap.out z m) ∘ fun w i => (w.1 i, w.2 i) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (Gap.measurable_out.comp hzm),
      ← Measure.map_map Gap.measurable_out hzm,
      Gap.zip_infinitePi (fun _ : ℕ => instrLaw d lam) (fun _ : ℕ => coin01 p)]
    have h2 := Gap.site_law (d := d) (p := p) hd hlam
    unfold Gap.stream Gap.rho at h2
    rw [h2]
    have : IsProbabilityMeasure (Gap.tau d lam p) := by
      constructor
      have h3 : (Gap.tau d lam p).map (Prod.map id (Prod.map (lazy_dec e₀) id)) Set.univ = 1 := by
        rw [lazy_tau hd hlam, measure_univ]
      rwa [Measure.map_apply hψ MeasurableSet.univ, Set.preimage_univ] at h3
    rw [Measure.infinitePi_map_pi _ (fun _ => hψ)]
    simp only [lazy_tau hd hlam]
  set G : (Torus d n → ℕ → Instr d) × (Torus d n → ℕ → Bool)
      → Torus d n → ℕ → Bool × (Fin d × Bool) × Bool := fun z y => f (z.1 y, z.2 y) with hG
  have hz : Measurable fun (z : (Torus d n → ℕ → Instr d) × (Torus d n → ℕ → Bool))
      (y : Torus d n) => (z.1 y, z.2 y) := by fun_prop
  have hF : Measurable fun (w : Torus d n → (ℕ → Instr d) × (ℕ → Bool)) y => f (w y) :=
    measurable_pi_iff.2 fun y => hfm.comp (measurable_pi_apply y)
  have hGm : Measurable G := hF.comp hz
  have hGlaw : ((Measure.infinitePi fun _ : Torus d n =>
        Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
      (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p)).map G
      = Measure.infinitePi fun _ : Torus d n =>
          Measure.infinitePi fun _ : ℕ => lazy_cell d lam p := by
    have h1 : G = (fun w y => f (w y)) ∘ fun z y => (z.1 y, z.2 y) := rfl
    rw [h1, ← Measure.map_map hF hz,
      Gap.zip_infinitePi
        (fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
        (fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p),
      Measure.infinitePi_map_pi _ (fun _ => hfm)]
    simp only [hsite]
  have hFG : lazy_F (n := n) e₀ = Prod.map id G ∘ MeasurableEquiv.prodAssoc := by
    funext κ
    refine Prod.ext rfl ?_
    funext y m
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (lazy_dec_dir e₀ (κ.1.2 y) m).symm
  refine ⟨?_, ?_⟩
  · rw [hFG]
    exact (measurable_id.prodMap hGm).comp MeasurableEquiv.prodAssoc.measurable
  · rw [hFG, ← Measure.map_map (measurable_id.prodMap hGm) MeasurableEquiv.prodAssoc.measurable]
    unfold lawT lawKV
    rw [(measurePreserving_prodAssoc _ _ _).map_eq,
      ← Measure.map_prod_map _ _ measurable_id hGm, Measure.map_id, hGlaw]

/-! ## The counters along the run of a given sequence of draws -/

private noncomputable def lazy_vold (v : ℕ → Drw d) (S : lazy_S d n) (y : Torus d n) : Bool :=
  if S.1.1.cnt y = 0 then (v (lazy_total S)).1 else decide (S.1.1.conf y = none)

private noncomputable def lazy_vlen (v : ℕ → Drw d) (S : lazy_S d n) (y : Torus d n) : ℕ :=
  1 + (lazy_vold v S y).toNat - (v (lazy_total S)).2.1.toNat

/-- The index of the gap bit which a toppling reads. -/
private noncomputable def lazy_vbit (v : ℕ → Drw d) (S : lazy_S d n) (y : Torus d n) : ℕ :=
  S.2 y + (lazy_vold v S y).toNat

/-- A lower bound for the gap bit which the next toppling of `y` reads. -/
private def lazy_low (S : lazy_S d n) (y : Torus d n) : ℕ :=
  if S.1.1.cnt y = 0 then 0 else S.2 y + (decide (S.1.1.conf y = none)).toNat

private lemma lazy_vtop (v : ℕ → Drw d) (H : ℕ) (α : Torus d n →₀ ℕ) (m : ℕ) (y : Torus d n)
    (h : lazy_head H (lazy_run (lazy_cg v) H α m).1.1 = some y) :
    let S := lazy_run (lazy_cg v) H α m
    let T := lazy_run (lazy_cg v) H α (m + 1)
    T.1.1.cnt y ≠ 0 ∧ lazy_low T y = lazy_vbit v S y + 1 ∧
      T.2 y = S.2 y + lazy_vlen v S y ∧
      ∀ z, z ≠ y → T.1.1.cnt z = S.1.1.cnt z ∧ T.1.1.conf z = S.1.1.conf z ∧ T.2 z = S.2 z := by
  classical
  intro S T
  have hu := (lazy_run_inv (lazy_cg v) H α m).used y
  have hT : T = lazy_stepC (lazy_cg v) H S := lazy_run_succ _ _ _ _
  have ho1 : (dout (fun _ => v (lazy_total S)) S.1.1 y).1 = lazy_vold v S y := by
    unfold dout lazy_vold
    by_cases h : S.1.1.cnt y = 0
    · have hn : ¬ S.1.1.used y := fun h' => hu.1 h' h
      simp [h, hn, lazy_total]
    · have hn : S.1.1.used y := hu.2 h
      simp [h, hn]
  have ho2 : (dout (fun _ => v (lazy_total S)) S.1.1 y).2.1 = (v (lazy_total S)).2.1 := rfl
  have ho3 : (dout (fun _ => v (lazy_total S)) S.1.1 y).2.2.length = lazy_vlen v S y := by
    have h1 : (dout (fun _ => v (lazy_total S)) S.1.1 y).2.2
        = ((List.finRange 2).take (1 + (dout (fun _ => v (lazy_total S)) S.1.1 y).1.toNat
            - (dout (fun _ => v (lazy_total S)) S.1.1 y).2.1.toNat)).map
          (v (lazy_total S)).2.2 := rfl
    rw [h1, ho1, ho2, List.length_map, List.length_take, List.length_finRange]
    unfold lazy_vlen
    have := Bool.toNat_le (lazy_vold v S y)
    omega
  obtain ⟨h1, h2, h3, -⟩ := lazy_stepC_some (lazy_cg v) H S y h _ rfl
  rw [← hT, ho2] at h2
  rw [← hT, ho3] at h3
  rw [← hT] at h1
  have hc : T.1.1.cnt y ≠ 0 := by
    rw [h1, Function.update_self]
    omega
  refine ⟨hc, ?_, by rw [h3, Function.update_self], fun z hz => ?_⟩
  · unfold lazy_low lazy_vbit
    rw [ite_eq_right hc, h2, h3, Function.update_self, Function.update_self]
    unfold lazy_vlen
    cases lazy_vold v S y <;> cases (v (lazy_total S)).2.1 <;> simp
  · rw [h1, h2, h3]
    exact ⟨Function.update_of_ne hz _ _, Function.update_of_ne hz _ _,
      Function.update_of_ne hz _ _⟩

private lemma lazy_vafter (v : ℕ → Drw d) (H : ℕ) (α : Torus d n →₀ ℕ) (m m' : ℕ)
    (y : Torus d n) (h : lazy_head H (lazy_run (lazy_cg v) H α m).1.1 = some y) (hm : m < m') :
    let S := lazy_run (lazy_cg v) H α m
    let T := lazy_run (lazy_cg v) H α m'
    T.1.1.cnt y ≠ 0 ∧ lazy_vbit v S y + 1 ≤ lazy_low T y ∧ S.2 y + lazy_vlen v S y ≤ T.2 y := by
  intro S T
  have key : ∀ k, m + 1 ≤ k →
      (lazy_run (lazy_cg v) H α k).1.1.cnt y ≠ 0 ∧
      lazy_vbit v S y + 1 ≤ lazy_low (lazy_run (lazy_cg v) H α k) y ∧
      S.2 y + lazy_vlen v S y ≤ (lazy_run (lazy_cg v) H α k).2 y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨h1, h2, h3, -⟩ := lazy_vtop v H α m y h
      exact ⟨h1, h2.ge, h3.ge⟩
    | succ k _ ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      cases hh : lazy_head H (lazy_run (lazy_cg v) H α k).1.1 with
      | none =>
        obtain ⟨-, h1, h2, h3⟩ := lazy_stepC_none (lazy_cg v) (lazy_cg v) H _ hh
        rw [← lazy_run_succ] at h1 h2 h3
        unfold lazy_low at i2 ⊢
        rw [h1, h2, h3]
        exact ⟨i1, i2, i3⟩
      | some z =>
        obtain ⟨h1, h2, h3, h4⟩ := lazy_vtop v H α k z hh
        by_cases hz : y = z
        · subst hz
          have hb : lazy_low (lazy_run (lazy_cg v) H α k) y
              = lazy_vbit v (lazy_run (lazy_cg v) H α k) y := by
            unfold lazy_low lazy_vbit lazy_vold
            rw [ite_eq_right i1, ite_eq_right i1]
          refine ⟨h1, ?_, ?_⟩
          · omega
          · omega
        · obtain ⟨e1, e2, e3⟩ := h4 y hz
          unfold lazy_low at i2 ⊢
          rw [e1, e2, e3]
          exact ⟨i1, i2, i3⟩
  exact key m' hm

/-! ## The law of the draws read -/

private lemma lazy_box {ι κ β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (K : Finset κ) (f : κ → ι) (t : κ → β) (T : Finset ι)
    (hf : Set.InjOn f K) (hT : ∀ k ∈ K, f k ∈ T) :
    ∏ q ∈ T, ν {x | ∀ k ∈ K, f k = q → x = t k} = ∏ k ∈ K, ν {t k} := by
  classical
  rw [← Finset.prod_subset (show K.image f ⊆ T from Finset.image_subset_iff.2 hT)]
  · rw [Finset.prod_image hf]
    refine Finset.prod_congr rfl fun k hk => congrArg ν (Set.ext fun x => ?_)
    refine ⟨fun h => h k hk rfl, fun h k' hk' he => ?_⟩
    rw [hf hk' hk he]
    exact h
  · intro q _ hq
    have h : {x : β | ∀ k ∈ K, f k = q → x = t k} = Set.univ :=
      Set.eq_univ_of_forall fun x k hk he =>
        (hq (Finset.mem_image.2 ⟨k, hk, he⟩)).elim
    rw [h, measure_univ]

private lemma lazy_ite {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (P : Prop) [Decidable P] (a : β) :
    (if P then ν {a} else 1) * ν (if P then Set.univ else {a}) = ν {a} := by
  split_ifs <;> simp

private lemma lazy_mem_ite {β : Type*} (P : Prop) [Decidable P] (x a : β) :
    x ∈ (if P then Set.univ else {a} : Set β) ↔ (¬ P → x = a) := by
  split_ifs with h <;> simp [h]

/-- The draw read at a toppling of the run of `v` is that of `v`. -/
private lemma lazy_read_iff (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (u : Drw d)
    (v : ℕ → Drw d) (S : lazy_S d n) (y : Torus d n) :
    lazy_read e₀ κ u S y = v (lazy_total S) ↔
      (S.1.1.cnt y = 0 → κ.1.1 y = (v (lazy_total S)).1) ∧
      (¬ S.1.1.cnt y = 0 → u.1 = (v (lazy_total S)).1) ∧
      gapBit (κ.1.2 y) (lazy_vbit v S y) = (v (lazy_total S)).2.1 ∧
      (∀ i : Fin 2, i.val < lazy_vlen v S y →
        lazy_jd e₀ κ y (S.2 y + i.val) = (v (lazy_total S)).2.2 i) ∧
      ∀ i : Fin 2, ¬ i.val < lazy_vlen v S y → u.2.2 i = (v (lazy_total S)).2.2 i := by
  generalize hw : v (lazy_total S) = w
  have hold : (S.1.1.cnt y = 0 → κ.1.1 y = w.1) → lazy_old κ S y = lazy_vold v S y := by
    intro h
    unfold lazy_old lazy_vold
    rw [hw]
    split_ifs with h0
    · exact h h0
    · rfl
  have hbit : lazy_old κ S y = lazy_vold v S y →
      lazy_bit κ S y = gapBit (κ.1.2 y) (lazy_vbit v S y) := by
    intro h
    unfold lazy_bit lazy_vbit
    rw [h]
  have hlen : lazy_old κ S y = lazy_vold v S y → lazy_bit κ S y = w.2.1 →
      lazy_len κ S y = lazy_vlen v S y := by
    intro h h'
    unfold lazy_len lazy_vlen
    rw [h, h', hw]
  unfold lazy_read
  rw [Prod.ext_iff, Prod.ext_iff, funext_iff]
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3⟩
    have ha : S.1.1.cnt y = 0 → κ.1.1 y = w.1 := fun h => by rwa [ite_eq_left h] at h1
    have ho := hold ha
    have hl := hlen ho h2
    refine ⟨ha, fun h => by rwa [ite_eq_right h] at h1, (hbit ho).symm.trans h2,
      fun i hi => ?_, fun i hi => ?_⟩
    · have := h3 i
      rwa [ite_eq_left (show i.val < lazy_len κ S y by omega)] at this
    · have := h3 i
      rwa [ite_eq_right (show ¬ i.val < lazy_len κ S y by omega)] at this
  · rintro ⟨h1, h1', h2, h3, h4⟩
    have ho := hold h1
    have hb := (hbit ho).trans h2
    have hl := hlen ho hb
    refine ⟨?_, hb, fun i => ?_⟩
    · split_ifs with h
      exacts [h1 h, h1' h]
    · split_ifs with hi
      · exact h3 i (by omega)
      · exact h4 i (by omega)

/-- The event that the first `N` draws are those of `v` is a box. -/
private lemma lazy_event (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (e₀ : Fin d × Bool) (H : ℕ) (α : Torus d n →₀ ℕ)
    (v : ℕ → Drw d) (N : ℕ) :
    MeasurableSet {x : KEnvV (Torus d n) d × (ℕ → Drw d) |
        ∀ k < N, lazy_G e₀ H α x.1 x.2 k = v k} ∧
      ((lawT d n lam r p).prod (drwLaw d lam r p))
          {x | ∀ k < N, lazy_G e₀ H α x.1 x.2 k = v k}
        = ∏ k ∈ Finset.range N, ((coin r).prod ((coin (sOf lam)).prod
            (Measure.pi fun _ : Fin 2 => (lazy_unif d).prod (coin01 p)))) {v k} := by
  classical
  have := Gap.prob_instr (d := d) hd hlam
  have := TreeLaw.isProbabilityMeasure_coin hr
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have : IsProbabilityMeasure (lazy_unif d) := PointBound.unif_prob hd
  set V := lazy_run (lazy_cg v) H α with hV
  set has : ℕ → Prop := fun k => ∃ q, lazy_At H V k q with hhas
  set τ : ℕ → ℕ × Torus d n := fun k => if h : has k then h.choose else (0, 0) with hτ
  set S : ℕ → lazy_S d n := fun k => V (τ k).1 with hS
  set yk : ℕ → Torus d n := fun k => (τ k).2 with hyk
  set C0 : ℕ → Prop := fun k => (S k).1.1.cnt (yk k) = 0 with hC0
  set bit : ℕ → ℕ := fun k => lazy_vbit v (S k) (yk k) with hbit
  set len : ℕ → ℕ := fun k => lazy_vlen v (S k) (yk k) with hlen
  set M : ℕ → ℕ := fun k => (S k).2 (yk k) with hM
  have hAt : ∀ k, has k → lazy_At H V k (τ k) := by
    intro k hk
    have : τ k = hk.choose := dite_eq_left hk
    rw [this]
    exact hk.choose_spec
  have htot : ∀ k, has k → lazy_total (S k) = k := fun k hk => (hAt k hk).2
  have hmlt : ∀ k k', has k → has k' → k < k' → (τ k).1 < (τ k').1 := by
    intro k k' hk hk' hlt
    by_contra h
    have h1 := lazy_total_mono (lazy_cg v) H α (not_lt.1 h)
    dsimp only at h1
    rw [(hAt k hk).2, (hAt k' hk').2] at h1
    omega
  have hafter : ∀ k k', has k → has k' → k < k' → yk k = yk k' →
      ¬ C0 k' ∧ bit k < bit k' ∧ M k + len k ≤ M k' := by
    intro k k' hk hk' hlt hy
    obtain ⟨h1, h2, h3⟩ := lazy_vafter v H α (τ k).1 (τ k').1 (yk k) (hAt k hk).1
      (hmlt k k' hk hk' hlt)
    have h4 : lazy_low (V (τ k').1) (yk k) = bit k' := by
      unfold lazy_low
      rw [ite_eq_right h1]
      simp only [hbit, lazy_vbit, lazy_vold, ← hy, hS]
      rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hC0, hS, ← hy] using h1
    · rw [h4] at h2
      exact h2
    · simpa only [hM, hlen, hS, ← hy] using h3
  set K1 := (Finset.range N).filter fun k => has k ∧ C0 k with hK1
  set K2 := (Finset.range N).filter fun k => has k with hK2
  set K3 := (Finset.range N ×ˢ (Finset.univ : Finset (Fin 2))).filter
    fun q => has q.1 ∧ q.2.val < len q.1 with hK3
  have hinj1 : Set.InjOn yk K1 := by
    intro a ha b hb he
    rw [Finset.mem_coe, hK1, Finset.mem_filter] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact ((hafter a b ha.2.1 hb.2.1 h he).1 hb.2.2).elim
    · exact h
    · exact ((hafter b a hb.2.1 ha.2.1 h he.symm).1 ha.2.2).elim
  have hinj2 : Set.InjOn (fun k => (yk k, bit k)) K2 := by
    intro a ha b hb he
    rw [Finset.mem_coe, hK2, Finset.mem_filter] at ha hb
    rw [Prod.mk.injEq] at he
    rcases lt_trichotomy a b with h | h | h
    · exact ((hafter a b ha.2 hb.2 h he.1).2.1.ne he.2).elim
    · exact h
    · exact ((hafter b a hb.2 ha.2 h he.1.symm).2.1.ne he.2.symm).elim
  have hinj3 : Set.InjOn (fun q : ℕ × Fin 2 => (yk q.1, M q.1 + q.2.val)) K3 := by
    rintro ⟨a, i⟩ ha ⟨b, j⟩ hb he
    rw [Finset.mem_coe, hK3, Finset.mem_filter] at ha hb
    rw [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    dsimp only at ha hb he1 he2
    rcases lt_trichotomy a b with h | h | h
    · have := (hafter a b ha.2.1 hb.2.1 h he1).2.2
      have := ha.2.2
      omega
    · subst h
      rw [Prod.mk.injEq]
      exact ⟨rfl, Fin.ext (by omega)⟩
    · have := (hafter b a hb.2.1 ha.2.1 h he1.symm).2.2
      have := hb.2.2
      omega
  set R : Finset ℕ := K2.image bit ∪ K3.image (fun q => M q.1 + q.2.val) with hR
  set Ss : Torus d n → Set Bool := fun y => {b | ∀ k ∈ K1, yk k = y → b = (v k).1} with hSs
  set Sg : Torus d n × ℕ → Set Bool :=
    fun q => {g | ∀ k ∈ K2, (yk k, bit k) = q → g = (v k).2.1} with hSg
  set Sj : Torus d n × ℕ → Set ((Fin d × Bool) × Bool) := fun q =>
    {j | ∀ a ∈ K3, (yk a.1, M a.1 + a.2.val) = q → j = (v a.1).2.2 a.2} with hSj
  set A1 : Set (Torus d n → Bool) := Set.pi (Finset.univ : Finset (Torus d n)) Ss with hA1
  set A2 : Set (Torus d n → ℕ → Bool × ((Fin d × Bool) × Bool)) :=
    Set.pi (Finset.univ : Finset (Torus d n))
      (fun y => Set.pi (R : Set ℕ) fun m => Sg (y, m) ×ˢ Sj (y, m)) with hA2
  set C : ℕ → Set (Drw d) := fun k =>
    (if has k ∧ C0 k then Set.univ else {(v k).1}) ×ˢ
      ((if has k then Set.univ else {(v k).2.1}) ×ˢ
        Set.pi Set.univ fun i : Fin 2 =>
          if has k ∧ i.val < len k then Set.univ else {(v k).2.2 i}) with hC
  set B : Set (ℕ → Drw d) := Set.pi (Finset.range N : Set ℕ) C with hB
  have hstep : ∀ (κ : KEnvV (Torus d n) d) (ω : ℕ → Drw d) (k : ℕ),
      lazy_pick e₀ κ H V ω k = v k ↔
        (has k → (C0 k → κ.1.1 (yk k) = (v k).1) ∧
          gapBit (κ.1.2 (yk k)) (bit k) = (v k).2.1 ∧
          ∀ i : Fin 2, i.val < len k → lazy_jd e₀ κ (yk k) (M k + i.val) = (v k).2.2 i) ∧
        ω k ∈ C k := by
    intro κ ω k
    have hmem : ω k ∈ C k ↔ (¬ (has k ∧ C0 k) → (ω k).1 = (v k).1) ∧
        (¬ has k → (ω k).2.1 = (v k).2.1) ∧
        ∀ i : Fin 2, ¬ (has k ∧ i.val < len k) → (ω k).2.2 i = (v k).2.2 i := by
      simp only [hC, Set.mem_prod, Set.mem_univ_pi, lazy_mem_ite]
    rw [hmem]
    by_cases hk : has k
    · rw [hV, lazy_pick_at e₀ κ H _ α ω k (τ k) (hV ▸ hAt k hk), ← hV]
      have h := lazy_read_iff e₀ κ (ω k) v (S k) (yk k)
      rw [htot k hk] at h
      rw [show V (τ k).1 = S k from rfl, show (τ k).2 = yk k from rfl, h]
      simp only [hk, true_and, not_true_eq_false, false_implies, forall_const]
      exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h3, h4⟩, h2, h5⟩,
        fun ⟨⟨h1, h3, h4⟩, h2, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
    · rw [lazy_pick_not e₀ κ H V ω k hk]
      simp only [hk, false_and, not_false_eq_true, forall_const, false_implies, true_and]
      exact ⟨fun h => h ▸ ⟨rfl, rfl, fun _ => rfl⟩,
        fun ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 (funext h3))⟩
  have hA : ∀ κ : KEnvV (Torus d n) d, lazy_F e₀ κ ∈ A1 ×ˢ A2 ↔
      ∀ k < N, has k → (C0 k → κ.1.1 (yk k) = (v k).1) ∧
        gapBit (κ.1.2 (yk k)) (bit k) = (v k).2.1 ∧
        ∀ i : Fin 2, i.val < len k → lazy_jd e₀ κ (yk k) (M k + i.val) = (v k).2.2 i := by
    intro κ
    simp only [hA1, hA2, lazy_F, Set.mem_prod, Set.mem_pi, Finset.coe_univ, Set.mem_univ,
      true_implies, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩ k hk hh
      have hk2 : k ∈ K2 := by
        rw [hK2, Finset.mem_filter]
        exact ⟨Finset.mem_range.2 hk, hh⟩
      refine ⟨fun h0 => ?_, ?_, fun i hi => ?_⟩
      · refine h1 (yk k) k ?_ rfl
        rw [hK1, Finset.mem_filter]
        exact ⟨Finset.mem_range.2 hk, hh, h0⟩
      · exact (h2 (yk k) (bit k)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk2))).1 k hk2 rfl
      · have h3 : (k, i) ∈ K3 := by
          rw [hK3, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨Finset.mem_range.2 hk, Finset.mem_univ _⟩, hh, hi⟩
        exact (h2 (yk k) (M k + i.val)
          (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(k, i), h3, rfl⟩))).2 (k, i) h3 rfl
    · intro h
      refine ⟨fun y k hk hy => ?_, fun y m _ => ⟨fun k hk he => ?_, fun a ha he => ?_⟩⟩
      · rw [hK1, Finset.mem_filter, Finset.mem_range] at hk
        rw [← hy]
        exact (h k hk.1 hk.2.1).1 hk.2.2
      · rw [hK2, Finset.mem_filter, Finset.mem_range] at hk
        rw [Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact (h k hk.1 hk.2).2.1
      · rw [hK3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
        rw [Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact (h a.1 ha.1.1 ha.2.1).2.2 a.2 ha.2.2
  have hset : {x : KEnvV (Torus d n) d × (ℕ → Drw d) |
      ∀ k < N, lazy_G e₀ H α x.1 x.2 k = v k} = (lazy_F e₀ ⁻¹' (A1 ×ˢ A2)) ×ˢ B := by
    ext ⟨κ, ω⟩
    rw [Set.mem_ofPred_eq, lazy_G_iff, Set.mem_prod, Set.mem_preimage, hA, hB]
    simp only [← hV, hstep, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    exact ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩,
      fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩
  obtain ⟨hFm, hFlaw⟩ := lazy_F_law (n := n) (p := p) hd hlam hr e₀
  have hA1m : MeasurableSet A1 :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => (Set.toFinite _).measurableSet
  have hA2m : MeasurableSet A2 :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ =>
      MeasurableSet.pi R.countable_toSet fun _ _ => (Set.toFinite _).measurableSet
  have hCm : ∀ k, MeasurableSet (C k) := fun k => (Set.toFinite _).measurableSet
  have hBm : MeasurableSet B :=
    MeasurableSet.pi (Finset.range N).countable_toSet fun k _ => hCm k
  refine ⟨hset ▸ (hFm (hA1m.prod hA2m)).prod hBm, ?_⟩
  have hdrw : drwLaw d lam r p B = ∏ k ∈ Finset.range N, ((coin r).prod ((coin (sOf lam)).prod
      (Measure.pi fun _ : Fin 2 => (lazy_unif d).prod (coin01 p)))) (C k) :=
    Measure.infinitePi_pi _ fun k _ => hCm k
  have h1 : (Measure.infinitePi fun _ : Torus d n => coin r) A1
      = ∏ k ∈ K1, coin r {(v k).1} := by
    rw [hA1, Measure.infinitePi_pi _ fun _ _ => (Set.toFinite _).measurableSet]
    exact lazy_box (coin r) K1 yk (fun k => (v k).1) Finset.univ hinj1
      fun _ _ => Finset.mem_univ _
  have h2 : (Measure.infinitePi fun _ : Torus d n =>
        Measure.infinitePi fun _ : ℕ => lazy_cell d lam p) A2
      = (∏ k ∈ K2, coin (sOf lam) {(v k).2.1}) *
        ∏ a ∈ K3, ((lazy_unif d).prod (coin01 p)) {(v a.1).2.2 a.2} := by
    rw [hA2, Measure.infinitePi_pi _ fun _ _ =>
      MeasurableSet.pi R.countable_toSet fun _ _ => (Set.toFinite _).measurableSet]
    have h3 : ∀ y : Torus d n, (Measure.infinitePi fun _ : ℕ => lazy_cell d lam p)
          (Set.pi (R : Set ℕ) fun m => Sg (y, m) ×ˢ Sj (y, m))
        = ∏ m ∈ R, coin (sOf lam) (Sg (y, m)) * ((lazy_unif d).prod (coin01 p)) (Sj (y, m)) := by
      intro y
      rw [Measure.infinitePi_pi _ fun _ _ => (Set.toFinite _).measurableSet]
      exact Finset.prod_congr rfl fun m _ => Measure.prod_prod _ _
    simp only [h3]
    rw [← Finset.prod_product' Finset.univ R fun y m =>
      coin (sOf lam) (Sg (y, m)) * ((lazy_unif d).prod (coin01 p)) (Sj (y, m)),
      Finset.prod_mul_distrib]
    congr 1
    · refine lazy_box (coin (sOf lam)) K2 (fun k => (yk k, bit k)) (fun k => (v k).2.1)
        (Finset.univ ×ˢ R) hinj2 fun k hk => ?_
      exact Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)⟩
    · refine lazy_box ((lazy_unif d).prod (coin01 p)) K3
        (fun a => (yk a.1, M a.1 + a.2.val)) (fun a => (v a.1).2.2 a.2)
        (Finset.univ ×ˢ R) hinj3 fun a ha => ?_
      exact Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, rfl⟩)⟩
  have hlawA : lawT d n lam r p (lazy_F e₀ ⁻¹' (A1 ×ˢ A2))
      = (∏ k ∈ K1, coin r {(v k).1}) * ((∏ k ∈ K2, coin (sOf lam) {(v k).2.1}) *
        ∏ a ∈ K3, ((lazy_unif d).prod (coin01 p)) {(v a.1).2.2 a.2}) := by
    rw [← Measure.map_apply hFm (hA1m.prod hA2m), hFlaw, Measure.prod_prod, h1, h2]
  have : IsProbabilityMeasure (drwLaw d lam r p) := by
    unfold drwLaw
    infer_instance
  rw [hset, Measure.prod_prod, hlawA, hdrw, hK1, hK2, hK3, Finset.prod_filter,
    Finset.prod_filter, Finset.prod_filter, Finset.prod_product, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hsing : ({v k} : Set (Drw d)) = {(v k).1} ×ˢ ({(v k).2.1} ×ˢ
      Set.pi Set.univ fun i : Fin 2 => {(v k).2.2 i}) := by
    rw [Set.univ_pi_singleton, Set.singleton_prod_singleton, Set.singleton_prod_singleton]
  rw [hsing]
  simp only [hC, Measure.prod_prod, Measure.pi_pi]
  have e1 := lazy_ite (coin r) (has k ∧ C0 k) (v k).1
  have e2 := lazy_ite (coin (sOf lam)) (has k) (v k).2.1
  have e3 : (∏ i : Fin 2, if has k ∧ i.val < len k then
          ((lazy_unif d).prod (coin01 p)) {(v k).2.2 i} else 1) *
        ∏ i : Fin 2, ((lazy_unif d).prod (coin01 p))
          (if has k ∧ i.val < len k then Set.univ else {(v k).2.2 i})
      = ∏ i : Fin 2, ((lazy_unif d).prod (coin01 p)) {(v k).2.2 i} := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => lazy_ite _ _ _
  conv_rhs => rw [← e1, ← e2, ← e3]
  ring

/-! ## Measurability of the driven exploration -/

private lemma lazy_dstep_congr (g g' : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n))
    (h : ∀ y w rest, P.1.queue = (y, w) :: rest → dout g P.1 y = dout g' P.1 y) :
    dstep g H P = dstep g' H P := by
  obtain ⟨⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩, l⟩ := P
  cases queue with
  | nil => rfl
  | cons q rest =>
    obtain ⟨y, w⟩ := q
    have h1 := h y w rest rfl
    dsimp only at h1
    simp only [dstep, h1]

private lemma lazy_dstep_total (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    ∑ x, (dstep g H P).1.cnt x ≤ ∑ x, P.1.cnt x + 1 := by
  have h : (dstep g H P).1.cnt = P.1.cnt ∨
      ∃ y, (dstep g H P).1.cnt = Function.update P.1.cnt y (P.1.cnt y + 1) := by
    obtain ⟨⟨conf, cnt, forest, queue, dfr, bdry, acc, defer, trees⟩, l⟩ := P
    cases queue with
    | nil =>
      refine Or.inl ?_
      simp only [dstep]
      split_ifs <;> rfl
    | cons q rest =>
      obtain ⟨y, w⟩ := q
      simp only [dstep]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨y, rfl⟩
  rcases h with h | ⟨y, h⟩
  · rw [h]
    exact Nat.le_succ _
  · rw [h, lazy_sum_update]

private lemma lazy_iter_meas (H : ℕ) (α : Torus d n →₀ ℕ) (m : ℕ)
    (T : Set (Exp d n × List (Rec d n))) :
    MeasurableSet {g : ℕ → Drw d | (dstep g H)^[m] (dstart α) ∈ T} := by
  have key : ∀ g g' : ℕ → Drw d, (∀ i < m, g i = g' i) → ∀ j ≤ m,
      (dstep g H)^[j] (dstart α) = (dstep g' H)^[j] (dstart α) ∧
        ∑ x, ((dstep g H)^[j] (dstart α)).1.cnt x ≤ j := by
    intro g g' h j
    induction j with
    | zero => exact fun _ => ⟨rfl, by simp [dstart, Exp.start]⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h1]
      refine ⟨lazy_dstep_congr g g' H _ fun y w rest _ => ?_,
        (lazy_dstep_total g H _).trans (by omega)⟩
      unfold dout
      rw [h _ (by omega)]
  set ρ : (ℕ → Drw d) → (Fin m → Drw d) := fun g i => g i.val with hρ
  have hρm : Measurable ρ := by fun_prop
  have h : {g : ℕ → Drw d | (dstep g H)^[m] (dstart α) ∈ T}
      = ρ ⁻¹' (ρ '' {g | (dstep g H)^[m] (dstart α) ∈ T}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro g ⟨g', hg', he⟩
    have h1 := (key g' g (fun i hi => congrFun he ⟨i, hi⟩) m le_rfl).1
    change (dstep g H)^[m] (dstart α) ∈ T
    rw [← h1]
    exact hg'
  rw [h]
  exact hρm (Set.toFinite _).measurableSet

private lemma lazy_done_meas (H : ℕ) (α : Torus d n →₀ ℕ) :
    MeasurableSet {g : ℕ → Drw d | ∃ N, ((dstep g H)^[N] (dstart α)).1.done} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun N => lazy_iter_meas H α N {P | P.1.done}

private lemma lazy_obs_meas (H : ℕ) (α : Torus d n →₀ ℕ) (c : List (Rec d n) × ℕ) :
    MeasurableSet {g : ℕ → Drw d | obsD α H g = c} := by
  classical
  set D : ℕ → Set (ℕ → Drw d) := fun m => {g | ((dstep g H)^[m] (dstart α)).1.done} with hD
  set O : ℕ → Set (ℕ → Drw d) := fun m =>
    {g | (((dstep g H)^[m] (dstart α)).2, ((dstep g H)^[m] (dstart α)).1.defer) = c} with hO
  have hDm : ∀ m, MeasurableSet (D m) := fun m => lazy_iter_meas H α m {P | P.1.done}
  have hOm : ∀ m, MeasurableSet (O m) := fun m =>
    lazy_iter_meas H α m {P | (P.2, P.1.defer) = c}
  have h : {g : ℕ → Drw d | obsD α H g = c}
      = (⋃ m, (D m ∩ ⋂ j, ⋂ (_ : j < m), (D j)ᶜ) ∩ O m) ∪ ((⋂ m, (D m)ᶜ) ∩ O 0) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, hD, hO, obsD, drun]
    by_cases hx : ∃ N, ((dstep g H)^[N] (dstart α)).1.done
    · rw [dite_eq_left hx]
      constructor
      · exact fun h => Or.inl ⟨Nat.find hx,
          ⟨Nat.find_spec hx, fun j hj => Nat.find_min hx hj⟩, h⟩
      · rintro (⟨m, ⟨h1, h2⟩, h3⟩ | ⟨h1, -⟩)
        · rwa [(Nat.find_eq_iff hx).2 ⟨h1, h2⟩]
        · exact (h1 _ hx.choose_spec).elim
    · rw [dite_eq_right hx]
      constructor
      · exact fun h => Or.inr ⟨fun m hm => hx ⟨m, hm⟩, h⟩
      · rintro (⟨m, ⟨h1, -⟩, -⟩ | ⟨-, h⟩)
        · exact (hx ⟨m, h1⟩).elim
        · exact h
  rw [h]
  exact (MeasurableSet.iUnion fun m => ((hDm m).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (hDm j).compl)).inter (hOm m)).union
    ((MeasurableSet.iInter fun m => (hDm m).compl).inter (hOm 0))

/-! ## The exploration on the stacks and the driven one -/

/-- The completing draws do not matter for the run. -/
private lemma lazy_indep (e₀ : Fin d × Bool) (H : ℕ) (α : Torus d n →₀ ℕ)
    (κ : KEnvV (Torus d n) d) (ω ω' : ℕ → Drw d) (m : ℕ) :
    lazy_run (lazy_cr e₀ κ ω) H α m = lazy_run (lazy_cr e₀ κ ω') H α m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hu := (lazy_run_inv (lazy_cr e₀ κ ω') H α m).used
    rw [lazy_run_succ, lazy_run_succ, ih]
    generalize lazy_run (lazy_cr e₀ κ ω') H α m = S at hu ⊢
    have h : ∀ y, dout (fun _ => lazy_cr e₀ κ ω S y) S.1.1 y
        = dout (fun _ => lazy_cr e₀ κ ω' S y) S.1.1 y := fun y => by
      rw [lazy_dout e₀ κ _ S y (hu y), lazy_dout e₀ κ _ S y (hu y)]
    unfold lazy_stepC
    split
    · rename_i y w rest heq
      have hs : dstep (fun _ => lazy_cr e₀ κ ω S y) H S.1
          = dstep (fun _ => lazy_cr e₀ κ ω' S y) H S.1 := by
        refine lazy_dstep_congr _ _ H _ fun z w' rest' hz => ?_
        rw [heq] at hz
        cases hz
        exact h y
      rw [hs, h y]
    · rename_i heq
      have hs : dstep (fun _ => lazy_cr e₀ κ ω S 0) H S.1
          = dstep (fun _ => lazy_cr e₀ κ ω' S 0) H S.1 := by
        refine lazy_dstep_congr _ _ H _ fun z w' rest' hz => ?_
        rw [heq] at hz
        exact (List.cons_ne_nil _ _ hz.symm).elim
      rw [hs]

private lemma lazy_obs_congr (H : ℕ) (α : Torus d n →₀ ℕ) (g g' : ℕ → Drw d)
    (h : ∀ m, (dstep g H)^[m] (dstart α) = (dstep g' H)^[m] (dstart α)) :
    obsD α H g = obsD α H g' := by
  classical
  have hiff : ∀ N, ((dstep g H)^[N] (dstart α)).1.done ↔ ((dstep g' H)^[N] (dstart α)).1.done :=
    fun N => by rw [h]
  have hd : drun α H g = drun α H g' := by
    unfold drun
    by_cases hx : ∃ N, ((dstep g H)^[N] (dstart α)).1.done
    · have hx' : ∃ N, ((dstep g' H)^[N] (dstart α)).1.done := hx.imp fun N => (hiff N).1
      rw [dite_eq_left hx, dite_eq_left hx', Nat.find_congr' (hp := hx) (hq := hx')
        fun {m} => hiff m, h]
    · have hx' : ¬ ∃ N, ((dstep g' H)^[N] (dstart α)).1.done :=
        fun ⟨N, hN⟩ => hx ⟨N, (hiff N).2 hN⟩
      rw [dite_eq_right hx, dite_eq_right hx']
  unfold obsD
  rw [hd]

/-- The exploration on the stacks is the run on the stacks, with other values of the
configuration and of the counters. -/
private lemma lazy_real (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ)
    (H : ℕ) (α : Torus d n →₀ ℕ) (ω : ℕ → Drw d) (m : ℕ) :
    ∃ C K, (Exp.step κ H)^[m] (Exp.start α κ.1.1)
        = { (lazy_run (lazy_cr e₀ κ ω) H α m).1.1 with conf := C, cnt := K } ∧
      lazy_Rel κ C K (lazy_run (lazy_cr e₀ κ ω) H α m) := by
  induction m with
  | zero =>
    refine ⟨fun x => if κ.1.1 x then none else some 0, fun _ => 0, rfl, ?_, fun y _ => rfl,
      fun y h => (h rfl).elim⟩
    intro y
    change lazy_Site (κ.1.2 y) 0 0 (if κ.1.1 y then none else some 0)
    unfold lazy_Site
    cases κ.1.1 y <;> simp [lazy_start]
  | succ m ih =>
    obtain ⟨C, K, h1, h2⟩ := ih
    obtain ⟨C', K', h3, h4⟩ := lazy_sim e₀ κ hJ H
      (ω (lazy_total (lazy_run (lazy_cr e₀ κ ω) H α m))) (lazy_cr e₀ κ ω) _
      (fun _ _ => rfl) C K h2 (lazy_run_inv (lazy_cr e₀ κ ω) H α m)
    refine ⟨C', K', ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h1, lazy_run_succ]
      exact h3
    · rw [lazy_run_succ]
      exact h4

/-- The exploration on the stacks and the exploration driven by the draws stop together, with the
same accepted vertices and the same number of deferred deliveries. -/
private lemma lazy_match (e₀ : Fin d × Bool) (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ)
    (H : ℕ) (α : Torus d n →₀ ℕ) (ω : ℕ → Drw d)
    (hdone : ∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done) :
    (∃ N, ((dstep (lazy_G e₀ H α κ ω) H)^[N] (dstart α)).1.done) ∧
      (explo α H κ).acc = ((obsD α H (lazy_G e₀ H α κ ω)).1.map fun q => (q.1, q.2.1)) ∧
      (explo α H κ).defer = (obsD α H (lazy_G e₀ H α κ ω)).2 := by
  classical
  have key : ∀ m,
      (((Exp.step κ H)^[m] (Exp.start α κ.1.1)).done ↔
        ((dstep (lazy_G e₀ H α κ ω) H)^[m] (dstart α)).1.done) ∧
      ((Exp.step κ H)^[m] (Exp.start α κ.1.1)).acc
        = ((dstep (lazy_G e₀ H α κ ω) H)^[m] (dstart α)).2.map (fun q => (q.1, q.2.1)) ∧
      ((Exp.step κ H)^[m] (Exp.start α κ.1.1)).defer
        = ((dstep (lazy_G e₀ H α κ ω) H)^[m] (dstart α)).1.defer := by
    intro m
    obtain ⟨C, K, h1, -⟩ := lazy_real e₀ κ hJ H α ω m
    rw [h1, lazy_G_run]
    exact ⟨Iff.rfl, (lazy_run_inv (lazy_cr e₀ κ ω) H α m).recs, rfl⟩
  have hdr : ∃ N, ((dstep (lazy_G e₀ H α κ ω) H)^[N] (dstart α)).1.done := by
    obtain ⟨N, hN⟩ := hdone
    exact ⟨N, (key N).1.1 hN⟩
  have hfind : Nat.find hdone = Nat.find hdr := Nat.find_congr' fun {m} => (key m).1
  refine ⟨hdr, ?_⟩
  unfold explo obsD drun
  rw [dite_eq_left hdone, dite_eq_left hdr, hfind]
  exact (key _).2

/-! ## The statement -/

theorem LazyStmt_holds : LazyStmt := by
  classical
  intro hExp H d n lam r p hd hlam hr hp α
  have := Gap.prob_instr (d := d) hd hlam
  have := TreeLaw.isProbabilityMeasure_coin hr
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have : IsProbabilityMeasure (lazy_unif d) := PointBound.unif_prob hd
  have : IsProbabilityMeasure (lawT d n lam r p) := by
    unfold lawT lawKV
    infer_instance
  have : IsProbabilityMeasure (drwLaw d lam r p) := by
    unfold drwLaw
    infer_instance
  set e₀ : Fin d × Bool := (⟨0, hd⟩, true) with he₀
  set dflt : Drw d := (false, false, fun _ => (e₀, false)) with hdflt
  set ω₀ : ℕ → Drw d := fun _ => dflt with hω₀
  set Ψ : KEnvV (Torus d n) d × (ℕ → Drw d) → (ℕ → Drw d) :=
    fun x => lazy_G e₀ H α x.1 x.2 with hΨ
  -- the law of the draws read
  have hfin : ∀ N : ℕ, Measurable (fun x (i : Fin N) => Ψ x i.val) ∧
      ∀ w : Fin N → Drw d, ((lawT d n lam r p).prod (drwLaw d lam r p))
          ((fun x (i : Fin N) => Ψ x i.val) ⁻¹' {w})
        = ∏ i : Fin N, ((coin r).prod ((coin (sOf lam)).prod
            (Measure.pi fun _ : Fin 2 => (lazy_unif d).prod (coin01 p)))) {w i} := by
    intro N
    have h : ∀ w : Fin N → Drw d,
        MeasurableSet ((fun x (i : Fin N) => Ψ x i.val) ⁻¹' {w}) ∧
        ((lawT d n lam r p).prod (drwLaw d lam r p))
            ((fun x (i : Fin N) => Ψ x i.val) ⁻¹' {w})
          = ∏ i : Fin N, ((coin r).prod ((coin (sOf lam)).prod
              (Measure.pi fun _ : Fin 2 => (lazy_unif d).prod (coin01 p)))) {w i} := by
      intro w
      set v : ℕ → Drw d := fun k => if h : k < N then w ⟨k, h⟩ else dflt with hv
      have hvi : ∀ i : Fin N, v i.val = w i := fun i => by
        simp only [hv, dite_eq_left i.isLt, Fin.eta]
      have hset : (fun x (i : Fin N) => Ψ x i.val) ⁻¹' {w}
          = {x | ∀ k < N, lazy_G e₀ H α x.1 x.2 k = v k} := by
        ext x
        rw [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        constructor
        · intro h k hk
          rw [hvi ⟨k, hk⟩]
          exact h ⟨k, hk⟩
        · intro h i
          rw [← hvi i]
          exact h i.val i.isLt
      obtain ⟨h1, h2⟩ := lazy_event (n := n) (p := p) hd hlam hr e₀ H α v N
      rw [hset, h2]
      refine ⟨h1, ?_⟩
      rw [← Fin.prod_univ_eq_prod_range]
      simp only [hvi]
    exact ⟨measurable_to_countable' fun w => (h w).1, fun w => (h w).2⟩
  have hΨm : Measurable Ψ := measurable_pi_iff.2 fun k =>
    (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp (hfin (k + 1)).1
  have hΨ_law : ((lawT d n lam r p).prod (drwLaw d lam r p)).map Ψ = drwLaw d lam r p := by
    refine eq_infinitePi_of_prefix ((coin r).prod ((coin (sOf lam)).prod
      (Measure.pi fun _ : Fin 2 => (lazy_unif d).prod (coin01 p)))) _ fun N => ?_
    refine Measure.ext_of_singleton fun w => ?_
    rw [Measure.map_map (by fun_prop) hΨm,
      Measure.map_apply (show Measurable ((fun x (i : Fin N) => x i.val) ∘ Ψ) from (hfin N).1)
        (measurableSet_singleton w), Measure.pi_singleton]
    exact (hfin N).2 w
  -- the observation
  have hobs : ∀ κ ω, obsD α H (Ψ (κ, ω)) = obsD α H (Ψ (κ, ω₀)) := fun κ ω => by
    refine lazy_obs_congr H α _ _ fun m => ?_
    simp only [hΨ]
    rw [lazy_G_run, lazy_G_run, lazy_indep e₀ H α κ ω ω₀]
  have hreal := hExp H
  obtain ⟨_, hreal⟩ := hreal
  have hgood : ∀ᵐ κ ∂lawT d n lam r p, ExploJumps κ ∧
      ∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done := by
    filter_upwards [explo_jumps_ae (p := p) n hd hlam hr,
      hreal d n lam r p hd hlam hr hp α] with κ h1 h2
    exact ⟨h1, h2.1⟩
  refine ⟨fun κ => obsD α H (Ψ (κ, ω₀)), fun c => ?_, ?_, ?_⟩
  · have hT := lazy_obs_meas H α c
    have h1 : MeasurableSet {κ : KEnvV (Torus d n) d | obsD α H (Ψ (κ, ω₀)) = c} :=
      (hΨm.comp (measurable_prodMk_right (y := ω₀))) hT
    refine ⟨h1, hT, ?_⟩
    have h2 : Ψ ⁻¹' {g | obsD α H g = c}
        = {κ : KEnvV (Torus d n) d | obsD α H (Ψ (κ, ω₀)) = c} ×ˢ Set.univ := by
      ext ⟨κ, ω⟩
      rw [Set.mem_preimage, Set.mem_ofPred_eq, hobs κ ω, Set.mem_prod]
      simp
    calc lawT d n lam r p {κ | obsD α H (Ψ (κ, ω₀)) = c}
        = ((lawT d n lam r p).prod (drwLaw d lam r p))
            ({κ | obsD α H (Ψ (κ, ω₀)) = c} ×ˢ Set.univ) := by
          rw [Measure.prod_prod, measure_univ, mul_one]
      _ = drwLaw d lam r p {g | obsD α H g = c} := by
          rw [← h2, ← Measure.map_apply hΨm hT, hΨ_law]
  · have hD := lazy_done_meas (d := d) (n := n) H α
    rw [ae_iff]
    change drwLaw d lam r p {g | ∃ N, ((dstep g H)^[N] (dstart α)).1.done}ᶜ = 0
    have h1 : Ψ ⁻¹' {g | ∃ N, ((dstep g H)^[N] (dstart α)).1.done}ᶜ
        ⊆ {κ : KEnvV (Torus d n) d | ¬ (ExploJumps κ ∧
            ∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done)} ×ˢ Set.univ := by
      rintro ⟨κ, ω⟩ h
      exact ⟨fun hg => h (lazy_match e₀ κ hg.1 H α ω hg.2).1, trivial⟩
    have h2 : ((lawT d n lam r p).prod (drwLaw d lam r p))
        (Ψ ⁻¹' {g | ∃ N, ((dstep g H)^[N] (dstart α)).1.done}ᶜ) = 0 :=
      measure_mono_null h1 (by rw [Measure.prod_prod, ae_iff.1 hgood, zero_mul])
    rwa [← Measure.map_apply hΨm hD.compl, hΨ_law] at h2
  · filter_upwards [hgood] with κ h
    exact (lazy_match e₀ κ h.1 H α ω₀ h.2).2

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.LazyStmt_holds
