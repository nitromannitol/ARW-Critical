/-
What every run of the driven exploration satisfies (o.462-480): the records are the accepted
vertices, their addresses are distinct and closed under parents, only children of accepted
vertices are deferred, and the first visits of the states count the recorded sites.
-/
import HighDimSeeded.Lower.Cuts.Local

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## The invariants -/

/-- The addresses of the records and, in a forest, of the waiting vertices. -/
private def daddr (P : Exp d n × List (Rec d n)) : List Vtx :=
  (P.2.map fun q => q.2.1) ++ if P.1.forest then P.1.queue.map Prod.snd else []

/-- The number of waiting vertices which are not roots. -/
private def nonroot (l : List (Torus d n × Vtx)) : ℕ := l.countP fun q => decide (q.2.2 ≠ [])

private structure DInv (P : Exp d n × List (Rec d n)) : Prop where
  acc : P.1.acc = P.2.map fun q => (q.1, q.2.1)
  addr_nodup : (daddr P).Nodup
  addr_parent : ∀ u ∈ daddr P, u.2 ≠ [] → (u.1, u.2.dropLast) ∈ P.2.map fun q => q.2.1
  rec_root : ∀ q ∈ P.2, q.2.1.1 < P.1.trees
  queue_root : P.1.forest = true → ∀ q ∈ P.1.queue, q.2.1 < P.1.trees
  bdry_forest : P.1.forest = true → P.1.bdry = []
  bdry_unused : ∀ y ∈ P.1.bdry, ¬ P.1.used y
  roots_unused : P.1.forest = true → ∀ q ∈ P.1.queue, q.2.2 = [] → ¬ P.1.used q.1
  /-- The roots of a forest wait in front of the other vertices, at distinct sites. -/
  roots_first : P.1.forest = true →
    P.1.queue.Pairwise fun a b => b.2.2 = [] → a.2.2 = [] ∧ a.1 ≠ b.1
  count : P.1.defer + (if P.1.forest then nonroot P.1.queue else 0) ≤ 2 * P.2.length

private lemma inv_start (α : Torus d n →₀ ℕ) : DInv (dstart (d := d) α) := by
  constructor <;> simp [dstart, Exp.start, Exp.used, daddr]

private lemma targets_length (g : ℕ → Drw d) (E : Exp d n) (y : Torus d n) :
    (targets y (dout g E y)).length ≤ 2 := by
  unfold targets dout
  dsimp only
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map]
  exact (List.length_take_le' _ _).trans (by simp)

private lemma inv_take (E : Exp d n) (R : List (Rec d n)) (I : DInv (E, R)) (y : Torus d n)
    (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hf : E.forest = true) (o : Out d) (ho : (targets y o).length ≤ 2)
    (conf : Conf (Torus d n)) (cnt : Torus d n → ℕ) :
    DInv ({ E with
      conf := conf, cnt := cnt
      queue := rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
      acc := E.acc ++ [(y, w)] }, R ++ [(y, w, o)]) := by
  set C := (targets y o).mapIdx fun i z => ((z, (w.1, w.2 ++ [i])) : Torus d n × Vtx) with hC
  have hhead : (y, w) ∈ E.queue := by rw [hq]; exact List.mem_cons_self
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have hCmem : ∀ q ∈ C, q.2.1 = w.1 ∧ q.2.2 ≠ [] ∧ q.2.2.dropLast = w.2 := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    simp
  have hold : daddr (E, R) = (R.map fun q => q.2.1) ++ w :: rest.map Prod.snd := by
    simp [daddr, hf, hq]
  have hnew : daddr ({ E with
      conf := conf, cnt := cnt, queue := rest ++ C,
      acc := E.acc ++ [(y, w)] }, R ++ [(y, w, o)]) = daddr (E, R) ++ C.map Prod.snd := by
    rw [hold]
    simp [daddr, hf]
  have hw : w ∉ R.map fun q => q.2.1 := by
    have h := I.addr_nodup
    rw [hold, List.nodup_append] at h
    exact fun hm => h.2.2 w hm w List.mem_cons_self rfl
  have hsub : ∀ v ∈ R.map (fun q => q.2.1), v ∈ (R ++ [(y, w, o)]).map fun q => q.2.1 := by
    intro v hv
    rw [List.map_append]
    exact List.mem_append_left _ hv
  have hfirst := I.roots_first hf
  dsimp only at hfirst
  rw [hq, List.pairwise_cons] at hfirst
  refine
    { acc := ?_, addr_nodup := ?_, addr_parent := ?_, rec_root := ?_, queue_root := ?_
      bdry_forest := I.bdry_forest, bdry_unused := ?_, roots_unused := ?_, roots_first := ?_
      count := ?_ }
  · rw [List.map_append]
    exact congrArg (· ++ [(y, w)]) I.acc
  · have e : C.map Prod.snd = (List.range (targets y o).length).map
        fun i => ((w.1, w.2 ++ [i]) : Vtx) := by
      refine List.ext_getElem (by simp [hC]) fun i h1 h2 => ?_
      simp [hC]
    rw [hnew, List.nodup_append]
    refine ⟨I.addr_nodup, ?_, ?_⟩
    · rw [e]
      exact List.Nodup.map (fun i j h => by simpa using h) List.nodup_range
    · rintro u hu v hv rfl
      obtain ⟨q, hqC, rfl⟩ := List.mem_map.1 hv
      have h := I.addr_parent _ hu (hCmem q hqC).2.1
      rw [(hCmem q hqC).1, (hCmem q hqC).2.2] at h
      exact hw h
  · intro u hu hne
    rw [hnew, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub _ (I.addr_parent u hu hne)
    · obtain ⟨q, hqC, rfl⟩ := List.mem_map.1 hu
      rw [(hCmem q hqC).1, (hCmem q hqC).2.2]
      simp
  · intro q h
    rcases List.mem_append.1 h with h | h
    · exact I.rec_root q h
    · rw [List.mem_singleton] at h
      subst h
      exact I.queue_root hf _ hhead
  · intro _ q h
    rcases List.mem_append.1 h with h | h
    · exact I.queue_root hf q (htail q h)
    · change q.2.1 < E.trees
      rw [(hCmem q h).1]
      exact I.queue_root hf _ hhead
  · intro z hz
    change z ∈ E.bdry at hz
    rw [show E.bdry = [] from I.bdry_forest hf] at hz
    exact absurd hz List.not_mem_nil
  · intro _ q h h0
    rcases List.mem_append.1 h with h | h
    · rintro ⟨v, hv⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact I.roots_unused hf q (htail q h) h0 ⟨v, hv⟩
      · rw [List.mem_singleton, Prod.mk.injEq] at hv
        exact (hfirst.1 q h h0).2 hv.1.symm
    · exact absurd h0 (hCmem q h).2.1
  · intro _
    exact List.pairwise_append.2 ⟨hfirst.2,
      List.pairwise_of_forall_mem_list fun a _ b hb h0 => absurd h0 (hCmem b hb).2.1,
      fun a _ b hb h0 => absurd h0 (hCmem b hb).2.1⟩
  · have h : E.defer + nonroot ((y, w) :: rest) ≤ 2 * R.length := by
      simpa [hf, hq] using I.count
    have h1 : nonroot rest ≤ nonroot ((y, w) :: rest) :=
      (List.sublist_cons_self _ _).countP_le
    have h2 : nonroot C ≤ 2 := by
      refine le_trans (List.countP_le_length) ?_
      rw [hC, List.length_mapIdx]
      exact ho
    have h3 : nonroot (rest ++ C) = nonroot rest + nonroot C := List.countP_append
    change E.defer + (if E.forest then nonroot (rest ++ C) else 0) ≤ 2 * (R ++ [(y, w, o)]).length
    rw [ite_eq_left hf, h3, List.length_append, List.length_singleton]
    omega

private lemma inv_drop (H : ℕ) (E : Exp d n) (R : List (Rec d n)) (I : DInv (E, R))
    (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hf : E.forest = true) (ha : ¬ E.accepts H y w) :
    DInv ({ E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 }, R) := by
  have hhead : (y, w) ∈ E.queue := by rw [hq]; exact List.mem_cons_self
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have hne : w.2 ≠ [] := fun h =>
    ha fun w' hw => absurd ⟨w', hw⟩ (I.roots_unused hf (y, w) hhead h)
  have hsub : (daddr ({ E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 },
      R)).Sublist (daddr (E, R)) := by
    simp only [daddr, hf, ite_true, hq, List.map_cons]
    exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  have hfirst := I.roots_first hf
  dsimp only at hfirst
  rw [hq, List.pairwise_cons] at hfirst
  refine
    { acc := I.acc, addr_nodup := I.addr_nodup.sublist hsub
      addr_parent := fun u hu => I.addr_parent u (hsub.subset hu)
      rec_root := I.rec_root, queue_root := fun _ q h => I.queue_root hf q (htail q h)
      bdry_forest := I.bdry_forest, bdry_unused := I.bdry_unused
      roots_unused := fun _ q h => I.roots_unused hf q (htail q h)
      roots_first := fun _ => hfirst.2, count := ?_ }
  have h : E.defer + nonroot ((y, w) :: rest) ≤ 2 * R.length := by simpa [hf, hq] using I.count
  have h1 : nonroot ((y, w) :: rest) = nonroot rest + 1 :=
    List.countP_cons_of_pos (by simpa using hne)
  change E.defer + 1 + (if E.forest then nonroot rest else 0) ≤ 2 * R.length
  rw [ite_eq_left hf]
  omega

private lemma inv_late (E : Exp d n) (R : List (Rec d n)) (I : DInv (E, R))
    (hf : E.forest = false) (conf : Conf (Torus d n)) (cnt : Torus d n → ℕ)
    (X : List (Torus d n × Vtx)) (Y : List (Torus d n)) (hY : ∀ z ∈ Y, ¬ E.used z) :
    DInv ({ E with conf := conf, cnt := cnt, queue := X, bdry := E.bdry ++ Y }, R) := by
  have no : ∀ {P : Prop}, E.forest = true → P := fun h => absurd (h.symm.trans hf) (by decide)
  have haddr : daddr ({ E with conf := conf, cnt := cnt, queue := X, bdry := E.bdry ++ Y }, R)
      = daddr (E, R) := by simp [daddr, hf]
  refine
    { acc := I.acc, addr_nodup := haddr ▸ I.addr_nodup
      addr_parent := fun u hu => I.addr_parent u (haddr ▸ hu)
      rec_root := I.rec_root, queue_root := fun h => no h, bdry_forest := fun h => no h
      bdry_unused := fun z hz => ?_, roots_unused := fun h => no h
      roots_first := fun h => no h, count := ?_ }
  · rcases List.mem_append.1 hz with hz | hz
    · exact I.bdry_unused z hz
    · exact hY z hz
  · have h := I.count
    simpa [hf] using h

private lemma inv_close (E : Exp d n) (R : List (Rec d n)) (I : DInv (E, R)) (hq : E.queue = [])
    (hf : E.forest = true) (X : List (Torus d n × Vtx)) (Y : List (Torus d n)) :
    DInv ({ E with forest := false, queue := X, dfr := Y }, R) := by
  have haddr : daddr ({ E with forest := false, queue := X, dfr := Y }, R) = daddr (E, R) := by
    simp [daddr, hf, hq]
  refine
    { acc := I.acc, addr_nodup := haddr ▸ I.addr_nodup
      addr_parent := fun u hu => I.addr_parent u (haddr ▸ hu)
      rec_root := I.rec_root, queue_root := fun h => absurd h Bool.false_ne_true
      bdry_forest := fun h => absurd h Bool.false_ne_true, bdry_unused := I.bdry_unused
      roots_unused := fun h => absurd h Bool.false_ne_true
      roots_first := fun h => absurd h Bool.false_ne_true, count := ?_ }
  have h := I.count
  simp only [hf, ite_true] at h
  change E.defer + 0 ≤ 2 * R.length
  omega

private lemma inv_grow (E : Exp d n) (R : List (Rec d n)) (I : DInv (E, R)) (hf : E.forest = false)
    (L : List (Torus d n)) (hL : L.Nodup) (hu : ∀ y ∈ L, ¬ E.used y) (Y : List (Torus d n)) :
    DInv ({ E with
      forest := true, queue := L.mapIdx fun i y => (y, (E.trees + i, []))
      dfr := Y, bdry := [], trees := E.trees + L.length }, R) := by
  set C := L.mapIdx fun i y => ((y, (E.trees + i, [])) : Torus d n × Vtx) with hC
  have hCmem : ∀ q ∈ C, q.1 ∈ L ∧ q.2.2 = [] ∧ q.2.1 < E.trees + L.length := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    exact ⟨List.getElem_mem hi, rfl, Nat.add_lt_add_left hi _⟩
  have haddr : daddr (E, R) = R.map fun q => q.2.1 := by simp [daddr, hf]
  have eadd : C.map Prod.snd = (List.range L.length).map fun i => ((E.trees + i, []) : Vtx) := by
    refine List.ext_getElem (by simp [hC]) fun i h1 h2 => ?_
    simp [hC]
  have esite : C.map Prod.fst = L := by
    refine List.ext_getElem (by simp [hC]) fun i h1 h2 => ?_
    simp [hC]
  refine
    { acc := I.acc, addr_nodup := ?_, addr_parent := ?_
      rec_root := fun q h => Nat.lt_add_right _ (I.rec_root q h)
      queue_root := fun _ q h => (hCmem q h).2.2, bdry_forest := fun _ => rfl
      bdry_unused := fun z h => absurd h List.not_mem_nil
      roots_unused := fun _ q h _ => hu _ (hCmem q h).1, roots_first := ?_, count := ?_ }
  · change ((R.map fun q => q.2.1) ++ C.map Prod.snd).Nodup
    rw [List.nodup_append, eadd]
    refine ⟨haddr ▸ I.addr_nodup, List.Nodup.map (fun i j h => by simpa using h) List.nodup_range,
      ?_⟩
    rintro u hu' v hv rfl
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
    obtain ⟨q, hqm, e⟩ := List.mem_map.1 hu'
    have h1 : q.2.1.1 < E.trees := I.rec_root q hqm
    rw [e] at h1
    change E.trees + i < E.trees at h1
    omega
  · intro u hu' hne
    change u ∈ (R.map fun q => q.2.1) ++ C.map Prod.snd at hu'
    rcases List.mem_append.1 hu' with h | h
    · exact I.addr_parent u (haddr ▸ h) hne
    · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 h
      exact absurd (hCmem q hqm).2.1 hne
  · intro _
    have h : C.Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.1 (show (C.map Prod.fst).Pairwise
      (· ≠ ·) by rw [esite]; exact hL)
    exact h.imp_of_mem fun ha _ hab _ => ⟨(hCmem _ ha).2.1, hab⟩
  · have h : E.defer ≤ 2 * R.length := by simpa [hf] using I.count
    have h0 : nonroot C = 0 := by
      refine List.countP_eq_zero.2 fun q hq' => ?_
      simp [(hCmem q hq').2.1]
    change E.defer + nonroot C ≤ 2 * R.length
    omega

open scoped Classical in
private lemma inv_step (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (I : DInv P) :
    DInv (dstep g H P) := by
  obtain ⟨E, R⟩ := P
  unfold dstep
  dsimp only
  split
  · rename_i y w rest hq
    by_cases hf : E.forest = true
    · rw [ite_eq_left hf]
      by_cases ha : E.accepts H y w
      · rw [ite_eq_left ha]
        exact inv_take E R I y w rest hq hf _ (targets_length g E y) _ _
      · rw [ite_eq_right ha]
        exact inv_drop H E R I y w rest hq hf ha
    · rw [ite_eq_right hf]
      refine inv_late E R I (by simpa using hf) _ _ _ _ fun z hz => ?_
      have h := (List.mem_filter.1 hz).2
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h
  · rename_i hq
    split_ifs with hf hb
    · exact inv_close E R I hq hf _ _
    · exact I
    · have hf' : E.forest = false := by simpa using hf
      exact inv_grow E R I hf' _ (List.nodup_dedup _)
        (fun y hy => I.bdry_unused y (List.mem_dedup.1 hy)) _

private lemma inv_run (α : Torus d n →₀ ℕ) (g : ℕ → Drw d) (H k : ℕ) :
    DInv ((dstep g H)^[k] (dstart α)) := by
  induction k with
  | zero => exact inv_start α
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step g H _ ih

/-! ## The states of the records -/

/-- The bits of a state are those read off the records. -/
lemma stateR_snd (H : ℕ) (l : List (Rec d n)) (q : Rec d n) (j : Fin (2 ^ H - 1)) :
    (stateR H l q j).map Prod.snd = (heapR l q j.val).map fun v =>
      (v.1.2.2.1, v.1.2.2.2.1, isFirstR l v.1,
        if gen j.val + 1 < H then (childR l v.1 0).isSome else keptO v.1.2.2 0,
        if gen j.val + 1 < H then (childR l v.1 1).isSome else keptO v.1.2.2 1) := by
  unfold stateR canon forestR
  simp only [id_eq, ite_eq_left j.isLt, Option.map_map]
  refine Option.map_congr fun v _ => ?_
  exact (apply_ite Prod.snd _ _ _).trans (ite_self _)

/-- The renumbered axes are few. -/
private lemma canon_axis {H : ℕ} (F : Forest H) (j : Fin (2 ^ H - 1)) (m : Node H)
    (hm : canon F id j = some m) : m.step.1.val < 2 ^ H := by
  have hj := j.isLt
  have h2 : 0 < 2 ^ H := by positivity
  have key : ∀ (i0 : ℕ) (f : ℕ → Finset (Fin (2 ^ (H + 1)))), i0 ≤ j.val →
      (∀ a, (f a).card ≤ 1) →
      (((Finset.range i0).filter fun i => i ≠ 0).biUnion f).card < 2 ^ H := by
    intro i0 f h0 h1
    have h3 := Finset.card_biUnion_le_card_mul ((Finset.range i0).filter fun i => i ≠ 0) f 1
      fun a _ => h1 a
    have h4 := Finset.card_filter_le (Finset.range i0) fun i => i ≠ 0
    rw [Finset.card_range] at h4
    omega
  unfold canon at hm
  obtain ⟨n0, _, rfl⟩ := Option.map_eq_some_iff.1 hm
  unfold Node.step
  split
  · exact h2
  · dsimp only
    rw [Fin.val_ofNat]
    refine lt_of_le_of_lt (Nat.mod_le _ _) (key _ _ ?_ ?_)
    · split
      · rename_i hs
        have h := Finset.min'_mem _ hs
        rw [Finset.mem_filter, Finset.mem_range] at h
        simp only [id_eq] at h ⊢
        omega
      · exact le_rfl
    · intro a
      cases F (id a) <;> simp

private lemma isState_stateR (H : ℕ) (l : List (Rec d n)) (q : Rec d n) :
    IsState (stateR H l q) := by
  refine ⟨fun k => ?_, fun k m hm => canon_axis _ k m hm⟩
  have hk := k.isLt
  have hsome : (stateR H l q k).isSome = (heapR l q k.val).isSome := by
    have h := congrArg Option.isSome (stateR_snd H l q k)
    simpa only [Option.isSome_map] using h
  rw [hsome]
  split_ifs with h0
  · rw [h0, heapR]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, k.val = i + 1 := ⟨k.val - 1, by omega⟩
  have hp : parent k.val < 2 ^ H - 1 := by unfold parent; omega
  have hg : gen (parent k.val) + 1 < H := by
    have h1 : gen k.val < H := (Nat.log2_lt (by omega)).2 (by omega)
    have h2 : gen k.val = gen (parent k.val) + 1 := by
      have e : parent k.val + 1 = (k.val + 1) / 2 := by unfold parent; omega
      unfold gen
      rw [e]
      conv_lhs => rw [Nat.log2_def]
      rw [ite_eq_left (by omega)]
    have h3 : gen (parent k.val) + 1 = gen k.val := h2.symm
    omega
  have hpar := stateR_snd H l q ⟨parent k.val, hp⟩
  dsimp only at hpar
  have hstep : heapR l q k.val = (heapR l q (parent k.val)).bind fun v =>
      (childR l v.1 (childNo k.val)).map fun c =>
        (c, (v.1.2.2.2.2[childNo k.val]?).map Prod.fst) := by
    rw [hi, heapR]
  rw [hstep]
  cases hs : stateR H l q ⟨parent k.val, hp⟩ with
  | none =>
    rw [hs, Option.map_none, eq_comm, Option.map_eq_none_iff] at hpar
    rw [hpar]
    rfl
  | some m =>
    rw [hs, Option.map_some, eq_comm, Option.map_eq_some_iff] at hpar
    obtain ⟨v, hv, e⟩ := hpar
    rw [hv]
    have hc : childNo k.val = 0 ∨ childNo k.val = 1 := by unfold childNo; omega
    rcases hc with hc | hc <;> simp [hc, Node.kid, ← e, hg]

private lemma first_stateR (H : ℕ) (hH : 1 ≤ H) (l : List (Rec d n)) (q : Rec d n) :
    vR stateFirst (stateR H l q) = if isFirstR l q then 1 else 0 := by
  have h0 : 0 < 2 ^ H - 1 := by
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) hH
    omega
  have h := stateR_snd H l q ⟨0, h0⟩
  dsimp only at h
  rw [heapR, Option.map_some, Option.map_eq_some_iff] at h
  obtain ⟨m, hm, e⟩ := h
  unfold vR
  rw [dite_eq_left (isState_stateR H l q)]
  unfold stateFirst stateRoot ofState
  dsimp only
  rw [dite_eq_left h0, hm]
  simp [Node.first, e]

/-- With distinct addresses, the first records count the sites. -/
private lemma sum_isFirst (l : List (Rec d n)) (h : (l.map fun q => q.2.1).Nodup) :
    (l.map fun q => if isFirstR l q then (1 : ℝ) else 0).sum
      = ((l.map fun q => q.1).toFinset.card : ℝ) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.nodup_append] at h
    have hsome : ∀ y, y ∈ l.map (fun q => q.1) →
        ∃ c, (l.find? fun c => decide (c.1 = y)) = some c := by
      intro y hy
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hy
      exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨q, hq, by simpa using e⟩)
    have hold : ∀ q ∈ l, isFirstR (l ++ [a]) q = isFirstR l q := by
      intro q hq
      obtain ⟨c, hc⟩ := hsome q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)
      unfold isFirstR
      rw [List.find?_append, hc, Option.some_or]
    have hnew : isFirstR (l ++ [a]) a = decide (a.1 ∉ l.map fun q => q.1) := by
      unfold isFirstR
      by_cases ha : a.1 ∈ l.map fun q => q.1
      · obtain ⟨c, hc⟩ := hsome a.1 ha
        have hne : c.2.1 ≠ a.2.1 := h.2.2 _ (List.mem_map.2 ⟨c, List.mem_of_find?_eq_some hc, rfl⟩)
          _ (by simp)
        rw [List.find?_append, hc, Option.some_or, decide_eq_decide]
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨fun e => absurd e hne, fun e => absurd ha e⟩
      · have hn : (l.find? fun c => decide (c.1 = a.1)) = none :=
          List.find?_eq_none.2 fun c hc e =>
            ha (List.mem_map.2 ⟨c, hc, of_decide_eq_true e⟩)
        rw [List.find?_append, hn, decide_eq_decide]
        simp [ha]
    have hset : ((l ++ [a]).map fun q => q.1).toFinset
        = insert a.1 (l.map fun q => q.1).toFinset := by
      ext z
      rw [List.mem_toFinset, Finset.mem_insert, List.mem_toFinset, List.map_append,
        List.mem_append, List.map_singleton, List.mem_singleton]
      exact Or.comm
    have hmap : (l.map fun q => if isFirstR (l ++ [a]) q then (1 : ℝ) else 0)
        = l.map fun q => if isFirstR l q then (1 : ℝ) else 0 :=
      List.map_congr_left fun q hq => by rw [hold q hq]
    rw [List.map_append, List.sum_append, hmap, ih h.1, hset, List.map_singleton,
      List.sum_singleton, hnew]
    by_cases ha : a.1 ∈ l.map fun q => q.1
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
      simp [ha]
    · rw [Finset.card_insert_of_notMem (mt List.mem_toFinset.1 ha)]
      simp [ha]

theorem RecordStmt_holds : RecordStmt := by
  intro d n α H hH g k P
  have I : DInv P := inv_run α g H k
  have hnd : (P.2.map fun q => q.2.1).Nodup :=
    I.addr_nodup.sublist (List.sublist_append_left _ _)
  refine ⟨I.acc, le_trans (Nat.le_add_right _ _) I.count, hnd, fun c hc hne => ?_,
    fun q _ => isState_stateR H P.2 q, ?_⟩
  · have h := I.addr_parent c.2.1
      (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)) hne
    obtain ⟨q, hq, e⟩ := List.mem_map.1 h
    refine ⟨q, hq, ?_⟩
    simp [isChild, e, hne]
  · simp only [first_stateR H hH]
    exact sum_isFirst P.2 hnd

end ArwHighDim.Seeded.Lower.LowerCut
