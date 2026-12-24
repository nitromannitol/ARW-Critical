/-
Heaps of records. A turned pending jump is seen by no record; one appended record enters the heap
below a record at one place at most; every record below `q` is in the heap of `q`, at the torus
point of its place on `ℤ^d`, and the last record at a site carries the stored bit.
-/
import HighDimSeeded.Lower.Proofs.ChildRun
import HighDimSeeded.Lower.Proofs.Shared.HeapState
import HighDimSeeded.Lower.Proofs.Shared.TStep

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (RForest rpos)

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace HeapStep

open ChildPot ChildRun EpochInv

variable {d n : ℕ}

/-! ## A turned jump -/

private lemma turnJ_bits (e : Fin d × Bool) (l : List ((Fin d × Bool) × Bool)) (i : ℕ) :
    (turnJ e i l).map Prod.snd = l.map Prod.snd := by
  induction l generalizing i with
  | nil => simp [turnJ]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases b
    · simp [turnJ, ih]
    · cases i <;> simp [turnJ, ih]

private lemma bits_congr (o o' : Out d) (h : o.2.2.map Prod.snd = o'.2.2.map Prod.snd) (t : ℕ) :
    keptO o t = keptO o' t ∧ rankO o t = rankO o' t := by
  have h1 : ∀ o : Out d, keptO o t = ((o.2.2.map Prod.snd)[t]?).any id := fun o => by
    unfold keptO
    cases h : o.2.2[t]? <;> simp [h]
  have h2 : ∀ o : Out d, rankO o t = (((o.2.2.map Prod.snd).take t).filter id).length := fun o => by
    unfold rankO
    rw [← List.map_take, List.filter_map, List.length_map]
    rfl
  rw [h1, h1, h2, h2, h]
  exact ⟨rfl, rfl⟩

/-- A turn changes only the retained jump with the given number. -/
private lemma turnJ_get (e : Fin d × Bool) (l : List ((Fin d × Bool) × Bool)) (i t : ℕ) :
    (turnJ e i l)[t]? = l[t]? ∨ ((l.take t).filter fun j => j.2).length = i := by
  induction l generalizing i t with
  | nil => simp [turnJ]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases t with
    | zero => cases b <;> cases i <;> simp [turnJ]
    | succ t =>
      cases b
      · simpa [turnJ] using ih i t
      · cases i with
        | zero => simp [turnJ]
        | succ i => simpa [turnJ] using ih i t

lemma turnJ_get_self (e : Fin d × Bool) (l : List ((Fin d × Bool) × Bool)) (t : ℕ)
    (h : (l[t]?).any (fun j => j.2) = true) :
    (turnJ e ((l.take t).filter fun j => j.2).length l)[t]? = some (e, true) := by
  induction l generalizing t with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    cases t with
    | zero =>
      obtain rfl : b = true := by simpa using h
      simp [turnJ]
    | succ t =>
      rw [List.getElem?_cons_succ] at h
      cases b <;> simpa [turnJ] using ih t h

/-! ## What a record sees of a turned list -/

lemma turn_kid (l : List (Rec d n)) (w : Vtx) (e : Fin d × Bool) (v : Rec d n) (t : ℕ) :
    childR (l.map (turnRec w e)) (turnRec w e v) t = (childR l v t).map (turnRec w e)
      ∧ keptO (turnRec w e v).2.2 t = keptO v.2.2 t := by
  have hb : (turnRec w e v).2.2.2.2.map Prod.snd = v.2.2.2.2.map Prod.snd := by
    unfold turnRec
    split_ifs
    exacts [turnJ_bits _ _ _, rfl]
  obtain ⟨hk, hr⟩ := bits_congr _ _ hb t
  refine ⟨?_, hk⟩
  unfold childR
  rw [hk, hr, turnRec_name]
  split_ifs
  · rw [List.find?_map]
    congr 2
    funext c
    simp [turnRec_name]
  · rfl

lemma turn_heap (l : List (Rec d n)) (w : Vtx) (e : Fin d × Bool)
    (hw : ∀ c ∈ l, c.2.1 ≠ w) (q : Rec d n) (hq : q ∈ l) (k : ℕ) :
    heapR (l.map (turnRec w e)) (turnRec w e q) k
      = (heapR l q k).map fun v => (turnRec w e v.1, v.2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [heapR]
    rw [heapR, heapR, ih _ (by unfold parent; omega)]
    cases hu : heapR l q (parent (k + 1)) with
    | none => rfl
    | some v =>
      have hvm : v.1 ∈ l := by
        rcases heapR_mem _ v hu with h | h
        · rwa [h]
        · exact h
      simp only [Option.map_some, Option.bind_some]
      rw [(turn_kid l w e v.1 _).1]
      cases hc : childR l v.1 (childNo (k + 1)) with
      | none => rfl
      | some c =>
        obtain ⟨hkept, hcm, hcn⟩ := childR_some hc
        have hj : ((turnRec w e v.1).2.2.2.2[childNo (k + 1)]?)
            = v.1.2.2.2.2[childNo (k + 1)]? := by
          unfold turnRec
          split_ifs with hv
          swap
          · rfl
          refine (turnJ_get e _ (idxW w) (childNo (k + 1))).resolve_right fun hr => ?_
          replace hr : rankO v.1.2.2 (childNo (k + 1)) = idxW w := hr
          rcases List.eq_nil_or_concat w.2 with h0 | ⟨a, i, h0⟩
          · exact hw v.1 hvm (by rw [hv]; simp [parW, h0, Prod.ext_iff])
          · refine hw c hcm ?_
            rw [hcn]
            unfold childName
            rw [hv, hr]
            simp [parW, idxW, h0, Prod.ext_iff, List.concat_eq_append]
        simp only [Option.map_some, hj]

private lemma turn_rank (w : Vtx) (e : Fin d × Bool) (v : Rec d n) (t : ℕ) :
    rankO (turnRec w e v).2.2 t = rankO v.2.2 t := by
  refine (bits_congr (turnRec w e v).2.2 v.2.2 ?_ t).2
  unfold turnRec
  split_ifs
  exacts [turnJ_bits _ _ _, rfl]

lemma turn_child (w : Vtx) (e : Fin d × Bool) (v : Rec d n) (t : ℕ) :
    childName (turnRec w e v) t = childName v t := by
  unfold childName
  rw [turnRec_name, turn_rank]

lemma turn_sees (l : List (Rec d n)) (w : Vtx) (e : Fin d × Bool)
    (hw : ∀ c ∈ l, c.2.1 ≠ w) (q : Rec d n) (hq : q ∈ l) (H k : ℕ) :
    nameAt (l.map (turnRec w e)) (turnRec w e q) k = nameAt l q k ∧
      realF H (l.map (turnRec w e)) (turnRec w e q) k = realF H l q k := by
  have ho : ∀ v : Rec d n, (turnRec w e v).1 = v.1 ∧ (turnRec w e v).2.2.1 = v.2.2.1 ∧
      (turnRec w e v).2.2.2.1 = v.2.2.2.1 := fun v => by
    unfold turnRec
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hf : ∀ v : Rec d n, isFirstR (l.map (turnRec w e)) (turnRec w e v) = isFirstR l v := by
    intro v
    unfold isFirstR
    rw [List.find?_map, Option.map_map, turnRec_name]
    congr 3
    · funext c
      simp [turnRec_name]
    · congr 2
      funext c
      simp [(ho c).1, (ho v).1]
  constructor
  · unfold nameAt
    rw [turn_heap l w e hw q hq, Option.bind_map]
    congr 1
    funext v
    simp only [Function.comp_apply, (turn_kid l w e v.1 _).2, turn_rank, turnRec_name]
  · unfold realF
    rw [turn_heap l w e hw q hq, Option.map_map]
    congr 2
    funext v
    simp only [Function.comp_apply, ho, hf, (turn_kid l w e v.1 _).1, (turn_kid l w e v.1 _).2,
      Option.isSome_map]

/-! ## One more record -/

private lemma app_childR (l : List (Rec d n)) (c v : Rec d n) (t : ℕ)
    (h : keptO v.2.2 t = true → childName v t ≠ c.2.1) : childR (l ++ [c]) v t = childR l v t := by
  unfold childR
  split_ifs with hk
  · have h1 : ¬ c.2.1 = (v.2.1.1, v.2.1.2 ++ [rankO v.2.2 t]) := fun e => h hk e.symm
    rw [List.find?_append]
    simp [h1]
  · rfl

/-- The only place through depth `H` at which `c` can enter the heap below `q` is `k₀`. -/
def Only (H : ℕ) (l : List (Rec d n)) (q c : Rec d n) (k₀ : ℕ) : Prop :=
  (gen k₀ = H ∨ k₀ = 0) ∧ ∀ j v t, t < 2 → gen j < H → heapR l q j = some v →
    keptO v.1.2.2 t = true → childName v.1 t = c.2.1 → 2 * j + 1 + t = k₀

lemma gen_top (H k : ℕ) : k < 2 ^ (H + 1) - 1 ↔ gen k ≤ H := by
  rw [VStep.gen_lt_iff]
  omega

lemma Only.away {H : ℕ} {l : List (Rec d n)} {q c : Rec d n} {k₀ : ℕ}
    (h : Only H l q c k₀) {j : ℕ} (hj : gen j < H) : j = k₀ → j = 0 := fun e => by
  rcases h.1 with h1 | h1
  · rw [e] at hj
    omega
  · omega

lemma app_heap {H : ℕ} {l : List (Rec d n)} {q c : Rec d n} {k₀ : ℕ}
    (h : Only H l q c k₀) (k : ℕ) (hk : gen k ≤ H) (h0 : k = k₀ → k = 0) :
    heapR (l ++ [c]) q k = heapR l q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [heapR]
    obtain ⟨h1, h2⟩ := two_parent hk0
    have hg := Init.gen_parent hk0
    have hp : gen (parent k) < H := by omega
    rw [← h1, heapR_child _ _ _ _ h2, heapR_child _ _ _ _ h2,
      ih (parent k) (by unfold parent; omega) hp.le (h.away hp)]
    cases hv : heapR l q (parent k) with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      rw [app_childR]
      intro hkept hn
      have e := h.2 _ v _ h2 hp hv hkept hn
      rw [h1] at e
      exact hk0 (h0 e)

lemma app_realF {H : ℕ} {l : List (Rec d n)} {q c : Rec d n} {k₀ : ℕ}
    (h : Only H l q c k₀) (hq : q ∈ l) (k : ℕ) (h0 : k = k₀ → k = 0) :
    realF H (l ++ [c]) q k = realF H l q k := by
  unfold realF
  refine ite_congr rfl (fun hk => ?_) fun _ => rfl
  rw [app_heap h k ((gen_top H k).1 hk) h0]
  refine Option.map_congr fun v hv => ?_
  have hm : v.1 ∈ l := by
    rcases heapR_mem _ v hv with e | e
    · rwa [e]
    · exact e
  have h1 : isFirstR (l ++ [c]) v.1 = isFirstR l v.1 := by
    unfold isFirstR
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨v.1, hm, by simp⟩ :
      (l.find? fun y => decide (y.1 = v.1.1)).isSome)
    rw [List.find?_append, hx, Option.some_or]
  have h2 : ∀ t < 2, gen k + 1 < H → childR (l ++ [c]) v.1 t = childR l v.1 t := by
    intro t ht hg
    refine app_childR l c v.1 t fun hkept hn => ?_
    have e := h.2 k v t ht (by omega) hv hkept hn
    have hg2 := VStep.gen_child k t ht
    rcases h.1 with h3 | h3
    · rw [e] at hg2
      omega
    · omega
  rw [h1]
  split_ifs with hg
  · rw [h2 0 two_pos hg, h2 1 one_lt_two hg]
  · rfl

lemma app_state {H : ℕ} {l : List (Rec d n)} {q c : Rec d n} {k₀ : ℕ}
    (h : Only H l q c k₀) (hq : q ∈ l) : stateR H (l ++ [c]) q = stateR H l q := by
  rw [← rcanon_realF H l q]
  have hb : ∀ j < 2 ^ H - 1, gen j < H := fun j hj => (VStep.gen_lt_iff j H).1 hj
  have hr : ∀ j < 2 ^ H - 1, realF H l q j
      = (heapR (l ++ [c]) q j).map fun v => (v.2.elim 0 (nbr (0 : Site d)),
        bitsR H (l ++ [c]) v.1 j) := fun j hj => by
    rw [← app_realF h hq j (h.away (hb j hj)), realF,
      ite_eq_left ((gen_top H j).2 (hb j hj).le)]
    rfl
  refine (rcanon_of_heap H _ q _ (fun j hj hv => ?_) (fun j hj v hv => ?_)).symm
  · rw [hr j hj, hv, Option.map_none]
  · exact ⟨_, by rw [hr j hj, hv]; rfl, fun _ => rfl⟩

lemma app_name {H : ℕ} {l : List (Rec d n)} {q c : Rec d n} {k₀ : ℕ}
    (h : Only H l q c k₀) (k : ℕ) (hk : k ≠ 0) (hg : gen k ≤ H) :
    nameAt (l ++ [c]) q k = nameAt l q k := by
  have h1 := Init.gen_parent hk
  have hp : gen (parent k) < H := by omega
  unfold nameAt
  rw [app_heap h _ hp.le (h.away hp)]

/-! ## The records of a state of the run -/

lemma childR_of {l : List (Rec d n)} (hN : (l.map fun q => q.2.1).Nodup) {v c : Rec d n}
    {t : ℕ} (hk : keptO v.2.2 t = true) (hc : c ∈ l) (e : c.2.1 = childName v t) :
    childR l v t = some c := by
  unfold childR
  rw [ite_eq_left hk]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, hc, decide_eq_true e⟩ :
    (l.find? fun y : Rec d n => decide (y.2.1 = childName v t)).isSome)
  have h1 := of_decide_eq_true
    (List.find?_some (p := fun y : Rec d n => decide (y.2.1 = childName v t)) hx)
  change (l.find? fun y : Rec d n => decide (y.2.1 = childName v t)) = some c
  rw [hx, List.inj_on_of_nodup_map hN (List.mem_of_find?_eq_some hx) hc (h1.trans e.symm)]

lemma sub_mono' (v : ℕ) : StrictMono (VStep.sub v) := fun _ _ h =>
  add_lt_add_of_lt_of_le h
    (Nat.mul_le_mul_left v (Nat.pow_le_pow_right two_pos (VLawAux.gen_mono h.le)))

variable {P : Exp d n × List (Rec d n)} {A : List (Ent d n) × List ℕ}

/-- The first name in the queue is that of no record. -/
lemma head_new (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup)
    (hf : P.1.forest = true) {y : Torus d n} {w : Vtx} {rest : List (Torus d n × Vtx)}
    (hq : P.1.queue = (y, w) :: rest) : ∀ c ∈ P.2, c.2.1 ≠ w := by
  intro c hc e
  obtain ⟨ev, hev, rfl⟩ := ent_of_rec I hc
  have h1 := (bfs_rec I hf hev (x := (y, w)) (by rw [hq]; exact List.mem_cons_self ..)
    (by rw [e])).1
  rw [← pos_ent I hN hev, e] at h1
  exact lt_irrefl _ h1

/-- The number of a record in the heap of its tree, from its number below `q`. -/
lemma heap_pos (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup)
    {eq : Ent d n} (he : eq ∈ A.1) {j : ℕ} {v : Rec d n × Option (Fin d × Bool)}
    (h : heapR P.2 eq.1 j = some v) : qpos A.1 v.1.2.1 = VStep.sub eq.2.1 j := by
  obtain ⟨ev, hev, e1, e2⟩ := heap_ent I hN he j v h
  rw [← e1, pos_ent I hN hev, e2]

/-- Every record below `q` is in its heap. -/
lemma heap_surj (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup)
    {q : Rec d n} (hq : q ∈ P.2) (s : List ℕ) :
    ∀ c ∈ P.2, c.2.1 = (q.2.1.1, q.2.1.2 ++ s) →
      ∃ j x, heapR P.2 q j = some (c, x) ∧ gen j = s.length := by
  induction s using List.reverseRecOn with
  | nil =>
    intro c hc e
    rw [List.append_nil] at e
    obtain rfl := List.inj_on_of_nodup_map hN hc hq e
    exact ⟨0, none, by simp [heapR], by simp [gen]⟩
  | append_singleton s i ih =>
    intro c hc e
    obtain ⟨ev, hev, rfl⟩ := ent_of_rec I hc
    rcases I.node ev hev with ⟨h0, -⟩ | ⟨p, hp, t, j, ht, hj, -, hw, -⟩
    · simp [e] at h0
    have e' := hw.symm.trans e
    rw [Prod.mk.injEq, ← List.append_assoc] at e'
    obtain ⟨j0, x, h1, h2⟩ :=
      ih p.1 (rec_of_ent I hp) (Prod.ext e'.1 (List.append_inj' e'.2 rfl).1)
    have ht2 : t < 2 := by
      have := I.len p hp
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 ht
      omega
    have hc' := childR_of hN ((keptO_iff _ _).2 ⟨j, ht, hj⟩) hc hw
    refine ⟨2 * j0 + 1 + t, (p.1.2.2.2.2[t]?).map Prod.fst, ?_, ?_⟩
    · rw [heapR_child _ _ _ _ ht2, h1]
      simp [hc']
    · rw [VStep.gen_child j0 t ht2, h2, List.length_append, List.length_singleton]

/-- The site of the child through a slot is the target of its jump. -/
private lemma kid_site (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup)
    {v c : Rec d n} (hv : v ∈ P.2) (hc : c ∈ P.2) {t : ℕ} (ht : t < 2)
    (hk : keptO v.2.2 t = true) (e : c.2.1 = childName v t) :
    ∃ j, v.2.2.2.2[t]? = some j ∧ c.1 = tstep v.1 j.1 := by
  obtain ⟨ev, hev, rfl⟩ := ent_of_rec I hc
  rcases I.node ev hev with ⟨h0, -⟩ | ⟨p, hp, s, j, hs, hj, hy, hw, -⟩
  · simp [e, childName] at h0
  have e' := hw.symm.trans e
  rw [childName, Prod.mk.injEq] at e'
  obtain ⟨e1, e2⟩ := List.append_inj' e'.2 rfl
  obtain rfl := List.inj_on_of_nodup_map hN (rec_of_ent I hp) hv (Prod.ext e'.1 e1)
  have hs2 : s < 2 := by
    have := I.len p hp
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hs
    omega
  obtain rfl := rank_inj p.1.2.2 hs2 ht ((keptO_iff _ _).2 ⟨j, hs, hj⟩) hk (by simpa using e2)
  exact ⟨j, hs, hy⟩

/-! ## The place of a record and the old bit -/

lemma cast_inj' {H : ℕ} (hn : H ≤ n) {a b : Site d} (ha : ∀ i, |a i| ≤ H)
    (hb : ∀ i, |b i| ≤ H) (h : (Ideal.castT a : Torus d n) = Ideal.castT b) : a = b := by
  funext i
  have h1 := congrFun h i
  simp only [Ideal.castT] at h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := abs_le.1 (ha i)
  have h3 := abs_le.1 (hb i)
  have h4 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 (by push_cast; omega))
  omega

/-- The site of a record of the heap is the torus point of its place on `ℤ^d`. -/
lemma heap_site (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup) {H : ℕ}
    {q : Rec d n} (hq : q ∈ P.2) (j : ℕ) : ∀ v x, heapR P.2 q j = some (v, x) → gen j ≤ H →
      v.1 = q.1 + Ideal.castT (rpos (realF H P.2 q) j)
        ∧ ∀ i, |rpos (realF H P.2 q) j i| ≤ gen j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro v x hv hg
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [heapR, Option.some.injEq, Prod.mk.injEq] at hv
      have h0 : Ideal.castT (0 : Site d) = (0 : Torus d n) := by funext i; simp [Ideal.castT]
      simp [rpos, h0, hv.1]
    obtain ⟨h1, h2⟩ := two_parent hj0
    have hv' := hv
    rw [← h1, heapR_child _ _ _ _ h2] at hv'
    obtain ⟨u, hu, hv'⟩ := Option.bind_eq_some_iff.1 hv'
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 hv'
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, hx⟩ := e
    obtain ⟨hk, hcm, hcn⟩ := childR_some hc
    have hum : u.1 ∈ P.2 := by
      rcases heapR_mem _ u hu with e | e
      · rwa [e]
      · exact e
    obtain ⟨a, ha, hsite⟩ := kid_site I hN hum hcm h2 hk hcn
    rw [ha, Option.map_some] at hx
    have hg' := Init.gen_parent hj0
    obtain ⟨hs, hb⟩ := ih (parent j) (by unfold parent; omega) u.1 u.2 hu (by omega)
    have hp : rpos (realF H P.2 q) j
        = rpos (realF H P.2 q) (parent j) + nbr (0 : Site d) a.1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [rpos, realF, ite_eq_left ((gen_top H _).2 hg), hv, ← hx]
      rfl
    rw [hp]
    refine ⟨by rw [hsite, hs, tstep_eq_add, add_assoc, ← tstep_eq_add, Ideal.tstep_castT],
      fun i => ?_⟩
    have h1' : |nbr (0 : Site d) a.1 i| ≤ 1 := by
      simp only [nbr, Function.update_apply, Pi.zero_apply]
      split_ifs <;> simp
    have h2' := hb i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by omega)

/-- The last record at a site is the one with the largest number in a heap which holds them
all. -/
lemma lastNew_max (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup)
    {eq : Ent d n} (he : eq ∈ A.1) {y : Torus d n} {i : ℕ}
    (htree : ∀ c ∈ P.2, c.1 = y → c.2.1.1 = i) {j : ℕ} {v : Rec d n} {x : Option (Fin d × Bool)}
    (hv : heapR P.2 eq.1 j = some (v, x)) (hvm : v ∈ P.2) (hvy : v.1 = y)
    (hall : ∀ c ∈ P.2, c.1 = y → ∃ k x, heapR P.2 eq.1 k = some (c, x) ∧ k ≤ j) :
    lastNew P.2 y = some v.2.2.2.1 := by
  have hp : (P.2.filter fun c => decide (c.1 = y)).Pairwise
      fun a b => qpos A.1 a.2.1 < qpos A.1 b.2.1 := by
    have h1 : (P.2.filter fun c => decide (c.2.1.1 = i)).Pairwise
        fun a b => qpos A.1 a.2.1 < qpos A.1 b.2.1 := by
      have := (List.pairwise_append.1 (I.srt i)).1
      rw [List.pairwise_map] at this
      rw [I.recs, List.filter_map, List.pairwise_map]
      refine this.imp_of_mem fun {a b} ha hb h => ?_
      rwa [pos_ent I hN (List.mem_of_mem_filter ha), pos_ent I hN (List.mem_of_mem_filter hb)]
    have h2 : (P.2.filter fun c => decide (c.1 = y))
        = (P.2.filter fun c => decide (c.2.1.1 = i)).filter fun c => decide (c.1 = y) := by
      rw [List.filter_filter]
      refine List.filter_congr fun c hc => ?_
      by_cases h : c.1 = y
      · simp [h, htree c hc h]
      · simp [h]
    rw [h2]
    exact h1.filter _
  have hv' : v ∈ P.2.filter fun c => decide (c.1 = y) :=
    List.mem_filter.2 ⟨hvm, decide_eq_true hvy⟩
  have hne := List.ne_nil_of_mem hv'
  have hc := List.mem_filter.1 (List.getLast_mem hne)
  obtain ⟨k, x', hk, hkj⟩ := hall _ hc.1 (of_decide_eq_true hc.2)
  have e : v = (P.2.filter fun c => decide (c.1 = y)).getLast hne := by
    rw [← List.dropLast_append_getLast hne] at hp hv'
    rcases List.mem_append.1 hv' with h | h
    · have hlt := (List.pairwise_append.1 hp).2.2 v h _ (List.mem_singleton_self _)
      rw [heap_pos I hN he hv, heap_pos I hN he hk] at hlt
      have := (sub_mono' _).lt_iff_lt.1 hlt
      omega
    · exact List.mem_singleton.1 h
  unfold lastNew
  rw [List.getLast?_eq_some_getLast hne, ← e]
  rfl

end HeapStep

end ArwHighDim.Seeded.Lower.LowerCut
