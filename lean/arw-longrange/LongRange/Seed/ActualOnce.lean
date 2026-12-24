/-
Along the exploration no place and no address is read twice.
-/
import LongRange.Seed.ActualRead

set_option autoImplicit false

open ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-! ## No place and no address is read twice -/

def addrs (S : State d) : List (List (Fin 2)) := S.1.1.map Visit.addr ++ S.1.2.map Prod.fst

/-- The number of the next bit, and of the next unused direction. -/
def nxt (S : State d) (x : Site d) : ℕ := (found S x).elim 0 fun _ => S.2 x

def used (S : State d) (x : Site d) : ℕ := (found S x).elim 0 fun v => S.2 x - v.bit.toNat

structure Good (S : State d) : Prop where
  nodup : (addrs S).Nodup
  parent : ∀ u ∈ addrs S, u ≠ [] → u.dropLast ∈ S.1.1.map Visit.addr
  depth : ∀ u ∈ addrs S, u.length ≤ S.1.1.length
  bit_le : ∀ x v, found S x = some v → v.bit.toNat ≤ S.2 x

structure Later (S T : State d) : Prop where
  done : ∀ u ∈ S.1.1.map Visit.addr, u ∈ T.1.1.map Visit.addr
  nxt : ∀ x, nxt S x ≤ nxt T x
  used : ∀ x, used S x ≤ used T x

lemma good_start : Good (start : State d) :=
  ⟨by simp [addrs, start], by simp [addrs, start], by simp [addrs, start],
    by simp [found, start]⟩

/-- One visit, at the head `(w, x)`. -/
lemma good_step (o : Site d → Bool) (b : Site d → ℕ → Bool) (e : Site d → ℕ → ℕ → Site d)
    (S : State d) (G : Good S) :
    Good (vstep o b e S) ∧ Later S (vstep o b e S) ∧
      ∀ w x rest, S.1.2 = (w, x) :: rest → w ∈ (vstep o b e S).1.1.map Visit.addr ∧
        _root_.ArwLongrange.StageB.Actual.nxt (vstep o b e S) x = idx o S w x + 1 ∧
        _root_.ArwLongrange.StageB.Actual.used (vstep o b e S) x
          = idx o S w x - (oldBit o S w x).toNat
            + (1 + (oldBit o S w x).toNat - (b x (idx o S w x)).toNat) := by
  obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, n⟩ := S
  · exact ⟨G, ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl⟩, fun _ _ _ h => by simp at h⟩
  set S : State d := ((done, (w, x) :: rest), n) with hS
  set k := idx o S w x with hk
  set old := oldBit o S w x with hold
  set T := vstep o b e S with hT
  have T1 : T.1.1 = ⟨w, x, b x k⟩ :: done := rfl
  have T2 : T.1.2 = rest ++ kids e w x old (b x k) k := rfl
  have T3 : T.2 = Function.update n x (k + 1) := rfl
  have hold1 := Bool.toNat_le old
  have hnew := Bool.toNat_le (b x k)
  have hfound : ∀ y, found T y = if y = x then some ⟨w, x, b x k⟩ else found S y := by
    intro y
    rw [found, T1, List.find?_cons]
    by_cases h : y = x
    · simp [h]
    · simp [h, Ne.symm h, found, hS]
  have hkv : ∀ v, found S x = some v → k = S.2 x ∧ old = v.bit := fun v hv => by
    rw [hk, hold, idx, oldBit, hv]
    exact ⟨rfl, rfl⟩
  have hk0 : found S x = none → k = old.toNat := fun hv => by
    rw [hk, hold, idx, hv]
    rfl
  have hok : old.toNat ≤ k := by
    cases hv : found S x with
    | none => rw [hk0 hv]
    | some v => rw [(hkv v hv).1, (hkv v hv).2]
                exact G.bit_le x v hv
  have hnx : _root_.ArwLongrange.StageB.Actual.nxt T x = k + 1 := by
    simp [_root_.ArwLongrange.StageB.Actual.nxt, hfound, T3]
  have hux : _root_.ArwLongrange.StageB.Actual.used T x
      = k - old.toNat + (1 + old.toNat - (b x k).toNat) := by
    simp [_root_.ArwLongrange.StageB.Actual.used, hfound, T3]
    omega
  have hw : w ∉ done.map Visit.addr := fun h => by
    have := (List.nodup_append.1 G.nodup).2.2 w h w (by simp [hS])
    exact this rfl
  set new := (kids e w x old (b x k) k).map Prod.fst with hnewdef
  have hmem : ∀ u ∈ new, ∃ i < 2, u = w ++ [Fin.ofNat 2 i] := fun u hu => by
    simp only [hnewdef, kids, List.map_map, List.mem_map, List.mem_range,
      Function.comp_apply] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact ⟨i, by omega, rfl⟩
  have hperm : (addrs T).Perm (addrs S ++ new) := by
    simp only [addrs, T1, T2, List.map_cons, List.map_append, ← hnewdef, hS, List.append_assoc,
      List.cons_append]
    exact List.perm_middle.symm
  have hndn : new.Nodup := by
    rw [hnewdef, kids, List.map_map]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    have h' := congrArg Fin.val (List.singleton_inj.1 (List.append_cancel_left h))
    simp only [Fin.val_ofNat] at h'
    omega
  have hTmem : ∀ u ∈ addrs T, u ∈ addrs S ∨ u ∈ new := fun u hu =>
    List.mem_append.1 (hperm.mem_iff.1 hu)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun w' x' rest' h => ?_⟩
  · refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨G.nodup, hndn, fun u hu v hv h => ?_⟩)
    obtain ⟨i, -, rfl⟩ := hmem v hv
    subst h
    have := G.parent _ hu (by simp)
    rw [List.dropLast_concat] at this
    exact hw this
  · intro u hu hne
    rw [T1, List.map_cons, List.mem_cons]
    rcases hTmem u hu with h | h
    · exact Or.inr (G.parent u h hne)
    · obtain ⟨i, -, rfl⟩ := hmem u h
      exact Or.inl List.dropLast_concat
  · intro u hu
    rw [T1, List.length_cons]
    rcases hTmem u hu with h | h
    · exact (G.depth u h).trans (Nat.le_succ _)
    · obtain ⟨i, -, rfl⟩ := hmem u h
      have := G.depth w (by simp [addrs, hS])
      simpa using this
  · intro y v hv
    rw [hfound] at hv
    rw [T3]
    split at hv
    · rename_i h
      subst h
      cases hv
      rw [Function.update_self]
      change (b y k).toNat ≤ k + 1
      omega
    · rename_i h
      rw [Function.update_of_ne h]
      exact G.bit_le y v hv
  · intro u hu
    rw [T1, List.map_cons]
    exact List.mem_cons_of_mem _ hu
  · intro y
    by_cases h : y = x
    · rw [h, hnx, _root_.ArwLongrange.StageB.Actual.nxt]
      cases hv : found S x with
      | none => exact Nat.zero_le _
      | some v => simp only [Option.elim, (hkv v hv).1]; exact Nat.le_succ _
    · refine le_of_eq ?_
      simp only [_root_.ArwLongrange.StageB.Actual.nxt, hfound, ite_eq_right h, T3,
        Function.update_of_ne h, hS]
  · intro y
    by_cases h : y = x
    · rw [h, hux, _root_.ArwLongrange.StageB.Actual.used]
      cases hv : found S x with
      | none => exact Nat.zero_le _
      | some v =>
        simp only [Option.elim, ← (hkv v hv).2]
        exact le_trans (le_of_eq (by rw [(hkv v hv).1])) (Nat.le_add_right _ _)
    · refine le_of_eq ?_
      simp only [_root_.ArwLongrange.StageB.Actual.used, hfound, ite_eq_right h, T3,
        Function.update_of_ne h, hS]
  · rw [hS] at h
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    exact ⟨by rw [T1]; simp, hnx, hux⟩

lemma recon_good (v : ℕ → Mark d) (m : ℕ) : Good (recon v m) := by
  induction m with
  | zero => exact good_start
  | succ m ih => exact (good_step _ _ _ _ ih).1

lemma recon_later (v : ℕ → Mark d) (m m' : ℕ) (h : m ≤ m') : Later (recon v m) (recon v m') := by
  induction m', h using Nat.le_induction with
  | base => exact ⟨fun _ h => h, fun _ => le_rfl, fun _ => le_rfl⟩
  | succ m' _ ih =>
    have s := (good_step (fun _ => (v (4 * m')).1) (fun _ _ => (v (4 * m' + 1)).2.1)
      (fun _ _ i => (v (4 * m' + 2 + i)).2.2) _ (recon_good v m')).2.1
    exact ⟨fun u hu => s.done u (ih.done u hu), fun x => (ih.nxt x).trans (s.nxt x),
      fun x => (ih.used x).trans (s.used x)⟩

lemma nxt_le (o : Site d → Bool) (S : State d) (w : List (Fin 2)) (x : Site d) :
    nxt S x ≤ idx o S w x := by
  unfold nxt idx
  cases found S x
  · exact Nat.zero_le _
  · exact le_rfl

lemma used_le (o : Site d → Bool) (S : State d) (w : List (Fin 2)) (x : Site d) :
    used S x ≤ idx o S w x - (oldBit o S w x).toNat := by
  unfold used idx oldBit
  cases found S x
  · exact Nat.zero_le _
  · exact le_rfl

lemma slot_spec {S : State d} {o new : Bool} {j : ℕ} {q : Place d × Addr}
    (h : slot S o new j = some q) : ∃ w x rest, S.1.2 = (w, x) :: rest ∧
      ((j = 0 ∧ found S x = none ∧ q = (.inl x, (w, 0))) ∨
       (j = 1 ∧ q = (.inr (x, .inl (idx (fun _ => o) S w x)), (w, 1))) ∨
       ∃ i, j = i + 2 ∧ i < 1 + (oldBit (fun _ => o) S w x).toNat - new.toNat ∧
         q = (.inr (x, .inr (idx (fun _ => o) S w x - (oldBit (fun _ => o) S w x).toNat + i)),
           (w ++ [Fin.ofNat 2 i], 2))) := by
  obtain ⟨⟨w, x⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rest, hq⟩ := List.head?_eq_some_iff.1 hc
  refine ⟨w, x, rest, hq, ?_⟩
  dsimp only at h
  split_ifs at h with h0 hf h1 hi
  · exact Or.inl ⟨h0, hf.1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h1, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr ⟨j - 2, by omega, hi, (Option.some.inj h).symm⟩)

end ArwLongrange.StageB.Actual
