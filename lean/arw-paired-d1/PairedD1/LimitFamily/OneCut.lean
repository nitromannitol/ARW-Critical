/-
Lines 942-946: one cut of the discrete system. The cut input is the
least `s` with `H s + J (s - H s) >= 0`, and the responses of the interval are those of the two
portions.

Everything follows from one equivalence: two configurations on adjacent blocks are a supersolution
of the whole interval exactly when each is a supersolution of its block, with what the other sends
as inside input.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LeastExistence

open MeasureTheory ArwStacks ArwDensity

namespace ArwHyper

namespace L2aAux

lemma count_mono_le {α : Type*} (s : ℤ → α) (S : Set α) : Monotone (count s S) := by
  intro x y h
  unfold ArwStacks.count
  refine sub_le_sub
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h) fun k _ _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left h) fun k _ _ => ?_) <;>
    split_ifs <;> norm_num

lemma dep_mono_le {V : Type*} (b : Bits V) {z z' : V → ℤ} (h : z ≤ z') : dep b z ≤ dep b z' := by
  intro i
  simp only [dep, bit, Pi.sub_apply]
  rcases Int.lt_or_eq_of_le (h i) with e | e
  · split_ifs <;> omega
  · rw [e]

lemma arr_mono_le {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*} (net : Net V A)
    (e : Dirs A) {y y' : V → ℤ} (h : y ≤ y') (j : V) : net.arr e y j ≤ net.arr e y' j :=
  Finset.sum_le_sum fun i _ => count_mono_le _ _ (h i)

/-- The source of the sites `u+1, ..., u+m` with the inputs `a` and `c`. -/
noncomputable def src (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ := fun i =>
  balanced (lam.rho) θ (u + 1 + i.1) + (if i.1 = 0 then a else 0)
    + (if i.1 + 1 = m then c else 0)

lemma sol_eq (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    sol lam θ ω u m a c = (lineZ m).ysol (restr u m ω) (src lam θ u m a c) := rfl

lemma src_mono (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) {a c a' c' : ℤ} (ha : a ≤ a') (hc : c ≤ c') :
    src lam θ u m a c ≤ src lam θ u m a' c' := by
  intro i
  refine add_le_add (add_le_add le_rfl ?_) ?_ <;> split_ifs <;> first | exact le_rfl | assumption

/-- The jumps to the left from the first site, at a configuration `z` of arrivals. -/
noncomputable def outL (ω : LineEnv) (u : ℤ) (m : ℕ) (z : Fin m → ℤ) : ℤ :=
  if h : 0 < m then count (ω.1 (u + 1)) {false} (dep (restr u m ω).2 z ⟨0, h⟩) else 0

/-- The jumps to the right from the last site. -/
noncomputable def outR (ω : LineEnv) (u : ℤ) (m : ℕ) (z : Fin m → ℤ) : ℤ :=
  if h : 0 < m then
    count (ω.1 (u + m)) {true} (dep (restr u m ω).2 z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩)
  else 0

lemma outL_mono (ω : LineEnv) (u : ℤ) (m : ℕ) : Monotone (outL ω u m) := by
  intro z z' h
  unfold outL
  split
  · exact count_mono_le _ _ (dep_mono_le _ h _)
  · exact le_rfl

lemma outR_mono (ω : LineEnv) (u : ℤ) (m : ℕ) : Monotone (outR ω u m) := by
  intro z z' h
  unfold outR
  split
  · exact count_mono_le _ _ (dep_mono_le _ h _)
  · exact le_rfl

lemma head_iff (m : ℕ) (i j : Fin m) (a : Bool) :
    (lineZ m).head i a = some j ↔ cond a (j.1 = i.1 + 1) (j.1 + 1 = i.1) := by
  cases a
  · simp only [lineZ, Bool.cond_false]
    split
    · simp only [reduceCtorEq, false_iff]; omega
    · rw [Option.some_inj, Fin.ext_iff]; simp only []; omega
  · simp only [lineZ, Bool.cond_true]
    split
    · rw [Option.some_inj, Fin.ext_iff]; exact eq_comm
    · have := j.2
      simp only [reduceCtorEq, false_iff]; omega

lemma count_empty {α : Type*} (s : ℤ → α) (ℓ : ℤ) : count s ∅ ℓ = 0 := by
  simp [ArwStacks.count]

section Blocks

variable (ω : LineEnv) (u : ℤ) (k l : ℕ)

lemma restr_left_fst (i : Fin k) :
    (restr u (k + l) ω).1 (Fin.castAdd l i) = (restr u k ω).1 i := rfl

lemma restr_right_fst (i : Fin l) :
    (restr u (k + l) ω).1 (Fin.natAdd k i) = (restr (u + k) l ω).1 i := by
  funext q
  simp only [restr, Fin.val_natAdd]
  push_cast; ring

lemma dep_left (z : Fin (k + l) → ℤ) (i : Fin k) :
    dep (restr u (k + l) ω).2 z (Fin.castAdd l i)
      = dep (restr u k ω).2 (fun j => z (Fin.castAdd l j)) i := rfl

lemma dep_right (z : Fin (k + l) → ℤ) (i : Fin l) :
    dep (restr u (k + l) ω).2 z (Fin.natAdd k i)
      = dep (restr (u + k) l ω).2 (fun j => z (Fin.natAdd k j)) i := by
  have e : (restr u (k + l) ω).2 (Fin.natAdd k i) = (restr (u + k) l ω).2 i := by
    funext q
    simp only [restr, Fin.val_natAdd]
    push_cast; ring
  simp only [dep, bit, Pi.sub_apply, e]

/-- Arrivals in the left block: from inside, and at its last site from the right block. -/
lemma arr_left (hl : 0 < l) (z : Fin (k + l) → ℤ) (j : Fin k) :
    (lineZ (k + l)).arr (restr u (k + l) ω).1 (dep (restr u (k + l) ω).2 z) (Fin.castAdd l j)
      = (lineZ k).arr (restr u k ω).1
          (dep (restr u k ω).2 fun i => z (Fin.castAdd l i)) j
        + if j.1 + 1 = k then outL ω (u + k) l (fun i => z (Fin.natAdd k i)) else 0 := by
  unfold Net.arr
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hs : {a : Bool | (lineZ (k + l)).head (Fin.castAdd l i) a = some (Fin.castAdd l j)}
        = {a | (lineZ k).head i a = some j} := by
      ext a
      simp only [Set.mem_ofPred_eq, head_iff, Fin.val_castAdd]
    rw [hs, dep_left, restr_left_fst]
  · have hs : ∀ i : Fin l,
        {a : Bool | (lineZ (k + l)).head (Fin.natAdd k i) a = some (Fin.castAdd l j)}
          = if i = ⟨0, hl⟩ ∧ j.1 + 1 = k then {false} else ∅ := by
      intro i
      have := j.2
      have hi : i = ⟨0, hl⟩ ↔ i.1 = 0 := Fin.ext_iff
      ext a
      cases a <;> simp only [Set.mem_ofPred_eq, head_iff, Fin.val_castAdd, Fin.val_natAdd, hi,
        Bool.cond_false, Bool.cond_true] <;> split_ifs <;>
        simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, Bool.true_eq_false,
          iff_false, iff_true] <;> omega
    simp only [hs, dep_right, restr_right_fst]
    by_cases h : j.1 + 1 = k
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
      · rw [ite_eq_left ⟨rfl, h⟩, outL, dite_eq_left hl]
        congr 1
        simp [restr]
      · intro i _ hi
        rw [ite_eq_right fun e => hi e.1, count_empty]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun e => h e.2, count_empty]

/-- Arrivals in the right block: from inside, and at its first site from the left block. -/
lemma arr_right (hk : 0 < k) (z : Fin (k + l) → ℤ) (j : Fin l) :
    (lineZ (k + l)).arr (restr u (k + l) ω).1 (dep (restr u (k + l) ω).2 z) (Fin.natAdd k j)
      = (lineZ l).arr (restr (u + k) l ω).1
          (dep (restr (u + k) l ω).2 fun i => z (Fin.natAdd k i)) j
        + if j.1 = 0 then outR ω u k (fun i => z (Fin.castAdd l i)) else 0 := by
  unfold Net.arr
  rw [Fin.sum_univ_add, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hs : {a : Bool | (lineZ (k + l)).head (Fin.natAdd k i) a = some (Fin.natAdd k j)}
        = {a | (lineZ l).head i a = some j} := by
      ext a
      cases a <;> simp only [Set.mem_ofPred_eq, head_iff, Fin.val_natAdd, Bool.cond_false,
        Bool.cond_true] <;> omega
    rw [hs, dep_right, restr_right_fst]
  · have hs : ∀ i : Fin k,
        {a : Bool | (lineZ (k + l)).head (Fin.castAdd l i) a = some (Fin.natAdd k j)}
          = if i = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ∧ j.1 = 0 then {true} else ∅ := by
      intro i
      have := i.2
      have hi : i = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ↔ i.1 = k - 1 := Fin.ext_iff
      ext a
      cases a <;> simp only [Set.mem_ofPred_eq, head_iff, Fin.val_castAdd, Fin.val_natAdd, hi,
        Bool.cond_false, Bool.cond_true] <;> split_ifs <;>
        simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, Bool.false_eq_true,
          iff_false, iff_true] <;> omega
    simp only [hs, dep_left, restr_left_fst]
    by_cases h : j.1 = 0
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k)]
      · rw [ite_eq_left ⟨rfl, h⟩, outR, dite_eq_left hk]
        congr 1
        have e : u + 1 + ((k - 1 : ℕ) : ℤ) = u + k := by omega
        simp [restr, e]
      · intro i _ hi
        rw [ite_eq_right fun e => hi e.1, count_empty]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun e => h e.2, count_empty]

end Blocks

/-- Two configurations on adjacent blocks are a supersolution of the whole interval exactly when
each is one for its block, with what the other sends as inside input. -/
lemma super_append (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (a c : ℤ) (z : Fin (k + l) → ℤ) :
    (lineZ (k + l)).Super (restr u (k + l) ω) (src lam θ u (k + l) a c) z ↔
      (lineZ k).Super (restr u k ω)
          (src lam θ u k a (outL ω (u + k) l fun i => z (Fin.natAdd k i)))
          (fun i => z (Fin.castAdd l i)) ∧
        (lineZ l).Super (restr (u + k) l ω)
          (src lam θ (u + k) l (outR ω u k fun i => z (Fin.castAdd l i)) c)
          (fun i => z (Fin.natAdd k i)) := by
  have hL : ∀ (j : Fin k) (v : ℤ), src lam θ u (k + l) a c (Fin.castAdd l j)
      + (if j.1 + 1 = k then v else 0) = src lam θ u k a v j := by
    intro j v
    have h1 : ¬ j.1 + 1 = k + l := by have := j.2; omega
    simp only [src, Fin.val_castAdd, ite_eq_right h1, add_zero]
  have hR : ∀ (j : Fin l) (x : ℤ), src lam θ u (k + l) a c (Fin.natAdd k j)
      + (if j.1 = 0 then x else 0) = src lam θ (u + k) l x c j := by
    intro j x
    have h1 : ¬ k + j.1 = 0 := by omega
    have h2 : (k + j.1 + 1 = k + l) = (j.1 + 1 = l) := propext (by omega)
    have h3 : u + 1 + ((k + j.1 : ℕ) : ℤ) = u + k + 1 + j.1 := by push_cast; ring
    simp only [src, Fin.val_natAdd, ite_eq_right h1, h2, h3]
    ring
  unfold Net.Super
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [arr_left ω u k l hl, ← hL, add_assoc, add_comm ((lineZ k).arr _ _ _)]
  · rw [arr_right ω u k l hk, ← hR, add_assoc, add_comm ((lineZ l).arr _ _ _)]

lemma super_anti {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*} (net : Net V A)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {ω : Env A} {t t' z : V → ℤ} (h : t ≤ t') (hz : net.Super ω t' z) : net.Super ω t z :=
  fun j => (add_le_add (h j) le_rfl).trans (hz j)

lemma super_inf {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*} (net : Net V A)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {ω : Env A} {t z z' : V → ℤ} (hz : net.Super ω t z) (hz' : net.Super ω t z') :
    net.Super ω t (z ⊓ z') := fun j =>
  le_inf
    ((add_le_add le_rfl (arr_mono_le net _ (dep_mono_le _ inf_le_left) j)).trans (hz j))
    ((add_le_add le_rfl (arr_mono_le net _ (dep_mono_le _ inf_le_right) j)).trans (hz' j))

lemma respI_fst (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) {m : ℕ} (hm : 0 < m) (a c : ℤ) :
    (respI lam θ ω u m a c).1
      = a - outL ω u m ((lineZ m).zsol (restr u m ω) (src lam θ u m a c)) := by
  simp only [respI, resp, dite_eq_left hm, Int.floor_intCast, outL, sol_eq, Net.ysol]

lemma respI_snd (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) {m : ℕ} (hm : 0 < m) (a c : ℤ) :
    (respI lam θ ω u m a c).2
      = c - outR ω u m ((lineZ m).zsol (restr u m ω) (src lam θ u m a c)) := by
  simp only [respI, resp, dite_eq_left hm, Int.floor_intCast, outR, sol_eq, Net.ysol]

lemma resp_eq (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) {m : ℕ} (hm : 0 < m) (a c : ℤ) :
    resp lam θ ω u m a c
      = (((respI lam θ ω u m a c).1 : ℝ), ((respI lam θ ω u m a c).2 : ℝ)) := by
  simp only [respI, resp, dite_eq_left hm, Int.floor_intCast]

/-- The discrete cut at one environment in which every line system has a least solution. -/
theorem cut_of_least (lam : Model) (θ : ℝ) (ω : LineEnv)
    (hex : ∀ (u : ℤ) (m : ℕ) (t : Fin m → ℤ),
      IsLeast {z | (lineZ m).Super (restr u m ω) t z} ((lineZ m).zsol (restr u m ω) t))
    (u : ℤ) (k m : ℕ) (hk : 0 < k) (hkm : k < m) (a c : ℤ) :
    let s := (cutInt lam θ ω u k m a c).1
    let h := (cutInt lam θ ω u k m a c).2
    let H : ℤ → ℤ := fun v => (respI lam θ ω u k a v).2
    IsLeast {v : ℤ | 0 ≤ H v + (respI lam θ ω (u + k) (m - k) (v - H v) c).1} s ∧
      H s = h ∧
      H s + (respI lam θ ω (u + k) (m - k) (s - H s) c).1 = 0 ∧
      resp lam θ ω u m a c
        = ((resp lam θ ω u k a s).1, (resp lam θ ω (u + k) (m - k) (s - h) c).2) := by
  obtain ⟨l, rfl⟩ : ∃ l, m = k + l := ⟨m - k, by omega⟩
  have hl : 0 < l := by omega
  have hkl : 0 < k + l := by omega
  rw [Nat.add_sub_cancel_left]
  set z := (lineZ (k + l)).zsol (restr u (k + l) ω) (src lam θ u (k + l) a c) with hz
  set zL : Fin k → ℤ := fun i => z (Fin.castAdd l i) with hzL
  set zR : Fin l → ℤ := fun i => z (Fin.natAdd k i) with hzR
  set s := outL ω (u + k) l zR with hs
  set r := outR ω u k zL with hr
  have hmin := hex u (k + l) (src lam θ u (k + l) a c)
  rw [← hz] at hmin
  have hsup := (super_append lam θ ω u hk hl a c z).1 hmin.1
  -- what two block supersolutions give for the least solution of the whole
  have below : ∀ (wL : Fin k → ℤ) (wR : Fin l → ℤ),
      (lineZ k).Super (restr u k ω) (src lam θ u k a (outL ω (u + k) l wR)) wL →
      (lineZ l).Super (restr (u + k) l ω) (src lam θ (u + k) l (outR ω u k wL) c) wR →
      zL ≤ wL ∧ zR ≤ wR := by
    intro wL wR h1 h2
    have h : (lineZ (k + l)).Super (restr u (k + l) ω) (src lam θ u (k + l) a c)
        (Fin.append wL wR) := by
      rw [super_append lam θ ω u hk hl]
      simp only [Fin.append_left, Fin.append_right]
      exact ⟨h1, h2⟩
    have := hmin.2 h
    constructor
    · intro i
      simpa [hzL] using this (Fin.castAdd l i)
    · intro i
      simpa [hzR] using this (Fin.natAdd k i)
  have leastL : (lineZ k).zsol (restr u k ω) (src lam θ u k a s) = zL := by
    have h := hex u k (src lam θ u k a s)
    refine le_antisymm (h.2 hsup.1) ?_
    set w := (lineZ k).zsol (restr u k ω) (src lam θ u k a s)
    have hw : (lineZ k).Super (restr u k ω) (src lam θ u k a s) (w ⊓ zL) :=
      super_inf _ h.1 hsup.1
    have h2 : (lineZ l).Super (restr (u + k) l ω)
        (src lam θ (u + k) l (outR ω u k (w ⊓ zL)) c) zR :=
      super_anti _ (src_mono lam θ _ _ (outR_mono ω u k inf_le_right) le_rfl) hsup.2
    exact (below _ _ hw h2).1.trans inf_le_left
  have leastR : (lineZ l).zsol (restr (u + k) l ω) (src lam θ (u + k) l r c) = zR := by
    have h := hex (u + k) l (src lam θ (u + k) l r c)
    refine le_antisymm (h.2 hsup.2) ?_
    set w := (lineZ l).zsol (restr (u + k) l ω) (src lam θ (u + k) l r c)
    have hw : (lineZ l).Super (restr (u + k) l ω) (src lam θ (u + k) l r c) (w ⊓ zR) :=
      super_inf _ h.1 hsup.2
    have h1 : (lineZ k).Super (restr u k ω)
        (src lam θ u k a (outL ω (u + k) l (w ⊓ zR))) zL :=
      super_anti _ (src_mono lam θ _ _ le_rfl (outL_mono ω _ l inf_le_right)) hsup.1
    exact (below _ _ h1 hw).2.trans inf_le_left
  have hcut : cutInt lam θ ω u k (k + l) a c = (s, s - r) := by
    have h0 : 0 < k ∧ k < k + l := ⟨hk, hkm⟩
    have e1 : (⟨k, h0.2⟩ : Fin (k + l)) = Fin.natAdd k ⟨0, hl⟩ := Fin.ext (by simp)
    have e2 : (⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) h0.2⟩ : Fin (k + l))
        = Fin.castAdd l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext rfl
    have hsl : count (ω.1 (u + k + 1)) {false}
        (sol lam θ ω u (k + l) a c ⟨k, h0.2⟩) = s := by
      rw [e1, sol_eq, Net.ysol, ← hz, dep_right, ← hzR, hs, outL, dite_eq_left hl]
    have hrr : count (ω.1 (u + k)) {true}
        (sol lam θ ω u (k + l) a c ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) h0.2⟩) = r := by
      rw [e2, sol_eq, Net.ysol, ← hz, dep_left, ← hzL, hr, outR, dite_eq_left hk]
    simp only [cutInt, dite_eq_left h0]
    rw [hsl, hrr]
  have hH : (respI lam θ ω u k a s).2 = s - r := by
    rw [respI_snd _ _ _ _ hk, leastL]
  have hx : s - (s - r) = r := by ring
  have hJ : (respI lam θ ω (u + k) l r c).1 = r - s := by
    rw [respI_fst _ _ _ _ hl, leastR]
  have h0 : (s - r) + (r - s) = 0 := by ring
  intro s' h' H
  have es : s' = s := by simp only [s', hcut]
  have eh : h' = s - r := by simp only [h', hcut]
  have eH : H s = s - r := hH
  rw [es, eh]
  refine ⟨⟨?_, ?_⟩, eH, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, eH, hx, hJ, h0, le_refl]
  · intro v hv
    set wL := (lineZ k).zsol (restr u k ω) (src lam θ u k a v) with hwL
    set x := outR ω u k wL with hxdef
    set wR := (lineZ l).zsol (restr (u + k) l ω) (src lam θ (u + k) l x c) with hwR
    have eHv : H v = v - x := by
      simp only [H, respI_snd _ _ _ _ hk, ← hwL, ← hxdef]
    have hv' : outL ω (u + k) l wR ≤ v := by
      simp only [Set.mem_ofPred_eq, eHv] at hv
      rw [show v - (v - x) = x by ring, respI_fst _ _ _ _ hl, ← hwR] at hv
      omega
    have h1 : (lineZ k).Super (restr u k ω)
        (src lam θ u k a (outL ω (u + k) l wR)) wL :=
      super_anti _ (src_mono lam θ _ _ le_rfl hv') (hex u k _).1
    have h2 := (below wL wR h1 (hex (u + k) l _).1).2
    exact (outL_mono ω _ l h2).trans hv'
  · rw [eH, hx, hJ, h0]
  · rw [resp_eq _ _ _ _ hkl, resp_eq _ _ _ _ hk, resp_eq _ _ _ _ hl,
      respI_fst _ _ _ _ hkl, respI_snd _ _ _ _ hkl, respI_fst _ _ _ _ hk,
      respI_snd _ _ _ _ hl, hx, leastL, leastR, ← hz]
    have e1 : outL ω u (k + l) z = outL ω u k zL := by
      unfold outL
      rw [dite_eq_left hkl, dite_eq_left hk]
      have e : (⟨0, hkl⟩ : Fin (k + l)) = Fin.castAdd l ⟨0, hk⟩ := Fin.ext rfl
      rw [e, dep_left]
    have e2 : outR ω u (k + l) z = outR ω (u + k) l zR := by
      unfold outR
      rw [dite_eq_left hkl, dite_eq_left hl]
      have e : (⟨k + l - 1, Nat.sub_lt hkl Nat.one_pos⟩ : Fin (k + l))
          = Fin.natAdd k ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have eu : u + ((k + l : ℕ) : ℤ) = u + k + (l : ℤ) := by push_cast; ring
      rw [e, dep_right, eu]
    rw [e1, e2]

end L2aAux

theorem L2a_holds (𝓜 : Set Model) : L2a 𝓜 := by
  intro hL _ lam hlam
  filter_upwards [ae_zsol 𝓜 hL hlam] with ω hex θ u k m hk hkm a c
  exact L2aAux.cut_of_least lam θ ω hex u k m hk hkm a c

end ArwHyper

#print axioms ArwHyper.L2a_holds
