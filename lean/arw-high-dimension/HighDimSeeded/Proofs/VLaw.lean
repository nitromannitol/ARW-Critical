/-
`VLawStmt`: given the generations below `n + h`, the new arrivals under the vertices of the
generation `n` are independent, with the weights of `explore`.

The marks used by the last generation below `v` are resampled: the vertex itself keeps its
retention bit and each of its two children gets a new one. This changes nothing that the
conditioning sees.
-/
import HighDimSeeded.Proofs.InitLaw
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.VLawAux

open ArwHighDim.Seeded

export ArwHighDim.Seeded.Index (sub le_gen_iff gen_zero parent_child childNo_child eq_child
  childNo_lt parent_lt sub_zero sub_strictMono sub_child gen_sub sub_ne_zero parent_sub childNo_sub
  below_sub sub_inj top_coe top_sub)

/-! ## The binary heap -/

lemma gen_eq {k m : ℕ} (h1 : 2 ^ m ≤ k + 1) (h2 : k + 1 < 2 ^ (m + 1)) : gen k = m :=
  (Nat.log2_eq_iff (Nat.succ_ne_zero k)).2 ⟨h1, h2⟩

lemma gen_spec (k : ℕ) : 2 ^ gen k ≤ k + 1 ∧ k + 1 < 2 ^ (gen k + 1) :=
  Index.gen_bounds k

lemma gen_lt_iff {k m : ℕ} : gen k < m ↔ k + 1 < 2 ^ m :=
  Nat.log2_lt (Nat.succ_ne_zero k)

lemma gen_mono {i j : ℕ} (hij : i ≤ j) : gen i ≤ gen j :=
  le_gen_iff.2 (le_trans (gen_spec i).1 (by omega))

lemma eq_zero_of_gen {k : ℕ} (hk : gen k = 0) : k = 0 :=
  Index.gen_eq_zero.1 hk

lemma gen_child {k c : ℕ} (hc : c < 2) : gen (2 * k + 1 + c) = gen k + 1 :=
  Index.gen_child k c hc

lemma gen_parent {k : ℕ} (hk : k ≠ 0) : gen (parent k) + 1 = gen k := by
  conv_rhs => rw [eq_child hk]
  rw [gen_child (childNo_lt k)]

lemma iter_parent_sub (v : ℕ) : ∀ t i : ℕ, t ≤ gen i →
    parent^[t] (sub v i) = sub v (parent^[t] i) ∧ gen (parent^[t] i) + t = gen i :=
  Index.iterate_parent_sub v

lemma iter_parent_self (i : ℕ) : parent^[gen i] i = 0 :=
  Index.iterate_parent_gen i

lemma exists_sub_of_below {v j : ℕ} (hj : Below v j) : ∃ i, j = sub v i := by
  obtain ⟨hle, hit⟩ := hj
  generalize ht : gen j - gen v = t at hit
  induction t generalizing j with
  | zero => exact ⟨0, by rw [sub_zero]; exact hit⟩
  | succ t ih =>
    have hj0 : j ≠ 0 := by
      rintro rfl; rw [gen_zero] at ht; omega
    have hg := gen_parent hj0
    rw [Function.iterate_succ_apply] at hit
    obtain ⟨i, hi⟩ := ih (j := parent j) (by omega) (by omega) hit
    refine ⟨2 * i + 1 + childNo j, ?_⟩
    rw [sub_child v _ (childNo_lt j), ← hi]
    exact eq_child hj0

lemma mem_genSet {n v : ℕ} : v ∈ genSet n ↔ gen v = n :=
  Index.mem_genSet v n

/-! ## The exploration -/

variable {d : ℕ}

/-- The earlier vertices of the consulted subtree which stand at the position of `k`. -/
noncomputable def prior (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun j =>
    (data seed h ω j).1 = true ∧ Below (top h k) j ∧ pos ω j = pos ω k

lemma data_fst (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    (data seed h ω k).1 = if _hk : k = 0 then true
      else (data seed h ω (parent k)).1 && (ω k).2.2.2 &&
        decide (childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed h ω (parent k)).2.toNat) := by
  rw [data]

lemma data_snd (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    (data seed h ω k).2 = if hp : (prior seed h ω k).Nonempty
      then (ω ((prior seed h ω k).max' hp)).2.1
      else if seed && k == 0 then false else (ω k).2.2.1 := by
  unfold prior
  exact Init.old_eq seed h ω k

lemma isNew_iff (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    IsNew seed h ω k ↔ ¬ (prior seed h ω k).Nonempty := by
  rw [Finset.not_nonempty_iff_eq_empty, prior, Finset.filter_eq_empty_iff]
  unfold IsNew Alive
  simp only [Finset.mem_range, not_and, ne_eq]

lemma pos_of_ne_zero (ω : Marks d) {k : ℕ} (hk : k ≠ 0) :
    pos ω k = pos ω (parent k) + (ω k).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, pos]

lemma alive_parent {seed : Bool} {h : ℕ∞} {ω : Marks d} {m : ℕ} (hm : Alive seed h ω m) :
    Alive seed h ω (parent m) :=
  Index.alive_parent seed h ω m hm

/-- `data` and `pos` below `N` depend only on the marks below `N`. -/
lemma data_dep (seed : Bool) (h : ℕ∞) {ω ω' : Marks d} {N : ℕ} (hω : ∀ j < N, ω j = ω' j) :
    ∀ m < N, pos ω m = pos ω' m ∧ data seed h ω m = data seed h ω' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hpos : pos ω m = pos ω' m := by
      by_cases h0 : m = 0
      · subst h0; simp [pos]
      · rw [pos_of_ne_zero ω h0, pos_of_ne_zero ω' h0, hω m hm,
          (ih _ (parent_lt h0) (lt_trans (parent_lt h0) hm)).1]
    have hpr : prior seed h ω m = prior seed h ω' m := by
      unfold prior
      refine Finset.filter_congr fun j hj => ?_
      have hjm := Finset.mem_range.1 hj
      have := ih j hjm (lt_trans hjm hm)
      rw [this.1, this.2, hpos]
    refine ⟨hpos, Prod.ext ?_ ?_⟩
    · rw [data_fst seed h ω, data_fst seed h ω']
      by_cases h0 : m = 0
      · rw [dite_eq_left h0, dite_eq_left h0]
      · rw [dite_eq_right h0, dite_eq_right h0,
        (ih _ (parent_lt h0) (lt_trans (parent_lt h0) hm)).2,
          hω m hm, hω _ (lt_trans (parent_lt h0) hm)]
    · rw [data_snd, data_snd]
      have key : ∀ s t : Finset ℕ, s = t → (∀ j ∈ s, ω j = ω' j) →
          (if hp : s.Nonempty then (ω (s.max' hp)).2.1
            else if seed && m == 0 then false else (ω m).2.2.1)
          = if hp : t.Nonempty then (ω' (t.max' hp)).2.1
            else if seed && m == 0 then false else (ω' m).2.2.1 := by
        rintro s t rfl hs
        split_ifs with h1 h2
        · rw [hs _ (s.max'_mem h1)]
        · rfl
        · rw [hω m hm]
      refine key _ _ hpr fun j hj => hω j ?_
      exact lt_trans (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) hm

/-! ## Renumbering the axes of a subtree -/

section Axes

variable (e : ℕ → Site d) (ex : ℕ → Prop)

/-- Two vertices step along one axis. -/
def same (i j : ℕ) : Prop := e i = e j ∨ e i = -e j

/-- The vertex `i` is the first one on its axis. -/
def Fst (i : ℕ) : Prop := i ≠ 0 ∧ ex i ∧ ∀ i' < i, i' ≠ 0 → ex i' → ¬ same e i' i

open scoped Classical in
/-- The number of axes which appear before the vertex `m`. -/
noncomputable def cnt (m : ℕ) : ℕ := ((Finset.range m).filter fun i => Fst e ex i).card

open scoped Classical in
/-- The first vertex on the axis of `j`. -/
noncomputable def i0 (j : ℕ) : ℕ :=
  if hs : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ ex i ∧ same e i j).Nonempty
  then ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ ex i ∧ same e i j).min' hs else j

open scoped Classical in
/-- The renumbered step of the vertex `j`. -/
noncomputable def pat (h j : ℕ) : Step h :=
  if j = 0 then (0, true)
  else (Fin.ofNat (2 ^ (h + 1)) (cnt e ex (i0 e ex j)), decide (e j = e (i0 e ex j)))

variable {e ex}

lemma same_refl (i : ℕ) : same e i i := Or.inl rfl

lemma same_symm {i j : ℕ} (hij : same e i j) : same e j i := by
  rcases hij with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

lemma same_trans {i j k : ℕ} (hij : same e i j) (hjk : same e j k) : same e i k := by
  unfold same at *
  rcases hij with h1 | h1 <;> rcases hjk with h2 | h2 <;> simp [h1, h2]

lemma cnt_succ_fst {k : ℕ} (hk : Fst e ex k) : cnt e ex (k + 1) = cnt e ex k + 1 := by
  classical
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hk,
    Finset.card_insert_of_notMem (by simp)]

lemma cnt_succ_not {k : ℕ} (hk : ¬ Fst e ex k) : cnt e ex (k + 1) = cnt e ex k := by
  classical
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hk]

lemma cnt_le (m : ℕ) : cnt e ex m ≤ m := by
  classical
  unfold cnt
  exact le_trans (Finset.card_filter_le _ _) (Finset.card_range m).le

lemma cnt_mono {m m' : ℕ} (h : m ≤ m') : cnt e ex m ≤ cnt e ex m' := by
  classical
  unfold cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma cnt_lt {m m' : ℕ} (hm : Fst e ex m) (h : m < m') : cnt e ex m < cnt e ex m' := by
  have h1 := cnt_succ_fst hm
  have h2 := cnt_mono (e := e) (ex := ex) (show m + 1 ≤ m' by omega)
  omega

lemma fst_unique {m m' : ℕ} (hm : Fst e ex m) (hm' : Fst e ex m') (h : same e m m') : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd h (hm'.2.2 m hlt hm.1 hm.2.1)
  · exact heq
  · exact absurd (same_symm h) (hm.2.2 m' hgt hm'.1 hm'.2.1)

lemma cnt_surj {a k : ℕ} (ha : a < cnt e ex k) : ∃ m < k, Fst e ex m ∧ cnt e ex m = a := by
  induction k with
  | zero => have := cnt_le (e := e) (ex := ex) 0; omega
  | succ k ih =>
    by_cases hk : Fst e ex k
    · rw [cnt_succ_fst hk] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
      · obtain ⟨m, hm, H⟩ := ih h
        exact ⟨m, by omega, H⟩
      · exact ⟨k, by omega, hk, h.symm⟩
    · rw [cnt_succ_not hk] at ha
      obtain ⟨m, hm, H⟩ := ih ha
      exact ⟨m, by omega, H⟩

lemma i0_spec {j : ℕ} (hj : j ≠ 0) (hx : ex j) :
    Fst e ex (i0 e ex j) ∧ i0 e ex j ≤ j ∧ same e (i0 e ex j) j := by
  classical
  set S := (Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ ex i ∧ same e i j with hS
  have hne : S.Nonempty := ⟨j, by rw [hS, Finset.mem_filter]; simp [hj, hx, same_refl]⟩
  have e0 : i0 e ex j = S.min' hne := by unfold i0; rw [dite_eq_left hne]
  have hm := S.min'_mem hne
  have hmin : ∀ i ∈ S, S.min' hne ≤ i := fun i hi => S.min'_le i hi
  have hm' := Finset.mem_filter.1 hm
  rw [Finset.mem_range] at hm'
  replace hm := hm'
  rw [e0]
  refine ⟨⟨hm.2.1, hm.2.2.1, fun i' hi' h0 hx' hs => ?_⟩, by omega, hm.2.2.2⟩
  have : i' ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_trans hi' hm.1, h0, hx', same_trans hs hm.2.2.2⟩
  exact absurd (hmin i' this) (not_le.2 hi')

lemma i0_eq {j m : ℕ} (hj : j ≠ 0) (hx : ex j) (hm : Fst e ex m) (hs : same e m j) :
    i0 e ex j = m := by
  have h := i0_spec (e := e) hj hx
  exact fst_unique h.1 hm (same_trans h.2.2 (same_symm hs))

/-- The renumbering depends only on the vertices up to the one which is read. -/
lemma cnt_congr {e' : ℕ → Site d} {ex' : ℕ → Prop} {m : ℕ}
    (h : ∀ i < m, e i = e' i ∧ (ex i ↔ ex' i)) : cnt e ex m = cnt e' ex' m := by
  classical
  unfold cnt
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [Finset.mem_range] at hi
  unfold Fst same
  rw [(h i hi).1, (h i hi).2]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun i' => imp_congr_right fun hi' => ?_
  rw [(h i' (by omega)).1, (h i' (by omega)).2]

lemma pat_congr {e' : ℕ → Site d} {ex' : ℕ → Prop} {j : ℕ} (hx : ex j)
    (h : ∀ i ≤ j, e i = e' i ∧ (ex i ↔ ex' i)) (H : ℕ) : pat e ex H j = pat e' ex' H j := by
  classical
  by_cases hj : j = 0
  · simp [pat, hj]
  have hs : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ ex i ∧ same e i j)
      = (Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ ex' i ∧ same e' i j := by
    refine Finset.filter_congr fun i hi => ?_
    rw [Finset.mem_range] at hi
    unfold same
    rw [(h i (by omega)).1, (h i (by omega)).2, (h j le_rfl).1]
  have h0 : i0 e ex j = i0 e' ex' j := by
    unfold i0
    simp only [hs]
  have hle := (i0_spec (e := e) hj hx).2.1
  have hc : cnt e ex (i0 e ex j) = cnt e' ex' (i0 e ex j) :=
    cnt_congr fun i hi => h i (by omega)
  unfold pat
  rw [ite_eq_right hj, ite_eq_right hj, ← h0, ← hc, (h j le_rfl).1, (h _ hle).1]

end Axes

/-! ## Directions -/

lemma nbr_not (i : Fin d) (b : Bool) :
    nbr (0 : Site d) (i, !b) = -nbr (0 : Site d) (i, b) := by
  rw [Init.nbr_zero, Init.nbr_zero, ← Pi.single_neg]
  cases b <;> simp

lemma nbr_same_iff (p p' : Fin d × Bool) :
    (nbr (0 : Site d) p = nbr 0 p' ∨ nbr (0 : Site d) p = -nbr 0 p') ↔ p.1 = p'.1 := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := p'
  rw [← nbr_not]
  constructor
  · rintro (h | h)
    · exact congrArg Prod.fst (Init.nbr_zero_injective h)
    · have h' := congrArg Prod.fst (Init.nbr_zero_injective h)
      exact h'
  · rintro (rfl : i = j)
    rcases Bool.eq_or_eq_not b c with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## The subtree of a vertex -/

open scoped Classical in
/-- The node of the vertex `j` of the subtree of `v`, with renumbered axes. -/
noncomputable def vnode (seed : Bool) (h : ℕ) (ω : Marks d) (v j : ℕ) : Node h :=
  (pat (fun i => (ω (sub v i)).1) (fun i => Alive seed h ω (sub v i)) h j,
    (data seed h ω (sub v j)).2, (ω (sub v j)).2.1,
    decide (IsNew seed h ω (sub v j)),
    decide (Alive seed h ω (2 * sub v j + 1)), decide (Alive seed h ω (2 * sub v j + 2)))

open scoped Classical in
/-- The vertices of the subtree of `v` which have a number below `k`. -/
noncomputable def TF (seed : Bool) (h : ℕ) (ω : Marks d) (v k : ℕ) : Forest h := fun j =>
  if j < k ∧ Alive seed h ω (sub v j) then some (vnode seed h ω v j) else none

/-- The same vertices with their steps on `ℤ^d`. -/
noncomputable def mG (seed : Bool) (h : ℕ) (ω : Marks d) (v k : ℕ) : Init.RForest d := fun j =>
  if j < k ∧ (data seed h ω (sub v j)).1 = true then some (Init.mnode seed h ω (sub v j)) else none

lemma vraw_eq_TF (m : ℕ) (seed : Bool) (h : ℕ) (ω : Marks d) (v : ℕ) :
    vraw m seed h ω v = TF seed h ω v (2 ^ m - 1) := by
  classical
  funext j
  unfold vraw TF vnode pat i0 cnt Fst same sub
  dsimp only
  congr!

section Sub

variable {seed : Bool} {h : ℕ} {ω : Marks d} {v k : ℕ}

local notation "eω" => fun i => (Prod.fst (ω (sub v i)) : Site d)
local notation "xω" => fun i => Alive seed h ω (sub v i)

lemma TF_of_lt {j : ℕ} (hj : j < k) (hx : Alive seed h ω (sub v j)) :
    TF seed h ω v k j = some (vnode seed h ω v j) := by
  unfold TF; rw [ite_eq_left ⟨hj, hx⟩]

lemma TF_succ_of_ne {j : ℕ} (hj : j ≠ k) : TF seed h ω v (k + 1) j = TF seed h ω v k j := by
  classical
  unfold TF
  exact if_congr (and_congr_left' (by omega)) rfl rfl

lemma TF_succ_not (hk : ¬ Alive seed h ω (sub v k)) :
    TF seed h ω v (k + 1) = TF seed h ω v k := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [TF, hk]
  · exact TF_succ_of_ne hj

lemma axes_TF (hk : k < 2 ^ (h + 1)) : axesBefore (TF seed h ω v k) k = cnt eω xω k := by
  induction k with
  | zero =>
    have := cnt_le (e := eω) (ex := xω) 0
    simp [axesBefore]; omega
  | succ k ih =>
    have hA : axesBefore (TF seed h ω v (k + 1)) (k + 1)
        = max (if k = 0 then 0 else (TF seed h ω v (k + 1) k).elim 0 (fun n => n.step.1.val + 1))
            (axesBefore (TF seed h ω v k) k) := by
      unfold axesBefore
      rw [Finset.range_add_one, Finset.sup_insert]
      congr 1
      refine Finset.sup_congr rfl fun j hj => ?_
      rw [TF_succ_of_ne (by rw [Finset.mem_range] at hj; omega)]
    rw [hA, ih (by omega)]
    by_cases hk0 : k = 0
    · have : ¬ Fst eω xω k := fun H => H.1 hk0
      rw [ite_eq_left hk0, cnt_succ_not this, Nat.zero_max]
    rw [ite_eq_right hk0]
    by_cases hx : Alive seed h ω (sub v k)
    swap
    · have : ¬ Fst eω xω k := fun H => hx H.2.1
      rw [TF_succ_not hx]
      have e0 : TF seed h ω v k k = none := by simp [TF]
      rw [e0, cnt_succ_not this]; simp
    have hs := i0_spec (e := eω) (ex := xω) hk0 hx
    have hc := cnt_le (e := eω) (ex := xω) (i0 eω xω k)
    have hval : (TF seed h ω v (k + 1) k).elim 0 (fun n => n.step.1.val + 1)
        = cnt eω xω (i0 eω xω k) + 1 := by
      rw [TF_of_lt (by omega) hx]
      simp only [Option.elim_some, vnode, Node.step, pat, ite_eq_right hk0, Fin.ofNat_eq_cast,
        Fin.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    by_cases hf : Fst eω xω k
    · rw [i0_eq hk0 hx hf (same_refl k), cnt_succ_fst hf]
      omega
    · have hlt : i0 eω xω k < k := by
        refine lt_of_le_of_ne hs.2.1 fun H => hf ?_
        have h1 := hs.1
        rwa [H] at h1
      have := cnt_lt hs.1 hlt
      rw [cnt_succ_not hf]
      omega

/-- The renumbered subtree and the subtree on `ℤ^d` describe the same vertices. -/
lemma rel_TF (hk : k < 2 ^ (h + 1)) (δ : ℕ → Fin d × Bool)
    (hδ : ∀ m < k, Fst eω xω m → (ω (sub v m)).1 = nbr 0 (δ (cnt eω xω m))) :
    Init.Rel (TF seed h ω v k) (mG seed h ω v k) k (cnt eω xω k) δ where
  axes := axes_TF hk
  le := cnt_le k
  inj := by
    intro i j hi hj hij
    obtain ⟨m, hm, hmf, rfl⟩ := cnt_surj hi
    obtain ⟨m', hm', hmf', rfl⟩ := cnt_surj hj
    have : same eω m m' := by
      unfold same
      simp only
      rw [hδ m hm hmf, hδ m' hm' hmf']
      exact (nbr_same_iff _ _).2 hij
    rw [fst_unique hmf hmf' this]
  none := by
    intro j
    unfold TF mG Alive
    split_ifs <;> simp
  rest := by
    intro j a b ha hb
    unfold TF at ha
    unfold mG at hb
    split_ifs at ha hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    have e5 : ∀ (b : Bool) (i : Decidable (b = true)), @decide (b = true) i = b :=
      fun b i => by cases b <;> simp
    simp only [vnode, Init.mnode, Alive]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact Prod.ext (e5 _ _) (e5 _ _)
  step := by
    intro j a b hj0 ha hb
    unfold TF at ha
    unfold mG at hb
    split_ifs at ha hb with h1
    obtain ⟨hjk, hx⟩ := h1
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    have hs := i0_spec (e := eω) (ex := xω) hj0 hx
    have hlt : cnt eω xω (i0 eω xω j) < cnt eω xω k := cnt_lt hs.1 (by omega)
    have hc := cnt_le (e := eω) (ex := xω) k
    have hv : (vnode seed h ω v j).1.1.val = cnt eω xω (i0 eω xω j) := by
      simp only [vnode, pat, ite_eq_right hj0, Fin.ofNat_eq_cast, Fin.val_natCast]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by rw [hv]; exact hlt, ?_⟩
    have h2 : (vnode seed h ω v j).1.2
        = decide ((ω (sub v j)).1 = (ω (sub v (i0 eω xω j))).1) := by
      simp only [vnode, pat, ite_eq_right hj0]
    have h3 := hδ _ (show i0 eω xω j < k by omega) hs.1
    show (ω (sub v j)).1 = nbr 0 (Init.dirOf δ (vnode seed h ω v j).1)
    unfold Init.dirOf
    rw [hv, h2]
    by_cases hq : (ω (sub v j)).1 = (ω (sub v (i0 eω xω j))).1
    · rw [decide_eq_true hq, (by decide : ∀ b : Bool, (b == true) = b), Prod.mk.eta, hq, h3]
    · rw [decide_eq_false hq, (by decide : ∀ b : Bool, (b == false) = !b), nbr_not,
        Prod.mk.eta, ← h3]
      rcases hs.2.2 with h4 | h4
      · exact absurd h4.symm hq
      · simp only at h4
        rw [h4, neg_neg]
  tail := by
    intro j hj
    unfold TF
    rw [ite_eq_right (by omega)]

/-- The axis of a new step is the renumbered step of the vertex. -/
lemma absD_eq_pat (hk0 : k ≠ 0) (hx : Alive seed h ω (sub v k)) (δ : ℕ → Fin d × Bool)
    (hδ : ∀ m < k, Fst eω xω m → (ω (sub v m)).1 = nbr 0 (δ (cnt eω xω m)))
    (q : Fin d × Bool) (hq : (ω (sub v k)).1 = nbr 0 q) (hl : cnt eω xω k < 2 ^ (h + 1)) :
    Init.absD δ (cnt eω xω k) hl q = pat eω xω h k := by
  classical
  have hs := i0_spec (e := eω) (ex := xω) hk0 hx
  unfold Init.absD
  split_ifs with H
  · obtain ⟨hi, hax⟩ := Nat.find_spec H
    obtain ⟨m, hm, hmf, hcm⟩ := cnt_surj hi
    have h3 := hδ m hm hmf
    rw [hcm] at h3
    have hsm : same eω m k := by
      unfold same
      simp only
      rw [h3, hq]
      exact (nbr_same_iff _ _).2 hax
    have h0 := i0_eq hk0 hx hmf hsm
    have hc := cnt_le (e := eω) (ex := xω) k
    unfold pat
    rw [ite_eq_right hk0, h0, hcm]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp only
      have e4 : (ω (sub v k)).1 = (ω (sub v m)).1
          ↔ nbr (0 : Site d) q = nbr 0 (δ (Nat.find H)) := by rw [h3, hq]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      refine Iff.trans ?_ e4.symm
      constructor
      · intro h4
        exact congrArg (nbr 0) (Prod.ext hax h4).symm
      · intro h4
        exact (congrArg Prod.snd (Init.nbr_zero_injective h4)).symm
  · have h0 : i0 eω xω k = k := by
      refine le_antisymm hs.2.1 (not_lt.1 fun hlt => H ?_)
      refine ⟨_, cnt_lt hs.1 hlt, ?_⟩
      have h3 := hδ _ hlt hs.1
      have h4 := hs.2.2
      unfold same at h4
      simp only at h4
      rw [h3, hq] at h4
      exact (nbr_same_iff _ _).1 h4
    unfold pat
    rw [ite_eq_right hk0, h0]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
      exact (Nat.mod_eq_of_lt hl).symm
    · simp

end Sub

/-! ## One vertex of the subtree, sample by sample -/

section Step

variable {seed : Bool} {h : ℕ} {ω : Marks d} {n v k : ℕ}

lemma alive_parent_sub {j : ℕ} (hj : j ≠ 0) (ha : (data seed h ω (sub v j)).1 = true) :
    (data seed h ω (sub v (parent j))).1 = true := by
  have := alive_parent (seed := seed) (h := (h : ℕ∞)) (ω := ω) (m := sub v j) ha
  rwa [parent_sub v hj] at this

lemma rpos_mG (j : ℕ) (hj : j < k) (ha : (data seed h ω (sub v j)).1 = true) :
    Init.rpos (mG seed h ω v k) j = pos ω (sub v j) - pos ω v := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [Init.rpos, sub_zero, sub_self]
    | succ j =>
      have hpar : parent (j + 1) < j + 1 := by unfold parent; omega
      have hap := alive_parent_sub (by omega : j + 1 ≠ 0) ha
      rw [Init.rpos, ih _ hpar (by omega) hap,
        pos_of_ne_zero ω (sub_ne_zero v (by omega : j + 1 ≠ 0)), parent_sub v (by omega)]
      simp [mG, hj, ha, Init.mnode]
      abel

lemma rpending_mG (hk : k ≠ 0) :
    Init.rpending (mG seed h ω v k) k = (data seed h ω (sub v k)).1 := by
  have hpar : parent k < k := by unfold parent; omega
  have hc : childNo k < 2 := childNo_lt k
  have hsplit : sub v k = 2 * sub v (parent k) + 1 + childNo k := by
    rw [← sub_child v _ hc, ← eq_child hk]
  unfold Init.rpending
  by_cases hap : (data seed h ω (sub v (parent k))).1 = true
  · have e : mG seed h ω v k (parent k) = some (Init.mnode seed h ω (sub v (parent k))) := by
      simp [mG, hpar, hap]
    rw [e]
    simp only [Option.elim_some, Init.mnode]
    have hc' : childNo k = 0 ∨ childNo k = 1 := by omega
    rcases hc' with hc' | hc' <;> rw [hc'] at hsplit ⊢
    · rw [ite_eq_left rfl, hsplit]
    · rw [ite_eq_right one_ne_zero, hsplit]
  · have e : mG seed h ω v k (parent k) = none := by simp [mG, hap]
    rw [e]
    refine (Bool.eq_false_iff.2 fun H => hap (alive_parent_sub hk H)).symm

variable (hv : gen v = n) (hg : gen k = h) (hk : k ≠ 0)
include hv hg hk

lemma mG_step :
    (if Init.rpending (mG seed h ω v k) k then
        Init.radd (mG seed h ω v k) k (Init.draw ω (sub v k))
      else mG seed h ω v k) = mG seed h ω v (k + 1) := by
  classical
  have hpar : parent k < k := by unfold parent; omega
  rw [rpending_mG hk]
  by_cases ha : (data seed h ω (sub v k)).1 = true
  swap
  · rw [ite_eq_right ha]
    funext j
    unfold mG
    refine if_congr ?_ rfl rfl
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : j ≠ k := by
        rintro rfl; exact ha h2
      exact ⟨by omega, h2⟩
  rw [ite_eq_left ha]
  set u := sub v k with hu
  have hu0 : u ≠ 0 := sub_ne_zero v hk
  have htop : top (h : ℕ∞) u = v := top_sub hv hg
  have hap := alive_parent_sub (v := v) hk ha
  have hy : Init.rpos (mG seed h ω v k) (parent k) + (Init.draw ω u).1 = pos ω u - pos ω v := by
    rw [rpos_mG _ hpar hap, hu, pos_of_ne_zero ω (sub_ne_zero v hk), parent_sub v hk]
    show _ + (ω (sub v k)).1 = _
    abel
  set P := (Finset.range k).filter fun j =>
    (data seed h ω (sub v j)).1 = true ∧ pos ω (sub v j) = pos ω u with hP
  have hprior : ((Finset.range k).filter fun j => (mG seed h ω v k j).isSome = true ∧
        Init.rpos (mG seed h ω v k) j = pos ω u - pos ω v) = P := by
    refine Finset.filter_congr fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases haj : (data seed h ω (sub v j)).1 = true
    · rw [rpos_mG j hj haj]
      simp [mG, hj, haj, sub_left_inj]
    · simp [mG, haj]
  have hQ : prior seed h ω u = P.image (sub v) := by
    ext j
    unfold prior
    rw [Finset.mem_filter, Finset.mem_image, htop, Finset.mem_range]
    constructor
    · rintro ⟨hju, haj, hb, hpos⟩
      obtain ⟨i, rfl⟩ := exists_sub_of_below hb
      refine ⟨i, ?_, rfl⟩
      rw [hP, Finset.mem_filter, Finset.mem_range]
      exact ⟨(sub_strictMono v).lt_iff_lt.1 hju, haj, hpos⟩
    · rintro ⟨i, hi, rfl⟩
      rw [hP, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨sub_strictMono v hi.1, hi.2.1, below_sub hv i, hi.2.2⟩
  have hfirst : (!decide P.Nonempty) = (Init.mnode seed h ω u).2.2.2.1 := by
    rw [Bool.eq_iff_iff]
    simp only [Init.mnode, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rw [isNew_iff, hQ, Finset.image_nonempty]
  have hold : (if hp : P.Nonempty then
        (mG seed h ω v k (P.max' hp)).elim false (fun n => n.2.2.1)
      else (Init.draw ω u).2.2.1) = (data seed h ω u).2 := by
    rw [data_snd]
    by_cases hp : P.Nonempty
    · have hp' : (prior seed h ω u).Nonempty := by rw [hQ]; exact hp.image _
      rw [dite_eq_left hp, dite_eq_left hp']
      have hmax : (prior seed h ω u).max' hp' = sub v (P.max' hp) := by
        simp only [hQ]
        exact Finset.max'_image (sub_strictMono v).monotone P _
      have hm := Finset.max'_mem _ hp
      simp only [hP, Finset.mem_filter, Finset.mem_range] at hm
      rw [hmax]
      simp only [← hP] at hm
      simp [mG, hm.1, hm.2.1, Init.mnode]
    · have hp' : ¬ (prior seed h ω u).Nonempty := by
        rw [hQ, Finset.image_nonempty]; exact hp
      rw [dite_eq_right hp, dite_eq_right hp', ite_eq_right (by simp [hu0])]
      rfl
  have hrn : Init.rnode (Init.draw ω u) (data seed h ω u).2 (Init.mnode seed h ω u).2.2.2.1
      = Init.mnode seed h ω u := by
    have h1 := Init.alive_left seed h ω u ha
    have h2 := Init.alive_right seed h ω u ha
    unfold Init.rnode Init.draw
    simp only [Init.mnode, h1, h2]
  have hadd : Init.radd (mG seed h ω v k) k (Init.draw ω u)
      = Function.update (mG seed h ω v k) k (some (Init.mnode seed h ω u)) := by
    unfold Init.radd
    simp only [hy, hprior, hold, hfirst, hrn]
  rw [hadd]
  funext j
  by_cases hj : j = k
  · subst hj
    rw [Function.update_self]
    unfold mG
    rw [← hu, ite_eq_left ⟨by omega, ha⟩]
  · rw [Function.update_of_ne hj]
    unfold mG
    exact if_congr (and_congr_left' (by omega)) rfl rfl

lemma TF_step (hkh : k < 2 ^ (h + 1)) (δ : ℕ → Fin d × Bool)
    (hδ : ∀ m < k, Fst (fun i => (ω (sub v i)).1) (fun i => Alive seed h ω (sub v i)) m →
      (ω (sub v m)).1 = nbr 0 (δ (cnt (fun i => (ω (sub v i)).1)
        (fun i => Alive seed h ω (sub v i)) m)))
    (q : Fin d × Bool) (hq : (ω (sub v k)).1 = nbr 0 q)
    (hl : cnt (fun i => (ω (sub v i)).1) (fun i => Alive seed h ω (sub v i)) k < 2 ^ (h + 1)) :
    TF seed h ω v (k + 1)
      = if pending (TF seed h ω v k) k then
          addNode (TF seed h ω v k) k
            (Init.absD δ (cnt (fun i => (ω (sub v i)).1)
              (fun i => Alive seed h ω (sub v i)) k) hl q, (Init.draw ω (sub v k)).2)
        else TF seed h ω v k := by
  have R := rel_TF (seed := seed) (ω := ω) (v := v) hkh δ hδ
  rw [Init.pending_eq R, rpending_mG hk]
  by_cases ha : (data seed h ω (sub v k)).1 = true
  swap
  · rw [ite_eq_right ha]; exact TF_succ_not ha
  rw [ite_eq_left ha]
  have hemb : Init.emb (q, (Init.draw ω (sub v k)).2) = Init.draw ω (sub v k) :=
    Prod.ext hq.symm rfl
  have R' := R.add hk hl (q, (Init.draw ω (sub v k)).2)
  have hm := mG_step (seed := seed) (ω := ω) hv hg hk
  rw [rpending_mG hk, ite_eq_left ha] at hm
  rw [hemb, hm] at R'
  funext j
  by_cases hj : j = k
  swap
  · rw [TF_succ_of_ne hj]
    unfold addNode
    exact (Function.update_of_ne hj _ _).symm
  subst j
  have hb : mG seed h ω v (k + 1) k = some (Init.mnode seed h ω (sub v k)) := by
    unfold mG
    rw [ite_eq_left ⟨by omega, ha⟩]
  rw [TF_of_lt (by omega : k < k + 1) ha]
  obtain ⟨a, hA, ha1⟩ : ∃ a, addNode (TF seed h ω v k) k
      (Init.absD δ (cnt (fun i => (ω (sub v i)).1) (fun i => Alive seed h ω (sub v i)) k) hl q,
        (Init.draw ω (sub v k)).2) k = some a ∧
      a.1 = Init.absD δ (cnt (fun i => (ω (sub v i)).1) (fun i => Alive seed h ω (sub v i)) k)
        hl q := by
    unfold addNode
    exact ⟨_, Function.update_self _ _ _, rfl⟩
  have h2 := R'.rest k a _ hA hb
  rw [hA]
  refine congrArg some (Prod.ext ?_ ?_)
  · rw [ha1, absD_eq_pat hk ha δ hδ q hq hl]
    rfl
  · rw [h2]
    have e5 : ∀ (b : Bool) (i : Decidable (b = true)), @decide (b = true) i = b :=
      fun b i => by cases b <;> simp
    simp only [vnode, Init.mnode, Alive]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact Prod.ext (e5 _ _) (e5 _ _)

end Step

end ArwHighDim.Seeded.VLawAux

/-! ## Resampling the marks of one vertex -/

namespace ArwHighDim.Seeded.VLawAux

open ArwHighDim.Seeded

variable {d : ℕ}

lemma integrable_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hC
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

lemma bdd_countable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hC : ∃ C, ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  integrable_bdd μ (measurable_of_countable f) hC

section Single

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

lemma mp_single (k : ℕ) :
    MeasurePreserving (fun p : (ℕ → X) × X => Function.update p.1 k p.2)
      ((Measure.infinitePi fun _ : ℕ => ν).prod ν) (Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  have hm : Measurable (fun p : (ℕ → X) × X => Function.update p.1 k p.2) := measurable_update'
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  have e : (fun p : (ℕ → X) × X => Function.update p.1 k p.2) ⁻¹' Set.pi (s : Set ℕ) t
      = Set.pi (s.erase k : Set ℕ) t ×ˢ (if k ∈ s then t k else Set.univ) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro H
      refine ⟨fun i hi => ?_, ?_⟩
      · have := H i hi.1
        rwa [Function.update_of_ne hi.2] at this
      · split_ifs with hk
        · simpa using H k hk
        · trivial
    · rintro ⟨H1, H2⟩ i hi
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left hi] at H2
        simpa using H2
      · rw [Function.update_of_ne hik]
        exact H1 i ⟨hi, hik⟩
  rw [Measure.map_apply hm hpi, e, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => ht i)]
  split_ifs with hk
  · exact Finset.prod_erase_mul s (fun i => ν (t i)) hk
  · rw [Finset.erase_eq_of_notMem hk, measure_univ, mul_one]

/-- One coordinate may be drawn again, through any kernel which preserves its law. -/
lemma resample [Countable X] [MeasurableSingletonClass X] {α : Type*} [Fintype α]
    (wa : α → ℝ) (m : X → α → X)
    (hν : ∀ f : X → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂ν = ∫ x, ∑ a, wa a * f (m x a) ∂ν)
    (k : ℕ) (g : (ℕ → X) → ℝ) (hg : Measurable g) (hC : ∃ C, ∀ ω, |g ω| ≤ C) :
    Measurable (fun ω => ∑ a, wa a * g (Function.update ω k (m (ω k) a))) ∧
    (∃ C, ∀ ω : ℕ → X, |∑ a, wa a * g (Function.update ω k (m (ω k) a))| ≤ C) ∧
    ∫ ω, g ω ∂(Measure.infinitePi fun _ : ℕ => ν)
      = ∫ ω, ∑ a, wa a * g (Function.update ω k (m (ω k) a))
        ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  obtain ⟨C, hC⟩ := hC
  set F : (ℕ → X) → ℝ := fun ω => ∑ a, wa a * g (Function.update ω k (m (ω k) a)) with hF
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun a _ => (hg.comp ?_).const_mul _
    exact measurable_update'.comp (measurable_id.prodMk
      ((measurable_of_countable fun x => m x a).comp (measurable_pi_apply k)))
  have hFC : ∀ ω, |F ω| ≤ ∑ a, |wa a| * C := by
    intro ω
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  refine ⟨hFm, ⟨_, hFC⟩, ?_⟩
  set μ := Measure.infinitePi fun _ : ℕ => ν with hμ
  have hT : MeasurePreserving (fun p : (ℕ → X) × X => Function.update p.1 k p.2)
      (μ.prod ν) μ := mp_single ν k
  have key : ∀ f : (ℕ → X) → ℝ, Measurable f →
      ∫ ω, f ω ∂μ = ∫ p, f (Function.update p.1 k p.2) ∂(μ.prod ν) := by
    intro f hf
    conv_lhs => rw [← hT.map_eq]
    rw [integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable]
  have hi : ∀ f : (ℕ → X) → ℝ, Measurable f → (∃ C, ∀ ω, |f ω| ≤ C) →
      Integrable (fun p : (ℕ → X) × X => f (Function.update p.1 k p.2)) (μ.prod ν) := by
    rintro f hf ⟨B, hB⟩
    exact integrable_bdd _ (hf.comp hT.measurable) ⟨B, fun p => hB _⟩
  rw [key g hg, key F hFm, integral_prod _ (hi g hg ⟨C, hC⟩),
    integral_prod _ (hi F hFm ⟨_, hFC⟩)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [hν (fun x => g (Function.update ω k x)) ⟨C, fun x => hC _⟩]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hF, Function.update_self, Function.update_idem]

end Single

/-! ### The law of one mark -/

lemma bw_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ Init.bw q b := by
  unfold Init.bw
  split_ifs <;> linarith

lemma sum_bw (q : ℝ) : ∑ b : Bool, Init.bw q b = 1 := by
  simp [Init.bw]

lemma int_coin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂coin01 q = ∑ b : Bool, Init.bw q b * g b := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [measureReal_def, Init.coin01_single q h0 h1, ENNReal.toReal_ofReal (bw_nonneg h0 h1 b),
    smul_eq_mul]

lemma int_step (hd : 0 < d) (g : Site d → ℝ) :
    ∫ x, g x ∂stepLaw d = ∑ e : Fin d × Bool, (2 * (d : ℝ))⁻¹ * g (nbr (0 : Site d) e) := by
  unfold stepLaw
  rw [ite_eq_left hd, integral_smul_measure,
    integral_finsetSum_measure (fun e _ => integrable_dirac enorm_lt_top), Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  push_cast
  ring

section Mark

variable (hd : 0 < d) {lam r p : ℝ} (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam ≤ 1)
  (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hd hs0 hs1 hr hp

lemma int_mark (f : Mark d → ℝ) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂markLaw d lam r p
      = ∑ e : Fin d × Bool, (2 * (d : ℝ))⁻¹ * ∑ a : Bool, Init.bw (sOf lam) a *
          ∑ b : Bool, Init.bw r b * ∑ c : Bool, Init.bw p c * f (nbr (0 : Site d) e, a, b, c) := by
  obtain ⟨C, hC⟩ := hC
  unfold markLaw
  rw [integral_prod _ (bdd_countable _ ⟨C, hC⟩), int_step hd]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  rw [integral_prod _ (bdd_countable _ ⟨C, fun x => hC _⟩), int_coin hs0 hs1]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [integral_prod _ (bdd_countable _ ⟨C, fun x => hC _⟩), int_coin hr.1 hr.2]
  refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
  rw [int_coin hp.1 hp.2]

lemma keep_step (f : Mark d → ℝ) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂markLaw d lam r p
      = ∫ x, ∑ a : (Fin d × Bool) × Bool × Bool,
          ((2 * (d : ℝ))⁻¹ * Init.bw (sOf lam) a.2.1 * Init.bw r a.2.2) *
            f (nbr (0 : Site d) a.1, a.2.1, a.2.2, x.2.2.2) ∂markLaw d lam r p := by
  set K : Bool → ℝ := fun c => ∑ a : (Fin d × Bool) × Bool × Bool,
    ((2 * (d : ℝ))⁻¹ * Init.bw (sOf lam) a.2.1 * Init.bw r a.2.2) *
      f (nbr (0 : Site d) a.1, a.2.1, a.2.2, c) with hK
  have hKC : ∃ C, ∀ x : Mark d, |K x.2.2.2| ≤ C := by
    refine ⟨max |K true| |K false|, fun x => ?_⟩
    cases x.2.2.2
    · exact le_max_right _ _
    · exact le_max_left _ _
  show _ = ∫ x, K x.2.2.2 ∂markLaw d lam r p
  rw [int_mark hd hs0 hs1 hr hp f hC,
    int_mark hd hs0 hs1 hr hp (fun x => K x.2.2.2) hKC]
  simp only [← Finset.sum_mul, sum_bw, Init.sum_dirs hd, one_mul]
  simp only [hK, Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma keep_retain (f : Mark d → ℝ) (hC : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂markLaw d lam r p
      = ∫ x, ∑ c : Bool, Init.bw p c * f (x.1, x.2.1, x.2.2.1, c) ∂markLaw d lam r p := by
  obtain ⟨C, hC⟩ := hC
  have h2 : ∃ C', ∀ x : Mark d, |∑ c : Bool, Init.bw p c * f (x.1, x.2.1, x.2.2.1, c)| ≤ C' := by
    refine ⟨∑ c : Bool, |Init.bw p c| * C, fun x => ?_⟩
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  rw [int_mark hd hs0 hs1 hr hp f ⟨C, hC⟩, int_mark hd hs0 hs1 hr hp _ h2]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
  dsimp only
  rw [← Finset.sum_mul, sum_bw, one_mul]

end Mark

/-- The marks with the draw of the vertex `u` replaced by `w`. -/
noncomputable def redo (u : ℕ) (ω : Marks d) (w : Init.ADraw d) : Marks d :=
  Function.update (Function.update (Function.update ω (2 * u + 2)
      ((ω (2 * u + 2)).1, (ω (2 * u + 2)).2.1, (ω (2 * u + 2)).2.2.1, w.2.2.2.2))
    (2 * u + 1) ((ω (2 * u + 1)).1, (ω (2 * u + 1)).2.1, (ω (2 * u + 1)).2.2.1, w.2.2.2.1))
    u (nbr (0 : Site d) w.1, w.2.1, w.2.2.1, (ω u).2.2.2)

lemma resample_vertex (hd : 0 < d) {lam r p : ℝ} (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam ≤ 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (u : ℕ)
    (g : Marks d → ℝ) (hg : Measurable g) (hC : ∃ C, ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω ∂marksLaw d lam r p
      = ∫ ω, ∑ w : Init.ADraw d, Init.wt (sOf lam) r p w * g (redo u ω w)
          ∂marksLaw d lam r p := by
  have h1 := resample (markLaw d lam r p)
    (fun a : (Fin d × Bool) × Bool × Bool =>
      (2 * (d : ℝ))⁻¹ * Init.bw (sOf lam) a.2.1 * Init.bw r a.2.2)
    (fun x a => (nbr (0 : Site d) a.1, a.2.1, a.2.2, x.2.2.2))
    (keep_step hd hs0 hs1 hr hp) u g hg hC
  obtain ⟨m1, b1, e1⟩ := h1
  have h2 := resample (markLaw d lam r p) (fun c : Bool => Init.bw p c)
    (fun x c => (x.1, x.2.1, x.2.2.1, c)) (keep_retain hd hs0 hs1 hr hp) (2 * u + 1) _ m1 b1
  obtain ⟨m2, b2, e2⟩ := h2
  have h3 := resample (markLaw d lam r p) (fun c : Bool => Init.bw p c)
    (fun x c => (x.1, x.2.1, x.2.2.1, c)) (keep_retain hd hs0 hs1 hr hp) (2 * u + 2) _ m2 b2
  obtain ⟨-, -, e3⟩ := h3
  unfold marksLaw
  rw [e1, e2, e3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have n1 : u ≠ 2 * u + 1 := by omega
  have n2 : u ≠ 2 * u + 2 := by omega
  have n3 : 2 * u + 1 ≠ 2 * u + 2 := by omega
  simp only [Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3]
  unfold redo Init.wt Init.Wb
  generalize (2 * (d : ℝ))⁻¹ = t
  simp only [Fintype.sum_prod_type (α₁ := Fin d × Bool),
    Fintype.sum_prod_type (α₁ := Bool), Fintype.sum_bool, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

end ArwHighDim.Seeded.VLawAux

/-! ## What does not change when one vertex is drawn again -/

namespace ArwHighDim.Seeded.VLawAux

open ArwHighDim.Seeded

variable {d : ℕ} {u : ℕ} {ω : Marks d} {w : Init.ADraw d}

lemma redo_other {j : ℕ} (h0 : j ≠ u) (h1 : j ≠ 2 * u + 1) (h2 : j ≠ 2 * u + 2) :
    redo u ω w j = ω j := by
  unfold redo
  rw [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]

lemma redo_self : redo u ω w u = (nbr (0 : Site d) w.1, w.2.1, w.2.2.1, (ω u).2.2.2) := by
  unfold redo
  rw [Function.update_self]

lemma redo_c1 : redo u ω w (2 * u + 1)
    = ((ω (2 * u + 1)).1, (ω (2 * u + 1)).2.1, (ω (2 * u + 1)).2.2.1, w.2.2.2.1) := by
  unfold redo
  rw [Function.update_of_ne (by omega : 2 * u + 1 ≠ u), Function.update_self]

lemma redo_c2 : redo u ω w (2 * u + 2)
    = ((ω (2 * u + 2)).1, (ω (2 * u + 2)).2.1, (ω (2 * u + 2)).2.2.1, w.2.2.2.2) := by
  unfold redo
  rw [Function.update_of_ne (by omega : 2 * u + 2 ≠ u),
    Function.update_of_ne (by omega : 2 * u + 2 ≠ 2 * u + 1), Function.update_self]

lemma redo_keep {j : ℕ} (hj : j ≠ u) : (redo u ω w j).1 = (ω j).1 ∧
    (redo u ω w j).2.1 = (ω j).2.1 ∧ (redo u ω w j).2.2.1 = (ω j).2.2.1 := by
  by_cases h1 : j = 2 * u + 1
  · subst h1; rw [redo_c1]; exact ⟨rfl, rfl, rfl⟩
  by_cases h2 : j = 2 * u + 2
  · subst h2; rw [redo_c2]; exact ⟨rfl, rfl, rfl⟩
  rw [redo_other hj h1 h2]
  exact ⟨rfl, rfl, rfl⟩

lemma redo_retain {j : ℕ} (h1 : j ≠ 2 * u + 1) (h2 : j ≠ 2 * u + 2) :
    (redo u ω w j).2.2.2 = (ω j).2.2.2 := by
  by_cases h0 : j = u
  · subst h0; rw [redo_self]
  rw [redo_other h0 h1 h2]

lemma redo_draw : Init.draw (redo u ω w) u = Init.emb w := by
  unfold Init.draw Init.emb
  rw [redo_self, redo_c1, redo_c2]

lemma redo_unit (hu : ∀ j, ∃ q, (ω j).1 = nbr 0 q) :
    ∀ j, ∃ q, (redo u ω w j).1 = nbr 0 q := by
  intro j
  by_cases hj : j = u
  · subst hj; exact ⟨w.1, by rw [redo_self]⟩
  · rw [(redo_keep hj).1]; exact hu j

lemma gen_two_mul {c : ℕ} (hc : c < 2) (m : ℕ) : gen (2 * m + 1 + c) = gen m + 1 := gen_child hc

lemma ne_child {m : ℕ} (hm : gen m ≤ gen u) {c : ℕ} (hc : c < 2) : m ≠ 2 * u + 1 + c := by
  intro H
  have := congrArg gen H
  rw [gen_two_mul hc] at this
  omega

lemma redo_pos (j : ℕ) (hj : gen j ≤ gen u) (hju : j ≠ u) :
    pos (redo u ω w) j = pos ω j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h0 : j = 0
    · subst h0; simp [pos]
    have hlt : parent j < j := by unfold parent; omega
    have hg := Init.gen_parent h0
    have hpu : parent j ≠ u := fun H => by rw [H] at hg; omega
    rw [pos_of_ne_zero _ h0, pos_of_ne_zero _ h0, ih _ hlt (by omega) hpu, (redo_keep hju).1]

variable {seed : Bool} {h : ℕ}

/-- The data of a vertex whose old bit is not touched by the new draw. -/
def Safe (h u m : ℕ) : Prop := gen m = gen u → m ≠ u ∧ (u < m → ¬ Below (top (h : ℕ∞) m) u)

lemma redo_state (m : ℕ) (hm : gen m ≤ gen u) :
    (data seed h (redo u ω w) m).1 = (data seed h ω m).1 ∧
    (Safe h u m → (data seed h (redo u ω w) m).2 = (data seed h ω m).2 ∧
      prior seed h (redo u ω w) m = prior seed h ω m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hA : (data seed h (redo u ω w) m).1 = (data seed h ω m).1 := by
      by_cases h0 : m = 0
      · subst h0
        rw [Init.alive_zero, Init.alive_zero]
      have hlt : parent m < m := by unfold parent; omega
      have hg := Init.gen_parent h0
      have hpu : parent m ≠ u := fun H => by rw [H] at hg; omega
      have ihp := ih _ hlt (by omega : gen (parent m) ≤ gen u)
      have ihB := ihp.2 (fun H => absurd H (by omega))
      rw [Init.alive_eq _ _ _ h0, Init.alive_eq _ _ _ h0, ihp.1, ihB.1, (redo_keep hpu).2.1,
        redo_retain (ne_child hm (by omega : 0 < 2)) (ne_child hm (by omega : 1 < 2))]
    refine ⟨hA, fun hsafe => ?_⟩
    have hmu : m ≠ u := fun H => (hsafe (by rw [H])).1 H
    have hP : prior seed h (redo u ω w) m = prior seed h ω m := by
      unfold prior
      refine Finset.filter_congr fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hgj : gen j ≤ gen m := gen_mono hj.le
      rw [(ih j hj (le_trans hgj hm)).1]
      by_cases hju : j = u
      · subst hju
        have hgm : gen m = gen j := le_antisymm hm hgj
        have := (hsafe hgm).2 hj
        simp only [this, false_and, and_false]
      · rw [redo_pos j (le_trans hgj hm) hju, redo_pos m hm hmu]
    refine ⟨?_, hP⟩
    have hmax : ∀ j ∈ prior seed h ω m, j ≠ u := by
      intro j hj hju
      subst hju
      unfold prior at hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hgm : gen m = gen j := le_antisymm hm (gen_mono hj.1.le)
      exact (hsafe hgm).2 hj.1 hj.2.2.1
    rw [data_snd, data_snd]
    by_cases hne : (prior seed h ω m).Nonempty
    · have hne' : (prior seed h (redo u ω w) m).Nonempty := by rw [hP]; exact hne
      rw [dite_eq_left hne', dite_eq_left hne]
      have e : (prior seed h (redo u ω w) m).max' hne' = (prior seed h ω m).max' hne := by
        simp only [hP]
      rw [e, (redo_keep (hmax _ (Finset.max'_mem _ hne))).2.1]
    · have hne' : ¬ (prior seed h (redo u ω w) m).Nonempty := by rw [hP]; exact hne
      rw [dite_eq_right hne', dite_eq_right hne, (redo_keep hmu).2.2]

lemma redo_vnode {n v k v' j : ℕ} (hv : gen v = n) (hg : gen k = h) (hv' : gen v' = n)
    (hj : gen j ≤ h) (hjk : v' = v → j < k) :
    (Alive seed h (redo (sub v k) ω w) (sub v' j) ↔ Alive seed h ω (sub v' j)) ∧
    (ω (sub v' j)).1 = (redo (sub v k) ω w (sub v' j)).1 ∧
    (Alive seed h ω (sub v' j) →
      vnode seed h (redo (sub v k) ω w) v' j = vnode seed h ω v' j) := by
  classical
  have key : ∀ i ≤ j, (Alive seed h (redo (sub v k) ω w) (sub v' i)
        ↔ Alive seed h ω (sub v' i)) ∧
      (redo (sub v k) ω w (sub v' i)).1 = (ω (sub v' i)).1 ∧
      sub v' i ≠ sub v k ∧ gen (sub v' i) ≤ gen (sub v k) ∧ Safe h (sub v k) (sub v' i) := by
    intro i hi
    have hgi : gen i ≤ h := le_trans (gen_mono hi) hj
    have hne : sub v' i ≠ sub v k := by
      intro H
      have hvv : v' = v := sub_inj hv' hv H
      have := hjk hvv
      rw [hvv] at H
      have := (sub_strictMono v).injective H
      omega
    have hle : gen (sub v' i) ≤ gen (sub v k) := by
      rw [gen_sub hv', gen_sub hv]; omega
    have hsafe : Safe h (sub v k) (sub v' i) := by
      intro heq
      refine ⟨hne, fun hlt hb => ?_⟩
      rw [gen_sub hv', gen_sub hv] at heq
      have hih : gen i = h := by omega
      rw [top_sub hv' hih] at hb
      have hvv : v' = v := by
        have h2 := hb.2
        rw [gen_sub hv, hv', hg, Nat.add_sub_cancel_left, ← hg,
          (iter_parent_sub v _ k le_rfl).1, iter_parent_self, sub_zero] at h2
        exact h2.symm
      have h3 := hjk hvv
      rw [hvv] at hlt
      have h4 := (sub_strictMono v).lt_iff_lt.1 hlt
      omega
    exact ⟨by unfold Alive; rw [(redo_state _ hle).1], (redo_keep hne).1, hne, hle, hsafe⟩
  obtain ⟨hal, hst, hne, hle, hsafe⟩ := key j le_rfl
  refine ⟨hal, hst.symm, fun halive => ?_⟩
  have hB := (redo_state (seed := seed) (h := h) (ω := ω) (w := w) _ hle).2 hsafe
  have hkid : ∀ c < 2, (Alive seed h (redo (sub v k) ω w) (2 * sub v' j + 1 + c)
      ↔ Alive seed h ω (2 * sub v' j + 1 + c)) := by
    intro c hc
    have h0 : 2 * sub v' j + 1 + c ≠ 0 := by omega
    unfold Alive
    rw [Init.alive_eq _ _ _ h0, Init.alive_eq _ _ _ h0, parent_child hc,
      (redo_state _ hle).1, hB.1, (redo_keep hne).2.1,
      redo_retain (by omega) (by omega)]
  have hnew : IsNew seed h (redo (sub v k) ω w) (sub v' j) ↔ IsNew seed h ω (sub v' j) := by
    rw [isNew_iff, isNew_iff, hB.2]
  have hpat := pat_congr (e := fun i => (ω (sub v' i)).1)
    (ex := fun i => Alive seed h ω (sub v' i))
    (e' := fun i => (redo (sub v k) ω w (sub v' i)).1)
    (ex' := fun i => Alive seed h (redo (sub v k) ω w) (sub v' i))
    (j := j) halive (fun i hi => ⟨(key i hi).2.1.symm, (key i hi).1.symm⟩) h
  have k0 := hkid 0 (by omega)
  have k1 := hkid 1 (by omega)
  rw [Nat.add_zero] at k0
  rw [show 2 * sub v' j + 1 + 1 = 2 * sub v' j + 2 by omega] at k1
  unfold vnode
  rw [← hpat, hB.1, (redo_keep hne).2.1]
  simp only [hnew, k0, k1]

lemma redo_TF {n v k v' K : ℕ} (hv : gen v = n) (hg : gen k = h) (hv' : gen v' = n)
    (hK : K ≤ 2 ^ (h + 1) - 1) (hKk : v' = v → K ≤ k) :
    TF seed h (redo (sub v k) ω w) v' K = TF seed h ω v' K := by
  classical
  funext j
  unfold TF
  by_cases hj : j < K
  swap
  · rw [ite_eq_right (fun H => hj H.1), ite_eq_right (fun H => hj H.1)]
  have hgj : gen j ≤ h := Nat.lt_succ_iff.1 (gen_lt_iff.2 (by omega))
  have := redo_vnode (seed := seed) (ω := ω) (w := w) hv hg hv' hgj
    (fun H => lt_of_lt_of_le hj (hKk H))
  by_cases ha : Alive seed h ω (sub v' j)
  · rw [ite_eq_left ⟨hj, this.1.2 ha⟩, ite_eq_left ⟨hj, ha⟩, this.2.2 ha]
  · rw [ite_eq_right (fun H => ha (this.1.1 H.2)), ite_eq_right (fun H => ha H.2)]

/-! ## Measurability and bounds -/

lemma meas_dep {β : Type*} [MeasurableSpace β] (f : Marks d → β) (N : ℕ)
    (hf : ∀ ω ω' : Marks d, (∀ j < N, ω j = ω' j) → f ω = f ω') : Measurable f := by
  have e : f = (fun x : Fin N → Mark d =>
      f fun j => if hj : j < N then x ⟨j, hj⟩ else (0, true, true, true))
      ∘ fun (ω : Marks d) (i : Fin N) => ω i.val := by
    funext ω
    refine hf _ _ fun j hj => ?_
    simp [hj]
  rw [e]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_pi_apply _)

lemma alive_dep {ω ω' : Marks d} {N m : ℕ} (hω : ∀ j < N, ω j = ω' j) (hm : m < N) :
    Alive seed h ω m ↔ Alive seed h ω' m := by
  unfold Alive
  rw [(data_dep seed h hω m hm).2]

lemma TF_dep (v K : ℕ) {ω ω' : Marks d} (hω : ∀ j < 2 * sub v K + 3, ω j = ω' j) :
    TF seed h ω v K = TF seed h ω' v K := by
  classical
  funext j
  unfold TF
  by_cases hj : j < K
  swap
  · rw [ite_eq_right (fun H => hj H.1), ite_eq_right (fun H => hj H.1)]
  have hs : sub v j < sub v K := sub_strictMono v hj
  have hjN : sub v j < 2 * sub v K + 3 := by omega
  have ha := alive_dep (seed := seed) (h := h) hω hjN
  by_cases hx : Alive seed h ω (sub v j)
  swap
  · rw [ite_eq_right (fun H => hx H.2), ite_eq_right (fun H => hx (ha.2 H.2))]
  rw [ite_eq_left ⟨hj, hx⟩, ite_eq_left ⟨hj, ha.1 hx⟩]
  have hsub : ∀ i ≤ j, sub v i < 2 * sub v K + 3 := fun i hi =>
    lt_of_le_of_lt ((sub_strictMono v).monotone hi) hjN
  have hpat := pat_congr (e := fun i => (ω (sub v i)).1)
    (ex := fun i => Alive seed h ω (sub v i)) (e' := fun i => (ω' (sub v i)).1)
    (ex' := fun i => Alive seed h ω' (sub v i)) (j := j) hx
    (fun i hi => ⟨by rw [hω _ (hsub i hi)], alive_dep hω (hsub i hi)⟩) h
  have k0 := alive_dep (seed := seed) (h := h) (m := 2 * sub v j + 1) hω (by omega)
  have k1 := alive_dep (seed := seed) (h := h) (m := 2 * sub v j + 2) hω (by omega)
  have hP : prior seed h ω (sub v j) = prior seed h ω' (sub v j) := by
    unfold prior
    refine Finset.filter_congr fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 := data_dep seed h hω i (by omega)
    rw [h1.1, h1.2, (data_dep seed h hω _ hjN).1]
  have hnew : IsNew seed h ω (sub v j) ↔ IsNew seed h ω' (sub v j) := by
    rw [isNew_iff, isNew_iff, hP]
  unfold vnode
  rw [hpat, (data_dep seed h hω _ hjN).2, hω _ hjN]
  simp only [hnew, k0, k1]

lemma TF_bdd (v K : ℕ) (G : Forest h → ℝ) : ∃ C, ∀ ω : Marks d, |G (TF seed h ω v K)| ≤ C := by
  classical
  let ext : (Fin K → Option (Node h)) → Forest h := fun x j =>
    if hj : j < K then x ⟨j, hj⟩ else none
  have hfin : (Set.range ext).Finite := Set.finite_range ext
  obtain ⟨C, hC⟩ := (hfin.image fun F => |G F|).bddAbove
  refine ⟨C, fun ω => hC ⟨TF seed h ω v K, ⟨fun i => TF seed h ω v K i.val, ?_⟩, rfl⟩⟩
  funext j
  by_cases hj : j < K
  · simp [ext, hj]
  · simp only [ext, hj, dite_false]
    unfold TF
    rw [ite_eq_right (fun H => hj H.1)]

lemma TF_meas (v K : ℕ) (G : Forest h → ℝ) :
    Measurable fun ω : Marks d => G (TF seed h ω v K) :=
  meas_dep _ (2 * sub v K + 3) fun _ _ hω => by rw [TF_dep v K hω]

lemma alive_meas (m : ℕ) : MeasurableSet {ω : Marks d | Alive seed h ω m} := by
  have : Measurable fun ω : Marks d => (data seed h ω m).1 :=
    meas_dep _ (m + 1) fun _ _ hω => by rw [(data_dep seed h hω m (by omega)).2]
  exact this (measurableSet_singleton true)

end ArwHighDim.Seeded.VLawAux

/-! ## The two inductions -/

namespace ArwHighDim.Seeded.VLawAux

open ArwHighDim.Seeded

variable {d : ℕ}

/-- The average over the draw of the vertex `k`. -/
noncomputable def stepG {h : ℕ} (lam r p τ : ℝ) (G : Forest h → ℝ) (k : ℕ) (F : Forest h) : ℝ :=
  if pending F k then
    ∑ c : Draw h, ev (drawWeight lam (axesBefore F k) c) r p τ * G (addNode F k c)
  else G F

/-- The exploration from `k` over `m` vertices. -/
noncomputable def EG {h : ℕ} (lam r p τ : ℝ) (Φ : Forest h → ℝ) (k m : ℕ) (F : Forest h) : ℝ :=
  ev (explore lam (fun F' => MvPolynomial.C (Φ F')) (List.range' k m) F) r p τ

lemma EG_succ {h : ℕ} (lam r p τ : ℝ) (Φ : Forest h → ℝ) (k m : ℕ) (F : Forest h) :
    EG lam r p τ Φ k (m + 1) F = stepG lam r p τ (EG lam r p τ Φ (k + 1) m) k F := by
  unfold EG stepG
  rw [List.range'_succ, explore]
  split_ifs
  · rw [Init.ev_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Init.ev_mul]
  · rfl

section Fixed

variable {lam r p : ℝ} {h : ℕ} {seed : Bool} {n v : ℕ} (hd : 0 < d) (hhd : 2 ^ (h + 1) ≤ d)
  (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam ≤ 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  (hp : p ∈ Set.Icc (0 : ℝ) 1) (hh : 1 ≤ h) (hv : gen v = n)
  (hunit : ∀ᵐ ω ∂marksLaw d lam r p, ∀ j, ∃ q, (ω j).1 = nbr (0 : Site d) q)
  (H : Marks d → ℝ) (hHm : Measurable H) (hHC : ∃ C, ∀ ω, |H ω| ≤ C)
include hd hhd hs0 hs1 hr hp hh hv hunit hHm hHC

omit hh in
lemma step_int (k : ℕ) (hg : gen k = h) (hk0 : k ≠ 0)
    (hinv : ∀ ω w, H (redo (sub v k) ω w) = H ω) (G : Forest h → ℝ) :
    ∫ ω, H ω * G (TF seed h ω v (k + 1)) ∂marksLaw d lam r p
      = ∫ ω, H ω * stepG lam r p (tauOf d) G k (TF seed h ω v k) ∂marksLaw d lam r p := by
  classical
  have hkh : k < 2 ^ (h + 1) := by
    have := (gen_lt_iff (k := k) (m := h + 1)).1 (by omega)
    omega
  have hgm : Measurable fun ω : Marks d => H ω * G (TF seed h ω v (k + 1)) :=
    hHm.mul (TF_meas v (k + 1) G)
  have hgC : ∃ C, ∀ ω : Marks d, |H ω * G (TF seed h ω v (k + 1))| ≤ C := by
    obtain ⟨C, hC⟩ := hHC
    obtain ⟨C', hC'⟩ := TF_bdd (d := d) (seed := seed) v (k + 1) G
    refine ⟨C * C', fun ω => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC ω) (hC' ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hC ω))
  rw [resample_vertex hd hs0 hs1 hr hp (sub v k) _ hgm hgC]
  refine integral_congr_ae (hunit.mono fun ω hu => ?_)
  dsimp only
  set e : ℕ → Site d := fun i => (ω (sub v i)).1 with he
  set ex : ℕ → Prop := fun i => Alive seed h ω (sub v i) with hex
  set F := TF seed h ω v k with hF
  set l := cnt e ex k with hl
  have hlk : l ≤ k := cnt_le k
  have hl2 : l < 2 ^ (h + 1) := lt_of_le_of_lt hlk hkh
  have hld : l ≤ d := by omega
  choose q hq using hu
  set δ : ℕ → Fin d × Bool := fun a =>
    if H' : ∃ m, m < k ∧ Fst e ex m ∧ cnt e ex m = a then q (sub v (Nat.find H'))
    else (⟨0, hd⟩, true) with hδdef
  have hδ : ∀ m < k, Fst e ex m → e m = nbr 0 (δ (cnt e ex m)) := by
    intro m hm hmf
    have H' : ∃ m', m' < k ∧ Fst e ex m' ∧ cnt e ex m' = cnt e ex m := ⟨m, hm, hmf, rfl⟩
    have hf := Nat.find_spec H'
    have : Nat.find H' = m := by
      rcases lt_trichotomy (Nat.find H') m with hlt | heq | hgt
      · exact absurd hf.2.2 (cnt_lt hf.2.1 hlt).ne
      · exact heq
      · exact absurd hf.2.2 (cnt_lt hmf hgt).ne'
    simp only [hδdef, dite_eq_left H', this]
    exact hq _
  have haxes : axesBefore F k = l := axes_TF hkh
  have key : ∀ w : Init.ADraw d, TF seed h (redo (sub v k) ω w) v (k + 1)
      = if pending F k then addNode F k (Init.absD δ l hl2 w.1, w.2) else F := by
    intro w
    set ω' := redo (sub v k) ω w with hω'
    have hagree : ∀ i < k, (ω (sub v i)).1 = (ω' (sub v i)).1
        ∧ (Alive seed h ω (sub v i) ↔ Alive seed h ω' (sub v i)) := by
      intro i hi
      have hgi : gen i ≤ h := hg ▸ gen_mono hi.le
      have := redo_vnode (seed := seed) (ω := ω) (w := w) hv hg hv hgi (fun _ => hi)
      exact ⟨this.2.1, this.1.symm⟩
    have hFF : TF seed h ω' v k = F := by
      refine redo_TF hv hg hv ?_ (fun _ => le_rfl)
      have := (gen_lt_iff (k := k) (m := h + 1)).1 (by omega)
      omega
    have hc : ∀ m ≤ k, cnt (fun i => (ω' (sub v i)).1) (fun i => Alive seed h ω' (sub v i)) m
        = cnt e ex m := fun m hm =>
      (cnt_congr fun i hi => hagree i (lt_of_lt_of_le hi hm)).symm
    have hFst : ∀ m < k, Fst (fun i => (ω' (sub v i)).1) (fun i => Alive seed h ω' (sub v i)) m →
        Fst e ex m := by
      intro m hm hf
      refine ⟨hf.1, (hagree m hm).2.2 hf.2.1, fun i' hi' h0 hx hs => ?_⟩
      refine hf.2.2 i' hi' h0 ((hagree i' (by omega)).2.1 hx) ?_
      unfold same at hs ⊢
      simp only [← (hagree i' (by omega)).1, ← (hagree m hm).1]
      exact hs
    have hδ' : ∀ m < k, Fst (fun i => (ω' (sub v i)).1) (fun i => Alive seed h ω' (sub v i)) m →
        (ω' (sub v m)).1 = nbr 0 (δ (cnt (fun i => (ω' (sub v i)).1)
          (fun i => Alive seed h ω' (sub v i)) m)) := by
      intro m hm hf
      rw [hc m hm.le, ← (hagree m hm).1]
      exact hδ m hm (hFst m hm hf)
    have hq' : (ω' (sub v k)).1 = nbr 0 w.1 := by rw [hω', redo_self]
    have hl' : cnt (fun i => (ω' (sub v i)).1) (fun i => Alive seed h ω' (sub v i)) k
        < 2 ^ (h + 1) := by rw [hc k le_rfl]; exact hl2
    have hstep := TF_step (seed := seed) (ω := ω') hv hg hk0 hkh δ hδ' w.1 hq' hl'
    have hw : (Init.draw ω' (sub v k)).2 = w.2 := by rw [hω', redo_draw]; rfl
    rw [hstep, hFF, hw]
    simp only [hc k le_rfl, ← hl]
  simp only [hinv, key]
  unfold stepG
  by_cases hpe : pending F k
  swap
  · simp only [hpe, Bool.false_eq_true, ite_false]
    rw [← Finset.sum_mul, Init.sum_wt hd, one_mul]
  simp only [hpe, ite_true]
  have e1 : ∀ w : Init.ADraw d, Init.wt (sOf lam) r p w *
        (H ω * G (addNode F k (Init.absD δ l hl2 w.1, w.2)))
      = H ω * (Init.wt (sOf lam) r p w * G (addNode F k (Init.absD δ l hl2 w.1, w.2))) :=
    fun w => by ring
  simp only [e1, ← Finset.mul_sum]
  congr 1
  rw [Init.sum_wt_mul, haxes]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have inj : ∀ i j, i < l → j < l → (δ i).1 = (δ j).1 → i = j :=
    (rel_TF hkh δ hδ).inj
  have hst := Init.step_sum (h := h) r p hd δ l hl2 hld inj (fun s => G (addNode F k (s, c)))
  have e2 : ∀ s : Step h, ev (drawWeight lam l (s, c)) r p (tauOf d)
      = ev (stepWeight l s) r p (tauOf d) * Init.Wb (sOf lam) r p c := by
    intro s
    unfold drawWeight
    rw [Init.ev_mul, Init.ev_mul, Init.ev_mul, Init.ev_mul,
      ← Init.ev_bits (sOf lam) r p (tauOf d) c]
    ring
  calc ∑ x : Fin d × Bool, (2 * (d : ℝ))⁻¹ *
          (Init.Wb (sOf lam) r p c * G (addNode F k (Init.absD δ l hl2 x, c)))
      = Init.Wb (sOf lam) r p c * ∑ x : Fin d × Bool, (2 * (d : ℝ))⁻¹ *
          G (addNode F k (Init.absD δ l hl2 x, c)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ s : Step h, ev (drawWeight lam l (s, c)) r p (tauOf d) * G (addNode F k (s, c)) := by
        rw [hst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [e2]; ring

lemma one_vertex (hinv : ∀ k, gen k = h → ∀ ω w, H (redo (sub v k) ω w) = H ω)
    (Φ : Forest h → ℝ) :
    ∫ ω, H ω * Φ (TF seed h ω v (2 ^ (h + 1) - 1)) ∂marksLaw d lam r p
      = ∫ ω, H ω * EG lam r p (tauOf d) Φ (2 ^ h - 1) (2 ^ h) (TF seed h ω v (2 ^ h - 1))
          ∂marksLaw d lam r p := by
  have e1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have e2 : 2 ≤ 2 ^ h := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hh)
  have key : ∀ m k, k + m = 2 ^ (h + 1) - 1 → 2 ^ h - 1 ≤ k →
      ∫ ω, H ω * Φ (TF seed h ω v (2 ^ (h + 1) - 1)) ∂marksLaw d lam r p
        = ∫ ω, H ω * EG lam r p (tauOf d) Φ k m (TF seed h ω v k) ∂marksLaw d lam r p := by
    intro m
    induction m with
    | zero =>
      intro k hk _
      obtain rfl : k = 2 ^ (h + 1) - 1 := by omega
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp [EG, explore, ev]
    | succ m ih =>
      intro k hk hlo
      have hg : gen k = h := le_antisymm
        (Nat.lt_succ_iff.1 (gen_lt_iff.2 (by omega))) (le_gen_iff.2 (by omega))
      have hk0 : k ≠ 0 := by omega
      rw [ih (k + 1) (by omega) (by omega),
        step_int hd hhd hs0 hs1 hr hp hv hunit H hHm hHC k hg hk0 (hinv k hg)]
      simp only [EG_succ]
  exact key (2 ^ h) (2 ^ h - 1) (by omega) le_rfl

end Fixed

lemma ae_unit (hd : 0 < d) (lam r p : ℝ) :
    ∀ᵐ ω ∂marksLaw d lam r p, ∀ j, ∃ q, (ω j).1 = nbr (0 : Site d) q := by
  rw [ae_all_iff]
  intro j
  have hstep : ∀ᵐ x ∂stepLaw d, x ∈ Set.range (nbr (0 : Site d)) :=
    mem_ae_iff.2 (Init.stepLaw_compl hd)
  have hmark : ∀ᵐ x ∂markLaw d lam r p, x.1 ∈ Set.range (nbr (0 : Site d)) := by
    unfold markLaw
    exact Measure.quasiMeasurePreserving_fst.ae hstep
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p)
    j).quasiMeasurePreserving.ae hmark
  exact this.mono fun ω ⟨q, hq⟩ => ⟨q, hq.symm⟩

end ArwHighDim.Seeded.VLawAux

/-! ## The theorem -/

namespace ArwHighDim.Seeded

open VLawAux

theorem VLawStmt_holds : VLawStmt := by
  classical
  intro lam hlam h hh d hhd r hr p hp seed n A hA hAdep f
  have hd : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hhd
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by linarith)]
    linarith
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  set μ := marksLaw d lam r p with hμ
  have hunit := ae_unit (d := d) hd lam r p
  set a : Marks d → ℝ := A.indicator 1 with ha
  set K := 2 ^ (h + 1) - 1 with hK
  set M := 2 ^ h - 1 with hM
  set I : ℕ → Marks d → ℝ := fun v ω =>
    if Alive seed h ω v then (if TF seed h ω v K = f v then 1 else 0) else 1 with hI
  set W : ℕ → Marks d → ℝ := fun v ω =>
    if Alive seed h ω v then
      newWeight lam h r p (tauOf d) (TF seed h ω v M) (f v) else 1 with hW
  -- measurability and bounds
  have ham : Measurable a := measurable_one.indicator hA
  have haC : ∃ C, ∀ ω, |a ω| ≤ C := by
    refine ⟨1, fun ω => ?_⟩
    by_cases hω : ω ∈ A <;> simp [ha, hω]
  have hIm : ∀ v, Measurable (I v) := fun v =>
    Measurable.ite (alive_meas v)
      (TF_meas v K (fun F => if F = f v then (1 : ℝ) else 0)) measurable_const
  have hWm : ∀ v, Measurable (W v) := fun v =>
    Measurable.ite (alive_meas v)
      (TF_meas v M (fun F => newWeight lam h r p (tauOf d) F (f v))) measurable_const
  have hIC : ∀ v, ∃ C, ∀ ω, |I v ω| ≤ C := by
    refine fun v => ⟨1, fun ω => ?_⟩
    simp only [hI]
    split_ifs <;> simp
  have hWC : ∀ v, ∃ C, ∀ ω, |W v ω| ≤ C := by
    intro v
    obtain ⟨C, hC⟩ := TF_bdd (d := d) (seed := seed) v M
      (fun F => newWeight lam h r p (tauOf d) F (f v))
    refine ⟨max C 1, fun ω => ?_⟩
    simp only [hW]
    split_ifs
    · exact le_trans (hC ω) (le_max_left _ _)
    · simp
  have hmul : ∀ g g' : Marks d → ℝ, (∃ C, ∀ ω, |g ω| ≤ C) → (∃ C, ∀ ω, |g' ω| ≤ C) →
      ∃ C, ∀ ω, |g ω * g' ω| ≤ C := by
    rintro g g' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C * C', fun ω => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC ω) (hC' ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hC ω))
  have hprod : ∀ (s : Finset ℕ) (g : ℕ → Marks d → ℝ), (∀ v, ∃ C, ∀ ω, |g v ω| ≤ C) →
      ∃ C, ∀ ω, |∏ v ∈ s, g v ω| ≤ C := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun ω => by simp⟩
    | insert v s hv ih =>
      simp only [Finset.prod_insert hv]
      exact hmul _ _ (hg v) ih
  have hPm : ∀ (s : Finset ℕ) (g : ℕ → Marks d → ℝ), (∀ v, Measurable (g v)) →
      Measurable fun ω => ∏ v ∈ s, g v ω := fun s g hg =>
    Finset.measurable_prod _ fun v _ => hg v
  -- the replacement, one vertex at a time
  have main : ∀ s ⊆ genSet n,
      ∫ ω, a ω * (∏ v ∈ s, W v ω) * (∏ v ∈ genSet n \ s, I v ω) ∂μ
        = ∫ ω, a ω * ∏ v ∈ genSet n, I v ω ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvs ih =>
      intro hsub
      rw [Finset.insert_subset_iff] at hsub
      obtain ⟨hvS, hsS⟩ := hsub
      rw [← ih hsS]
      have hv : gen v = n := mem_genSet.1 hvS
      set t := genSet n \ insert v s with ht
      have hsdiff : genSet n \ s = insert v t := by
        rw [ht, Finset.sdiff_insert, Finset.insert_erase (Finset.mem_sdiff.2 ⟨hvS, hvs⟩)]
      have hvt : v ∉ t := by simp [ht]
      set H : Marks d → ℝ := fun ω => a ω * (∏ v' ∈ s, W v' ω) * (∏ v' ∈ t, I v' ω) with hH
      have hHm : Measurable H := (ham.mul (hPm s W hWm)).mul (hPm t I hIm)
      have hHC : ∃ C, ∀ ω, |H ω| ≤ C := hmul _ _ (hmul _ _ haC (hprod s W hWC)) (hprod t I hIC)
      set al : Marks d → ℝ := fun ω => if Alive seed h ω v then 1 else 0 with hal
      have halm : Measurable al :=
        Measurable.ite (alive_meas v) measurable_const measurable_const
      have halC : ∃ C, ∀ ω, |al ω| ≤ C := by
        refine ⟨1, fun ω => ?_⟩
        simp only [hal]; split_ifs <;> simp
      -- nothing in `H` sees the draws at the last level of the subtree of `v`
      have hinv : ∀ k, gen k = h → ∀ ω w, H (redo (sub v k) ω w) * al (redo (sub v k) ω w)
          = H ω * al ω := by
        intro k hg ω w
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [gen_zero] at hg
          omega
        have hgu : gen (sub v k) = n + h := by rw [gen_sub hv, hg]
        have h1 : a (redo (sub v k) ω w) = a ω := by
          have : (redo (sub v k) ω w ∈ A) ↔ ω ∈ A := by
            refine hAdep _ _ fun j hj => ?_
            have hu := (gen_spec (sub v k)).1
            rw [hgu] at hu
            exact redo_other (by omega) (by omega) (by omega)
          by_cases hω : ω ∈ A
          · simp [ha, hω, this.2 hω]
          · simp [ha, hω, mt this.1 hω]
        have halive : ∀ v', gen v' = n →
            (Alive seed h (redo (sub v k) ω w) v' ↔ Alive seed h ω v') := by
          intro v' hv'
          have := (redo_vnode (seed := seed) (ω := ω) (w := w) (j := 0) hv hg hv'
            (by rw [gen_zero]; omega) (fun _ => Nat.pos_of_ne_zero hk0)).1
          rwa [sub_zero] at this
        have hother : ∀ v' ∈ genSet n, v' ≠ v →
            I v' (redo (sub v k) ω w) = I v' ω ∧ W v' (redo (sub v k) ω w) = W v' ω := by
          intro v' hv'S hne
          have hv' : gen v' = n := mem_genSet.1 hv'S
          have e1 : TF seed h (redo (sub v k) ω w) v' K = TF seed h ω v' K :=
            redo_TF hv hg hv' le_rfl (fun H => absurd H hne)
          have e2 : TF seed h (redo (sub v k) ω w) v' M = TF seed h ω v' M := by
            refine redo_TF hv hg hv' ?_ (fun H => absurd H hne)
            have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
            omega
          simp only [hI, hW, e1, e2, halive v' hv', and_self]
        have h2 : ∏ v' ∈ s, W v' (redo (sub v k) ω w) = ∏ v' ∈ s, W v' ω :=
          Finset.prod_congr rfl fun v' hv' =>
            (hother v' (hsS hv') (fun H => hvs (H ▸ hv'))).2
        have h3 : ∏ v' ∈ t, I v' (redo (sub v k) ω w) = ∏ v' ∈ t, I v' ω := by
          refine Finset.prod_congr rfl fun v' hv' => ?_
          have hm : v' ∈ genSet n := (Finset.mem_sdiff.1 hv').1
          exact (hother v' hm (fun H => hvt (H ▸ hv'))).1
        have h4 : al (redo (sub v k) ω w) = al ω := by
          simp only [hal, halive v hv]
        simp only [hH, h1, h2, h3, h4]
      -- the vertex `v`
      have hone := one_vertex (seed := seed) (lam := lam) (r := r) (p := p) hd hhd hs0 hs1 hr hp
        hh hv hunit (fun ω => H ω * al ω) (hHm.mul halm) (hmul _ _ hHC halC) hinv
        (fun F => if F = f v then (1 : ℝ) else 0)
      have hN : ∀ F : Forest h, EG lam r p (tauOf d) (fun F => if F = f v then (1 : ℝ) else 0)
          M (2 ^ h) F = newWeight lam h r p (tauOf d) F (f v) := by
        intro F
        unfold EG newWeight
        have : (fun F' : Forest h => (MvPolynomial.C (if F' = f v then (1 : ℝ) else 0) :
            MvPolynomial (Fin 3) ℝ)) = fun F' => if F' = f v then 1 else 0 := by
          funext F'
          split_ifs <;> simp
        rw [this]
      simp only [← hμ, ← hK, ← hM, hN] at hone
      have hsplit : ∀ (X : Marks d → ℝ) (Y : Marks d → ℝ), Measurable Y →
          (∃ C, ∀ ω, |Y ω| ≤ C) → (∀ ω, X ω = if Alive seed h ω v then Y ω else 1) →
          ∫ ω, H ω * X ω ∂μ
            = (∫ ω, H ω * (1 - al ω) ∂μ) + ∫ ω, H ω * al ω * Y ω ∂μ := by
        intro X Y hYm hYC hX
        have i1 : Integrable (fun ω => H ω * (1 - al ω)) μ := by
          refine integrable_bdd _ (hHm.mul (measurable_const.sub halm)) (hmul _ _ hHC ?_)
          refine ⟨1, fun ω => ?_⟩
          simp only [hal]; split_ifs <;> simp
        have i2 : Integrable (fun ω => H ω * al ω * Y ω) μ :=
          integrable_bdd _ ((hHm.mul halm).mul hYm) (hmul _ _ (hmul _ _ hHC halC) hYC)
        rw [← integral_add i1 i2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [hX]
        simp only [hal]
        split_ifs <;> ring
      have hIv := hsplit (I v) (fun ω => if TF seed h ω v K = f v then (1 : ℝ) else 0)
        (TF_meas v K (fun F => if F = f v then (1 : ℝ) else 0))
        ⟨1, fun ω => by split_ifs <;> simp⟩ (fun ω => rfl)
      have hWv := hsplit (W v) (fun ω => newWeight lam h r p (tauOf d) (TF seed h ω v M) (f v))
        (TF_meas v M (fun F => newWeight lam h r p (tauOf d) F (f v)))
        (TF_bdd v M (fun F => newWeight lam h r p (tauOf d) F (f v))) (fun ω => rfl)
      have hL : ∫ ω, a ω * (∏ v' ∈ insert v s, W v' ω) * (∏ v' ∈ t, I v' ω) ∂μ
          = ∫ ω, H ω * W v ω ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hH, Finset.prod_insert hvs]
        ring
      have hR : ∫ ω, a ω * (∏ v' ∈ s, W v' ω) * (∏ v' ∈ genSet n \ s, I v' ω) ∂μ
          = ∫ ω, H ω * I v ω ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hH, hsdiff, Finset.prod_insert hvt]
        ring
      rw [hL, hR, hIv, hWv, hone]
  -- the two sides of the statement
  have hfin := main (genSet n) subset_rfl
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at hfin
  set E : Set (Marks d) := {ω | ∀ v ∈ genSet n, Alive seed h ω v → vraw (h + 1) seed h ω v = f v}
    with hE
  have hvr1 : ∀ (ω : Marks d) (v : ℕ), vraw (h + 1) seed h ω v = TF seed h ω v K := fun ω v =>
    vraw_eq_TF (h + 1) seed h ω v
  have hvr0 : ∀ (ω : Marks d) (v : ℕ), vraw h seed h ω v = TF seed h ω v M := fun ω v =>
    vraw_eq_TF h seed h ω v
  have hIE : ∀ ω, ∏ v ∈ genSet n, I v ω = if ω ∈ E then 1 else 0 := by
    intro ω
    split_ifs with hω
    · refine Finset.prod_eq_one fun v hv => ?_
      simp only [hI]
      split_ifs with h1 h2
      · rfl
      · exact absurd ((hvr1 ω v) ▸ hω v hv h1) h2
      · rfl
    · simp only [hE, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨v, hv, hal, hne⟩ := hω
      refine Finset.prod_eq_zero hv ?_
      rw [hvr1] at hne
      simp only [hI, ite_eq_left hal, ite_eq_right hne]
  have hEm : MeasurableSet E := by
    have : E = {ω | ∏ v ∈ genSet n, I v ω = 1} := by
      ext ω
      show ω ∈ E ↔ ∏ v ∈ genSet n, I v ω = 1
      rw [hIE]
      split_ifs with h1 <;> simp [h1]
    rw [this]
    exact (hPm _ I hIm) (measurableSet_singleton 1)
  have hL : μ.real (A ∩ E) = ∫ ω, a ω * ∏ v ∈ genSet n, I v ω ∂μ := by
    rw [← integral_indicator_one (hA.inter hEm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hIE]
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ E <;> simp [ha, h1, h2]
  rw [hL, ← hfin, ← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  by_cases h1 : ω ∈ A
  · rw [Set.indicator_of_mem h1]
    simp only [ha, Set.indicator_of_mem h1, Pi.one_apply, one_mul]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [hW, hvr0]
  · rw [Set.indicator_of_notMem h1]
    simp only [ha, Set.indicator_of_notMem h1, zero_mul]

end ArwHighDim.Seeded
