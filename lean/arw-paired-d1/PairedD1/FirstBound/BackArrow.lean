/-
Lines 699-706 of the text: given a terminal sleeper in the right half, all arrows at index zero
point left with probability at least `1 / (2 (n + 1))`.

The initial arrows are the last exits of ordinary walks from the terminal sleepers (the inverse
map), and the future letters are independent of the terminal bits. One sleeper `x` is routed
last. Its probability of visiting every site and leaving at the left end, `x / (n (n + 1))`, is
read off from the invariance of the tree law when one walker is added.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.OneCut
import PairedD1.Common.LeastExistence
import ArwStacks.MeanJumps
import ArwStacks.ShiftBijection
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ZeroBitTest
import ArwStacks.LeastExists

open MeasureTheory ProbabilityTheory Filter ArwStacks
open scoped ENNReal

namespace ArwHyper
namespace P1_BackArrowAux

variable {n : ℕ}

/-! ### The line -/

lemma acyc_step {a : Fin n → Bool} (h : (lineZ n).Acyclic a) (i j : Fin n) (hij : i.1 + 1 = j.1)
    (hi : a i = true) : a j = true := by
  by_contra hj
  rw [Bool.not_eq_true] at hj
  obtain ⟨k, hk, hk'⟩ := h {i, j} ⟨i, by simp⟩
  rcases Finset.mem_insert.1 hk with rfl | hk
  · refine hk' j (by simp) ?_
    rw [L2aAux.head_iff, hi]
    exact hij.symm
  · rw [Finset.mem_singleton] at hk
    subst hk
    refine hk' i (by simp) ?_
    rw [L2aAux.head_iff, hj]
    exact hij

lemma acyc_up {a : Fin n → Bool} (h : (lineZ n).Acyclic a) (i j : Fin n) (hij : i.1 ≤ j.1)
    (hi : a i = true) : a j = true := by
  have key : ∀ m, i.1 ≤ m → ∀ hm : m < n, a ⟨m, hm⟩ = true := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => hi
    | succ m _ ih => exact fun hm' => acyc_step h ⟨m, by omega⟩ _ rfl (ih (by omega))
  exact key j.1 hij j.2

/-- Signed number of letters `c` used at the site `k`; zero outside the interval. -/
noncomputable def used (e : Dirs fun _ : Fin n => Bool) (q : Fin n → ℤ) (c : Bool) (k : ℕ) : ℤ :=
  if h : k < n then count (e ⟨k, h⟩) {c} (q ⟨k, h⟩) else 0

lemma pick (f : ℕ → ℤ) (m : ℕ) :
    ∑ i : Fin n, (if i.1 = m then f i.1 else 0) = if m < n then f m else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = m then f i else 0), Finset.sum_ite_eq']
  simp

lemma arr_line (e : Dirs fun _ : Fin n => Bool) (q : Fin n → ℤ) (j : Fin n) :
    (lineZ n).arr e q j
      = (if 0 < j.1 then used e q true (j.1 - 1) else 0) + used e q false (j.1 + 1) := by
  have hterm : ∀ i : Fin n, count (e i) {a | (lineZ n).head i a = some j} (q i)
      = (if i.1 + 1 = j.1 then used e q true i.1 else 0)
        + (if i.1 = j.1 + 1 then used e q false i.1 else 0) := by
    intro i
    have hu : ∀ c, used e q c i.1 = count (e i) {c} (q i) := fun c => by
      simp [used, i.2]
    rw [hu, hu]
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ i.1 = j.1 + 1 := by omega
      have hset : {a | (lineZ n).head i a = some j} = {true} := by
        ext a
        rw [Set.mem_ofPred_eq, L2aAux.head_iff]
        cases a
        · simp; omega
        · simp; omega
      rw [hset, ite_eq_left h1, ite_eq_right h2, add_zero]
    by_cases h2 : i.1 = j.1 + 1
    · have hset : {a | (lineZ n).head i a = some j} = {false} := by
        ext a
        rw [Set.mem_ofPred_eq, L2aAux.head_iff]
        cases a
        · simp; omega
        · simp; omega
      rw [hset, ite_eq_right h1, ite_eq_left h2, zero_add]
    · have hset : {a | (lineZ n).head i a = some j} = ∅ := by
        ext a
        rw [Set.mem_ofPred_eq, L2aAux.head_iff]
        cases a
        · simp; omega
        · simp; omega
      rw [hset, ite_eq_right h1, ite_eq_right h2, L2aAux.count_empty, add_zero]
  unfold Net.arr
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, pick (used e q false)]
  congr 1
  · by_cases hj : 0 < j.1
    · have h : ∀ i : Fin n, (if i.1 + 1 = j.1 then used e q true i.1 else 0)
          = if i.1 = j.1 - 1 then used e q true i.1 else 0 := fun i =>
        if_congr (by omega) rfl rfl
      rw [Finset.sum_congr rfl fun i _ => h i, pick (used e q true), ite_eq_left hj,
        ite_eq_left (show j.1 - 1 < n by omega)]
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  · by_cases h : j.1 + 1 < n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, used, dite_eq_right h]

lemma count_split (s : ℤ → Bool) {l : ℤ} (hl : 0 ≤ l) :
    count s {true} l + count s {false} l = l := by
  unfold count
  rw [Finset.Ioc_eq_empty (a := l) (b := 0) (by omega)]
  simp only [Finset.sum_empty, sub_zero, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (show ∑ _k ∈ Finset.Ioc 0 l, (1 : ℤ) = l by simp [hl])
  cases hk : s k <;> simp

lemma count_pos (s : ℤ → Bool) {l : ℤ} (hl : 1 ≤ l) : 1 ≤ count s {s l} l := by
  unfold count
  rw [Finset.Ioc_eq_empty (a := l) (b := 0) (by omega), Finset.sum_empty, sub_zero]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => ?_)
    (show l ∈ Finset.Ioc 0 l from Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩))
  · simp
  · split_ifs <;> norm_num

/-- What one walker from `i0` does, when the arrows before and after have no cycle. -/
lemma walker (e : Dirs fun _ : Fin n => Bool) (i0 last : Fin n) (hlast : last.1 + 1 = n)
    (q : Fin n → ℤ) (hq : ∀ j, (Pi.single i0 1 : Fin n → ℤ) j + (lineZ n).arr e q j = q j)
    (hq0 : 0 ≤ q) (ha : (lineZ n).Acyclic fun i => e i (q i))
    (ha0 : (lineZ n).Acyclic fun i => e i 0) :
    ((∀ j, e j (q j) = false) ↔
        (∀ j, 1 ≤ q j ∧ e j (q j) = false) ∨ (q last = 0 ∧ ∀ j, e j 0 = false)) ∧
      (e i0 (q i0) = false ↔ (∀ j, 1 ≤ q j ∧ e j (q j) = false) ∨ q last = 0) := by
  set R := used e q true with hR
  set L := used e q false with hL
  have hnn : ∀ c k, 0 ≤ used e q c k := by
    intro c k
    unfold used
    split
    · rename_i h
      have h0 : count (e ⟨k, h⟩) {c} 0 = 0 := by simp [count]
      exact h0 ▸ L2aAux.count_mono_le _ _ (hq0 _)
    · exact le_rfl
  have hsum : ∀ (k : ℕ) (h : k < n), R k + L k = q ⟨k, h⟩ := by
    intro k h
    rw [hR, hL, used, used, dite_eq_left h, dite_eq_left h]
    exact count_split _ (hq0 _)
  have hpos : ∀ (k : ℕ) (h : k < n) (c : Bool), 1 ≤ q ⟨k, h⟩ →
      e ⟨k, h⟩ (q ⟨k, h⟩) = c → 1 ≤ used e q c k := by
    intro k h c h1 h2
    rw [used, dite_eq_left h, ← h2]
    exact count_pos _ h1
  have hflux : ∀ (k : ℕ) (h : k < n), q ⟨k, h⟩
      = (if k = i0.1 then 1 else 0) + (if 0 < k then R (k - 1) else 0) + L (k + 1) := by
    intro k h
    rw [← hq ⟨k, h⟩, arr_line, ← hR, ← hL, add_assoc, Pi.single_apply]
    congr 1
    simp [Fin.ext_iff]
  have hLn : L n = 0 := by rw [hL, used, dite_eq_right (lt_irrefl n)]
  have hD : ∀ k, k < n → R k - L (k + 1) = (if i0.1 ≤ k then 1 else 0) - L 0 := by
    intro k
    induction k with
    | zero =>
      intro h
      have h1 := hflux 0 h
      have h2 := hsum 0 h
      simp only [lt_self_iff_false, ite_false, add_zero] at h1
      have h3 : (if i0.1 ≤ 0 then (1 : ℤ) else 0) = if 0 = i0.1 then 1 else 0 :=
        if_congr (by omega) rfl rfl
      rw [h3]
      omega
    | succ k ih =>
      intro h
      have h1 := hflux (k + 1) h
      have h2 := hsum (k + 1) h
      have h3 := ih (by omega)
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel] at h1
      have h4 : (if i0.1 ≤ k + 1 then (1 : ℤ) else 0)
          = (if k + 1 = i0.1 then 1 else 0) + if i0.1 ≤ k then 1 else 0 := by
        split_ifs <;> omega
      rw [h4]
      omega
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i0.2
  have hi0 := i0.2
  have hlastn : last.1 = n - 1 := by omega
  have hout : R (n - 1) + L 0 = 1 := by
    have h := hD (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, hLn, ite_eq_left (by omega)] at h
    omega
  have hqi0 : 1 ≤ q i0 := by
    have h := hflux i0.1 i0.2
    rw [ite_eq_left rfl] at h
    have h1 : 0 ≤ (if 0 < i0.1 then R (i0.1 - 1) else 0) := by
      split_ifs
      · exact hnn _ _
      · exact le_rfl
    have h2 : 0 ≤ L (i0.1 + 1) := hnn _ _
    have h3 : q ⟨i0.1, i0.2⟩ = q i0 := rfl
    omega
  -- no walker leaves at the right end: the last exit from `i0` is to the left
  have hC2 : R (n - 1) = 0 → e i0 (q i0) = false := by
    intro h0
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have key : ∀ k, i0.1 ≤ k → k < n → 1 ≤ R k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => hpos i0.1 i0.2 true hqi0 hc
      | succ k hk ih =>
        intro hk'
        have h1 := ih (by omega)
        have h2 := hD k (by omega)
        rw [ite_eq_left hk] at h2
        have h3 := hsum (k + 1) hk'
        have h4 : (0 : ℤ) ≤ R (k + 1) := hnn _ _
        refine hpos (k + 1) hk' true (by omega) ?_
        exact acyc_up ha i0 ⟨k + 1, hk'⟩ (by simp only; omega) hc
    have := key (n - 1) (by omega) (by omega)
    omega
  have hC3 : e i0 (q i0) = false → R (n - 1) = 0 := by
    intro hc
    by_contra h0
    have h1 : (0 : ℤ) ≤ R (n - 1) := hnn _ _
    have h2 : (0 : ℤ) ≤ L 0 := hnn _ _
    have hL0 : L 0 = 0 := by omega
    have key : ∀ d k (h : k < n), k + d = i0.1 → 1 ≤ L k ∧ e ⟨k, h⟩ (q ⟨k, h⟩) = false := by
      intro d
      induction d with
      | zero =>
        intro k h hk
        have : (⟨k, h⟩ : Fin n) = i0 := Fin.ext (by simpa using hk)
        rw [this]
        refine ⟨?_, hc⟩
        have : k = i0.1 := by omega
        rw [this]
        exact hpos i0.1 i0.2 false hqi0 hc
      | succ d ih =>
        intro k h hk
        have h' : k + 1 < n := by omega
        obtain ⟨h1, h2⟩ := ih (k + 1) h' (by omega)
        have h3 := hD k h
        rw [ite_eq_right (by omega), hL0] at h3
        have h4 := hsum k h
        have h5 : (0 : ℤ) ≤ L k := hnn _ _
        have hf : e ⟨k, h⟩ (q ⟨k, h⟩) = false := by
          by_contra hf
          rw [Bool.not_eq_false] at hf
          have := acyc_up ha ⟨k, h⟩ ⟨k + 1, h'⟩ (Nat.le_succ k) hf
          rw [h2] at this
          exact Bool.false_ne_true this
        exact ⟨hpos k h false (by omega) hf, hf⟩
    have := (key i0.1 0 hn (by omega)).1
    omega
  have hC4 : R (n - 1) = 0 → 1 ≤ q last → ∀ j, 1 ≤ q j ∧ e j (q j) = false := by
    intro h0 h1
    have hlf : e last (q last) = false := by
      by_contra hf
      rw [Bool.not_eq_false] at hf
      have := hpos last.1 last.2 true h1 hf
      rw [hlastn] at this
      change 1 ≤ R (n - 1) at this
      omega
    have hall : ∀ j, e j (q j) = false := by
      intro j
      by_contra hf
      rw [Bool.not_eq_false] at hf
      have := acyc_up ha j last (by have := j.2; omega) hf
      rw [hlf] at this
      exact Bool.false_ne_true this
    have hL0 : L 0 = 1 := by omega
    have hlow : ∀ k (h : k < n), k ≤ i0.1 → 1 ≤ q ⟨k, h⟩ := by
      intro k h hk
      rcases k with _ | k
      · have h2 := hsum 0 h
        have h3 : (0 : ℤ) ≤ R 0 := hnn _ _
        omega
      · have h2 := hD k (by omega)
        rw [ite_eq_right (by omega), hL0] at h2
        have h3 := hsum (k + 1) h
        have h4 : (0 : ℤ) ≤ R (k + 1) := hnn _ _
        have h5 : (0 : ℤ) ≤ R k := hnn _ _
        omega
    have hhigh : ∀ d k (h : k < n), k + d = n - 1 → i0.1 ≤ k → 1 ≤ q ⟨k, h⟩ := by
      intro d
      induction d with
      | zero =>
        intro k h hk _
        have : (⟨k, h⟩ : Fin n) = last := Fin.ext (by simp only; omega)
        rw [this]
        exact h1
      | succ d ih =>
        intro k h hk hik
        have h' : k + 1 < n := by omega
        have h2 := ih (k + 1) h' (by omega) (by omega)
        have h3 := hpos (k + 1) h' false h2 (hall _)
        change 1 ≤ L (k + 1) at h3
        have h4 := hD k h
        rw [ite_eq_left hik, hL0] at h4
        have h5 := hsum k h
        have h6 : (0 : ℤ) ≤ L k := hnn _ _
        omega
    intro j
    refine ⟨?_, hall j⟩
    by_cases hj : j.1 ≤ i0.1
    · exact hlow j.1 j.2 hj
    · exact hhigh (n - 1 - j.1) j.1 j.2 (by have := j.2; omega) (by omega)
  have hC5 : q last = 0 → R (n - 1) = 0 := by
    intro h
    have h2 := hsum (n - 1) (by omega)
    have h3 : (⟨n - 1, by omega⟩ : Fin n) = last := Fin.ext hlastn.symm
    rw [h3, h] at h2
    have h4 : (0 : ℤ) ≤ R (n - 1) := hnn _ _
    have h5 : (0 : ℤ) ≤ L (n - 1) := hnn _ _
    omega
  have hcase : q last = 0 ∨ 1 ≤ q last := by
    have : (0 : ℤ) ≤ q last := hq0 last
    omega
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · rcases hcase with h0 | h1
    · refine Or.inr ⟨h0, fun j => ?_⟩
      by_contra hf
      rw [Bool.not_eq_false] at hf
      have h2 := acyc_up ha0 j last (by have := j.2; omega) hf
      have h3 := h last
      rw [h0] at h3
      rw [h3] at h2
      exact Bool.false_ne_true h2
    · exact Or.inl (hC4 (hC3 (h i0)) h1)
  · rintro (h | ⟨h0, h⟩) j
    · exact (h j).2
    · by_contra hf
      rw [Bool.not_eq_false] at hf
      have h2 := acyc_up ha j last (by have := j.2; omega) hf
      rw [h0, h last] at h2
      exact Bool.false_ne_true h2
  · rcases hcase with h0 | h1
    · exact Or.inr h0
    · exact Or.inl (hC4 (hC3 h) h1)
  · rintro (h | h)
    · exact (h i0).2
    · exact hC2 (hC5 h)

/-! ### Least solutions and the future letters -/

/-- The letters at the positive indices. -/
def fut (ω : Env fun _ : Fin n => Bool) : Fin n → ℕ → Bool := fun i k => ω.1 i (k + 1)

/-- Directions with the letters `f` at the positive indices. -/
def back (f : Fin n → ℕ → Bool) : Dirs fun _ : Fin n => Bool :=
  fun i k => if 1 ≤ k then f i (k - 1).toNat else false

lemma back_fut (ω : Env fun _ : Fin n => Bool) (i : Fin n) {k : ℤ} (hk : 1 ≤ k) :
    back (fut ω) i k = ω.1 i k := by
  simp only [back, ite_eq_left hk, fut]
  have h : (((k - 1).toNat : ℕ) : ℤ) + 1 = k := by omega
  rw [h]

lemma iter_back (ω : Env fun _ : Fin n => Bool) {s : Fin n → ℤ} (hs : 0 ≤ s) (m : ℕ) :
    Mean.iter (lineZ n) (back (fut ω)) s m = Mean.iter (lineZ n) ω.1 s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext j
    simp only [Mean.iter, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := Mean.iter_nonneg (lineZ n) ω.1 hs m i
    simp only [Pi.zero_apply] at h0
    unfold count
    rw [Finset.Ioc_eq_empty (a := Mean.iter (lineZ n) ω.1 s m i) (b := 0) (by omega)]
    simp only [Finset.sum_empty, sub_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [back_fut ω i (by have := (Finset.mem_Ioc.1 hk).1; omega)]

/-- Every site is visited and left last to the left. -/
def TF (s : Fin n → ℤ) : Set (Fin n → ℕ → Bool) :=
  {f | ∀ᶠ m in atTop, ∀ i, 1 ≤ Mean.iter (lineZ n) (back f) s m i ∧
    back f i (Mean.iter (lineZ n) (back f) s m i) = false}

/-- The site `last` is not visited. -/
def T0 (s : Fin n → ℤ) (last : Fin n) : Set (Fin n → ℕ → Bool) :=
  {f | ∀ᶠ m in atTop, Mean.iter (lineZ n) (back f) s m last = 0}

lemma iter_fut {ω : Env fun _ : Fin n => Bool} {s q : Fin n → ℤ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hl : IsLeast {x | (lineZ n).Super0 ω.1 s x} q) :
    ∀ᶠ m in atTop, Mean.iter (lineZ n) (back (fut ω)) s m = q := by
  filter_upwards [Mean.eventually_iter_eq (lineZ n) ω.1 hs hq hl] with m hm
  rw [iter_back ω hs, hm]

lemma mem_TF {ω : Env fun _ : Fin n => Bool} {s q : Fin n → ℤ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hl : IsLeast {x | (lineZ n).Super0 ω.1 s x} q) :
    fut ω ∈ TF s ↔ ∀ i, 1 ≤ q i ∧ ω.1 i (q i) = false := by
  have h : ∀ᶠ m in atTop, (∀ i, 1 ≤ Mean.iter (lineZ n) (back (fut ω)) s m i ∧
      back (fut ω) i (Mean.iter (lineZ n) (back (fut ω)) s m i) = false) ↔
        ∀ i, 1 ≤ q i ∧ ω.1 i (q i) = false := by
    filter_upwards [iter_fut hs hq hl] with m hm
    rw [hm]
    refine forall_congr' fun i => and_congr_right fun hi => ?_
    rw [back_fut ω i hi]
  exact (eventually_congr h).trans eventually_const

lemma mem_T0 {ω : Env fun _ : Fin n => Bool} {s q : Fin n → ℤ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hl : IsLeast {x | (lineZ n).Super0 ω.1 s x} q) (last : Fin n) :
    fut ω ∈ T0 s last ↔ q last = 0 := by
  have h : ∀ᶠ m in atTop, Mean.iter (lineZ n) (back (fut ω)) s m last = 0 ↔ q last = 0 := by
    filter_upwards [iter_fut hs hq hl] with m hm
    rw [hm]
  exact (eventually_congr h).trans eventually_const

lemma measurable_back : Measurable (back (n := n)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  unfold back
  split
  · exact (measurable_pi_apply _).comp (measurable_pi_apply i)
  · exact measurable_const

lemma measurable_iter_back (s : Fin n → ℤ) (m : ℕ) :
    Measurable fun f : Fin n → ℕ → Bool => Mean.iter (lineZ n) (back f) s m :=
  (Mean.meas_iter (lineZ n) s m).comp measurable_back

lemma measurable_eventually {X : Type*} [MeasurableSpace X] {p : ℕ → X → Prop}
    (hp : ∀ m, MeasurableSet {x | p m x}) : MeasurableSet {x | ∀ᶠ m in atTop, p m x} := by
  have h : {x | ∀ᶠ m in atTop, p m x} = ⋃ N, ⋂ m, ⋂ (_ : N ≤ m), {x | p m x} := by
    ext x
    simp [eventually_atTop]
  rw [h]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => hp m

lemma measurableSet_TF (s : Fin n → ℤ) : MeasurableSet (TF s) := by
  refine measurable_eventually fun m => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hx : Measurable fun f : Fin n → ℕ → Bool => Mean.iter (lineZ n) (back f) s m i :=
    (measurable_pi_apply i).comp (measurable_iter_back s m)
  have h : {f : Fin n → ℕ → Bool | 1 ≤ Mean.iter (lineZ n) (back f) s m i ∧
      back f i (Mean.iter (lineZ n) (back f) s m i) = false}
      = ⋃ k : ℤ, {f | Mean.iter (lineZ n) (back f) s m i = k} ∩ {f | 1 ≤ k ∧ back f i k = false} := by
    ext f
    simp
  rw [h]
  refine MeasurableSet.iUnion fun k => (hx (measurableSet_singleton k)).inter ?_
  refine (MeasurableSet.const _).inter ?_
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_back))
    (measurableSet_singleton false)

lemma measurableSet_T0 (s : Fin n → ℤ) (last : Fin n) : MeasurableSet (T0 s last) :=
  measurable_eventually fun m =>
    ((measurable_pi_apply last).comp (measurable_iter_back s m)) (measurableSet_singleton 0)

lemma measurable_fut : Measurable (fut (n := n)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun _k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)

/-! ### The law of the interval -/

noncomputable abbrev bits (n : ℕ) (lam : Model) : Measure (Bits (Fin n)) :=
  lam.all _

noncomputable abbrev mu (n : ℕ) (lam : Model) : Measure (Env fun _ : Fin n => Bool) :=
  (lineZ n).lawF (bits n lam)

lemma stat_bits (lam : Model) : Stationary (bits n lam) := LeastAE.stationary_modelAll lam _

/-- No cycle at index zero, and every source has a least solution. -/
def Good (ω : Env fun _ : Fin n => Bool) : Prop :=
  ω ∈ (lineZ n).Fev ∧ ∀ s : Fin n → ℤ, ∃ q, IsLeast {x | (lineZ n).Super0 ω.1 s x} q

lemma ae_exists (lam : Model) : ∀ᵐ ω ∂mu n lam, ∀ t : Fin n → ℤ,
    (∃ z, IsLeast {z | (lineZ n).Super ω t z} z) ∧
      ∃ q, IsLeast {q | (lineZ n).Super0 ω.1 t q} q := by
  have h := LeastExists_holds (lineZ n) (bits n lam) (stat_bits lam) (LeastAE.transient_lineZ n)
  have h' := (cond_absolutelyContinuous (μ := (lineZ n).law (bits n lam))
    (s := (lineZ n).Fev)).ae_le h
  filter_upwards [h'] with ω hω t
  exact ⟨(hω t).1, (hω t).2.1⟩

lemma ae_good (lam : Model) : ∀ᵐ ω ∂mu n lam, Good ω := by
  have hF : MeasurableSet (lineZ n).Fev := (AllMeasurable_holds (net := lineZ n)).1
  filter_upwards [ae_cond_mem (μ := (lineZ n).law (bits n lam)) hF, ae_exists lam] with ω h1 h2
  exact ⟨h1, fun s => (h2 s).2⟩

lemma qsol_eq {e : Dirs fun _ : Fin n => Bool} {s q : Fin n → ℤ}
    (h : IsLeast {x | (lineZ n).Super0 e s x} q) : (lineZ n).qsol e s = q := by
  have hex : ∃ x, IsLeast {x | (lineZ n).Super0 e s x} x := ⟨q, h⟩
  unfold Net.qsol least
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique h

lemma good_sol {ω : Env fun _ : Fin n => Bool} (hω : Good ω) {s : Fin n → ℤ} (hs : 0 ≤ s) :
    IsLeast {x | (lineZ n).Super0 ω.1 s x} ((lineZ n).qsol ω.1 s) ∧
      (∀ j, s j + (lineZ n).arr ω.1 ((lineZ n).qsol ω.1 s) j = (lineZ n).qsol ω.1 s j) ∧
      0 ≤ (lineZ n).qsol ω.1 s ∧
      (lineZ n).Acyclic fun i => ω.1 i ((lineZ n).qsol ω.1 s i) := by
  obtain ⟨q, hq⟩ := hω.2 s
  rw [qsol_eq hq]
  have hsol := (LeastSolves_holds (lineZ n) ω s q).2.1 hq
  have h0 : ∀ j, (0 : Fin n → ℤ) j + (lineZ n).arr ω.1 0 j = (0 : Fin n → ℤ) j := by
    intro j
    simp [Mean.arr_zero]
  have hl0 := (ZeroBitTest_holds (lineZ n) ω.1 0 0 fun j => (h0 j).symm).2 hω.1
  refine ⟨hq, hsol, hl0.2 fun j => ?_, (ZeroBitTest_holds (lineZ n) ω.1 s q fun j => (hsol j).symm).1 hq⟩
  have h1 := hsol j
  have h2 : (0 : ℤ) ≤ s j := hs j
  simp only [Pi.zero_apply, zero_add]
  omega

/-- Adding walkers. -/
noncomputable def add (s : Fin n → ℤ) (ω : Env fun _ : Fin n => Bool) :
    Env fun _ : Fin n => Bool :=
  shift ((lineZ n).qsol ω.1 s) ((lineZ n).qsol ω.1 s) ω

lemma measurable_shift₂ : Measurable fun p : (Fin n → ℤ) × (Fin n → ℤ) ×
    (Env fun _ : Fin n => Bool) => shift p.1 p.2.1 p.2.2 := by
  have h : ∀ m m' : Fin n → ℤ, Measurable (shift m m' :
      Env (fun _ : Fin n => Bool) → Env fun _ : Fin n => Bool) := fun m m' =>
    (((ShiftsPreserve_holds (lineZ n) (iidBits fun _ => (1 : ℝ)))
      (LeastAE.stationary_iidBits _)).1 m m').measurable
  have h2 : ∀ m : Fin n → ℤ, Measurable fun p : (Fin n → ℤ) × (Env fun _ : Fin n => Bool) =>
      shift m p.1 p.2 := fun m => measurable_from_prod_countable_right fun m' => h m m'
  exact measurable_from_prod_countable_right fun m => h2 m

lemma measurable_add (s : Fin n → ℤ) : Measurable (add s) := by
  have hq : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).qsol ω.1 s :=
    ((AllMeasurable_holds (net := lineZ n)).2.2.2.2.1 s).comp measurable_fst
  exact measurable_shift₂.comp (hq.prodMk (hq.prodMk measurable_id))

lemma map_add (lam : Model) (s : Fin n → ℤ) : Measure.map (add s) (mu n lam) = mu n lam :=
  OrdinaryAction_holds (net := lineZ n) (ν := bits n lam) (stat_bits lam)
    (LeastAE.transient_lineZ n) s

lemma real_add (lam : Model) (s : Fin n → ℤ) {B : Set (Env fun _ : Fin n => Bool)}
    (hB : MeasurableSet B) : (mu n lam).real (add s ⁻¹' B) = (mu n lam).real B := by
  rw [← map_measureReal_apply (measurable_add s) hB, map_add]

lemma fresh (lam : Model) (E : Set (Env fun _ : Fin n => Bool))
    (hE : E ∈ [(lineZ n).Fev, (lineZ n).Gev]) :
    let past : Env (fun _ : Fin n => Bool) → (Fin n → ℕ → Bool) × Bits (Fin n) :=
      fun ω => (fun i k => ω.1 i (-(k : ℤ)), ω.2)
    IndepFun fut past (((lineZ n).law (bits n lam))[|E]) ∧
      Measure.map fut (((lineZ n).law (bits n lam))[|E])
        = Measure.map fut ((lineZ n).law (bits n lam)) :=
  FreshDirections_holds (lineZ n) (bits n lam) SelectionProb_holds
    (AllMeasurable_holds (net := lineZ n)) (stat_bits lam) (LeastAE.transient_lineZ n) E hE

/-- One walker visits every site and leaves at the left end. -/
lemma single (lam : Model) (i0 last : Fin n) (hlast : last.1 + 1 = n) (hhalf : n ≤ 2 * (i0.1 + 1))
    [IsProbabilityMeasure (mu n lam)]
    (hα : (mu n lam).real {ω | ∀ j, ω.1 j 0 = false} = 1 / ((n : ℝ) + 1))
    (hβ : (mu n lam).real {ω | ω.1 i0 0 = false} = ((n : ℝ) - i0.1) / ((n : ℝ) + 1)) :
    1 / (2 * ((n : ℝ) + 1)) ≤ (mu n lam).real (fut ⁻¹' TF (Pi.single i0 1)) := by
  set δ : Fin n → ℤ := Pi.single i0 1 with hδ
  have hδ0 : 0 ≤ δ := by
    intro j
    rw [hδ, Pi.zero_apply, Pi.single_apply]
    split_ifs <;> norm_num
  set G : Set (Env fun _ : Fin n => Bool) := fut ⁻¹' TF δ with hG
  set Z : Set (Env fun _ : Fin n => Bool) := fut ⁻¹' T0 δ last with hZ
  set A : Set (Env fun _ : Fin n => Bool) := {ω | ∀ j, ω.1 j 0 = false} with hA
  set B : Set (Env fun _ : Fin n => Bool) := {ω | ω.1 i0 0 = false} with hB
  have hcoord : ∀ j : Fin n, Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.1 j 0 :=
    fun j => (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
  have hBm : MeasurableSet B := hcoord i0 (measurableSet_singleton false)
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hcoord j (measurableSet_singleton false)
  have hGm : MeasurableSet G := measurable_fut (measurableSet_TF δ)
  have hZm : MeasurableSet Z := measurable_fut (measurableSet_T0 δ last)
  have hae : ∀ᵐ ω ∂mu n lam, (ω ∈ add δ ⁻¹' A ↔ ω ∈ G ∪ Z ∩ A) ∧
      (ω ∈ add δ ⁻¹' B ↔ ω ∈ G ∪ Z) ∧ (ω ∈ G → ω ∉ Z) := by
    filter_upwards [ae_good lam] with ω hω
    obtain ⟨hl, hsol, hq0, hac⟩ := good_sol hω hδ0
    set q := (lineZ n).qsol ω.1 δ with hq
    have hw := walker ω.1 i0 last hlast q hsol hq0 hac hω.1
    have hg : ω ∈ G ↔ ∀ j, 1 ≤ q j ∧ ω.1 j (q j) = false := mem_TF hδ0 hq0 hl
    have hz : ω ∈ Z ↔ q last = 0 := mem_T0 hδ0 hq0 hl last
    have hadd : ∀ j, (add δ ω).1 j 0 = ω.1 j (q j) := by
      intro j
      simp only [add, shift, ← hq, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.mem_union, Set.mem_inter_iff, hg, hz]
      refine Iff.trans ?_ hw.1
      exact forall_congr' fun j => by rw [hadd]
    · rw [Set.mem_union, hg, hz]
      refine Iff.trans ?_ hw.2
      change (add δ ω).1 i0 0 = false ↔ _
      rw [hadd]
    · intro h1 h2
      have h3 := ((hg.1 h1) last).1
      rw [hz.1 h2] at h3
      omega
  have hAe : (mu n lam).real A = (mu n lam).real (G ∪ Z ∩ A) := by
    rw [← real_add lam δ hAm]
    exact measureReal_congr (hae.mono fun ω h => propext h.1)
  have hBe : (mu n lam).real B = (mu n lam).real (G ∪ Z) := by
    rw [← real_add lam δ hBm]
    exact measureReal_congr (hae.mono fun ω h => propext h.2.1)
  have hdis : AEDisjoint (mu n lam) G Z := by
    refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun ω h h' => ?_)
    exact h.2.2 h'.1 h'.2
  have hZA : (mu n lam).real (Z ∩ A) = (mu n lam).real Z * (mu n lam).real A := by
    have h := (fresh (n := n) lam (lineZ n).Fev (by simp)).1
    have h2 := h.measure_inter_preimage_eq_mul (T0 δ last)
      {p : (Fin n → ℕ → Bool) × Bits (Fin n) | ∀ j, p.1 j 0 = false}
      (measurableSet_T0 δ last) (by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j =>
          (show Measurable fun p : (Fin n → ℕ → Bool) × Bits (Fin n) => p.1 j 0 from
            (measurable_pi_apply (0 : ℕ)).comp ((measurable_pi_apply j).comp measurable_fst))
            (measurableSet_singleton false))
    have h3 : (fun ω : Env (fun _ : Fin n => Bool) => ((fun i (k : ℕ) => ω.1 i (-(k : ℤ))), ω.2))
        ⁻¹' {p : (Fin n → ℕ → Bool) × Bits (Fin n) | ∀ j, p.1 j 0 = false} = A := by
      ext ω
      simp [hA]
    rw [h3] at h2
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal h2
  have h1 : (mu n lam).real (G ∪ Z ∩ A)
      = (mu n lam).real G + (mu n lam).real Z * (mu n lam).real A := by
    rw [measureReal_union₀ (hZm.inter hAm).nullMeasurableSet
      (AEDisjoint.mono hdis subset_rfl Set.inter_subset_left), hZA]
  have h2 : (mu n lam).real (G ∪ Z) = (mu n lam).real G + (mu n lam).real Z :=
    measureReal_union₀ hZm.nullMeasurableSet hdis
  rw [h1] at hAe
  rw [h2] at hBe
  rw [hα] at hAe
  rw [hβ] at hBe
  set g := (mu n lam).real G with hgd
  set z := (mu n lam).real Z with hzd
  have hn : (0 : ℝ) < n := by
    have := i0.2
    exact_mod_cast (show 0 < n by omega)
  have hx : (n : ℝ) ≤ 2 * ((i0.1 : ℝ) + 1) := by exact_mod_cast hhalf
  have hz' : z = ((n : ℝ) - i0.1) / ((n : ℝ) + 1) - g := by linarith
  rw [hz'] at hAe
  have hg : g * ((n : ℝ) * ((n : ℝ) + 1)) = i0.1 + 1 := by
    field_simp at hAe
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * 1 ≤ (n : ℝ) * (g * (2 * ((n : ℝ) + 1))) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn

/-- Adding the other walkers first. -/
lemma many (lam : Model) (i0 : Fin n) (s : Fin n → ℤ) (hs : 0 ≤ s - Pi.single i0 1)
    [IsProbabilityMeasure (mu n lam)] :
    (mu n lam).real (fut ⁻¹' TF (Pi.single i0 1)) ≤ (mu n lam).real (fut ⁻¹' TF s) := by
  set δ : Fin n → ℤ := Pi.single i0 1 with hδ
  have hδ0 : 0 ≤ δ := by
    intro j
    rw [hδ, Pi.zero_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have hs0 : 0 ≤ s := by
    have := add_nonneg hs hδ0
    rwa [sub_add_cancel] at this
  set s' := s - δ with hs'
  rw [← real_add lam s' (measurable_fut (measurableSet_TF δ))]
  have hgood' : ∀ᵐ ω ∂mu n lam, Good (add s' ω) := by
    refine ae_of_ae_map (measurable_add s').aemeasurable ?_
    rw [map_add]
    exact ae_good lam
  have hle : ∀ᵐ ω ∂mu n lam,
      ω ∈ add s' ⁻¹' (fut ⁻¹' TF δ) → ω ∈ fut ⁻¹' TF s := by
    filter_upwards [ae_good lam, hgood'] with ω hω hω' h
    obtain ⟨-, hsol1, hq1, -⟩ := good_sol hω hs
    obtain ⟨hl2, hsol2, hq2, hac2⟩ := good_sol hω' hδ0
    set q1 := (lineZ n).qsol ω.1 s' with hq1d
    set q2 := (lineZ n).qsol (add s' ω).1 δ with hq2d
    have he : (add s' ω).1 = fun i k => ω.1 i (q1 i + k) := rfl
    have h' := (mem_TF hδ0 hq2 hl2).1 h
    have hsol : ∀ j, s j + (lineZ n).arr ω.1 (q1 + q2) j = (q1 + q2) j := by
      intro j
      rw [Ord.arr_add, ← he]
      have h1 := hsol1 j
      have h2 := hsol2 j
      simp only [hs', Pi.sub_apply] at h1
      simp only [Pi.add_apply]
      omega
    have hac : (lineZ n).Acyclic fun i => ω.1 i ((q1 + q2) i) := hac2
    have hl := (ZeroBitTest_holds (lineZ n) ω.1 s (q1 + q2) fun j => (hsol j).symm).2 hac
    refine (mem_TF hs0 (add_nonneg hq1 hq2) hl).2 fun i => ⟨?_, (h' i).2⟩
    have h1 : (0 : ℤ) ≤ q1 i := hq1 i
    have h2 := (h' i).1
    simp only [Pi.add_apply]
    omega
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)

/-- The inverse map: the terminal sleepers and then the arrows at index zero. -/
lemma main (lam : Model) (x : Fin n → Bool) (i0 : Fin n) (_hx : x i0 = true) (c : ℝ)
    [IsProbabilityMeasure (mu n lam)]
    (hc : c ≤ (mu n lam).real (fut ⁻¹' TF fun i => if x i then 1 else 0)) :
    (mu n lam).real {ω | (lineZ n).eta ω 0 = x} * c
      ≤ (mu n lam).real ({ω | (lineZ n).eta ω 0 = x} ∩ {ω | ∀ j, ω.1 j 0 = false}) := by
  set s : Fin n → ℤ := fun i => if x i then 1 else 0 with hs
  have hs0 : 0 ≤ s := by
    intro i
    simp only [hs, Pi.zero_apply]
    split_ifs <;> norm_num
  have hstat := stat_bits (n := n) lam
  have htr := LeastAE.transient_lineZ n
  have hall := AllMeasurable_holds (net := lineZ n)
  set Φ := (lineZ n).Phi 0 with hΦ
  have hΦm : Measurable Φ := by
    have hz : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).zsol ω 0 := hall.2.2.1 0
    have hdep : Measurable fun p : (Fin n → ℤ) × (Env fun _ : Fin n => Bool) => dep p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => Bij.measurable_dep z
    have hy : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).ysol ω 0 :=
      hdep.comp (hz.prodMk measurable_id)
    exact measurable_shift₂.comp (hy.prodMk (hz.prodMk measurable_id))
  have hmap : Measure.map Φ (mu n lam) = (lineZ n).lawG (bits n lam) :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (lineZ n) (bits n lam)) hall
      hstat htr 0
  set P : Set (Env fun _ : Fin n => Bool) := {ω | ∀ i, ω.2 i 0 = x i} with hP
  have hPm : MeasurableSet P := by
    rw [hP, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (show Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.2 i 0 from
        (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd))
        (measurableSet_singleton (x i))
  have hTm : MeasurableSet (fut ⁻¹' TF s) := measurable_fut (measurableSet_TF s)
  have hPΦ : Φ ⁻¹' P = {ω | (lineZ n).eta ω 0 = x} := by
    ext ω
    simp only [hP, Set.mem_preimage, Set.mem_ofPred_eq, funext_iff]
    refine forall_congr' fun i => ?_
    have h : (Φ ω).2 i 0 = (lineZ n).eta ω 0 i := by
      simp only [hΦ, Net.Phi, shift, shiftBits, add_zero, Net.eta]
    rw [h]
  have hF := fresh (n := n) lam (lineZ n).Fev (by simp)
  have hG := fresh (n := n) lam (lineZ n).Gev (by simp)
  have hTeq : ((lineZ n).lawG (bits n lam)) (fut ⁻¹' TF s) = (mu n lam) (fut ⁻¹' TF s) := by
    have h : Measure.map fut ((lineZ n).lawG (bits n lam)) = Measure.map fut (mu n lam) :=
      hG.2.trans hF.2.symm
    rw [← Measure.map_apply measurable_fut (measurableSet_TF s), h,
      Measure.map_apply measurable_fut (measurableSet_TF s)]
  have hind : ((lineZ n).lawG (bits n lam)) (fut ⁻¹' TF s ∩ P)
      = ((lineZ n).lawG (bits n lam)) (fut ⁻¹' TF s) * ((lineZ n).lawG (bits n lam)) P := by
    have h := hG.1.measure_inter_preimage_eq_mul (TF s)
      {p : (Fin n → ℕ → Bool) × Bits (Fin n) | ∀ i, p.2 i 0 = x i}
      (measurableSet_TF s) (by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i =>
          (show Measurable fun p : (Fin n → ℕ → Bool) × Bits (Fin n) => p.2 i 0 from
            (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd))
            (measurableSet_singleton (x i)))
    exact h
  have hsub : ∀ᵐ ω ∂mu n lam, ω ∈ Φ ⁻¹' (fut ⁻¹' TF s ∩ P) →
      ω ∈ {ω | (lineZ n).eta ω 0 = x} ∩ {ω | ∀ j, ω.1 j 0 = false} := by
    have hinv := InverseEquation_holds (lineZ n) (bits n lam) hstat htr
    filter_upwards [hinv, ae_exists lam] with ω h1 h2 h
    have heta : (lineZ n).eta ω 0 = x := by
      have : ω ∈ Φ ⁻¹' P := h.2
      rwa [hPΦ] at this
    refine ⟨heta, ?_⟩
    obtain ⟨z, hz⟩ := (h2 0).1
    have hzs : (lineZ n).zsol ω 0 = z := by
      have hex : ∃ x, IsLeast {z | (lineZ n).Super ω 0 z} x := ⟨z, hz⟩
      unfold Net.zsol least
      rw [dite_eq_left hex]
      exact hex.choose_spec.unique hz
    have hz0 : z ≤ 0 := by
      refine hz.2 fun j => ?_
      have hd : dep ω.2 0 ≤ 0 := by
        intro i
        simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
        split_ifs <;> norm_num
      have := Least.arr_mono (lineZ n) ω.1 hd j
      rw [Mean.arr_zero] at this
      simpa using this
    have hq0 : 0 ≤ -((lineZ n).ysol ω 0) := by
      intro i
      have h3 : z i ≤ 0 := hz0 i
      simp only [Net.ysol, hzs, dep, bit, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> omega
    have hsrc : bit ω.2 ((lineZ n).zsol ω 0) - 0 = s := by
      funext i
      rw [sub_zero, hs, ← heta]
      rfl
    have hl := h1 0
    rw [hsrc] at hl
    have hT := (mem_TF (ω := Φ ω) hs0 hq0 hl).1 h.1
    intro j
    have h3 := (hT j).2
    have h4 : (Φ ω).1 j ((-((lineZ n).ysol ω 0)) j) = ω.1 j 0 := by
      simp only [hΦ, Net.Phi, shift, Pi.neg_apply, add_neg_cancel]
    rwa [h4] at h3
  have hfin : (mu n lam) (fut ⁻¹' TF s) * (mu n lam) {ω | (lineZ n).eta ω 0 = x}
      ≤ (mu n lam) ({ω | (lineZ n).eta ω 0 = x} ∩ {ω | ∀ j, ω.1 j 0 = false}) := by
    have h1 : ((lineZ n).lawG (bits n lam)) P = (mu n lam) {ω | (lineZ n).eta ω 0 = x} := by
      rw [← hmap, Measure.map_apply hΦm hPm, hPΦ]
    rw [← hTeq, ← h1, ← hind, ← hmap, Measure.map_apply hΦm (hTm.inter hPm)]
    exact measure_mono_ae hsub
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hfin
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at h
  refine le_trans ?_ h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hc measureReal_nonneg

/-! ### The tree law on the line -/

lemma measurable_setArrows (n b : ℕ) : Measurable (setArrows n b) := by
  refine Measurable.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun k => ?_)
    measurable_snd
  by_cases h : k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ)
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst)

lemma tree_apply (lam : Model) (n : ℕ) {E : Set LineEnv} (hE : MeasurableSet E) :
    lawTree lam n E
      = ((n : ℝ≥0∞) + 1)⁻¹ * ∑ b ∈ Finset.range (n + 1), lawLeft lam (setArrows n b ⁻¹' E) := by
  unfold lawTree
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun b _ => Measure.map_apply (measurable_setArrows n b) hE

instance (lam : Model) : IsProbabilityMeasure (lawLeft lam) := by
  unfold lawLeft
  infer_instance

lemma set_at (b : ℕ) (ω : LineEnv) (j : Fin n) :
    (restr 0 n (setArrows n b ω)).1 j 0 = decide ((b : ℤ) < 0 + 1 + (j.1 : ℤ)) := by
  have h : (0 : ℤ) = 0 ∧ (1 : ℤ) ≤ 0 + 1 + (j.1 : ℤ) ∧ (0 : ℤ) + 1 + (j.1 : ℤ) ≤ (n : ℤ) := by
    have := j.2
    omega
  unfold restr setArrows
  exact ite_eq_left h

/-- The measure under the tree law of an event that the number `b` decides. -/
lemma tree_of_b (lam : Model) (n : ℕ) {E : Set LineEnv} (hE : MeasurableSet E) (p : ℕ → Prop)
    [DecidablePred p] (h : ∀ b ∈ Finset.range (n + 1), ∀ ω, (setArrows n b ω ∈ E ↔ p b)) :
    (lawTree lam n).real E = (((Finset.range (n + 1)).filter p).card : ℝ) / ((n : ℝ) + 1) := by
  have hs : ∑ b ∈ Finset.range (n + 1), lawLeft lam (setArrows n b ⁻¹' E)
      = (((Finset.range (n + 1)).filter p).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hp : p b
    · have : setArrows n b ⁻¹' E = Set.univ :=
        Set.eq_univ_of_forall fun ω => (h b hb ω).2 hp
      rw [this, ite_eq_left hp, measure_univ, Nat.cast_one]
    · have : setArrows n b ⁻¹' E = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hp ((h b hb ω).1 hω)
      rw [this, ite_eq_right hp, measure_empty, Nat.cast_zero]
  rw [measureReal_def, tree_apply lam n hE, hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_one, div_eq_inv_mul]

end P1_BackArrowAux

open P1_BackArrowAux in
theorem P1_BackArrow_holds (𝓜 : Set Model) : P1_BackArrow 𝓜 := by
  intro _ _ hpin hsel lam hlam n A hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  obtain ⟨i1, -, -⟩ := hA x0 hx0
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i1.2
  have hrm : Measurable (restr 0 n) := LeastAE.measurable_restr 0 n
  have hmapr : Measure.map (restr 0 n) (lawTree lam n) = mu n lam := hsel lam hlam n
  have hreal : ∀ {S : Set (Env fun _ : Fin n => Bool)}, MeasurableSet S →
      (mu n lam).real S = (lawTree lam n).real (restr 0 n ⁻¹' S) := by
    intro S hS
    rw [← hmapr, map_measureReal_apply hrm hS]
  have hprob : IsProbabilityMeasure (mu n lam) := by
    constructor
    rw [← hmapr, Measure.map_apply hrm MeasurableSet.univ, Set.preimage_univ,
      tree_apply lam n MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hcoord : ∀ j : Fin n, Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.1 j 0 :=
    fun j => (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
  have hLm : MeasurableSet {ω : Env (fun _ : Fin n => Bool) | ∀ j, ω.1 j 0 = false} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hcoord j (measurableSet_singleton false)
  have hα : (mu n lam).real {ω | ∀ j, ω.1 j 0 = false} = 1 / ((n : ℝ) + 1) := by
    rw [hreal hLm, tree_of_b lam n (hrm hLm) (fun b => b = n)]
    · rw [Finset.filter_eq' (Finset.range (n + 1)) n, ite_eq_left (Finset.self_mem_range_succ n),
        Finset.card_singleton, Nat.cast_one]
    · intro b hb ω
      have hb' := Finset.mem_range.1 hb
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, set_at, decide_eq_false_iff_not, not_lt]
      constructor
      · intro h
        have := h ⟨n - 1, by omega⟩
        simp only at this
        omega
      · intro h j
        have := j.2
        omega
  have hβ : ∀ i0 : Fin n, (mu n lam).real {ω | ω.1 i0 0 = false}
      = ((n : ℝ) - i0.1) / ((n : ℝ) + 1) := by
    intro i0
    have hm : MeasurableSet {ω : Env (fun _ : Fin n => Bool) | ω.1 i0 0 = false} :=
      hcoord i0 (measurableSet_singleton false)
    rw [hreal hm, tree_of_b lam n (hrm hm) (fun b => i0.1 + 1 ≤ b)]
    · have h : (Finset.range (n + 1)).filter (fun b => i0.1 + 1 ≤ b)
          = Finset.Ico (i0.1 + 1) (n + 1) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [h, Nat.card_Ico, show n + 1 - (i0.1 + 1) = n - i0.1 by omega,
        Nat.cast_sub i0.2.le]
    · intro b _ ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, set_at, decide_eq_false_iff_not, not_lt]
      omega
  have heta : ∀ x : Fin n → Bool, MeasurableSet {ω | (lineZ n).eta ω 0 = x} := by
    intro x
    have hz : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).zsol ω 0 :=
      (AllMeasurable_holds (net := lineZ n)).2.2.1 0
    have h : {ω | (lineZ n).eta ω 0 = x}
        = ⋂ i, ⋃ k : ℤ, {ω | (lineZ n).zsol ω 0 i = k} ∩ {ω | ω.2 i k = x i} := by
      ext ω
      simp [funext_iff, Net.eta]
    rw [h]
    refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun k => ?_
    have h1 : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).zsol ω 0 i :=
      (measurable_pi_apply i).comp hz
    have h2 : Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.2 i k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (h1 (measurableSet_singleton k)).inter (h2 (measurableSet_singleton (x i)))
  set c : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hc
  have hone : ∀ x ∈ A, (mu n lam).real {ω | (lineZ n).eta ω 0 = x} * c
      ≤ (mu n lam).real ({ω | (lineZ n).eta ω 0 = x} ∩ {ω | ∀ j, ω.1 j 0 = false}) := by
    intro x hx
    obtain ⟨i0, hi0, hhalf⟩ := hA x hx
    refine main lam x i0 hi0 c ?_
    refine le_trans (single lam i0 ⟨n - 1, by omega⟩ (by simp only; omega) hhalf hα (hβ i0)) ?_
    refine many lam i0 _ fun i => ?_
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_apply]
    by_cases h : i = i0
    · subst h
      simp [hi0]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  classical
  set F := A.toFinite.toFinset with hF
  have hmemF : ∀ x, x ∈ F ↔ x ∈ A := fun x => by simp [hF]
  have hsum : ∀ (S : Set (Env fun _ : Fin n => Bool)), MeasurableSet S →
      (mu n lam).real ({ω | (lineZ n).eta ω 0 ∈ A} ∩ S)
        = ∑ x ∈ F, (mu n lam).real ({ω | (lineZ n).eta ω 0 = x} ∩ S) := by
    intro S hS
    have h : {ω | (lineZ n).eta ω 0 ∈ A} ∩ S
        = ⋃ x ∈ F, ({ω | (lineZ n).eta ω 0 = x} ∩ S) := by
      ext ω
      simp [hmemF]
    rw [h, measureReal_biUnion_finset]
    · intro x _ y _ hxy
      exact Set.disjoint_left.2 fun ω h1 h2 => hxy (h1.1.symm.trans h2.1)
    · exact fun x _ => (heta x).inter hS
  have hAm : MeasurableSet {ω | (lineZ n).eta ω 0 ∈ A} := by
    have h : {ω | (lineZ n).eta ω 0 ∈ A} = ⋃ x ∈ F, {ω | (lineZ n).eta ω 0 = x} := by
      ext ω
      simp [hmemF]
    rw [h]
    exact Finset.measurableSet_biUnion _ fun x _ => heta x
  have hbound : (mu n lam).real {ω | (lineZ n).eta ω 0 ∈ A} * c
      ≤ (mu n lam).real ({ω | (lineZ n).eta ω 0 ∈ A} ∩ {ω | ∀ j, ω.1 j 0 = false}) := by
    have h := hsum Set.univ MeasurableSet.univ
    simp only [Set.inter_univ] at h
    rw [h, hsum _ hLm, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => hone x ((hmemF x).1 hx)
  have hL : (mu n lam).real ({ω | (lineZ n).eta ω 0 ∈ A} ∩ {ω | ∀ j, ω.1 j 0 = false})
      = (lawLeft lam).real {ω | termBits ω n ∈ A} / ((n : ℝ) + 1) := by
    have hm := hAm.inter hLm
    rw [hreal hm, measureReal_def, tree_apply lam n (hrm hm)]
    have hs : ∑ b ∈ Finset.range (n + 1), lawLeft lam (setArrows n b ⁻¹' (restr 0 n ⁻¹'
          ({ω | (lineZ n).eta ω 0 ∈ A} ∩ {ω | ∀ j, ω.1 j 0 = false})))
        = lawLeft lam {ω | termBits ω n ∈ A} := by
      rw [Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ n)]
      · refine measure_congr ?_
        filter_upwards [(hpin lam hlam)] with ω hω
        have hid : setArrows n n ω = ω := by
          refine Prod.ext (funext fun y => funext fun k => ?_) rfl
          simp only [setArrows]
          split_ifs with h
          · rw [h.1, hω.1 y, decide_eq_false_iff_not]
            omega
          · rfl
        have hleft : ∀ j : Fin n, (restr 0 n ω).1 j 0 = false := fun j => hω.1 _
        refine propext ?_
        change setArrows n n ω ∈ restr 0 n ⁻¹' _ ↔ termBits ω n ∈ A
        rw [hid]
        exact ⟨fun h => h.1, fun h => ⟨h, hleft⟩⟩
      · intro b hb hbn
        have hb' := Finset.mem_range.1 hb
        have : setArrows n b ⁻¹' (restr 0 n ⁻¹'
            ({ω | (lineZ n).eta ω 0 ∈ A} ∩ {ω | ∀ j, ω.1 j 0 = false})) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
          have h := hω.2 ⟨n - 1, by omega⟩
          rw [set_at, decide_eq_false_iff_not] at h
          simp only at h
          omega
        rw [this, measure_empty]
    rw [hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_one, div_eq_inv_mul, measureReal_def]
  have hT : (lawTree lam n).real {ω | termBits ω n ∈ A}
      = (mu n lam).real {ω | (lineZ n).eta ω 0 ∈ A} := by
    rw [hreal hAm]
    rfl
  rw [hT]
  rw [hL, hc] at hbound
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hn1] at hbound
  nlinarith

end ArwHyper

#print axioms ArwHyper.P1_BackArrow_holds
