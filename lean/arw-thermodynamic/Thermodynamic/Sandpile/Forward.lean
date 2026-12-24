/-
Forward toppling with given instructions: at each site the letters are used in order, two at a
time. A stable state reached from `m` with even departures `d` bounds the departures of every
forward toppling (least action), so forward toppling stops.
-/
import Thermodynamic.Sandpile.Statements

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} {V : Finset (Site d)}

/-- The instructions after the first two letters at `i` have been used. -/
def drop2 (i : V) (e : V → ℕ → Fin d × Bool) : V → ℕ → Fin d × Bool :=
  Function.update e i fun n => e i (n + 2)

/-- The state after `k` topplings with the instructions `e`; a stable state stays. -/
noncomputable def fwd : ℕ → (V → ℕ) → (V → ℕ → Fin d × Bool) → (V → ℕ)
  | 0, m, _ => m
  | k + 1, m, e =>
    if h : ∃ i, 2 ≤ m i then
      fwd k (topple h.choose (e h.choose 0) (e h.choose 1) m) (drop2 h.choose e)
    else m

/-- The particles arriving at `j` when each site `i` has used its first `c i` letters. -/
def arrN (e : V → ℕ → Fin d × Bool) (c : V → ℕ) (j : V) : ℕ :=
  ∑ i, ∑ n ∈ Finset.range (c i), if (j : Site d) = nbr (i : Site d) (e i n) then 1 else 0

lemma topple_apply (i : V) (a b : Fin d × Bool) (m : V → ℕ) (j : V) :
    topple i a b m j = Function.update m i (m i - 2) j
      + (if (j : Site d) = nbr (i : Site d) a then 1 else 0)
      + (if (j : Site d) = nbr (i : Site d) b then 1 else 0) := rfl

lemma arrN_mono (e : V → ℕ → Fin d × Bool) {c c' : V → ℕ} (h : c ≤ c') : arrN e c ≤ arrN e c' :=
  fun _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (h i))

/-- Two letters used at `i` and the rest of the instructions. -/
lemma arrN_peel (i : V) (e : V → ℕ → Fin d × Bool) (c : V → ℕ) (j : V) :
    arrN e (c + Pi.single i 2) j
      = (if (j : Site d) = nbr (i : Site d) (e i 0) then 1 else 0)
        + (if (j : Site d) = nbr (i : Site d) (e i 1) then 1 else 0)
        + arrN (drop2 i e) c j := by
  unfold arrN
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_assoc]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [drop2, Function.update_self, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
    omega
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.ne_of_mem_erase hl
    simp [drop2, Function.update_of_ne hl', Pi.single_eq_of_ne hl']

/-- Least action. The second alternative says that every one of the `k` steps toppled a site. -/
lemma fwd_bound (s : V → ℕ) (hs : ∀ j, s j ≤ 1) :
    ∀ (k : ℕ) (m : V → ℕ) (e : V → ℕ → Fin d × Bool) (b : V → ℕ), (∀ j, Even (b j)) →
      (∀ j, s j + b j = m j + arrN e b j) →
      ∃ c : V → ℕ, c ≤ b ∧ (∀ j, Even (c j)) ∧ (∀ j, fwd k m e j + c j = m j + arrN e c j) ∧
        ((∀ j, fwd k m e j ≤ 1) ∨ 2 * k ≤ ∑ j, c j) := by
  have hzero : ∀ (e : V → ℕ → Fin d × Bool) (j : V), arrN e 0 j = 0 := by
    intro e j
    simp [arrN]
  intro k
  induction k with
  | zero =>
    intro m e b _ _
    exact ⟨0, fun _ => Nat.zero_le _, fun _ => Even.zero, fun j => by simp [fwd, hzero],
      Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    intro m e b hb hsol
    by_cases h : ∃ i, 2 ≤ m i
    swap
    · refine ⟨0, fun _ => Nat.zero_le _, fun _ => Even.zero, fun j => by simp [fwd, h, hzero],
        Or.inl fun j => ?_⟩
      simp only [fwd, dite_eq_right h]
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun hj => h ⟨j, hj⟩)
    set i := h.choose with hi
    have hm : 2 ≤ m i := h.choose_spec
    have hbi : 2 ≤ b i := by
      have h1 := hsol i
      have h2 := hs i
      obtain ⟨r, hr⟩ := hb i
      omega
    set b' : V → ℕ := b - Pi.single i 2 with hb'
    have hbb : b' + Pi.single i 2 = b := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [hb', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hb', Pi.single_eq_of_ne hj]
    have hstep : ∀ j, topple i (e i 0) (e i 1) m j + (Pi.single i 2 : V → ℕ) j
        = m j + (if (j : Site d) = nbr (i : Site d) (e i 0) then 1 else 0)
          + (if (j : Site d) = nbr (i : Site d) (e i 1) then 1 else 0) := by
      intro j
      rw [topple_apply]
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, Pi.single_eq_same]
        omega
      · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
        omega
    have hev : ∀ j, Even (b' j) := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simp only [hb', Pi.sub_apply, Pi.single_eq_same]
        exact (Nat.even_sub hbi).2 (iff_of_true (hb _) even_two)
      · simpa [hb', Pi.single_eq_of_ne hj] using hb j
    obtain ⟨c, hcb, hce, hstate, halt⟩ :=
      ih (topple i (e i 0) (e i 1) m) (drop2 i e) b' hev fun j => by
        have h1 := hsol j
        rw [← hbb, arrN_peel, Pi.add_apply] at h1
        have h2 := hstep j
        omega
    have hf : fwd (k + 1) m e = fwd k (topple i (e i 0) (e i 1) m) (drop2 i e) := by
      simp only [fwd, dite_eq_left h, ← hi]
    refine ⟨c + Pi.single i 2, ?_, fun j => ?_, fun j => ?_, ?_⟩
    · rw [← hbb]
      exact add_le_add hcb le_rfl
    · rcases eq_or_ne j i with rfl | hj
      · simpa using (hce _).add even_two
      · simpa [Pi.single_eq_of_ne hj] using hce j
    · rw [hf, arrN_peel, Pi.add_apply]
      have h1 := hstate j
      have h2 := hstep j
      omega
    · rw [hf]
      refine halt.imp id fun h2 => ?_
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
      omega

/-- A stable state stays. -/
lemma fwd_stable (k : ℕ) (m : V → ℕ) (e : V → ℕ → Fin d × Bool) (h : ∀ j, fwd k m e j ≤ 1) :
    fwd (k + 1) m e = fwd k m e := by
  induction k generalizing m e with
  | zero =>
    have hn : ¬∃ i, 2 ≤ m i := fun ⟨i, hi⟩ => by
      have := h i
      simp only [fwd] at this
      omega
    simp [fwd, hn]
  | succ k ih =>
    by_cases hm : ∃ i, 2 ≤ m i
    · have e1 : ∀ n, fwd (n + 1) m e
          = fwd n (topple hm.choose (e hm.choose 0) (e hm.choose 1) m) (drop2 hm.choose e) :=
        fun n => by simp only [fwd, dite_eq_left hm]
      rw [e1, e1]
      exact ih _ _ fun j => e1 k ▸ h j
    · simp [fwd, hm]

/-- With a stable state at even departures `b`, forward toppling stops. -/
lemma fwd_stops (s : V → ℕ) (hs : ∀ j, s j ≤ 1) (m : V → ℕ) (e : V → ℕ → Fin d × Bool)
    (b : V → ℕ) (hb : ∀ j, Even (b j)) (hsol : ∀ j, s j + b j = m j + arrN e b j) :
    ∃ k, ∃ c : V → ℕ, c ≤ b ∧ (∀ j, Even (c j)) ∧ (∀ j, fwd k m e j + c j = m j + arrN e c j) ∧
      ∀ j, fwd k m e j ≤ 1 := by
  obtain ⟨c, hcb, hce, hstate, halt⟩ := fwd_bound s hs (∑ j, b j + 1) m e b hb hsol
  refine ⟨_, c, hcb, hce, hstate, halt.resolve_right fun h => ?_⟩
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcb j
  omega

end ArwThermodynamic.Sandpile
