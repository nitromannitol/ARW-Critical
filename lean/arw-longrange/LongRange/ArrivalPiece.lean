/-
One arrival: a site which holds an active particle and has not been toppled may be toppled once,
or, if it started as a sleeper, until its first jump and once more. The list of topplings stays
legal, every target of these jumps holds an active particle, and no other site loses its active
particles.
-/
import LongRange.RunTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

variable {d : ℕ}

/-! ### Lists of topplings

The lemmas of this section are adapted from the file `RunFacts.lean` of the public repository on the
activation threshold of activated random walk. -/

/-- A list continued by `m` is legal when the list is legal and each later toppling is. -/
private lemma legal_append {η : Site d → Option ℕ} {ins : Site d → ℕ → Step d}
    {l m : List (Site d)} :
    Legal η ins (l ++ m) ↔ Legal η ins l ∧
      ∀ (k : ℕ) (h : k < m.length), 0 < actives ((run η ins (l ++ m.take k)).1 m[k]) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h (l.length + k) (by rw [List.length_append]; omega)
      simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.take_length_add_append] using this
  · rintro ⟨h1, h2⟩ k hk
    rcases lt_or_ge k l.length with h | h
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact h1 k h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hj : j < m.length := by rw [List.length_append] at hk; omega
      simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.take_length_add_append] using h2 j hj

private lemma legal_snoc (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d))
    (x : Site d) :
    Legal η ins (l ++ [x]) ↔ Legal η ins l ∧ 0 < actives ((run η ins l).1 x) := by
  rw [legal_append]
  refine and_congr_right fun _ => ⟨fun h => by simpa using h 0 (by simp), fun h k hk => ?_⟩
  obtain rfl : k = 0 := by simpa using hk
  simpa using h

/-! ### One instruction -/

private lemma actives_arrive (o : Option ℕ) : actives o < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

/-- An arrival at a sleeper, or at a site with at least two particles, leaves at least two. -/
private lemma two_le_arrive (o : Option ℕ) (h : o = none ∨ 2 ≤ actives o) :
    2 ≤ actives (arrive o) := by
  cases o with
  | none => exact le_rfl
  | some k =>
    change 2 ≤ k + 1
    rcases h with h | h
    · exact absurd h (Option.some_ne_none k)
    · exact le_trans (show 2 ≤ k from h) (Nat.le_succ k)

/-- A sleep attempt does nothing at a site with at least two particles. -/
private lemma sleepTry_of_two {o : Option ℕ} (h : 2 ≤ actives o) : sleepTry o = o := by
  cases o with
  | none => exact absurd h (by decide)
  | some k =>
    rcases k with _ | _ | k
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl

/-- A toppling of `x` changes another site at most by one arrival. -/
private lemma useStep_other {x z : Site d} (s : Step d) (η : Site d → Option ℕ) (h : z ≠ x) :
    useStep x s η z = η z ∨ useStep x s η z = arrive (η z) := by
  cases s with
  | none => left; simp only [useStep, Function.update_of_ne h]
  | some y =>
    by_cases hz : z = x + y
    · right; subst hz
      simp only [useStep, Function.update_self, Function.update_of_ne h]
    · left; simp only [useStep, Function.update_of_ne hz, Function.update_of_ne h]

private lemma useStep_ne {x z : Site d} (s : Step d) (η : Site d → Option ℕ) (h : z ≠ x) :
    actives (η z) ≤ actives (useStep x s η z) := by
  rcases useStep_other s η h with e | e
  · exact le_of_eq (congrArg actives e.symm)
  · rw [e]
    exact (actives_arrive _).le

/-- The target of a jump holds an active particle right after the jump. -/
private lemma useStep_target {x y : Site d} (η : Site d → Option ℕ) :
    0 < actives (useStep x (some y) η (x + y)) := by
  simp only [useStep, Function.update_self]
  exact (Nat.zero_le _).trans_lt (actives_arrive _)

/-! ### Repeated topplings of one site -/

private lemma run_rep_succ (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d)
    {l : List (Site d)} {x : Site d} (hc : l.count x = 0) (i : ℕ) :
    (run η ins (l ++ List.replicate (i + 1) x)).1 =
      useStep x (ins x i) (run η ins (l ++ List.replicate i x)).1 := by
  rw [List.replicate_succ', ← List.append_assoc, RunTools.run_snoc]
  simp only [topple, RunTools.run_count, List.count_append, hc, List.count_replicate_self,
    zero_add]

/-- Topplings of `x` never lower the number of active particles at another site. -/
private lemma run_rep_mono (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d)
    {l : List (Site d)} {x : Site d} (hc : l.count x = 0) {z : Site d} (hz : z ≠ x) :
    Monotone fun i => actives ((run η ins (l ++ List.replicate i x)).1 z) :=
  monotone_nat_of_le_succ fun i => by
    have h := useStep_ne (ins x i) (run η ins (l ++ List.replicate i x)).1 hz
    rwa [← run_rep_succ η ins hc i] at h

private lemma legal_rep {η : Site d → Option ℕ} {ins : Site d → ℕ → Step d}
    {l : List (Site d)} {x : Site d} (hl : Legal η ins l) (t : ℕ)
    (h : ∀ i < t, 0 < actives ((run η ins (l ++ List.replicate i x)).1 x)) :
    Legal η ins (l ++ List.replicate t x) := by
  induction t with
  | zero => simpa using hl
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc, legal_snoc]
    exact ⟨ih fun i hi => h i (by omega), h t (by omega)⟩

/-- A sleeper which has not been toppled either still sleeps or holds at least two particles. -/
private lemma sleeper_state (a : Site d → Bool) (ins : Site d → ℕ → Step d) {x : Site d}
    (hx0 : x ≠ 0) (ha : a x = true) (l : List (Site d)) :
    l.count x = 0 →
      (run (seedInit a) ins l).1 x = none ∨ 2 ≤ actives ((run (seedInit a) ins l).1 x) := by
  induction l using List.reverseRecOn with
  | nil => intro _; left; simp [run, seedInit, hx0, ha]
  | append_singleton l w ih =>
    intro hc
    have hw : x ≠ w := by
      rintro rfl
      simp at hc
    rw [RunTools.run_snoc]
    have h := ih (by rw [List.count_append] at hc; omega)
    rcases useStep_other (ins w ((run (seedInit a) ins l).2 w)) (run (seedInit a) ins l).1 hw
      with e | e
    · simpa only [topple, e] using h
    · right
      simpa only [topple, e] using two_le_arrive _ h

/-- The conclusion for `t` topplings of `x`, each of which finds an active particle at `x`. -/
private lemma arrival_core {a : Site d → Bool} {ins : Site d → ℕ → Step d}
    {l : List (Site d)} {x : Site d} (hy : ∀ j y, ins x j = some y → y ≠ 0)
    (hl : Legal (seedInit a) ins l) (hc : l.count x = 0) (t : ℕ)
    (ht : ∀ i < t, 0 < actives ((run (seedInit a) ins (l ++ List.replicate i x)).1 x)) :
    Legal (seedInit a) ins (l ++ List.replicate t x) ∧
    (∀ j < t, ∀ y, ins x j = some y →
      0 < actives ((run (seedInit a) ins (l ++ List.replicate t x)).1 (x + y))) ∧
    ∀ z, z ≠ x → 0 < actives ((run (seedInit a) ins l).1 z) →
      0 < actives ((run (seedInit a) ins (l ++ List.replicate t x)).1 z) := by
  refine ⟨legal_rep hl t ht, fun j hj y hj' => ?_, fun z hz hz' => ?_⟩
  · have hyx : x + y ≠ x := fun h => hy j y hj' (add_eq_left.1 h)
    have h1 :
        0 < actives ((run (seedInit a) ins (l ++ List.replicate (j + 1) x)).1 (x + y)) := by
      rw [run_rep_succ _ _ hc, hj']
      exact useStep_target _
    exact h1.trans_le (run_rep_mono _ _ hc hyx (show j + 1 ≤ t by omega))
  · have h := run_rep_mono (seedInit a) ins hc hz (Nat.zero_le t)
    simp only [List.replicate_zero, List.append_nil] at h
    exact hz'.trans_le h

/-- Lemma 6, one arrival: a site which has received a particle and has not been toppled may be
toppled once, or, if it was a sleeper, until its first jump and once more; the topplings are legal,
all targets of these jumps hold an active particle, and other sites keep their active particles. -/
theorem ArrivalPiece_holds : ArrivalPiece := by
  intro d a ins l x γ hy hl hx hc hγ hne
  refine arrival_core hy hl hc _ fun i hi => ?_
  cases γ with
  | false =>
    obtain rfl : i = 0 := by simpa using hi
    simpa using hx
  | true =>
    rw [ite_eq_left rfl] at hi
    obtain ⟨hx0, ha⟩ := hγ rfl
    have hne' : {j : ℕ | ins x j ≠ none}.Nonempty := hne rfl
    obtain ⟨J, hJ⟩ : ∃ J, sInf {j : ℕ | ins x j ≠ none} = J := ⟨_, rfl⟩
    rw [hJ] at hi
    -- The site was a sleeper and has been hit, so it holds at least two particles.
    have htwo : 2 ≤ actives ((run (seedInit a) ins l).1 x) :=
      (sleeper_state a ins hx0 ha l hc).resolve_left fun h => by
        rw [h] at hx; exact lt_irrefl 0 hx
    -- Before the first jump, the sleep attempts change nothing.
    have hstill : ∀ n ≤ J, (run (seedInit a) ins (l ++ List.replicate n x)).1 =
        (run (seedInit a) ins l).1 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [run_rep_succ _ _ hc, ih (by omega)]
        have hn' : ins x n = none := by
          simpa using Nat.notMem_of_lt_sInf (s := {j : ℕ | ins x j ≠ none}) (m := n) (by omega)
        rw [hn']
        simp only [useStep, sleepTry_of_two htwo, Function.update_eq_self]
    rcases (show i ≤ J ∨ i = J + 1 by omega) with hi | rfl
    · rw [hstill i hi]
      exact hx
    · have hmem : J ∈ {j : ℕ | ins x j ≠ none} := hJ ▸ Nat.sInf_mem hne'
      have hmem' : ins x J ≠ none := hmem
      obtain ⟨y, hJy⟩ := Option.ne_none_iff_exists'.1 hmem'
      have hyx : x + y ≠ x := fun h => hy J y hJy (add_eq_left.1 h)
      rw [run_rep_succ _ _ hc, hstill J le_rfl, hJy]
      simp only [useStep, Function.update_of_ne hyx.symm, Function.update_self]
      show 0 < actives ((run (seedInit a) ins l).1 x) - 1
      omega

end Short
end ArwLongrange
