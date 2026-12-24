/-
The law of the coarse field (l.162-167). First part: the trial of a box reads only the data of
that box.
-/
import LongRange.StageBBox
import LongRange.SplitBase

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange.StageB.BoxOrder

variable {d : ℕ} {k : ℕ} {α c : ℝ}

/-- The data of the box `j` agree. -/
def SameBox (d k : ℕ) (α : ℝ) (j : Site d) (ζ ζ' : Source d) : Prop :=
  (∀ x, boxIndex (boxSide d k α) x = j →
    ζ.1.1 x = ζ'.1.1 x ∧ ζ.1.2 x = ζ'.1.2 x ∧ ζ.2.1 x = ζ'.2.1 x) ∧ ζ.2.2 j = ζ'.2.2 j

lemma boxIndex_eq {M : ℕ} (hM : Odd M) (i x : Site d)
    (h : ∀ q, |x q - (M : ℤ) * i q| ≤ ((M / 2 : ℕ) : ℤ)) : boxIndex M x = i := by
  funext q
  have hq := abs_le.1 (h q)
  have h2 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) + 1 := by
    have := Nat.two_mul_div_two_add_one_of_odd hM
    omega
  have e : x q + ((M / 2 : ℕ) : ℤ)
      = (x q - (M : ℤ) * i q + ((M / 2 : ℕ) : ℤ)) + (M : ℤ) * i q := by ring
  unfold boxIndex
  rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

lemma kind_zero (o y : Site d) (u : ℝ) (h : (stepKind d k α c o y u).1 = 0) :
    y ∈ shortSteps d k α := by
  unfold stepKind at h
  dsimp only at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The queued sites are within `n` short steps of the entrance. -/
def TrialNear (d k : ℕ) (α : ℝ) (z : Site d) (n : ℕ)
    (s : Exploration d × List (Site d × Site d)) : Prop :=
  ∀ p ∈ s.1.2, ∀ q, |((p.2 q : ℝ) - (z q : ℝ))|
    ≤ (n : ℝ) * ((boxSide d k α : ℝ) / (100 * (seedL d k α : ℝ)))

lemma near_step (i e z : Site d) (ζ : Source d) (n : ℕ)
    (s : Exploration d × List (Site d × Site d)) (h : TrialNear d k α z n s) :
    TrialNear d k α z (n + 1) (trialStep d k α c i e ζ s) := by
  have hδ : (0 : ℝ) ≤ (boxSide d k α : ℝ) / (100 * (seedL d k α : ℝ)) := by positivity
  obtain ⟨⟨done, q⟩, l⟩ := s
  cases q with
  | nil => intro p hp; simp [trialStep] at hp
  | cons a rest =>
    obtain ⟨w, x⟩ := a
    intro p hp q
    simp only [trialStep, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    rw [Nat.cast_add_one, add_one_mul]
    rcases hp with hp | ⟨o, ⟨⟨t, _, rfl⟩, ho⟩, rfl⟩
    · exact (h p (List.mem_cons_of_mem _ hp) q).trans (le_add_of_nonneg_right hδ)
    · have hx := h (w, x) List.mem_cons_self q
      have hy := kind_zero _ _ _ ho
      simp only [shortSteps, Set.mem_ofPred_eq] at hy
      have h1 := (Short.Split.coord _ q).trans hy
      show |(((x + _ : Site d) q : ℤ) : ℝ) - (z q : ℝ)| ≤ _
      rw [Pi.add_apply, Int.cast_add, add_sub_right_comm]
      exact (abs_add_le _ _).trans (add_le_add hx h1)

lemma step_same (i e : Site d) (ζ ζ' : Source d) (s : Exploration d × List (Site d × Site d))
    (h : ∀ p ∈ s.1.2, ζ.1.1 p.2 = ζ'.1.1 p.2 ∧ ζ.1.2 p.2 = ζ'.1.2 p.2 ∧ ζ.2.1 p.2 = ζ'.2.1 p.2) :
    trialStep d k α c i e ζ s = trialStep d k α c i e ζ' s := by
  obtain ⟨⟨done, q⟩, l⟩ := s
  cases q with
  | nil => rfl
  | cons a rest =>
    obtain ⟨w, x⟩ := a
    obtain ⟨h1, h2, h3⟩ := h (w, x) List.mem_cons_self
    simp only [trialStep, h1, h2, h3]

lemma trial_same (i e : Site d) (he : e ∈ central d (boxSide d k α)) (ζ ζ' : Source d)
    (h : SameBox d k α i ζ ζ') : trial d k α c i e ζ = trial d k α c i e ζ' := by
  have hM : Odd (boxSide d k α) := ⟨_, rfl⟩
  set M := boxSide d k α with hMdef
  set L := seedL d k α with hLdef
  set z : Site d := (M : ℤ) • i + e with hz
  have key : ∀ n ≤ L, (trialStep d k α c i e ζ)^[n] (([], [([], z)]), [])
        = (trialStep d k α c i e ζ')^[n] (([], [([], z)]), []) ∧
      TrialNear d k α z n ((trialStep d k α c i e ζ)^[n] (([], [([], z)]), [])) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rfl, fun p hp q => ?_⟩
      simp only [Function.iterate_zero_apply, List.mem_singleton] at hp
      subst hp
      simp
    | succ n ih =>
      intro hn
      obtain ⟨heq, hnear⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← heq]
      refine ⟨step_same i e ζ ζ' _ fun p hp => h.1 _ (boxIndex_eq hM _ _ fun q => ?_),
        near_step i e z ζ n _ hnear⟩
      have h1 := hnear p hp q
      have h2 : (n : ℝ) * ((M : ℝ) / (100 * (L : ℝ))) ≤ (M : ℝ) / 100 := by
        have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
        have hnL : (n : ℝ) ≤ L := by exact_mod_cast (show n ≤ L by omega)
        calc (n : ℝ) * ((M : ℝ) / (100 * (L : ℝ))) ≤ L * ((M : ℝ) / (100 * (L : ℝ))) := by
              gcongr
          _ = (M : ℝ) / 100 := by field_simp
      have h3 : |(e q : ℝ)| ≤ ((M / 8 : ℕ) : ℝ) := by
        have := Fintype.mem_piFinset.1 he q
        rw [Finset.mem_Icc, ← abs_le] at this
        generalize M / 8 = a at this ⊢
        exact_mod_cast this
      have h4 : ((M / 8 : ℕ) : ℝ) ≤ (M : ℝ) / 8 := Nat.cast_div_le
      have h5 : |((p.2 q : ℝ) - (M : ℝ) * (i q : ℝ))| ≤ (M : ℝ) / 8 + (M : ℝ) / 100 := by
        have e1 : (p.2 q : ℝ) - (M : ℝ) * (i q : ℝ) = ((p.2 q : ℝ) - (z q : ℝ)) + (e q : ℝ) := by
          simp [hz]; ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [← hMdef, ← hLdef] at h1
        linarith
      obtain ⟨m, hm⟩ : ∃ m, M = 2 * m + 1 := hM
      rw [show M / 2 = m by omega]
      by_contra hc
      have h6 : (m : ℤ) + 1 ≤ |p.2 q - (M : ℤ) * i q| := by omega
      have h7 : (m : ℝ) + 1 ≤ |((p.2 q : ℝ) - (M : ℝ) * (i q : ℝ))| := by exact_mod_cast h6
      have h8 : (M : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      have h9 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
  exact (key L le_rfl).1

end ArwLongrange.StageB.BoxOrder
