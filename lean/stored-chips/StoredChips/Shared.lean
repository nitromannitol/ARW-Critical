import StoredChips.PopComparison

/-!
Statements which several files use.
-/

open MeasureTheory ProbabilityTheory

namespace HeightStacks

section Environment

open ArwStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

namespace Bij

lemma seq_ext {s t : Seq Ht} (h : ∀ k, s k = t k) : s = t := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  obtain rfl : s = t := funext h
  rfl

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma shift_shift (m n m' n' : V → ℤ) (ω : Env Ht A) :
    shift m n (shift m' n' ω) = shift (m' + m) (n' + n) ω := by
  refine Prod.ext ?_ ?_
  · funext i k
    simp [shift, add_assoc]
  · funext i
    exact seq_ext fun k => by simp [shift, shiftBits, move_apply, add_assoc]

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma shift_zero (ω : Env Ht A) : shift 0 0 ω = ω := by
  refine Prod.ext ?_ ?_
  · funext i k
    simp [shift]
  · funext i
    exact seq_ext fun k => by simp [shift, shiftBits, move_apply]

end Bij

namespace AllMeas

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma measurable_dep (z : V → ℤ) : Measurable fun ω : Env Ht A => dep ω.2 z := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun ω : Env Ht A => ω.2 i (z i) :=
    (measurable_pi_apply _).comp
      ((comap_measurable Seq.val).comp ((measurable_pi_apply _).comp measurable_snd))
  change Measurable fun ω : Env Ht A => z i - (hgt (ω.2 i (z i)) : ℤ)
  exact (measurable_of_finite fun c : Ht => z i - (hgt c : ℤ)).comp h1

end AllMeas

end Environment

section Terminal

open ArwStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

lemma measurable_terminal {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (h : ∀ t, Measurable fun ω : Env Ht A => net.zsol ω t) (t : V → ℤ) :
    Measurable fun ω : Env Ht A => net.eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hb : Measurable fun p : Env Ht A × ℤ => p.1.2 i p.2 :=
    measurable_from_prod_countable_left fun n =>
      (measurable_pi_apply n).comp
        ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
  exact hb.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (h t)))

end Terminal

section Reading

open scoped Classical
open ArwMonotonicity ArwDensity
open StoredChips (Rule State Heights run step receive)

variable {R : Rule} {d : ℕ} {W : Finset (Site d)}

lemma fwd_stuck (t : ℕ) (s : State R W) (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1))
    (h : ¬∃ i, 1 ≤ s.2 i) : fwd t s e b = s := by
  cases t with
  | zero => rfl
  | succ t => exact dite_eq_right (c := ∃ i, 1 ≤ s.2 i) h

end Reading

end HeightStacks
