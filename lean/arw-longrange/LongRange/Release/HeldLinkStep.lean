import LongRange.StageBReleaseHeld

/-!
# Pending jumps and held sites

The order in which pending jumps land does not matter, landings keep harmonicity and the two
properties at held sites, and one instruction at a site above its threshold.
-/

set_option autoImplicit false

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}

/-! ## The order of the landings -/

private lemma held_addParticle_comm (η : Conf V) (i j : V) :
    addParticle (addParticle η i) j = addParticle (addParticle η j) i := by
  change deliver (some j) (deliver (some i) η) = deliver (some i) (deliver (some j) η)
  exact deliver_deliver _ _ _

lemma held_landing_append (H : Conf V → ℝ) (q r : List (V × ℕ)) (η : Conf V) :
    landing P H (q ++ r) η = landing P (landing P H r) q η := by
  induction q generalizing η with
  | nil => rfl
  | cons e q ih => exact Finset.sum_congr rfl fun y _ => by rw [← ih]; rfl

lemma held_landing_perm (H : Conf V → ℝ) {q r : List (V × ℕ)} (h : q.Perm r)
    (η : Conf V) : landing P H q η = landing P H r η := by
  induction h generalizing η with
  | nil => rfl
  | cons e _ ih => exact Finset.sum_congr rfl fun y _ => by rw [ih]
  | swap e f q =>
    simp only [landing, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [held_addParticle_comm]
    ring
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ## What landings keep -/

private lemma actives_le_addParticle (η : Conf V) (y i : V) :
    actives (η i) ≤ actives (addParticle η y i) := by
  have _ := ‹Fintype V›
  unfold addParticle
  by_cases h : i = y
  · subst h
    rw [Function.update_self]
    cases η i <;> simp [arrive, actives]
  · rw [Function.update_of_ne h]

lemma landing_heldZero {E : Finset V} {H : Conf V → ℝ} (hH : HeldZero E H)
    (q : List (V × ℕ)) : HeldZero E (landing P H q) := by
  induction q with
  | nil => exact hH
  | cons e q ih =>
    intro η i hi ha
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ih (addParticle η y) i hi (lt_of_lt_of_le ha (actives_le_addParticle η y i)),
      mul_zero]

lemma landing_heldSame {S E : Finset V} {H : Conf V → ℝ} (hH : HeldSame S E H)
    (q : List (V × ℕ)) : HeldSame S E (landing P H q) := by
  induction q with
  | nil => exact hH
  | cons e q ih =>
    intro η i hi hiE
    refine Finset.sum_congr rfl fun y _ => congrArg (P e.1 y * ·) ?_
    by_cases h : y = i
    · subst h
      refine congrArg (landing P H q) ?_
      simp [addParticle, arrive]
    · have hc : ∀ v : Option ℕ, addParticle (Function.update η i v) y
          = Function.update (addParticle η y) i v := by
        intro v
        unfold addParticle
        rw [Function.update_of_ne h, Function.update_comm (Ne.symm h)]
      rw [hc, hc]
      exact ih (addParticle η y) i hi hiE

private lemma held_topple_eq_sum (N : Data V) (i : V) (f : Conf V → ℝ) (η : Conf V) :
    ArwMonotonicity.topple N i f η = ∑ m : Move V, moveWt (sleepProb N) (fun k => 1 - sleepProb N k) N.P
      (fun k => 1 - ∑ l, N.P k l) i m * f (move i m η) :=
  toppleW_eq_sum (sleepProb N) (fun k => 1 - sleepProb N k) N.P (fun k => 1 - ∑ l, N.P k l)
    i f η

lemma landing_harmonic {N : Data V} {S : Finset V} {H : Conf V → ℝ}
    (hH : HarmonicAt N (two S) Finset.univ H) (q : List (V × ℕ)) :
    HarmonicAt N (two S) Finset.univ (landing P H q) := by
  induction q with
  | nil => exact hH
  | cons e q ih =>
    intro η i hi ha
    have ha0 : 1 ≤ actives (η i) := le_trans (by unfold two; split <;> omega) ha
    have key : ∀ y, ArwMonotonicity.topple N i (fun ζ => landing P H q (addParticle ζ y)) η
        = landing P H q (addParticle η y) := by
      intro y
      rw [← ih (addParticle η y) i hi (le_trans ha (actives_le_addParticle η y i)),
        held_topple_eq_sum, held_topple_eq_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [move_addParticle i y ha0 m]
    change ArwMonotonicity.topple N i (fun ζ => ∑ y, P e.1 y * landing P H q (addParticle ζ y)) η
      = ∑ y, P e.1 y * landing P H q (addParticle η y)
    simp only [← key, held_topple_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => by ring

/-! ## One instruction -/

lemma held_instruction {p lam : ℝ} (hP : ∀ x, ∑ y, P x y = 1) {S : Finset V}
    {K : Conf V → ℝ} (hK : HarmonicAt (chain P p lam) (two S) Finset.univ K) {y : V}
    {η : Conf V} (hy : two S y ≤ actives (η y)) (m : ℕ) :
    K η = sOf lam * K (attempt η y) + (1 - sOf lam) *
      (p * landing P K [(y, m)] (leave η y) + (1 - p) * K (leave η y)) := by
  have hsum : ∑ j, (chain P p lam).P y j = p := by
    change ∑ j, p * P y j = p
    rw [← Finset.mul_sum, hP, mul_one]
  have hjump : ∑ j, (chain P p lam).P y j * K (jump η y j)
      = p * landing P K [(y, m)] (leave η y) := by
    change ∑ j, p * P y j * K (addParticle (leave η y) j)
      = p * ∑ j, P y j * K (addParticle (leave η y) j)
    simp only [Finset.mul_sum, mul_assoc]
  have h := hK η y (Finset.mem_univ y) hy
  unfold ArwMonotonicity.topple at h
  rw [hsum, hjump] at h
  exact h.symm

end Release
end StageB
end ArwLongrange
