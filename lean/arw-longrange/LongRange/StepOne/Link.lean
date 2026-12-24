/-
`Link`: one delivery of a pending jump leaves the mean of a harmonic function unchanged.

The landings commute, so the delivered particle can be put down first. The other landings keep the
function harmonic, and one or two instructions at the arrival site give the sum.
-/
import LongRange.StageBStepOne

set_option autoImplicit false

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {P : V → V → ℝ}

/-! ## The order of the landings -/

private lemma addParticle_comm (η : Conf V) (i j : V) :
    addParticle (addParticle η i) j = addParticle (addParticle η j) i := by
  change deliver (some j) (deliver (some i) η) = deliver (some i) (deliver (some j) η)
  exact deliver_deliver _ _ _

private lemma landing_append (H : Conf V → ℝ) (q r : List (V × ℕ)) (η : Conf V) :
    landing P H (q ++ r) η = landing P (landing P H r) q η := by
  induction q generalizing η with
  | nil => rfl
  | cons e q ih => exact Finset.sum_congr rfl fun y _ => by rw [← ih]; rfl

private lemma landing_perm (H : Conf V → ℝ) {q r : List (V × ℕ)} (h : q.Perm r) (η : Conf V) :
    landing P H q η = landing P H r η := by
  induction h generalizing η with
  | nil => rfl
  | cons e _ ih => exact Finset.sum_congr rfl fun y _ => by rw [ih]
  | swap e f q =>
    simp only [landing, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [addParticle_comm]
    ring
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ## Harmonicity after landings -/

private lemma topple_eq_sum (N : Data V) (i : V) (f : Conf V → ℝ) (η : Conf V) :
    topple N i f η = ∑ m : Move V, moveWt (sleepProb N) (fun k => 1 - sleepProb N k) N.P
      (fun k => 1 - ∑ l, N.P k l) i m * f (move i m η) :=
  toppleW_eq_sum (sleepProb N) (fun k => 1 - sleepProb N k) N.P (fun k => 1 - ∑ l, N.P k l)
    i f η

private lemma harmonic_landing {N : Data V} {H : Conf V → ℝ}
    (hH : HarmonicAt N (fun _ => 1) Finset.univ H) (q : List (V × ℕ)) :
    HarmonicAt N (fun _ => 1) Finset.univ (landing P H q) := by
  induction q with
  | nil => exact hH
  | cons e q ih =>
    intro η i hi ha
    have key : ∀ y, topple N i (fun ζ => landing P H q (addParticle ζ y)) η
        = landing P H q (addParticle η y) := by
      intro y
      have ha' : 1 ≤ actives (addParticle η y i) := by
        unfold addParticle
        by_cases h : i = y
        · subst h
          rw [Function.update_self]
          exact actives_arrive_pos _
        · rwa [Function.update_of_ne h]
      rw [← ih (addParticle η y) i hi ha', topple_eq_sum, topple_eq_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [move_addParticle i y ha m]
    change topple N i (fun ζ => ∑ y, P e.1 y * landing P H q (addParticle ζ y)) η
      = ∑ y, P e.1 y * landing P H q (addParticle η y)
    simp only [← key, topple_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => by ring

/-! ## One delivery -/

private lemma topple_chain {p lam : ℝ} (hP : ∀ x, ∑ y, P x y = 1) {K : Conf V → ℝ}
    (hK : HarmonicAt (chain P p lam) (fun _ => 1) Finset.univ K) {y : V} {η : Conf V}
    (hy : 1 ≤ actives (η y)) (m : ℕ) :
    K η = lam / (1 + lam) * K (attempt η y) + (1 - lam / (1 + lam)) *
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
  unfold topple at h
  rw [hsum, hjump] at h
  exact h.symm

private lemma one_site {p lam : ℝ} (hP : ∀ x, ∑ y, P x y = 1) (hl : 0 < lam) {K : Conf V → ℝ}
    (hK : HarmonicAt (chain P p lam) (fun _ => 1) Finset.univ K) (a : V → Bool) (y : V) (m : ℕ) :
    K (addParticle (ofPattern a) y) =
      ∑ b : Bool, ∑ i ∈ Finset.range 3,
        (if b then lam / (1 + lam) else 1 - lam / (1 + lam)) *
        (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
          (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
        landing P K (List.replicate i (y, m)) (ofPattern (Function.update a y b)) := by
  set η : ℕ → Conf V := fun k => Function.update (ofPattern a) y (some k) with hη
  have hpat : ∀ b : Bool, ofPattern (Function.update a y b)
      = Function.update (ofPattern a) y (if b then none else some 0) := by
    intro b
    funext z
    by_cases h : z = y
    · subst h
      simp [ofPattern]
    · simp [ofPattern, Function.update_of_ne h]
  have h0 : ofPattern (Function.update a y false) = η 0 := hpat false
  have h1 : ofPattern (Function.update a y true) = Function.update (ofPattern a) y none := hpat true
  have hadd : addParticle (ofPattern a) y = η (if a y then 2 else 1) := by
    unfold addParticle
    cases h : a y <;> simp [hη, ofPattern, h, arrive]
  have hact : ∀ k, 1 ≤ actives (η (k + 1) y) := by simp [hη, actives]
  have hleave : ∀ k, leave (η (k + 1)) y = η k := by simp [hη, leave, actives]
  have hsleep : attempt (η 1) y = Function.update (ofPattern a) y none := by
    simp [hη, attempt, sleepTry]
  have hstay : attempt (η 2) y = η 2 := by simp [hη, attempt, sleepTry]
  have E1 := topple_chain hP hK (hact 0) m
  simp only [Nat.zero_add, hsleep, hleave 0] at E1
  rw [hadd, Fintype.sum_bool, h0, h1]
  cases h : a y
  · simp [Finset.sum_range_succ, landing]
    simp only [landing] at E1
    rw [E1]
    ring
  · have hA := harmonic_landing (P := P) hK [(y, m)]
    have E2 := topple_chain hP hK (hact 1) m
    simp only [Nat.reduceAdd, hstay, hleave 1] at E2
    have E3 := topple_chain hP hA (hact 0) m
    simp only [Nat.zero_add, hsleep, hleave 0] at E3
    have hs : 1 - lam / (1 + lam) ≠ 0 := by
      have : lam / (1 + lam) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have E4 : K (η 2) = p * landing P K [(y, m)] (η 1) + (1 - p) * K (η 1) :=
      mul_left_cancel₀ hs (by linear_combination E2)
    have htwo : landing P (landing P K [(y, m)]) [(y, m)] (η 0)
        = landing P K [(y, m), (y, m)] (η 0) := rfl
    rw [htwo] at E3
    simp [Finset.sum_range_succ, List.replicate_succ]
    have hnil : ∀ ζ, landing P K [] ζ = K ζ := fun _ => rfl
    simp only [hnil]
    rw [E4, E3, E1]
    ring

theorem Link_holds : Link.{u} := by
  intro V _ _ P p lam _ hP _ _ hl _ H hH a q₁ q₂ x m
  have hK := harmonic_landing (P := P) hH (q₁ ++ q₂)
  have hmove : ∀ (r : List (V × ℕ)) (η : Conf V),
      landing P H (q₁ ++ q₂ ++ r) η = landing P (landing P H (q₁ ++ q₂)) r η := by
    intro r η
    rw [landing_perm H List.perm_append_comm, landing_append]
  rw [landing_perm H List.perm_middle]
  change ∑ y, P x y * landing P H (q₁ ++ q₂) (addParticle (ofPattern a) y) = _
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [one_site hP hl hK a y (m + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmove]
  ring

end ArwLongrange.StepOne
