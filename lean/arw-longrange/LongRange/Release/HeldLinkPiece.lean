import LongRange.Release.HeldLinkStep

/-!
# The release is the stabilization with threshold two on the held sites

A held site keeps one particle and draws a new bit at each arrival.  One delivery of a pending jump
leaves the mean of a harmonic function unchanged, if that function vanishes where a delivery is
forbidden and does not tell a sleeper from a held particle at the other held sites.
-/

set_option autoImplicit false

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}

/-! ## One delivery -/

/-- One particle arrives at `y`, with the other pending jumps in the function `K`. -/
private def HeldArrival (P : V → V → ℝ) (p lam : ℝ) (S E : Finset V) (K : Conf V → ℝ)
    (a : V → Bool) (y : V) (m : ℕ) : Prop :=
  K (addParticle (ofPattern a) y) =
    ∑ b : Bool, ∑ i ∈ Finset.range 3,
      (if b then sOf lam else 1 - sOf lam) * wKill (sOf lam) S E y b *
        (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
          (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
        landing P K (List.replicate i (y, m)) (ofPattern (Function.update a y b))

private lemma held_ofPattern_update (a : V → Bool) (y : V) (b : Bool) :
    ofPattern (Function.update a y b)
      = Function.update (ofPattern a) y (if b then none else some 0) := by
  have _ := ‹Fintype V›
  funext z
  by_cases h : z = y
  · subst h
    simp [ofPattern]
  · simp [ofPattern, Function.update_of_ne h]

private lemma held_addParticle_ofPattern (a : V → Bool) (y : V) :
    addParticle (ofPattern a) y
      = Function.update (ofPattern a) y (some (if a y then 2 else 1)) := by
  have _ := ‹Fintype V›
  unfold addParticle
  cases h : a y <;> simp [ofPattern, h, arrive]

private lemma held_sleep_lt {lam : ℝ} (hl : 0 < lam) : 1 - sOf lam ≠ 0 := by
  have : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- A site which is not held. -/
private lemma arrival_free {p lam : ℝ} (hP : ∀ x, ∑ y, P x y = 1) (hl : 0 < lam)
    {S E : Finset V} {K : Conf V → ℝ} (hK : HarmonicAt (chain P p lam) (two S) Finset.univ K)
    (a : V → Bool) (y : V) (m : ℕ) (hyS : y ∉ S) (hyE : y ∉ E) :
    HeldArrival P p lam S E K a y m := by
  have htwo : two S y = 1 := by simp [two, hyS]
  have hw : ∀ b, wKill (sOf lam) S E y b = 1 := by
    intro b
    simp [wKill, wHeld, hyS, hyE]
  set η : ℕ → Conf V := fun k => Function.update (ofPattern a) y (some k) with hη
  have h0 : ofPattern (Function.update a y false) = η 0 := held_ofPattern_update a y false
  have h1 : ofPattern (Function.update a y true) = Function.update (ofPattern a) y none :=
    held_ofPattern_update a y true
  have hadd : addParticle (ofPattern a) y = η (if a y then 2 else 1) :=
    held_addParticle_ofPattern a y
  have hact : ∀ k, two S y ≤ actives (η (k + 1) y) := by simp [hη, actives, htwo]
  have hleave : ∀ k, leave (η (k + 1)) y = η k := by simp [hη, leave, actives]
  have hsleep : attempt (η 1) y = Function.update (ofPattern a) y none := by
    simp [hη, attempt, sleepTry]
  have hstay : attempt (η 2) y = η 2 := by simp [hη, attempt, sleepTry]
  have E1 := held_instruction hP hK (hact 0) m
  simp only [Nat.zero_add, hsleep, hleave 0] at E1
  unfold HeldArrival
  simp only [hw, mul_one]
  rw [hadd, Fintype.sum_bool, h0, h1]
  cases h : a y
  · simp [Finset.sum_range_succ, landing]
    simp only [landing] at E1
    rw [E1]
    ring
  · have hA := landing_harmonic (P := P) hK [(y, m)]
    have E2 := held_instruction hP hK (hact 1) m
    simp only [Nat.reduceAdd, hstay, hleave 1] at E2
    have E3 := held_instruction hP hA (hact 0) m
    simp only [Nat.zero_add, hsleep, hleave 0] at E3
    have E4 : K (η 2) = p * landing P K [(y, m)] (η 1) + (1 - p) * K (η 1) :=
      mul_left_cancel₀ (held_sleep_lt hl) (by linear_combination E2)
    have hl2 : landing P (landing P K [(y, m)]) [(y, m)] (η 0)
        = landing P K [(y, m), (y, m)] (η 0) := rfl
    rw [hl2] at E3
    simp [Finset.sum_range_succ, List.replicate_succ]
    have hnil : ∀ ζ, landing P K [] ζ = K ζ := fun _ => rfl
    simp only [hnil]
    rw [E4, E3, E1]
    ring

/-- A held site which takes the delivery: only the bit one has weight. -/
private lemma arrival_held {p lam : ℝ} (hP : ∀ x, ∑ y, P x y = 1) (hl : 0 < lam)
    {S E : Finset V} {K : Conf V → ℝ} (hK : HarmonicAt (chain P p lam) (two S) Finset.univ K)
    (hKS : HeldSame S E K) (a : V → Bool) (y : V) (m : ℕ) (hyS : y ∈ S) (hyE : y ∉ E) :
    HeldArrival P p lam S E K a y m := by
  have htwo : two S y = 2 := by simp [two, hyS]
  have hs0 : sOf lam ≠ 0 := by
    unfold sOf
    exact div_ne_zero (ne_of_gt hl) (by linarith)
  have hwt : wKill (sOf lam) S E y true = (sOf lam)⁻¹ := by simp [wKill, wHeld, hyS, hyE]
  have hwf : wKill (sOf lam) S E y false = 0 := by simp [wKill, wHeld, hyS, hyE]
  set η : ℕ → Conf V := fun k => Function.update (ofPattern a) y (some k) with hη
  set ζ : Conf V := Function.update (ofPattern a) y none with hζ
  have h1 : ofPattern (Function.update a y true) = ζ := held_ofPattern_update a y true
  have hadd : addParticle (ofPattern a) y = η (if a y then 2 else 1) :=
    held_addParticle_ofPattern a y
  unfold HeldArrival
  rw [Fintype.sum_bool, hwt, hwf]
  simp only [ite_true, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_inv_cancel₀ hs0,
    one_mul, Bool.toNat_true, Nat.add_sub_cancel_left, h1]
  rw [hadd]
  cases h : a y
  · simp [Finset.sum_range_succ, landing]
    exact (hKS (ofPattern a) y hyS hyE).symm
  · have hact : two S y ≤ actives (η 2 y) := by simp [hη, actives, htwo]
    have hleave : leave (η 2) y = η 1 := by simp [hη, leave, actives]
    have hstay : attempt (η 2) y = η 2 := by simp [hη, attempt, sleepTry]
    have E2 := held_instruction hP hK hact m
    rw [hstay, hleave] at E2
    have E4 : K (η 2) = p * landing P K [(y, m)] (η 1) + (1 - p) * K (η 1) :=
      mul_left_cancel₀ (held_sleep_lt hl) (by linear_combination E2)
    have e1 : K ζ = K (η 1) := hKS (ofPattern a) y hyS hyE
    have e2 : landing P K [(y, m)] ζ = landing P K [(y, m)] (η 1) :=
      landing_heldSame hKS [(y, m)] (ofPattern a) y hyS hyE
    have hnil : ∀ ξ, landing P K [] ξ = K ξ := fun _ => rfl
    simp [Finset.sum_range_succ, hnil]
    rw [e1, e2, E4]
    ring

/-- A site to which no delivery is allowed: both sides vanish. -/
private lemma arrival_killed {p lam : ℝ} {S E : Finset V} {K : Conf V → ℝ} (hK : HeldZero E K)
    (a : V → Bool) (y : V) (m : ℕ) (hyE : y ∈ E) : HeldArrival P p lam S E K a y m := by
  have hw : ∀ b, wKill (sOf lam) S E y b = 0 := by
    intro b
    simp [wKill, hyE]
  have h0 : K (addParticle (ofPattern a) y) = 0 := by
    refine hK _ y hyE ?_
    rw [held_addParticle_ofPattern]
    cases a y <;> simp [actives]
  unfold HeldArrival
  simp [hw, h0]

/-- One delivery of a pending jump leaves the mean unchanged. -/
private lemma held_link {p lam : ℝ} (hP : ∀ x, ∑ y, P x y = 1) (hl : 0 < lam) {S E : Finset V}
    {H : Conf V → ℝ} (hH : HarmonicAt (chain P p lam) (two S) Finset.univ H) (h0 : HeldZero E H)
    (hS : HeldSame S E H) (a : V → Bool) (q₁ q₂ : List (V × ℕ)) (x : V) (m : ℕ) :
    landing P H (q₁ ++ (x, m) :: q₂) (ofPattern a) =
      ∑ y, ∑ b : Bool, ∑ i ∈ Finset.range 3,
        P x y * (if b then sOf lam else 1 - sOf lam) * wKill (sOf lam) S E y b *
          (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
            (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
          landing P H (q₁ ++ q₂ ++ List.replicate i (y, m + 1))
            (ofPattern (Function.update a y b)) := by
  have hK := landing_harmonic (P := P) hH (q₁ ++ q₂)
  have hK0 := landing_heldZero (P := P) h0 (q₁ ++ q₂)
  have hKS := landing_heldSame (P := P) hS (q₁ ++ q₂)
  have hmove : ∀ (r : List (V × ℕ)) (η : Conf V),
      landing P H (q₁ ++ q₂ ++ r) η = landing P (landing P H (q₁ ++ q₂)) r η := by
    intro r η
    rw [held_landing_perm H List.perm_append_comm, held_landing_append]
  rw [held_landing_perm H List.perm_middle]
  change ∑ y, P x y * landing P H (q₁ ++ q₂) (addParticle (ofPattern a) y) = _
  refine Finset.sum_congr rfl fun y _ => ?_
  have harr : HeldArrival P p lam S E (landing P H (q₁ ++ q₂)) a y (m + 1) := by
    by_cases hyE : y ∈ E
    · exact arrival_killed hK0 a y _ hyE
    by_cases hyS : y ∈ S
    · exact arrival_held hP hl hK hKS a y _ hyS hyE
    · exact arrival_free hP hl hK a y _ hyS hyE
  rw [harr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmove]
  ring

/-! ## The release -/

/-- **The release is the stabilization with threshold two on the held sites**: landings keep the
two properties at held sites, and the mean over the landing sites is the release to any depth. -/
theorem HeldLinkPiece_holds : HeldLinkPiece := by
  intro V _ _ P p lam hC S E H
  obtain ⟨-, hP, -, -, hl, -⟩ := hC
  refine ⟨fun q => ⟨fun h => landing_heldZero h q, fun h => landing_heldSame h q⟩,
    fun hH h0 hS D n => ?_⟩
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a q
    simp only [val]
    split
    · rfl
    · rename_i x m hfind
      obtain ⟨hm, q₁, q₂, rfl, hq₁⟩ := List.find?_eq_some_iff_append.1 hfind
      have he : (q₁ ++ (x, m) :: q₂).eraseP (fun e => decide (e.2 ≤ D)) = q₁ ++ q₂ := by
        rw [List.eraseP_append_right _ (fun e he => by simpa using hq₁ e he),
          List.eraseP_cons_of_pos (by exact hm)]
      rw [he, held_link hP hl hH h0 hS a q₁ q₂ x m]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => ?_
      rw [← ih]

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.HeldLinkPiece_holds
