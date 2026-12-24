/-
The facts at one configuration behind the comparison of the exact release with the truncated one
(lines 213 and 215): the flags expanded over the subsets, the reading of held particles as
sleepers, and the first instruction at the held particle.
-/
import LongRange.StageBReleaseHeld
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {p lam : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- The signed product of the marks "no particle stands at `i`", summed over the subsets. -/
lemma core_sign (F : Finset V) (x : V → ℝ) :
    ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card * ∏ i ∈ E, x i = ∏ i ∈ F, (1 - x i) := by
  rw [Finset.prod_congr rfl (fun i _ => sub_eq_add_neg (1 : ℝ) (x i)), Finset.prod_one_add]
  exact Finset.sum_congr rfl fun E _ => (Finset.prod_neg _).symm

omit [Fintype V] in
/-- The observation is its flags times the centred bits read off the configuration. -/
lemma core_flags (r : ℝ) (S F C : Finset V) (hSC : Disjoint S C) (ζ : Conf V) :
    obs r F C ζ =
      (∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card *
        ∏ i ∈ E, if actives (ζ i) = 1 then (0 : ℝ) else 1) * bitsProd r C (bitsHeld S ζ) := by
  rw [core_sign]
  unfold obs bitsProd
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by split <;> norm_num
  · refine Finset.prod_congr rfl fun c hc => ?_
    have hcS : c ∉ S := Finset.disjoint_right.1 hSC hc
    cases h : ζ c <;> simp [bitsHeld, hcS, h]

/-- At a stable configuration the flags expand into the observations with nothing on a subset. -/
lemma core_expand (r : ℝ) (S F C : Finset V) (hFS : F ⊆ S) (ζ : Conf V)
    (hζ : StableAt (two S) Finset.univ ζ) :
    obs r F C ζ = ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card * obsE r E C ζ := by
  have hone : ∀ i ∈ F, (if actives (ζ i) = 1 then (1 : ℝ) else 0) =
      1 - (if actives (ζ i) = 0 then (1 : ℝ) else 0) := by
    intro i hi
    have h2 : actives (ζ i) < 2 := by
      simpa [two, hFS hi] using hζ i (Finset.mem_univ i)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
    · have h0 : actives (ζ i) = 0 := by omega
      simp [h0]
    · simp [h]
  unfold obs obsE
  rw [Finset.prod_congr rfl hone, ← core_sign, Finset.sum_mul]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [mul_assoc, Finset.prod_boole]
  congr

/-- Where no particle stands on `E`, a held particle on `S` may be read as a sleeper. -/
lemma core_same (S E : Finset V) (H : Conf V → ℝ) (hH : HeldSame S E H) (ζ : Conf V)
    (hζ : StableAt (two S) Finset.univ ζ) (h0 : ∀ i ∈ E, actives (ζ i) = 0) :
    H ζ = H (ofPattern (bitsHeld S ζ)) := by
  set T : Finset V := Finset.univ.filter (fun i => i ∈ S ∧ ζ i = some 1) with hT
  have key : ∀ U ⊆ T, H (fun i => if i ∈ U then none else ζ i) = H ζ := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert k U hk ih =>
      intro hU
      have hkT := hU (Finset.mem_insert_self k U)
      rw [hT, Finset.mem_filter] at hkT
      obtain ⟨-, hkS, hk1⟩ := hkT
      have hkE : k ∉ E := fun h => by
        have := h0 k h
        rw [hk1] at this
        exact one_ne_zero this
      have h1 : (fun i => if i ∈ insert k U then none else ζ i) =
          Function.update (fun i => if i ∈ U then none else ζ i) k none := by
        funext i
        rcases eq_or_ne i k with rfl | hi
        · simp
        · simp [hi]
      have h2 : (fun i => if i ∈ U then none else ζ i) =
          Function.update (fun i => if i ∈ U then none else ζ i) k (some 1) := by
        funext i
        rcases eq_or_ne i k with rfl | hi
        · simp [hk, hk1]
        · simp [Function.update_of_ne hi]
      rw [h1, hH _ k hkS hkE, ← h2]
      exact ih fun i hi => hU (Finset.mem_insert_of_mem hi)
  have hpat : (fun i => if i ∈ T then none else ζ i) = ofPattern (bitsHeld S ζ) := by
    funext i
    have hi := hζ i (Finset.mem_univ i)
    cases hz : ζ i with
    | none => simp [ofPattern, bitsHeld, hz, hT]
    | some k =>
      rw [hz] at hi
      change k < two S i at hi
      unfold two at hi
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS] at hi
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp [ofPattern, bitsHeld, hz, hT, actives]
        · simp [ofPattern, bitsHeld, hz, hT, hiS, actives]
      · rw [ite_eq_right hiS] at hi
        obtain rfl : k = 0 := by omega
        simp [ofPattern, bitsHeld, hz, hT, actives]
  rw [← hpat]
  exact (key T (Finset.Subset.refl T)).symm

/-- A configuration stable with `j` held stays so for `S` once `j` is emptied or put asleep. -/
lemma core_stable (S : Finset V) (j : V) (ζ : Conf V)
    (hζ : StableAt (two (insert j S)) Finset.univ ζ) (o : Option ℕ) (ho : actives o = 0) :
    StableAt (two S) Finset.univ (Function.update ζ j o) := by
  intro i _
  rcases eq_or_ne i j with rfl | hi
  · rw [Function.update_self, ho]
    exact two_pos S i
  · rw [Function.update_of_ne hi]
    simpa [two, hi] using hζ i (Finset.mem_univ i)

/-- The first instruction at the held particle: it sleeps, or it goes to the sink, or it jumps
and its delivery is pending. -/
lemma core_first (h : HeldChain P p lam) (r : ℝ) (S F C : Finset V) (j : V) (hj : j ∉ S)
    (ζ : Conf V) (hζ : StableAt (two (insert j S)) Finset.univ ζ) (h1 : actives (ζ j) = 1) :
    stabAt (chain P p lam) (two S) Finset.univ (obs r F C) ζ =
      sOf lam * obs r F C (Function.update ζ j none) +
      (1 - sOf lam) * (1 - p) * obs r F C (Function.update ζ j (some 0)) +
      (1 - sOf lam) * p *
        landing P (stabAt (chain P p lam) (two S) Finset.univ (obs r F C)) [(j, 1)]
          (Function.update ζ j (some 0)) := by
  obtain ⟨-, hsum, -, -, -, hN⟩ := h
  have hsp := StabSpecAt_holds V (chain P p lam) hN (two S) (two_pos S) Finset.univ (obs r F C)
  have hj1 : ζ j = some 1 := by
    cases hz : ζ j with
    | none => rw [hz] at h1; simp [actives] at h1
    | some k => rw [hz] at h1; exact congrArg some h1
  have hθj : two S j = 1 := by simp [two, hj]
  have hharm : ArwMonotonicity.topple (chain P p lam) j
      (stabAt (chain P p lam) (two S) Finset.univ (obs r F C)) ζ =
      stabAt (chain P p lam) (two S) Finset.univ (obs r F C) ζ :=
    hsp.1 ζ j (Finset.mem_univ j) (by rw [hθj, h1])
  have hatt : attempt ζ j = Function.update ζ j none := by unfold attempt; rw [hj1]; rfl
  have hleave : leave ζ j = Function.update ζ j (some 0) := by unfold leave; rw [h1]
  have hrow : ∑ y, (chain P p lam).P j y = p := by
    change ∑ y, p * P j y = p
    rw [← Finset.mul_sum, hsum, mul_one]
  have hjump : ∑ y, (chain P p lam).P j y *
      stabAt (chain P p lam) (two S) Finset.univ (obs r F C) (jump ζ j y) =
      p * landing P (stabAt (chain P p lam) (two S) Finset.univ (obs r F C)) [(j, 1)]
        (Function.update ζ j (some 0)) := by
    simp only [landing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hleave]
    change p * P j y * _ = p * (P j y * stabAt (chain P p lam) (two S) Finset.univ (obs r F C)
      (addParticle (leave ζ j) y))
    rw [mul_assoc]
    rfl
  conv_lhs => rw [← hharm]
  unfold ArwMonotonicity.topple
  rw [hjump, hrow, hatt, hleave, hsp.2 _ (core_stable S j ζ hζ none rfl),
    hsp.2 _ (core_stable S j ζ hζ (some 0) rfl)]
  change sOf lam * _ + (1 - sOf lam) * _ = _
  ring

end Release
end StageB
end ArwLongrange
