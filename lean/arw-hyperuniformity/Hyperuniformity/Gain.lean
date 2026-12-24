/-
`(A_i - B_i)(I - Q_i) = 0` at weight `z`, the identity `A_i = s_i R_i Q_i + B_i M_i`, and the
filling of an empty site by `R_i(z)` (l.404-413).
-/
import Hyperuniformity.Weight
import ArwMonotonicity.ProjTwice
import ArwMonotonicity.GainProj

open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

private lemma some_mem (i : S.V) : (some i : Option S.V) ∈ S.onV := by simp [onV]

private lemma cem_notMem : (none : Option S.V) ∉ S.onV := by simp [onV]

private lemma lift_stable (x : S.V → Bool) : StableOn S.onV (S.liftC (ofPattern x)) := by
  intro k hk
  cases k with
  | none => exact absurd hk S.cem_notMem
  | some j =>
    change actives (if x j then none else some 0) = 0
    split_ifs <;> rfl

/-! ### `(A_i - B_i)(I - Q_i) = 0` -/

/-- A test on stable states stabilizes to zero from a state with the held site occupied. -/
private lemma stab_ind_zero {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r))
    (y : S.V → Bool) {ξ : Conf (Option S.V)} (h : ξ none ≠ some 0) :
    stab (S.aug r) S.onV (S.ind y) ξ = 0 := by
  have e : avoid (S.aug r) S.onV S.cem (S.ind y) = stab (S.aug r) S.onV (S.ind y) := by
    unfold avoid
    refine congrArg (stab (S.aug r) S.onV) (funext fun ζ => ?_)
    split_ifs with c
    · rfl
    · rw [ind, ite_eq_right fun d => c fun k hk => ?_]
      rw [Finset.mem_singleton.1 hk]
      exact d.1
  rw [← e]
  exact avoid_eq_zero hN _ (Finset.mem_singleton_self _) S.cem_notMem h

/-- For a test which vanishes unless the held site is empty, holding it does not change the
projection. -/
private lemma proj_cem (N : Data (Option S.V)) (W : Finset (Option S.V)) (i : Option S.V)
    {g : Conf (Option S.V) → ℝ} (hg : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → g ζ = 0) :
    proj N W S.cem i g = proj N W ∅ i g := by
  have e : avoid N (W.erase i) (insert i S.cem) g = avoid N (W.erase i) (insert i ∅) g := by
    unfold avoid
    refine congrArg (stab N (W.erase i)) (funext fun ζ => ?_)
    by_cases z : ζ none = some 0
    · have h : (∀ d ∈ insert i S.cem, ζ d = some 0)
          ↔ (∀ d ∈ insert i (∅ : Finset (Option S.V)), ζ d = some 0) := by
        simp [cem, z]
      by_cases c : ∀ d ∈ insert i S.cem, ζ d = some 0
      · rw [ite_eq_left c, ite_eq_left (h.1 c)]
      · rw [ite_eq_right c, ite_eq_right (mt h.2 c)]
    · rw [hg ζ z, ite_self, ite_self]
  funext η
  unfold proj
  rw [e]

private lemma gainW (hA : AugAdmissible) (hD : ColumnDual) {r : ∀ i, S.A i → ℝ≥0∞}
    (hr : ∀ i a, r i a ≤ 1) (i : S.V) (μ : (S.V → Bool) → ℝ) :
    S.Aop r i (μ - S.Qop r i μ) = S.Bop r i (μ - S.Qop r i μ) := by
  have hN := hA S r hr
  funext y
  set G := gain (S.aug r) S.onV (some i) (S.ind y) with hG
  have hsub : ∀ ν, S.Aop r i ν y - S.Bop r i ν y = S.colF ν G := fun ν => by
    unfold Aop Bop colF
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hG, gain, mul_sub]
  have hv : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → G ζ = 0 := fun ζ h => by
    rw [hG, gain, sendOut_eq_zero (fun θ hθ => S.stab_ind_zero hN y hθ) (some i) h, sub_zero]
    exact S.stab_ind_zero hN y (by
      rwa [addParticle_apply_ne _ (Option.some_ne_none i).symm])
  have hQ : S.colF (S.Qop r i μ) G = S.colF μ G := by
    rw [(hD S r hr μ i G hv).2.2, S.proj_cem _ _ _ hv]
    refine Finset.sum_congr rfl fun x _ => congrArg (μ x * ·) ?_
    exact (gainProj (Option S.V) (S.aug r) hN S.onV (some i) (S.some_mem i) (S.ind y) _
      (S.lift_stable x)).symm
  have hlin : S.colF (μ - S.Qop r i μ) G = S.colF μ G - S.colF (S.Qop r i μ) G := by
    unfold colF
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  refine sub_eq_zero.1 ?_
  rw [hsub, hlin, hQ, sub_self]

/-! ### `eq:AM` -/

private lemma colF_lin (μ ν : (S.V → Bool) → ℝ) (a : ℝ) (g : Conf (Option S.V) → ℝ) :
    S.colF (μ - a • ν) g = S.colF μ g - a * S.colF ν g := by
  unfold colF
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma amW (hA : AugAdmissible) (hD : ColumnDual) {r : ∀ i, S.A i → ℝ≥0∞}
    (hr : ∀ i a, r i a ≤ 1) (i : S.V) (μ : (S.V → Bool) → ℝ) :
    S.Aop r i μ = S.s i • S.Rop r i (S.Qop r i μ) + S.Bop r i (S.Mz r i μ) := by
  funext y
  set ν := S.Qop r i μ with hν
  have hG := congrFun (S.gainW hA hD hr i μ) y
  have e1 : μ - ν = μ - (1 : ℝ) • ν := by rw [one_smul]
  have e2 : S.Mz r i μ = μ - S.s i • ν := rfl
  have hA1 : S.Aop r i (μ - ν) y = S.Aop r i μ y - S.Aop r i ν y := by
    unfold Aop
    rw [e1, S.colF_lin, one_mul]
  have hB1 : S.Bop r i (μ - ν) y = S.Bop r i μ y - S.Bop r i ν y := by
    unfold Bop
    rw [e1, S.colF_lin, one_mul]
  have hB2 : S.Bop r i (S.Mz r i μ) y = S.Bop r i μ y - S.s i * S.Bop r i ν y := by
    unfold Bop
    rw [e2, S.colF_lin]
  rw [← hν, hA1, hB1] at hG
  have hs : S.s i ≠ 0 := (S.s_pos i).ne'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rop, hB2]
  field_simp
  linear_combination hG

/-! ### `R_i(z)` fills an empty site -/

private lemma sleepProb_weight (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) :
    sleepProb (S.aug r) (some i) = S.s i := by
  have h1 : (1 : ℝ) - S.s i ≠ 0 := (sub_pos.2 (S.s_lt i)).ne'
  change S.s i / (1 - S.s i) / (1 + S.s i / (1 - S.s i)) = S.s i
  have h2 : 1 + S.s i / (1 - S.s i) = 1 / (1 - S.s i) := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- One instruction at a lone active particle at an empty site: it falls asleep there, or it is
sent out. -/
private lemma stab_add_empty {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (i : S.V)
    (f : Conf (Option S.V) → ℝ) {η : Conf (Option S.V)} (h : η (some i) = some 0) :
    stab (S.aug r) S.onV f (addParticle η (some i))
      = S.s i * stab (S.aug r) S.onV f (Function.update η (some i) none)
        + (1 - S.s i) * sendOut (S.aug r) (some i) (stab (S.aug r) S.onV f) η := by
  set F := stab (S.aug r) S.onV f with hF
  set ξ := addParticle η (some i) with hξ
  have hi : ξ (some i) = some 1 := by
    rw [hξ, addParticle_apply_self, h]
    rfl
  have hharm : topple (S.aug r) (some i) F ξ = F ξ :=
    harmonic_stab hN f ξ (some i) (S.some_mem i) (by rw [hi]; exact Nat.one_pos)
  have ha : attempt ξ (some i) = Function.update η (some i) none := by
    unfold attempt
    rw [hi, hξ]
    unfold addParticle
    rw [Function.update_idem]
    rfl
  have hl : leave ξ (some i) = η := by
    unfold leave
    rw [hi, hξ]
    unfold addParticle
    rw [Function.update_idem]
    change Function.update η (some i) (some 0) = η
    rw [← h, Function.update_eq_self]
  have hj : ∀ j, (S.aug r).P (some i) j * F (jump ξ (some i) j)
      = (S.aug r).P (some i) j * F (addParticle η j) := fun j => by
    by_cases e : j = some i
    · rw [e, hN.zero_diag, zero_mul, zero_mul]
    · unfold jump
      rw [hl]
      rfl
  rw [← hharm]
  unfold topple sendOut
  rw [S.sleepProb_weight, ha, hl, Finset.sum_congr rfl fun j _ => hj j]

private lemma fillW (hA : AugAdmissible) {r : ∀ i, S.A i → ℝ≥0∞} (hr : ∀ i a, r i a ≤ 1)
    (i : S.V) (μ : (S.V → Bool) → ℝ) (hμ : ∀ x, x i = true → μ x = 0) (y : S.V → Bool) :
    S.Rop r i μ y = if y i then μ (Function.update y i false) else 0 := by
  have hN := hA S r hr
  have hs : S.s i ≠ 0 := (S.s_pos i).ne'
  have hR : S.Rop r i μ y
      = ∑ x, μ x * (if Function.update x i true = y then 1 else 0) := by
    unfold Rop Aop Bop colF
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x i = true
    · rw [hμ x hx]
      ring
    have hi : S.liftC (ofPattern x) (some i) = some 0 := by
      change (if x i then none else some 0) = some 0
      rw [ite_eq_right hx]
    have hup : Function.update (S.liftC (ofPattern x)) (some i) none
        = S.liftC (ofPattern (Function.update x i true)) := by
      funext k
      cases k with
      | none => rw [Function.update_of_ne (Option.some_ne_none i).symm]; rfl
      | some j =>
        by_cases e : j = i
        · subst e
          rw [Function.update_self]
          change none = if Function.update x j true j then none else some 0
          rw [Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne (fun c => e (Option.some.inj c))]
          change (if x j then none else some 0)
            = if Function.update x i true j then none else some 0
          rw [Function.update_of_ne e]
    have hval : stab (S.aug r) S.onV (S.ind y)
          (S.liftC (ofPattern (Function.update x i true)))
        = if Function.update x i true = y then 1 else 0 := by
      rw [stab_of_stable (S.lift_stable _)]
      have hp : pattern (fun j => S.liftC (ofPattern (Function.update x i true)) (some j))
          = Function.update x i true := by
        funext j
        change (if Function.update x i true j then (none : Option ℕ) else some 0).isNone = _
        cases Function.update x i true j <;> rfl
      unfold ind
      rw [hp]
      exact if_congr (and_iff_right rfl) rfl rfl
    dsimp only
    rw [S.stab_add_empty hN i _ hi, hup, hval]
    field_simp
    ring
  rw [hR]
  split_ifs with hy
  · rw [Finset.sum_eq_single (Function.update y i false)]
    · have e : Function.update (Function.update y i false) i true = y := by
        rw [Function.update_idem, ← hy, Function.update_eq_self]
      rw [ite_eq_left e, mul_one]
    · intro x _ hx
      by_cases hxi : x i = true
      · rw [hμ x hxi, zero_mul]
      rw [ite_eq_right, mul_zero]
      intro c
      refine hx ?_
      rw [← c, Function.update_idem, ← Bool.eq_false_iff.2 hxi, Function.update_eq_self]
    · exact fun c => absurd (Finset.mem_univ _) c
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, mul_zero]
    intro c
    exact hy (by rw [← c, Function.update_self])

end Sys

open Sys

/-- `(A_i - B_i)(I - Q_i) = 0`, `eq:AM` and the filling, at weight `z`. -/
theorem PieceGain_holds : PieceGain := by
  intro hA hD
  exact ⟨fun S r hr i μ => S.gainW hA hD hr i μ, fun S r hr i μ => S.amW hA hD hr i μ,
    fun S r hr i μ hμ y => S.fillW hA hr i μ hμ y⟩

end ArwLower
