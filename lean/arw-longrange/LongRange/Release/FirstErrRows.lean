import LongRange.StageBReleaseBasic
import LongRange.Release.PatMean
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMassAt
import LongRange.StepOne.LateLe

/-!
**The first release from a root, the rows**: the function of rule (1) at one root, and the fact that
the chance to reach a site does not see whether a sleeper sits there.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace ErrRows

open StepOne

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The bit which the run of the released particle reads at `v` at the end. -/
noncomputable def relVal (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (v : V) (x : V → Bool) : ℝ :=
  StepOne.val P s p D wAll (fun a _ => if a v then 1 else 0) (2 ^ D - 1)
    (Function.update x v false) [(v, 1)]

/-- A sleeper at `v` is woken into an empty site. -/
def wakeAt (v : V) (η : Conf V) : Conf V := if η v = none then Function.update η v (some 0) else η

/-- The centred sleeper at `v` on the event that `v` is never reached. -/
noncomputable def freeObs (N : Data V) (r : ℝ) (v : V) (ζ : Conf V) : ℝ :=
  (1 - visAt N (fun _ => 1) v ζ) *
    (if actives (ζ v) = 0 then (if ζ v = none then 1 else 0) - r else 0)

lemma val_const (P : V → V → ℝ) (s p c : ℝ) (D : ℕ) (h1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
      StepOne.val P s p D wAll (fun _ _ => c) n a q = c := by
  intro n
  induction n with
  | zero => intro a q; rfl
  | succ n ih =>
    intro a q
    simp only [StepOne.val]
    split
    · rfl
    · next x m _ =>
      have hk : ∀ (y : V) (b : Bool), 1 + (a y).toNat - b.toNat ≤ 2 := fun y b => by
        have := Bool.toNat_le (a y)
        omega
      have hi : ∀ (A : ℝ) (k : ℕ), k ≤ 2 → ∑ i ∈ Finset.range 3,
          A * ((k.choose i : ℕ) : ℝ) * p ^ i * (1 - p) ^ (k - i) * c = A * c := by
        intro A k hk2
        have h := LateLeAux.binom_mean p k hk2 1 0
        simp only [mul_zero, add_zero, mul_one] at h
        calc _ = A * c * ∑ i ∈ Finset.range 3,
              ((k.choose i : ℕ) : ℝ) * p ^ i * (1 - p) ^ (k - i) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = A * c := by rw [h, mul_one]
      simp only [ih, wAll, mul_one, hi _ _ (hk _ _), Fintype.sum_bool, ite_true,
        Bool.false_eq_true, ite_false]
      calc _ = ∑ y, P x y * c := Finset.sum_congr rfl fun y _ => by ring
        _ = c := by rw [← Finset.sum_mul, h1, one_mul]

/-- The function of rule (1) at one root. -/
lemma phiOne_root (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (h1 : ∀ x, ∑ y, P x y = 1) (v : V)
    (x : V → Bool) :
    phiOne P s p r D ∅ ∅ {v} v x = s + (1 - s) * p * relVal P s p D v x - r := by
  have hw : wKill s (∅ : Finset V) ∅ = wAll := by
    funext y b
    simp [wKill, wHeld, wAll]
  have hx : ∀ z : V → Bool, heldBits ∅ x z = x := fun z => by
    funext i
    simp [heldBits]
  have hg : bitsProd r ({v} : Finset V) = fun b => (if b v then (1 : ℝ) else 0) - r := by
    funext b
    simp [bitsProd]
  have hv : StepOne.val P s p D wAll (fun b _ => (if b v then (1 : ℝ) else 0) - r) (2 ^ D - 1)
      (Function.update x v false) [(v, 1)] = relVal P s p D v x - r := by
    have e : (fun (b : V → Bool) (_ : List (V × ℕ)) => (if b v then (1 : ℝ) else 0) - r) =
        fun b q => 1 * (fun (b : V → Bool) (_ : List (V × ℕ)) => if b v then (1 : ℝ) else 0) b q
          + -r * (fun (_ : V → Bool) (_ : List (V × ℕ)) => (1 : ℝ)) b q := by
      funext b q
      ring
    rw [e, val_lin, val_const P s p 1 D h1]
    unfold relVal
    ring
  unfold phiOne phiRel
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
    Finset.prod_empty, one_mul, hx, ← Finset.sum_mul, sum_patWeight]
  unfold relTrunc
  rw [hw, hg]
  simp only [hv, Function.update_self, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma actives_wake (v : V) (η : Conf V) (u : V) : actives (wakeAt v η u) = actives (η u) := by
  unfold wakeAt
  split_ifs with h
  · rcases eq_or_ne u v with rfl | hu
    · rw [Function.update_self, h]
      rfl
    · rw [Function.update_of_ne hu]
  · rfl

/-- A move at another site which is not a jump to `v` does not see the value at `v`. -/
lemma move_update {i v : V} (hiv : i ≠ v) (o : Option ℕ) {m : Move V} (hm : m ≠ some (some v))
    (η : Conf V) : move i m (Function.update η v o) = Function.update (move i m η) v o := by
  match m, hm with
  | none, _ =>
    change attempt (Function.update η v o) i = Function.update (attempt η i) v o
    unfold attempt
    rw [Function.update_of_ne hiv, Function.update_comm hiv.symm]
  | some none, _ =>
    change leave (Function.update η v o) i = Function.update (leave η i) v o
    unfold leave
    rw [Function.update_of_ne hiv, Function.update_comm hiv.symm]
  | some (some j), hm =>
    have hjv : j ≠ v := fun e => hm (by rw [e])
    change jump (Function.update η v o) i j = Function.update (jump η i j) v o
    unfold jump leave
    rw [Function.update_of_ne hiv, Function.update_comm hiv.symm, Function.update_of_ne hjv,
      Function.update_comm hjv.symm]

lemma topple_move_eq {N : Data V} (i : V) {f g : Conf V → ℝ} {η η' : Conf V}
    (h : ∀ m : Move V, f (move i m η) = g (move i m η')) :
    ArwMonotonicity.topple N i f η = ArwMonotonicity.topple N i g η' := by
  have ha : f (attempt η i) = g (attempt η' i) := h none
  have hl : f (leave η i) = g (leave η' i) := h (some none)
  have hj : ∀ j, f (jump η i j) = g (jump η' i j) := fun j => h (some (some j))
  unfold ArwMonotonicity.topple
  simp only [ha, hl, hj]

/-- The chance to reach `v` does not see whether a sleeper sits there. -/
lemma visAt_wake {N : Data V} (hN : Admissible N) (v : V) (η : Conf V) :
    visAt N (fun _ => 1) v (wakeAt v η) = visAt N (fun _ => 1) v η := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  set vis := visAt N (fun _ => 1) v with hvis
  have hsp := StabSpecAt_holds V N hN _ hθ (Finset.univ.erase v)
    (fun ζ => if 0 < actives (ζ v) then (1 : ℝ) else 0)
  have hact : ∀ ξ : Conf V, 0 < actives (ξ v) → vis ξ = 1 := fun ξ h =>
    visAt_of_active StabMassAt_holds hN h
  have hid : ∀ ξ : Conf V, ξ v ≠ none → wakeAt v ξ = ξ := fun ξ h => by simp [wakeAt, h]
  have hpos : ∀ ξ : Conf V, 0 < actives (ξ v) → ξ v ≠ none := fun ξ h e => by
    rw [e] at h
    simp [actives] at h
  have hmove : ∀ (ζ : Conf V) (i : V), i ≠ v → ∀ m : Move V,
      vis (wakeAt v (move i m ζ)) = vis (move i m (wakeAt v ζ)) := by
    intro ζ i hiv m
    by_cases hz : ζ v = none
    · have hw : wakeAt v ζ = Function.update ζ v (some 0) := by simp [wakeAt, hz]
      by_cases hm : m = some (some v)
      · subst hm
        rw [hid _ (hpos _ (active_jump ζ i v)), hact _ (active_jump ζ i v),
          hact _ (active_jump _ i v)]
      · have e : move i m ζ v = none := (isSome_move hiv hm).trans hz
        have e' : wakeAt v (move i m ζ) = Function.update (move i m ζ) v (some 0) := by
          simp [wakeAt, e]
        rw [e', hw, move_update hiv _ hm]
    · rw [hid ζ hz, hid]
      by_cases hm : m = some (some v)
      · subst hm
        exact hpos _ (active_jump ζ i v)
      · rw [isSome_move hiv hm]
        exact hz
  have key : (fun ζ => vis (wakeAt v ζ)) = stabAt N (fun _ => 1) (Finset.univ.erase v)
      (fun ζ => if 0 < actives (ζ v) then (1 : ℝ) else 0) := by
    refine StabUniqueAt_holds V N hN _ hθ _ _ _ (fun ζ i hi ha => ?_) (fun ζ hζ => ?_)
    · have hiv : i ≠ v := Finset.ne_of_mem_erase hi
      have h1 : ArwMonotonicity.topple N i (fun ξ => vis (wakeAt v ξ)) ζ =
          ArwMonotonicity.topple N i vis (wakeAt v ζ) :=
        topple_move_eq i (hmove ζ i hiv)
      rw [h1]
      exact hsp.1 (wakeAt v ζ) i hi (by rwa [actives_wake])
    · have hst : StableAt (fun _ => 1) (Finset.univ.erase v) (wakeAt v ζ) := fun u hu => by
        rw [actives_wake]
        exact hζ u hu
      have e := hsp.2 _ hst
      rw [actives_wake] at e
      exact e
  exact congrFun key η

end ErrRows
end Release
end StageB
end ArwLongrange
