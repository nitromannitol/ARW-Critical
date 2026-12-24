/-
One step of the walk on the torus: the step as an addition, its reverse, and the number of
directions which lead to a given site.
-/
import HighDimSeeded.Lower.Defs

set_option autoImplicit false

open ArwMonotonicity

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

/-- The unit vector of a direction. -/
def tvec (e : Fin d × Bool) : Torus d n := tstep 0 e

lemma tstep_eq_add (x : Torus d n) (e : Fin d × Bool) : tstep x e = x + tvec e := by
  funext i
  by_cases h : i = e.1
  · subst h
    simp [tvec, tstep]
  · simp [tvec, tstep, h]

lemma tvec_flip (e : Fin d × Bool) : (tvec (e.1, !e.2) : Torus d n) = -tvec e := by
  funext i
  obtain ⟨k, b⟩ := e
  by_cases h : i = k
  · subst h
    cases b <;> simp [tvec, tstep]
  · simp [tvec, tstep, h]

/-- The reverse step leads back. -/
lemma tstep_back (x : Torus d n) (e : Fin d × Bool) : tstep (tstep x e) (e.1, !e.2) = x := by
  rw [tstep_eq_add, tstep_eq_add, tvec_flip, add_neg_cancel_right]

/-- At most two directions lead from `x` to `j`. -/
lemma bad_card (x j : Torus d n) :
    (Finset.univ.filter fun e : Fin d × Bool => tstep x e = j).card ≤ 2 := by
  have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
  rcases (Finset.univ.filter fun e : Fin d × Bool => tstep x e = j).eq_empty_or_nonempty with
    h | ⟨a, ha⟩
  · simp [h]
  refine (Finset.card_le_card (t := {(a.1, true), (a.1, false)}) fun e he => ?_).trans
    Finset.card_le_two
  rw [Finset.mem_filter] at ha he
  have h1 : e.1 = a.1 := by
    by_contra hne
    have h2 := congrFun (he.2.trans ha.2.symm) a.1
    unfold tstep at h2
    rw [Function.update_of_ne (Ne.symm hne), Function.update_self] at h2
    have h3 := left_eq_add.1 h2
    cases hb : a.2 <;> simp [hb] at h3
  obtain ⟨k, b⟩ := e
  subst h1
  cases b <;> simp

end ArwHighDim.Seeded.Lower

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

lemma tvec_apply_self (e : Fin d × Bool) :
    (tvec e : Torus d n) e.1 = if e.2 then 1 else -1 := by
  simp [tvec, tstep]

lemma tvec_apply_ne (e : Fin d × Bool) {i : Fin d} (h : i ≠ e.1) :
    (tvec e : Torus d n) i = 0 := by
  simp [tvec, tstep, h]

private lemma one_ne_neg_one' (hn : 1 ≤ n) : (1 : ZMod (2 * n + 2)) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (2 * n + 2)) = 0 := by
    push_cast
    linear_combination h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  omega

lemma tvec_injective (hn : 1 ≤ n) : Function.Injective (tvec : Fin d × Bool → Torus d n) := by
  intro a b h
  have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
  have h1 : a.1 = b.1 := by
    by_contra hne
    have h2 := congrFun h a.1
    rw [tvec_apply_self, tvec_apply_ne b hne] at h2
    cases hb : a.2 <;> simp [hb] at h2
  have h2 := congrFun h a.1
  rw [tvec_apply_self] at h2
  conv at h2 => rhs; rw [h1, tvec_apply_self]
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  subst h1
  have h3 := one_ne_neg_one' hn
  cases x <;> cases y <;> simp at h2 ⊢
  · exact h3 h2.symm
  · exact h3 h2

/-- On a torus of side at least `4` a step determines its direction. -/
lemma tstep_injective (hn : 1 ≤ n) (x : Torus d n) : Function.Injective (tstep x) := by
  intro a b h
  rw [tstep_eq_add, tstep_eq_add] at h
  exact tvec_injective hn (add_left_cancel h)

end ArwHighDim.Seeded.Lower.LowerCut
