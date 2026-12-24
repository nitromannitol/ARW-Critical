/-
The means with held sites, and fresh bits (line 213): the row. Fresh bits under the mean over the
initial pattern, at one held site and then on a set of held sites, and zero where `j` is missed.
-/
import LongRange.Release.HeldMeanFresh

open ArwMonotonicity ArwLongrange.StepOne Function

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {S : Finset V}

/-! ### One bit of the pattern -/

/-- The bit of the pattern at `i` can be drawn again. -/
private lemma held_pat_again (r : ℝ) (i : V) (F : (V → Bool) → ℝ) :
    ∑ a : V → Bool, patWeight r a * F a =
      ∑ a : V → Bool, patWeight r a *
        (r * F (update a i true) + (1 - r) * F (update a i false)) := by
  set w : Bool → ℝ := fun b => if b then r else 1 - r with hw
  let e : (V → Bool) × Bool → (V → Bool) × Bool := fun x => (update x.1 i x.2, x.1 i)
  have he : Involutive e := fun x => by simp [e]
  have hprod : ∀ (a : V → Bool) (b : Bool),
      patWeight r a * w b = patWeight r (update a i b) * w (a i) := by
    intro a b
    have h : ∀ c : V → Bool, patWeight r c = w (c i) * ∏ x ∈ Finset.univ.erase i, w (c x) :=
      fun c => (Finset.mul_prod_erase Finset.univ (fun x => w (c x)) (Finset.mem_univ i)).symm
    have h' : ∏ x ∈ Finset.univ.erase i, w (update a i b x) =
        ∏ x ∈ Finset.univ.erase i, w (a x) :=
      Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [h a, h (update a i b), h', update_self]
    ring
  calc ∑ a : V → Bool, patWeight r a * F a
      = ∑ x : (V → Bool) × Bool, patWeight r x.1 * w x.2 * F x.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Fintype.sum_bool, hw, ite_true, Bool.false_eq_true, ite_false]
        ring
    _ = ∑ x : (V → Bool) × Bool, patWeight r x.1 * w x.2 * F (update x.1 i x.2) := by
        refine (Fintype.sum_bijective e he.bijective _ _ fun x => ?_).symm
        rw [hprod x.1 x.2]
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Fintype.sum_bool, hw, ite_true, Bool.false_eq_true, ite_false]
        ring

/-! ### The mean over the initial pattern -/

/-- A fresh sleeper bit at one held site does not change the mean. -/
private lemma held_mean_site (hN : Admissible N) {i : V} (hi : i ∈ S) (r : ℝ) (β : V → ℕ)
    (f : Conf V → ℝ) :
    pmean N r β (two S) Finset.univ f =
      pmean N r β (two S) Finset.univ (heldRefresh1 r i f) := by
  obtain ⟨h1, h2⟩ := held_fresh_site hN hi r f _ rfl
  set F : (V → Bool) → ℝ := fun a => stabAt N (two S) Finset.univ f (initConf β a) -
    stabAt N (two S) Finset.univ (heldRefresh1 r i f) (initConf β a) with hF
  have h0 : ∑ a : V → Bool, patWeight r a * F a = 0 := by
    rw [held_pat_again r i F]
    refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
    have hoff : ∀ (b : Bool) (x : V), x ≠ i → initConf β (update a i b) x = initConf β a x :=
      fun b x hx => by simp only [initConf, update_of_ne hx]
    by_cases hb : β i = 0
    · have hset : ∀ b : Bool, initConf β (update a i b) =
          update (initConf β a) i (if b then none else some 0) := by
        intro b
        funext x
        by_cases hx : x = i
        · subst hx
          simp [initConf, hb]
        · rw [update_of_ne hx, hoff b x hx]
      have hη : actives (initConf β a i) = 0 := by
        cases h : a i <;> simp [initConf, hb, h, actives]
      have := h2 (initConf β a) hη
      simpa only [hF, hset, ite_true, Bool.false_eq_true, ite_false] using this
    · have hz : ∀ b : Bool, F (update a i b) = 0 := by
        intro b
        refine h1 _ ?_
        have : initConf β (update a i b) i = some (β i + if b then 1 else 0) := by
          simp [initConf, hb]
        rw [this]
        change 0 < β i + if b then 1 else 0
        omega
      rw [hz, hz, mul_zero, mul_zero, add_zero]
  unfold pmean
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa only [hF, mul_sub] using h0

/-- Fresh bits on one more site. -/
private lemma held_refresh_insert (r : ℝ) {T : Finset V} {i : V} (hi : i ∉ T) (f : Conf V → ℝ) :
    refreshSet r (insert i T) f = heldRefresh1 r i (refreshSet r T f) := by
  funext ζ
  set base : (V → Bool) → Conf V := fun z x =>
    if x ∈ T ∧ actives (ζ x) = 0 then (if z x then none else some 0) else ζ x with hbase
  unfold heldRefresh1
  by_cases h0 : actives (ζ i) = 0
  · have hL : refreshSet r (insert i T) f ζ =
        ∑ z : V → Bool, patWeight r z * f (update (base z) i (if z i then none else some 0)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 2
      funext x
      by_cases hx : x = i
      · subst hx
        simp [h0]
      · simp only [update_of_ne hx, hbase, Finset.mem_insert, hx, false_or]
    have hR : ∀ v : Option ℕ, refreshSet r T f (update ζ i v) =
        ∑ z : V → Bool, patWeight r z * f (update (base z) i v) := by
      intro v
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 2
      funext x
      by_cases hx : x = i
      · subst hx
        simp [hi]
      · simp only [update_of_ne hx, hbase]
    have hb : ∀ (z : V → Bool) (b : Bool), base (update z i b) = base z := by
      intro z b
      funext x
      by_cases hx : x = i
      · subst hx
        simp [hbase, hi]
      · simp only [hbase, update_of_ne hx]
    rw [ite_eq_left h0, hL, hR, hR, held_pat_again r i, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hb, update_self, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [ite_eq_right h0]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    funext x
    by_cases hx : x = i
    · subst hx
      simp [h0]
    · simp only [Finset.mem_insert, hx, false_or]

private lemma held_mean_set (hN : Admissible N) (r : ℝ) (β : V → ℕ) {T : Finset V} (hT : T ⊆ S) :
    ∀ f : Conf V → ℝ, pmean N r β (two S) Finset.univ f =
      pmean N r β (two S) Finset.univ (refreshSet r T f) := by
  induction T using Finset.induction_on with
  | empty =>
    intro f
    have : refreshSet r ∅ f = f := by
      funext ζ
      simp only [refreshSet, Finset.notMem_empty, false_and, ite_false]
      rw [← Finset.sum_mul, sum_patWeight, one_mul]
    rw [this]
  | insert i T hi ih =>
    intro f
    rw [held_refresh_insert r hi, ih (fun x hx => hT (Finset.mem_insert_of_mem hx)) f]
    exact held_mean_site hN (hT (Finset.mem_insert_self i T)) r β _

/-- Missing a site of `C` which is not in the held set gives zero. -/
private lemma held_mean_missed (hN : Admissible N) (r : ℝ) (β : V → ℕ) {F C : Finset V} {j : V}
    (hF : F ⊆ S) (hjC : j ∈ C) (hjS : j ∉ S) :
    pmean N r β (two (insert j S)) Finset.univ
      (fun ζ => if actives (ζ j) = 0 then obs r F C ζ else 0) = 0 := by
  set f : Conf V → ℝ := fun ζ => if actives (ζ j) = 0 then obs r F C ζ else 0 with hf
  have hjF : j ∉ F := fun h => hjS (hF h)
  have hobs : ∀ (ζ : Conf V) (v : Option ℕ), obs r F C (update ζ j v) =
      (∏ i ∈ F, if actives (ζ i) = 1 then (1 : ℝ) else 0) *
        (((if v = none then 1 else 0) - r) *
          ∏ x ∈ C.erase j, ((if ζ x = none then (1 : ℝ) else 0) - r)) := by
    intro ζ v
    unfold obs
    rw [← Finset.mul_prod_erase C _ hjC, update_self]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by
        rw [update_of_ne (ne_of_mem_of_not_mem hi hjF)]
    · congr 1
      exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  have h0 : heldRefresh1 r j f = fun _ => 0 := by
    funext ζ
    unfold heldRefresh1
    by_cases h : actives (ζ j) = 0
    · have h1 : ∀ v : Option ℕ, actives v = 0 → f (update ζ j v) = obs r F C (update ζ j v) := by
        intro v hv
        simp only [hf, update_self, hv, ite_true]
      rw [ite_eq_left h, h1 none rfl, h1 (some 0) rfl, hobs, hobs]
      simp only [ite_true, reduceCtorEq, ite_false]
      ring
    · rw [ite_eq_right h]
      exact ite_eq_right h
  rw [held_mean_site hN (Finset.mem_insert_self j S) r β f, h0]
  unfold pmean
  exact Finset.sum_eq_zero fun a _ => by
    rw [stabAt_zero StabSpecAt_holds StabUniqueAt_holds hN (two_pos _), mul_zero]

/-- The means with held sites, and fresh bits (line 213). -/
theorem HeldMeanPiece_holds : HeldMeanPiece := by
  intro V _ _ N hN
  refine ⟨fun r S E C hES => heldZero_obsE hN r E C hES,
    fun r S E C _ hSC => heldSame_obsE hN r E C hSC,
    fun r β T T' f hT => held_mean_set hN r β hT f,
    fun r β S F C j hF hjC hjS => held_mean_missed hN r β hF hjC hjS⟩

end Release
end StageB
end ArwLongrange
