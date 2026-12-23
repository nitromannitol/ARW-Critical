/-
Symmetry in final rotors, the uniform bounds, the longitudinal bounds (`uni_longE` and `uni_longAl` of
U1.lean): along at most one period of a changed cycle the other index changes at most once, since
the two changes have exactly one common bond modulo `q`.
-/
import FinalRotors.U1
import FinalRotors.X8Count
import FinalRotors.G1a0
import FinalRotors.FlowStep
import FinalRotors.X4a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace UniLong

open X24e

/-! ### The bond of a step -/

/-- The axis of the bond of a step. -/
def axis (d : Fin 4) : Fin 2 := ![0, 1, 0, 1] d

/-- From a site to the lower end of the bond of its step. -/
def off (d : Fin 4) : Z2 := ![0, 0, -unitStep 0, -unitStep 1] d

/-- The orientation of a step on its bond. -/
def sgn (d : Fin 4) : ℝ := ![1, 1, -1, -1] d

lemma stepVal_eq (F : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal F x d = sgn d * F (axis d) (x + off d) := by
  fin_cases d <;> simp [stepVal, sgn, axis, off, sub_eq_add_neg]

lemma sgn_sq (d : Fin 4) : sgn d * sgn d = 1 := by
  fin_cases d <;> simp [sgn]

lemma sgn_ne (d : Fin 4) : sgn d ≠ 0 := by
  intro h
  have := sgn_sq d
  rw [h, mul_zero] at this
  exact zero_ne_one this

lemma axis_cases : ∀ a b : Fin 4, axis a = axis b → a = b ∨ a = b + 2 := by decide

lemma off_two : ∀ b : Fin 4, off b - off (b + 2) = step b := by decide

lemma step_opp : ∀ b : Fin 4, step (b + 2) = -step b := by decide

/-! ### Two steps of one period lie on different bonds -/

lemma refl_cong (q a : Z2) : Cong q a a := ⟨0, by rw [X24a.mulG_zero, add_zero]⟩

lemma mod_of_cong {q h : Z2} (c : TorusCycle q h) {m p : ℕ} (e : Cong q (c.x p) (c.x m)) :
    p % c.len = m % c.len :=
  (visit c m (p % c.len) (c.x m) (refl_cong _ _) (Nat.mod_lt _ c.pos)).1
    ((cong_trans_iff (cong_mod c p)).1 e)

lemma bond_inj {q h : Z2} (c : TorusCycle q h) (hlen : 2 < c.len) {m p : ℕ}
    (ha : axis (c.d m) = axis (c.d p)) (hb : Cong q (c.x m + off (c.d m)) (c.x p + off (c.d p))) :
    m % c.len = p % c.len := by
  rcases axis_cases _ _ ha with hd | hd
  · rw [hd] at hb
    exact mod_of_cong c ((cong_add _ _ _).1 hb)
  · exfalso
    rw [hd] at hb
    have h1 : Cong q (c.x m) (c.x (p + 1)) := by
      have := (cong_add (q := q) _ _ (-off (c.d p + 2))).2 hb
      rw [add_neg_cancel_right] at this
      rwa [c.next p, ← off_two, sub_eq_add_neg, ← add_assoc]
    have h2 : Cong q (c.x (m + 1)) (c.x p) := by
      have := (cong_add (q := q) _ _ (step (c.d m))).2 h1
      rw [← c.next m, hd, step_opp, c.next p, add_neg_cancel_right] at this
      exact this
    have e1 : m ≡ p + 1 [MOD c.len] := mod_of_cong c h1
    have e2 : m + 1 ≡ p [MOD c.len] := mod_of_cong c h2
    have e3 : p ≡ p + 2 [MOD c.len] := e2.symm.trans (e1.add_right 1)
    have h3 : c.len ∣ 2 := by
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right p 2)).1 e3
      rwa [Nat.add_sub_cancel_left] at this
    exact absurd (Nat.le_of_dvd two_pos h3) (not_le.2 hlen)

/-! ### The count -/

/-- A function whose increments are a change `D`, which has one common bond with the unit flow of a
cycle and there equals `σ` times it, moves by at most one along one period. -/
lemma along_period {q h : Z2} (hq : 5 ≤ ‖toC q‖) (hh : h ≠ 0) (c : TorusCycle q h)
    (D : Fin 2 → Z2 → ℝ) (hD : Periodic q D) (σ : ℝ) (hσ : |σ| = 1)
    (heq : ∀ i x, c.flow i x ≠ 0 → D i x ≠ 0 → D i x = σ * c.flow i x)
    (hcard : {e : Fin 2 × Z2 | e.2 ∈ fund q ∧ c.flow e.1 e.2 ≠ 0 ∧ D e.1 e.2 ≠ 0}.ncard = 1)
    (g : Z2 → ℝ) (hg : ∀ x d, g (x + step d) - g x = stepVal D x d)
    (n l : ℕ) (hl : l ≤ c.len) : |g (c.x (n + l)) - g (c.x n)| ≤ 2 := by
  classical
  have hq0 : q ≠ 0 := Uni.ne_zero_of hq
  have hrep := (torusBasics_holds q hq0).2.2.1
  have hlen := FlowStep.two_lt_len hq hh c
  have one : ∀ m, stepVal c.flow (c.x m) (c.d m) = 1 := flowOnStep_holds q h hq hh c
  have fl : ∀ m, c.flow (axis (c.d m)) (c.x m + off (c.d m)) ≠ 0 := by
    intro m h0
    have := one m
    rw [stepVal_eq, h0, mul_zero] at this
    exact zero_ne_one this
  set term : ℕ → ℝ := fun t => stepVal D (c.x (n + t)) (c.d (n + t)) with hterm
  have tel : g (c.x (n + l)) - g (c.x n) = ∑ t ∈ Finset.range l, term t := by
    have sr : ∑ t ∈ Finset.range l, (g (c.x (n + (t + 1))) - g (c.x (n + t)))
        = g (c.x (n + l)) - g (c.x n) := Finset.sum_range_sub (fun t => g (c.x (n + t))) l
    rw [← sr]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hterm]
    rw [← hg, ← c.next, Nat.add_assoc]
  set S := (Finset.range l).filter (fun t => term t ≠ 0) with hS
  have nz : ∀ t ∈ S, D (axis (c.d (n + t))) (c.x (n + t) + off (c.d (n + t))) ≠ 0 := by
    intro t ht h0
    refine (Finset.mem_filter.1 ht).2 ?_
    simp only [hterm]
    rw [stepVal_eq, h0, mul_zero]
  have val : ∀ t ∈ S, term t = σ := by
    intro t ht
    have e := heq _ _ (fl (n + t)) (nz t ht)
    have o := one (n + t)
    rw [stepVal_eq] at o
    simp only [hterm]
    rw [stepVal_eq, e, mul_left_comm, o, mul_one]
  have card : S.card ≤ 1 := by
    refine Finset.card_le_one.2 fun t ht s hs => ?_
    obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hcard
    have mem : ∀ u ∈ S, ∃ y, (axis (c.d (n + u)), y) = e ∧
        Cong q (c.x (n + u) + off (c.d (n + u))) y := by
      intro u hu
      obtain ⟨y, hy, z, hz⟩ := hrep (c.x (n + u) + off (c.d (n + u)))
      refine ⟨y, ?_, z, hz⟩
      have f := fl (n + u)
      have d := nz u hu
      rw [hz, (X4a.flow_periodic c) _ y z] at f
      rw [hz, hD _ y z] at d
      have : (axis (c.d (n + u)), y) ∈ ({e} : Set (Fin 2 × Z2)) := by
        rw [← he]
        exact ⟨hy, f, d⟩
      exact this
    obtain ⟨y, hy, cy⟩ := mem t ht
    obtain ⟨y', hy', cy'⟩ := mem s hs
    have p := Prod.mk.inj (hy.trans hy'.symm)
    rw [← p.2] at cy'
    have cc : Cong q (c.x (n + t) + off (c.d (n + t))) (c.x (n + s) + off (c.d (n + s))) := by
      obtain ⟨z, hz⟩ := cy
      obtain ⟨w, hw⟩ := cy'
      refine ⟨z - w, ?_⟩
      rw [hz, hw, add_assoc, ← X24a.mulG_add, add_sub_cancel]
    have m := bond_inj c hlen p.1 cc
    have m' : t % c.len = s % c.len := Nat.ModEq.add_left_cancel' n m
    have tl := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have sl := Finset.mem_range.1 (Finset.mem_filter.1 hs).1
    rwa [Nat.mod_eq_of_lt (tl.trans_le hl), Nat.mod_eq_of_lt (sl.trans_le hl)] at m'
  rw [tel, ← Finset.sum_filter_ne_zero, ← hS, Finset.sum_congr rfl val, Finset.sum_const,
    nsmul_eq_mul, abs_mul, hσ, mul_one, Nat.abs_cast]
  have : (S.card : ℝ) ≤ 1 := by exact_mod_cast card
  linarith

/-! ### The increments of a potential and of the linear parts -/

lemma pot_step (F : Fin 2 → Z2 → ℝ) (P : Z2 → ℝ) (h : ∀ i x, F i x = P (x + unitStep i) - P x)
    (x : Z2) (d : Fin 4) : P (x + step d) - P x = stepVal F x d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  fin_cases d
  · show P (x + step 0) - P x = F 0 x
    rw [h0, h]
  · show P (x + step 1) - P x = F 1 x
    rw [h1, h]
  · show P (x + step 2) - P x = -F 0 (x - unitStep 0)
    rw [h2, h, sub_add_cancel, ← sub_eq_add_neg, neg_sub]
  · show P (x + step 3) - P x = -F 1 (x - unitStep 1)
    rw [h3, h, sub_add_cancel, ← sub_eq_add_neg, neg_sub]

lemma lin_step (w : ℂ) (x : Z2) (d : Fin 4) :
    (w * (starRingEnd ℂ) (toC (x + step d))).re - (w * (starRingEnd ℂ) (toC x)).re
      = stepVal (constField w) x d := by
  have e : (w * (starRingEnd ℂ) (toC (step d))).re = stepVal (constField w) x d := by
    fin_cases d <;> simp [stepVal, constField, step, toC, Complex.mul_re]
  rw [← e, Circuit.toC_add, map_add, mul_add, Complex.add_re, add_sub_cancel_left]

lemma stepVal_sub3 (A B C : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => A i y - B i y - C i y) x d
      = stepVal A x d - stepVal B x d - stepVal C x d := by
  fin_cases d <;> simp [stepVal] <;> ring

lemma ustep_ne (j : Fin 2) : unitStep j ≠ 0 := by
  revert j; decide

lemma unit_self (j : Fin 2) : unitStep j j = 1 := by
  revert j; decide

lemma wind_ne (j : Fin 2) : mulG ![0, 1] (unitStep j) ≠ 0 :=
  X24a.mulG_ne_zero (by decide) (ustep_ne j)

lemma flipK_self (k : Z2) (j : Fin 2) : flipK k k j = k + unitStep j := by
  funext i
  unfold flipK
  by_cases h : i = j
  · rw [h, Function.update_self, Pi.add_apply, unit_self]
    ring
  · rw [Function.update_of_ne h]
    have : unitStep j i = 0 := by revert h; revert i j; decide
    rw [Pi.add_apply, this, add_zero]

lemma flipL_self (k : Z2) (j : Fin 2) : flipL k k j = k - unitStep j := by
  funext i
  unfold flipL
  by_cases h : i = j
  · rw [h, Function.update_self, Pi.sub_apply, unit_self]
    ring
  · rw [Function.update_of_ne h]
    have : unitStep j i = 0 := by revert h; revert i j; decide
    rw [Pi.sub_apply, this, sub_zero]

lemma flipL_up (l : Z2) (j : Fin 2) : flipL (l + unitStep j) l j = l + unitStep j := by
  funext i
  unfold flipL
  by_cases h : i = j
  · rw [h, Function.update_self, Pi.add_apply, unit_self]
    ring
  · rw [Function.update_of_ne h]
    have : unitStep j i = 0 := by revert h; revert i j; decide
    rw [Pi.add_apply, this, add_zero]

lemma flipK_up (l : Z2) (j : Fin 2) : flipK (l + unitStep j) l j = l := by
  funext i
  unfold flipK
  by_cases h : i = j
  · rw [h, Function.update_self, Pi.add_apply, unit_self]
    ring
  · rw [Function.update_of_ne h]
    have : unitStep j i = 0 := by revert h; revert i j; decide
    rw [Pi.add_apply, this, add_zero]

lemma compat_self (k : Z2) : Compatible k k := fun i => Or.inl (sub_self _)

lemma compat_up (l : Z2) (j : Fin 2) : Compatible (l + unitStep j) l := by
  intro i
  have : unitStep j i = 0 ∨ unitStep j i = 1 := by revert i j; decide
  rw [Pi.add_apply]
  omega

/-- The current change in coordinate `j` at the label `ℓ = k + (h,h)`. -/
lemma dE_self {q m : Z2} (T : TorusFields q m) (k : Z2) (j i : Fin 2) (x : Z2) :
    dE T 0 k k j i x = T.E0 (k + unitStep j) i x
      + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x - T.E0 k i x := by
  simp only [dE, TorusFields.E, flipK_self, Circuit.toC_add]
  have e : (0 - (toC k + toC (unitStep j))) / (starRingEnd ℂ) (toC q)
      = (0 - toC k) / (starRingEnd ℂ) (toC q)
        + -toC (unitStep j) / (starRingEnd ℂ) (toC q) := by ring
  rw [e]
  fin_cases i <;> simp [constField] <;> ring

/-- The gradient change in coordinate `j` at the label `ℓ = k + (h,h)`. -/
lemma dAl_self {q m : Z2} (T : TorusFields q m) (k : Z2) (j i : Fin 2) (x : Z2) :
    dAl T 0 k k j i x = T.al0 (k - unitStep j) i x - T.al0 k i x
      - constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x := by
  simp only [dAl, TorusFields.al, flipL_self]
  have e : (toC (k - unitStep j) + hhalf - 0) / (starRingEnd ℂ) (toC q)
      = (toC k + hhalf - 0) / (starRingEnd ℂ) (toC q)
        - toC (unitStep j) / (starRingEnd ℂ) (toC q) := by
    have s : toC (k - unitStep j) = toC k - toC (unitStep j) := by
      apply Complex.ext <;> simp [toC]
    rw [s]; ring
  rw [e]
  fin_cases i <;> simp [constField] <;> ring

end UniLong

open UniLong in
theorem uni_longE_holds : uni_longE := by
  intro q m hq T k j c hc P P' hP hP' n l hl
  have hE : dE T 0 k k j = c.flow := by
    funext i x
    rw [dE_self, hc i x]
  set w : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with hw
  have hA : dAl T 0 k k j
      = fun i x => T.al0 (k - unitStep j) i x - T.al0 k i x - constField w i x := by
    funext i x
    rw [dAl_self]
  have cc := CrossCount_holds torusBasics_holds q m T hq 0 k k (compat_self k) j j
  rw [hE, if_pos rfl] at cc
  refine along_period hq (neg_ne_zero.2 (ustep_ne j)) c (dAl T 0 k k j)
    (X8.dAl_per T 0 k k j) 1 abs_one (fun i x a b => by rw [one_mul, cc.1 i x a b]) cc.2
    (fun x => P' x - P x - linP q j x) (fun x d => ?_) n l hl
  have a := pot_step _ P' hP'.2.1 x d
  have b := pot_step _ P hP.2.1 x d
  have l' := lin_step w x d
  rw [hA, stepVal_sub3]
  simp only [linP, ← hw]
  linarith

open UniLong in
theorem uni_longAl_holds : uni_longAl := by
  intro q m hq T l0 j c hc H H' hH hH' n l hl
  set w : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with hw
  have s : toC (l0 + unitStep j) = toC l0 + toC (unitStep j) := Circuit.toC_add _ _
  have hA : dualRot (dAl T 0 (l0 + unitStep j) l0 j) = c.flow := by
    funext i x
    rw [← hc i x]
    refine congrArg (fun A => dualRot A i x) ?_
    funext a y
    simp only [dAl, TorusFields.al, flipL_up]
    have e : (toC (l0 + unitStep j) + hhalf - 0) / (starRingEnd ℂ) (toC q)
        = (toC l0 + hhalf - 0) / (starRingEnd ℂ) (toC q) + w := by
      rw [s, hw]; ring
    rw [e]
    fin_cases a <;> simp [constField] <;> ring
  set F : Fin 2 → Z2 → ℝ := dE T 0 (l0 + unitStep j) l0 j with hF
  have hFe : ∀ a y, F a y = T.E0 l0 a y - T.E0 (l0 + unitStep j) a y + constField w a y := by
    intro a y
    simp only [hF, dE, TorusFields.E, flipK_up]
    have e : (0 - toC l0) / (starRingEnd ℂ) (toC q)
        = (0 - toC (l0 + unitStep j)) / (starRingEnd ℂ) (toC q) + w := by
      rw [s, hw]; ring
    rw [e]
    fin_cases a <;> simp [constField] <;> ring
  set D : Fin 2 → Z2 → ℝ := fun i x => -dualRot F i x with hD
  have Fper : Periodic q F := X8.dE_per T 0 (l0 + unitStep j) l0 j
  have Dper : Periodic q D := by
    intro i x z
    have e : ∀ v, x + mulG q z + v = x + v + mulG q z := fun v => add_right_comm _ _ _
    simp only [hD, dualRot, e, Fper _ _ z]
  have cc := CrossCount_holds torusBasics_holds q m T hq 0 (l0 + unitStep j) l0
    (compat_up l0 j) j j
  rw [if_pos rfl, ← hF] at cc
  set G := dAl T 0 (l0 + unitStep j) l0 j with hG
  -- the common bonds of the two rotated changes are the common bonds of the changes
  let τ : Fin 2 × Z2 → Fin 2 × Z2 := fun e =>
    if e.1 = 0 then (1, e.2 + unitStep 0) else (0, e.2 + unitStep 1)
  have rot : ∀ i x, c.flow i x ≠ 0 → D i x ≠ 0 → D i x = -1 * c.flow i x := by
    intro i x a b
    rw [← hA] at a ⊢
    simp only [hD] at b ⊢
    have key : ∀ (a' : Fin 2) (y : Z2), G a' y ≠ 0 → F a' y ≠ 0 → F a' y = G a' y :=
      fun a' y u v => cc.1 a' y v u
    fin_cases i
    · simp only [dualRot] at a b ⊢
      simp at a b ⊢
      exact key _ _ a b
    · simp only [dualRot] at a b ⊢
      simp at a b ⊢
      exact key _ _ a b
  have count : {e : Fin 2 × Z2 | e.2 ∈ fund q ∧ c.flow e.1 e.2 ≠ 0 ∧ D e.1 e.2 ≠ 0}.ncard = 1 := by
    have hq0 : q ≠ 0 := Uni.ne_zero_of hq
    obtain ⟨-, -, hrep, -⟩ := torusBasics_holds q hq0
    obtain ⟨e0, he0⟩ := Set.ncard_eq_one.1 cc.2
    have m0 : e0 ∈ ({e0} : Set (Fin 2 × Z2)) := rfl
    rw [← he0] at m0
    obtain ⟨m1, m2, m3⟩ := m0
    -- the face whose rotated bond is that bond, up to a period
    obtain ⟨i0, v, hv⟩ : ∃ (i0 : Fin 2) (v : Z2), ∀ x, τ (i0, x) = (e0.1, x + v) := by
      rcases Fin.exists_fin_two.1 (⟨e0.1, rfl⟩ : ∃ a, a = e0.1) with h | h
      · exact ⟨1, unitStep 1, fun x => by simp [τ, ← h]⟩
      · exact ⟨0, unitStep 0, fun x => by simp [τ, ← h]⟩
    have nzτ : ∀ (i : Fin 2) (x : Z2), (c.flow i x ≠ 0 ∧ D i x ≠ 0) ↔
        (G (τ (i, x)).1 (τ (i, x)).2 ≠ 0 ∧ F (τ (i, x)).1 (τ (i, x)).2 ≠ 0) := by
      intro i x
      rw [← hA]
      fin_cases i <;> simp [hD, dualRot, τ]
    have inj : ∀ (i i' : Fin 2), (∀ x, (τ (i, x)).1 = e0.1) → (∀ x, (τ (i', x)).1 = e0.1) →
        i = i' := by
      intro i i' a b
      have ab := (a 0).trans (b 0).symm
      revert ab
      fin_cases i <;> fin_cases i' <;> simp [τ]
    obtain ⟨f, hf, z, hz⟩ := hrep (e0.2 - v)
    have Gper : Periodic q G := X8.dAl_per T 0 (l0 + unitStep j) l0 j
    have shift : f + v = e0.2 + mulG q (-z) := by
      rw [X24a.mulG_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_right_comm, ← hz,
        sub_add_cancel]
    refine Set.ncard_eq_one.2 ⟨(i0, f), Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · refine ⟨hf, (nzτ i0 f).2 ?_⟩
      simp only [hv]
      rw [shift, Gper _ _ (-z), Fper _ _ (-z)]
      exact ⟨m3, m2⟩
    · rintro ⟨i, x⟩ ⟨hx, a⟩
      have b := (nzτ i x).1 a
      -- the image of `x`, brought back to the fundamental domain
      obtain ⟨y, hy, z', hz'⟩ := hrep (τ (i, x)).2
      have mem : ((τ (i, x)).1, y) ∈ ({e0} : Set (Fin 2 × Z2)) := by
        rw [← he0]
        rw [hz', Gper _ y z', Fper _ y z'] at b
        exact ⟨hy, b.2, b.1⟩
      have p := Prod.ext_iff.1 (Set.mem_singleton_iff.1 mem)
      have first : ∀ x', (τ (i, x')).1 = e0.1 := by
        intro x'
        rw [← p.1]
        simp only [τ]
        split_ifs <;> rfl
      have ii : i = i0 := inj i i0 first fun x' => by rw [hv]
      subst ii
      simp only [hv] at hz'
      have p2 : y = e0.2 := p.2
      rw [p2] at hz'
      have e02 : e0.2 = f + mulG q z + v := by rw [← hz, sub_add_cancel]
      have xf : x = f + mulG q (z' + z) := by
        have : x = e0.2 + mulG q z' - v := by rw [← hz', add_sub_cancel_right]
        rw [this, e02, X24a.mulG_add]
        abel
      exact congrArg (Prod.mk i) (G1a0.fund_unique hq0 hx hf xf)
  refine along_period hq (wind_ne j) c D Dper (-1) (by simp) rot count
    (fun x => H' x - H x - linS q j x) (fun x d => ?_) n l hl
  have a := pot_step (dualRot (T.E0 (l0 + unitStep j))) H' (fun i f => (hH'.2.1 i f).symm) x d
  have b := pot_step (dualRot (T.E0 l0)) H (fun i f => (hH.2.1 i f).symm) x d
  have l' := lin_step (I * toC (unitStep j) / (starRingEnd ℂ) (toC q)) x d
  have De : D = fun i y => dualRot (T.E0 (l0 + unitStep j)) i y - dualRot (T.E0 l0) i y
      - constField (I * toC (unitStep j) / (starRingEnd ℂ) (toC q)) i y := by
    have iw : I * toC (unitStep j) / (starRingEnd ℂ) (toC q) = I * w := by rw [hw]; ring
    funext i y
    rw [iw]
    fin_cases i <;> simp [hD, dualRot, hFe, constField] <;> ring
  rw [De, stepVal_sub3]
  simp only [linS]
  linarith

end FinalRotors

#print axioms FinalRotors.uni_longE_holds
#print axioms FinalRotors.uni_longAl_holds
