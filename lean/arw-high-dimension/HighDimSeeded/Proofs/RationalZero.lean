/-
`M_h` and `ν` at `τ = 0`: `det (1 - z M) = 1 - z p m`, `ν adj (1 - z M) = ν` and the mean number
of jumps of the root is `m = u + r`.

The first two follow from `StateRankStmt`. The third is read from `explore`: the exploration does
not touch the root, every pattern which it produces is a state, and at `τ = 0` the weights of the
draws have total mass one.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold Matrix

namespace ArwHighDim.Seeded

/-! ### Matrices with `M ^ h` of rank one -/

private lemma RationalZero_det_nil {S : Type*} [Fintype S] [DecidableEq S] (N : Matrix S S ℝ)
    (hN : IsNilpotent N) (z : ℝ) : (1 - z • N).det = 1 := by
  obtain ⟨a, -, ha⟩ := Polynomial.isUnit_iff.1 (isUnit_charpolyRev_of_isNilpotent hN)
  have h1 : a = 1 := by
    have := eval_charpolyRev (M := N)
    rwa [← ha, Polynomial.eval_C] at this
  have h2 : Polynomial.eval z N.charpolyRev = (1 - z • N).det := by
    rw [charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij, one_apply] <;> ring
  rw [← h2, ← ha, Polynomial.eval_C, h1]

private lemma RationalZero_matrix {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (w ν : S → ℝ) (h : ℕ) (hh : 1 ≤ h) (m : ℝ) (hpow : M ^ h = vecMulVec w ν)
    (hw : M *ᵥ w = m • w) (hν : ν ⬝ᵥ w = m ^ h) (hw0 : w ≠ 0) (z : ℝ) :
    (1 - z • M).det = 1 - z * m ∧ ν ᵥ* (1 - z • M).adjugate = ν := by
  -- `ν` is a left eigenvector
  have hleft : ν ᵥ* M = m • ν := by
    have e1 : M ^ (h + 1) = vecMulVec w (m • ν) := by
      rw [pow_succ', hpow, mul_vecMulVec, hw, smul_vecMulVec, vecMulVec_smul]
    have e2 : M ^ (h + 1) = vecMulVec w (ν ᵥ* M) := by
      rw [pow_succ, hpow, vecMulVec_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    funext j
    have := congr_fun (congr_fun (e2.symm.trans e1) i) j
    simp only [vecMulVec_apply] at this
    exact mul_left_cancel₀ hi this
  -- `M` minus its rank one part is nilpotent
  set c : ℝ := m / m ^ h with hc
  have hcm : c * m ^ h = m := by
    rcases eq_or_ne m 0 with h0 | h0
    · simp [hc, h0]
    · rw [hc, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
  set P : Matrix S S ℝ := vecMulVec w ν with hP
  set N : Matrix S S ℝ := M - c • P with hN
  have hNw : N *ᵥ w = 0 := by
    rw [hN, sub_mulVec, smul_mulVec, hP, vecMulVec_mulVec, hw, hν, op_smul_eq_smul, smul_smul,
      hcm, sub_self]
  have hNP : N * P = 0 := by
    rw [hP, mul_vecMulVec, hNw, zero_vecMulVec]
  have hnil : IsNilpotent N := by
    rcases eq_or_ne m 0 with h0 | h0
    · have hc0 : c = 0 := by simp [hc, h0]
      have hNM : N = M := by rw [hN, hc0, zero_smul, sub_zero]
      refine ⟨h + h, ?_⟩
      rw [hNM, pow_add, hpow, vecMulVec_mul_vecMulVec, hν, h0,
        zero_pow (by omega : h ≠ 0), zero_smul]
      ext i j
      simp [vecMulVec_apply]
    · have hcpow : ∀ n : ℕ, c * m ^ (n + 1) = m ^ (n + 1) * c := fun n => mul_comm _ _
      have hind : ∀ n : ℕ, N ^ (n + 1) = M ^ (n + 1) - (c * m ^ n) • P := by
        intro n
        induction n with
        | zero => simp [hN]
        | succ n ih =>
          have hMP : M ^ (n + 1) * P = m ^ (n + 1) • P := by
            have : ∀ k : ℕ, M ^ k *ᵥ w = m ^ k • w := by
              intro k
              induction k with
              | zero => simp
              | succ k ik =>
                rw [pow_succ, ← mulVec_mulVec, hw, mulVec_smul, ik, smul_smul, pow_succ,
                  mul_comm]
            rw [hP, mul_vecMulVec, this, smul_vecMulVec]
          have hPM : P * M = m • P := by
            rw [hP, vecMulVec_mul, hleft, vecMulVec_smul]
          have hPP : P * P = m ^ h • P := by
            rw [hP, vecMulVec_mul_vecMulVec, hν, vecMulVec_smul]
          have key : M ^ (n + 1) * N = M ^ (n + 1 + 1) - (c * m ^ (n + 1)) • P := by
            rw [hN, mul_sub, ← pow_succ, mul_smul_comm, hMP, smul_smul]
          have key2 : P * N = 0 := by
            rw [hN, mul_sub, mul_smul_comm, hPM, hPP, smul_smul, hcm, sub_self]
          rw [pow_succ, ih, sub_mul, smul_mul_assoc, key2, smul_zero, sub_zero, key]
      refine ⟨h, ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
      have h1 : c * m ^ n = 1 := by
        have : c * m ^ n * m = 1 * m := by rw [mul_assoc, ← pow_succ, hcm, one_mul]
        exact mul_right_cancel₀ h0 this
      rw [hind, hpow, h1, one_smul, sub_self]
  have hdet : ∀ y : ℝ, (1 - y • M).det = 1 - y * m := by
    intro y
    have hsplit : 1 - y • M = (1 - y • N) * (1 - (y * c) • P) := by
      have h0 : (y • N) * ((y * c) • P) = 0 := by
        rw [smul_mul_assoc, mul_smul_comm, hNP, smul_zero, smul_zero]
      rw [sub_mul, one_mul, mul_sub, mul_one, h0, sub_zero, hN, smul_sub, smul_smul]
      abel
    have hrank : (1 - (y * c) • P).det = 1 - y * m := by
      have e : 1 - (y * c) • P
          = 1 + replicateCol Unit (-(y * c) • w) * replicateRow Unit ν := by
        rw [← vecMulVec_eq, smul_vecMulVec, neg_smul, ← sub_eq_add_neg, hP]
      rw [e, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hν, smul_eq_mul]
      linear_combination -y * hcm
    rw [hsplit, det_mul, RationalZero_det_nil N hnil, one_mul, hrank]
  refine ⟨hdet z, ?_⟩
  -- off the zero of the determinant, then everywhere by continuity
  have hoff : ∀ y : ℝ, 1 - y * m ≠ 0 → ν ᵥ* (1 - y • M).adjugate = ν := by
    intro y hy
    have h1 : ν ᵥ* (1 - y • M) = (1 - y * m) • ν := by
      rw [vecMul_sub, vecMul_one, vecMul_smul, hleft, smul_smul, sub_smul, one_smul]
    have h2 := congrArg (fun v => v ᵥ* (1 - y • M).adjugate) h1
    simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, smul_vecMul, hdet] at h2
    funext i
    have := congr_fun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_left_cancel₀ hy this).symm
  have hcont : Continuous fun y : ℝ => ν ᵥ* (1 - y • M).adjugate := by
    have hA : Continuous fun y : ℝ => (1 - y • M).adjugate :=
      Continuous.matrix_adjugate (by fun_prop)
    exact Continuous.matrix_vecMul continuous_const hA
  have hdense : Dense ({m⁻¹}ᶜ : Set ℝ) := dense_compl_singleton _
  have heq : (fun y : ℝ => ν ᵥ* (1 - y • M).adjugate) = fun _ => ν := by
    refine Continuous.ext_on hdense hcont continuous_const fun y hy => hoff y fun h0 => hy ?_
    have : y * m = 1 := by linarith
    exact eq_inv_of_mul_eq_one_left this
  exact congr_fun heq z

/-! ### The exploration -/

private lemma RationalZero_explore_sum {h : ℕ} {ι : Type*} (lam : ℝ) (s : Finset ι) (a : ι → ℝ)
    (Φ : ι → Forest h → MvPolynomial (Fin 3) ℝ) (ks : List ℕ) (F : Forest h) :
    explore lam (fun F => ∑ i ∈ s, MvPolynomial.C (a i) * Φ i F) ks F
      = ∑ i ∈ s, MvPolynomial.C (a i) * explore lam (Φ i) ks F := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih =>
    simp only [explore]
    split
    · simp only [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    · exact ih F

/-- What holds when the vertices below `k` have been processed. -/
private def RationalZero_Inv {h : ℕ} (k : ℕ) (F : Forest h) : Prop :=
  (∀ j, k ≤ j → F j = none) ∧
  (∀ j < k, (F j).isSome = true ↔ j = 0 ∨ pending F j = true) ∧
  ∀ j a, j ≠ 0 → F j = some a → a.1.1.val < j

private lemma RationalZero_parent_lt {j : ℕ} (hj : j ≠ 0) : parent j < j := by
  unfold parent; omega

private lemma RationalZero_draw (lam : ℝ) (h l : ℕ) (hl : l < 2 ^ (h + 1)) (r p : ℝ) :
    ∑ c : Draw h, ev (drawWeight lam l c) r p 0 = 1 := by
  have hstep : ∑ e : Step h, ev (stepWeight l e) r p 0 = 1 := by
    have : ∀ e : Step h, ev (stepWeight l e) r p 0
        = if e = (⟨l, hl⟩, true) then 1 else 0 := by
      intro e
      obtain ⟨i, b⟩ := e
      unfold stepWeight
      simp only [Prod.mk.injEq, Fin.ext_iff]
      split
      · rename_i h1
        rw [ite_eq_right (fun h2 => by omega)]
        simp [ev]
      split
      · simp [ev]
      · simp [ev]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hbit : ∀ x : MvPolynomial (Fin 3) ℝ,
      ∑ b : Bool, ev (bitWeight x b) r p 0 = 1 := by
    intro x
    simp [bitWeight, ev]
  have hsplit : ∀ c : Draw h, ev (drawWeight lam l c) r p 0
      = ev (stepWeight l c.1) r p 0 * (ev (bitWeight (MvPolynomial.C (sOf lam)) c.2.1) r p 0 *
        (ev (bitWeight (MvPolynomial.X 0) c.2.2.1) r p 0 *
          (ev (bitWeight (MvPolynomial.X 1) c.2.2.2.1) r p 0 *
            ev (bitWeight (MvPolynomial.X 1) c.2.2.2.2) r p 0))) := by
    intro c
    simp only [drawWeight, ev, map_mul, mul_assoc]
  simp only [hsplit, Fintype.sum_prod_type, ← Finset.mul_sum, hbit, mul_one]
  rw [← Fintype.sum_prod_type' (f := fun a b => ev (stepWeight l (a, b)) r p 0)]
  exact hstep

private lemma RationalZero_axes {h : ℕ} {k : ℕ} (F : Forest h) (hk : k ≠ 0)
    (hF : RationalZero_Inv k F) : axesBefore F k < k := by
  unfold axesBefore
  refine (Finset.sup_lt_iff (show ⊥ < k by simpa [Nat.bot_eq_zero] using Nat.pos_of_ne_zero hk)).2
    fun j hj => ?_
  have hjk := Finset.mem_range.1 hj
  split
  · omega
  · rename_i h0
    cases e : F j with
    | none => simpa using Nat.pos_of_ne_zero hk
    | some a =>
      have := hF.2.2 j a h0 e
      simp only [Option.elim_some, Node.step]
      omega

private lemma RationalZero_value (lam : ℝ) (h : ℕ) (r p : ℝ)
    (Ψ : Forest h → MvPolynomial (Fin 3) ℝ) (x : ℝ) (F₀ : Forest h) (N : ℕ)
    (hN : N ≤ 2 ^ (h + 1))
    (hΨ : ∀ F : Forest h, RationalZero_Inv N F → F 0 = F₀ 0 → ev (Ψ F) r p 0 = x)
    (n k : ℕ) (hkn : k + n = N) (hk : k ≠ 0) (F : Forest h) (hF : RationalZero_Inv k F)
    (h0 : F 0 = F₀ 0) : ev (explore lam Ψ (List.range' k n) F) r p 0 = x := by
  induction n generalizing k F with
  | zero =>
    rw [List.range'_zero, explore]
    exact hΨ F (by rwa [← hkn]) h0
  | succ n ih =>
    have hpar : parent k < k := RationalZero_parent_lt hk
    rw [List.range'_succ, explore]
    split
    · rename_i hp
      have hax := RationalZero_axes F hk hF
      have hl : axesBefore F k < 2 ^ (h + 1) := by omega
      have hterm : ∀ c : Draw h,
          MvPolynomial.eval ![r, p, 0] (drawWeight lam (axesBefore F k) c *
              explore lam Ψ (List.range' (k + 1) n) (addNode F k c))
            = ev (drawWeight lam (axesBefore F k) c) r p 0 * x := by
        intro c
        rw [map_mul]
        change ev (drawWeight lam (axesBefore F k) c) r p 0
            * ev (explore lam Ψ (List.range' (k + 1) n) (addNode F k c)) r p 0 = _
        by_cases hc : c.1.1.val ≤ axesBefore F k
        swap
        · have : ev (drawWeight lam (axesBefore F k) c) r p 0 = 0 := by
            have : stepWeight (h := h) (axesBefore F k) c.1 = 0 := by
              unfold stepWeight
              rw [ite_eq_right (by omega), ite_eq_right (fun h2 => by omega)]
            simp [drawWeight, this, ev]
          rw [this, zero_mul, zero_mul]
        congr 1
        have hne : ∀ j, j ≠ k → addNode F k c j = F j := fun j hj => by
          unfold addNode
          exact Function.update_of_ne hj _ _
        have hpend : ∀ j, j ≤ k → j ≠ 0 → pending (addNode F k c) j = pending F j := by
          intro j hj hj0
          unfold pending
          rw [hne (parent j) (by have := RationalZero_parent_lt hj0; omega)]
        have hself : ∃ a, addNode F k c k = some a ∧ a.1 = c.1 := by
          unfold addNode
          simp only [Function.update_self]
          exact ⟨_, rfl, rfl⟩
        obtain ⟨a, ha, ha1⟩ := hself
        refine ih (k + 1) (by omega) (by omega) _ ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩ ?_
        · rw [hne j (by omega)]
          exact hF.1 j (by omega)
        · rcases eq_or_ne j k with rfl | hjk
          · rw [ha, hpend j le_rfl hk]
            simp [hp]
          · rw [hne j hjk]
            rcases eq_or_ne j 0 with rfl | hj0
            · simpa using hF.2.1 0 (by omega)
            · rw [hpend j (by omega) hj0]
              exact hF.2.1 j (by omega)
        · intro j b hj0 hb
          rcases eq_or_ne j k with rfl | hjk
          · rw [ha, Option.some.injEq] at hb
            subst hb
            rw [ha1]
            omega
          · rw [hne j hjk] at hb
            exact hF.2.2 j b hj0 hb
        · rw [hne 0 (Ne.symm hk)]
          exact h0
      unfold ev
      rw [map_sum]
      rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_mul,
        RationalZero_draw lam h _ hl, one_mul]
    · rename_i hp
      refine ih (k + 1) (by omega) (by omega) F ⟨fun j hj => hF.1 j (by omega), fun j hj => ?_,
        hF.2.2⟩ h0
      rcases eq_or_ne j k with rfl | hjk
      · rw [hF.1 j le_rfl]
        simp [hk, hp]
      · exact hF.2.1 j (by omega)

/-! ### The number of jumps of the root -/

private lemma RationalZero_state {h : ℕ} (F : Forest h)
    (hF : RationalZero_Inv (2 ^ h - 1) F) : IsState (canon F id) := by
  have hsome : ∀ j : Fin (2 ^ h - 1), (canon F id j).isSome = (F j.val).isSome := fun j => by
    simp [canon]
  have hkid : ∀ (j : Fin (2 ^ h - 1)) (c : ℕ),
      (canon F id j).elim false (fun n => n.kid c)
        = (F j.val).elim false (fun n => n.kid c) := by
    intro j c
    unfold canon
    simp only [id_eq]
    cases F j.val with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.elim_some]
      split <;> rfl
  refine ⟨fun k => ?_, fun k n hn => ?_⟩
  · rw [hsome]
    split
    · rename_i h0
      exact (hF.2.1 k.val k.isLt).2 (Or.inl h0)
    · rename_i h0
      rw [hkid]
      have := hF.2.1 k.val k.isLt
      unfold pending at this
      rw [Bool.eq_iff_iff, this]
      simp [h0]
  · have h2 : 0 < 2 ^ h := Nat.two_pow_pos h
    unfold canon at hn
    simp only [Option.mem_def, Option.map_eq_some_iff, id_eq] at hn
    obtain ⟨a, -, rfl⟩ := hn
    split
    · exact h2
    · rename_i h0
      simp only [Node.step, Fin.val_ofNat]
      refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
      refine lt_of_le_of_lt (Finset.card_biUnion_le_card_mul _ _ 1 fun i _ => ?_) ?_
      · cases F i <;> simp
      rw [mul_one]
      refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
      rw [Finset.card_range]
      have hk := k.isLt
      split
      · rename_i hs
        have := Finset.mem_of_mem_filter _ (Finset.min'_mem _ hs)
        rw [Finset.mem_range] at this
        omega
      · omega

private lemma RationalZero_emit (lam : ℝ) (h : ℕ) (hh : 1 ≤ h) (r p : ℝ) :
    initAt lam h false r p 0 ⬝ᵥ stateEmit = uOf lam + r := by
  have h2 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have h4 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
  set W : Bool × Bool × Bool × Bool → MvPolynomial (Fin 3) ℝ := fun c =>
    bitWeight (MvPolynomial.C (sOf lam)) c.1 * bitWeight (MvPolynomial.X 0) c.2.1 *
      bitWeight (MvPolynomial.X 1) c.2.2.1 * bitWeight (MvPolynomial.X 1) c.2.2.2 with hW
  set F₀ : Bool × Bool × Bool × Bool → Forest h := fun c k =>
    if k = 0 then some (rootNode false c.1 c.2.1 c.2.2.1 c.2.2.2) else none with hF₀
  set Φ : State h → Forest h → MvPolynomial (Fin 3) ℝ := fun t F =>
    if canon F id = t.1 then 1 else 0 with hΦ
  set ks : List ℕ := List.range' 1 (2 ^ h - 2) with hks
  set Ψ : Forest h → MvPolynomial (Fin 3) ℝ := fun F =>
    ∑ t : State h, MvPolynomial.C (stateEmit t) * Φ t F with hΨ
  have hval : ∀ c, ev (explore lam Ψ ks (F₀ c)) r p 0
      = 1 + (c.2.1.toNat : ℝ) - c.1.toNat := by
    intro c
    refine RationalZero_value lam h r p Ψ _ (F₀ c) (2 ^ h - 1) (by omega) (fun F hF h0 => ?_)
      (2 ^ h - 2) 1 (by omega) one_ne_zero (F₀ c) ⟨fun j hj => ?_, fun j hj => ?_,
        fun j a hj ha => ?_⟩ rfl
    · have hs := RationalZero_state F hF
      have hΨF : Ψ F = MvPolynomial.C (stateEmit (⟨canon F id, hs⟩ : State h)) := by
        rw [hΨ]
        simp only
        rw [Finset.sum_eq_single (⟨canon F id, hs⟩ : State h)]
        · simp [hΦ]
        · intro t _ ht
          have : canon F id ≠ t.1 := fun e => ht (Subtype.ext e.symm)
          simp [hΦ, this]
        · simp
      have hroot : F 0 = some (rootNode false c.1 c.2.1 c.2.2.1 c.2.2.2) := by
        rw [h0]
        simp [hF₀]
      have hr : stateRoot (⟨canon F id, hs⟩ : State h)
          = some (((0, true), (rootNode (h := h) false c.1 c.2.1 c.2.2.1 c.2.2.2).2)) := by
        unfold stateRoot ofState
        rw [dite_eq_left (show 0 < 2 ^ h - 1 by omega)]
        simp [canon, hroot]
      rw [hΨF]
      unfold ev
      rw [MvPolynomial.eval_C]
      unfold stateEmit
      rw [hr]
      simp [rootNode, Node.old, Node.fresh]
    · have : j ≠ 0 := by omega
      simp [hF₀, this]
    · have : j = 0 := by omega
      simp [hF₀, this]
    · simp [hF₀, hj] at ha
  have hsum : initAt lam h false r p 0 ⬝ᵥ stateEmit
      = ∑ c : Bool × Bool × Bool × Bool, ev (W c) r p 0 * ev (explore lam Ψ ks (F₀ c)) r p 0 := by
    have e : ∀ t : State h, stateInit lam h false t
        = ∑ c : Bool × Bool × Bool × Bool, W c * explore lam (Φ t) ks (F₀ c) := fun t => rfl
    have e2 : ∀ c, explore lam Ψ ks (F₀ c)
        = ∑ t : State h, MvPolynomial.C (stateEmit t) * explore lam (Φ t) ks (F₀ c) := fun c =>
      RationalZero_explore_sum lam Finset.univ stateEmit Φ ks (F₀ c)
    unfold dotProduct initAt ev
    simp only [e, e2, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  rw [hsum]
  simp only [hval]
  simp only [hW, ev, map_mul, Fintype.sum_prod_type, Fintype.sum_bool, bitWeight]
  simp [uOf]
  ring

theorem RationalZeroStmt_holds : RationalZeroStmt := by
  intro rank lam hlam h hh r p z
  have R := rank lam hlam h hh
  have hw0 : (stateWidth : State h → ℝ) ≠ 0 := by
    intro h0
    have e := (R 0 1).2.2.1
    rw [h0, dotProduct_zero, one_mul, add_zero] at e
    have : 0 < uOf lam := by
      unfold uOf sOf
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    exact (pow_pos this h).ne e
  obtain ⟨h1, h2, h3, -, -⟩ := R r p
  obtain ⟨a, b⟩ := RationalZero_matrix (matAt lam h r p 0) stateWidth
    (initAt lam h false r p 0) h hh (p * (uOf lam + r)) h1 h2 h3 hw0 z
  exact ⟨a, b, RationalZero_emit lam h hh r p⟩

end ArwHighDim.Seeded
