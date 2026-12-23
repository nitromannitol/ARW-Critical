/-
Symmetry in final rotors: shortest paths for the costs `1/2 - B` on the torus, where
`B` is the current field plus the constant `σ / q̄`.

The potential is the least cost of a simple walk from `0` to the class of the vertex. Extending such a walk by
one step either gives a simple walk or closes a simple cycle of the torus, whose cost is nonnegative by
the cycle bound (`cycleBound`); so no decomposition of circulations into cycles is used.
-/
import FinalRotors.C
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex X24a

namespace G1b

/-! ### Edge values -/

private lemma stepVal_grad' (P : Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (gradF P) x d = P (x + step d) - P x := by
  have h2 : x + step 2 = x - unitStep 0 := by
    ext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
  have h3 : x + step 3 = x - unitStep 1 := by
    ext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
  have e0 : step 0 = unitStep 0 := by ext i; fin_cases i <;> simp [step, unitStep]
  have e1 : step 1 = unitStep 1 := by ext i; fin_cases i <;> simp [step, unitStep]
  fin_cases d
  · simp [stepVal, gradF, e0]
  · simp [stepVal, gradF, e1]
  · simp [stepVal, gradF, h2]
  · simp [stepVal, gradF, h3]

private lemma stepVal_periodic {q : Z2} {F : Fin 2 → Z2 → ℝ} (hF : Periodic q F) (x z : Z2) (d : Fin 4) :
    stepVal F (x + mulG q z) d = stepVal F x d := by
  have h : ∀ i j, F i (x + mulG q z - unitStep j) = F i (x - unitStep j) := by
    intro i j; rw [add_sub_right_comm]; exact hF _ _ _
  unfold stepVal
  rw [hF, hF, h, h]

private lemma stepVal_const (c : ℂ) (x : Z2) (d : Fin 4) :
    stepVal (constField c) x d = c.re * (step d 0 : ℝ) + c.im * (step d 1 : ℝ) := by
  fin_cases d <;> simp [stepVal, constField, step]

/-! ### The constant part of a cycle -/

private lemma half_mul_le (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) (n : ℤ) :
    s * (n : ℝ) ≤ (n : ℝ) * n / 2 := by
  have h1 : n ≤ n * n := Int.le_self_sq n |>.trans_eq (by ring)
  have h2 : -n ≤ n * n := Int.le_self_sq (-n) |>.trans_eq (by ring)
  have h1' : (n : ℝ) ≤ n * n := by exact_mod_cast h1
  have h2' : -(n : ℝ) ≤ n * n := by exact_mod_cast h2
  rcases hs with rfl | rfl <;> linarith

private lemma const_cycle {q k ℓ h : Z2} (hq : toC q ≠ 0) (hk : Compatible k ℓ) :
    ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)).re * (mulG q h 0 : ℝ)
      + ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)).im * (mulG q h 1 : ℝ)
      ≤ Complex.normSq (toC h) / 2 := by
  set σ : ℂ := toC ℓ + hhalf - toC k with hσ
  set c : ℂ := σ / (starRingEnd ℂ) (toC q) with hc
  have hre : (toC (mulG q h)).re = (mulG q h 0 : ℝ) := by simp [toC]
  have him : (toC (mulG q h)).im = (mulG q h 1 : ℝ) := by simp [toC]
  have hdot : c.re * (mulG q h 0 : ℝ) + c.im * (mulG q h 1 : ℝ)
      = (c * (starRingEnd ℂ) (toC (mulG q h))).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]; ring
  have hcq : c * (starRingEnd ℂ) (toC (mulG q h)) = σ * (starRingEnd ℂ) (toC h) := by
    have hq' : (starRingEnd ℂ) (toC q) ≠ 0 := by simpa using hq
    rw [toC_mulG, map_mul, hc, ← mul_assoc, div_mul_cancel₀ _ hq']
  have hσre : σ.re = 1 / 2 ∨ σ.re = -(1 / 2) := by
    have e : σ.re = ((ℓ 0 - k 0 : ℤ) : ℝ) + 1 / 2 := by
      simp [hσ, hhalf, toC]; ring
    rcases hk 0 with h0 | h0 <;> rw [e, h0] <;> norm_num
  have hσim : σ.im = 1 / 2 ∨ σ.im = -(1 / 2) := by
    have e : σ.im = ((ℓ 1 - k 1 : ℤ) : ℝ) + 1 / 2 := by
      simp [hσ, hhalf, toC]; ring
    rcases hk 1 with h1 | h1 <;> rw [e, h1] <;> norm_num
  have hr : (toC h).re = (h 0 : ℝ) := by simp [toC]
  have hi : (toC h).im = (h 1 : ℝ) := by simp [toC]
  rw [hdot, hcq, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, hr, hi]
  have a := half_mul_le _ hσre (h 0)
  have b := half_mul_le _ hσim (h 1)
  linarith

/-! ### Finitely many classes -/

private lemma reps {q : Z2} (hq : toC q ≠ 0) :
    ∃ R : Finset Z2, ∀ x, ∃ y ∈ R, ∃ z, x = y + mulG q z := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * ‖toC q‖)
  refine ⟨Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) M), fun x => ?_⟩
  set N : ℝ := Complex.normSq (toC q) with hN
  have hN0 : 0 < N := Complex.normSq_pos.2 hq
  set w : ℂ := toC x * (starRingEnd ℂ) (toC q) with hw
  set z : Z2 := ![⌊w.re / N⌋, ⌊w.im / N⌋] with hz
  refine ⟨x - mulG q z, ?_, z, by abel⟩
  set y : Z2 := x - mulG q z with hy
  have hxy : toC y = toC x - toC q * toC z := by
    have e : x = y + mulG q z := by rw [hy]; abel
    have e' : toC x = toC y + toC (mulG q z) := by
      rw [e]; apply Complex.ext <;> simp [toC]
    rw [e', toC_mulG]; ring
  have hyq : toC y * (starRingEnd ℂ) (toC q) = w - (N : ℂ) * toC z := by
    rw [hxy, hw, hN, ← Complex.mul_conj]; ring
  have hz0 : (toC z).re = (⌊w.re / N⌋ : ℝ) := by simp [toC, hz]
  have hz1 : (toC z).im = (⌊w.im / N⌋ : ℝ) := by simp [toC, hz]
  have frac : ∀ a : ℝ, 0 ≤ a - N * (⌊a / N⌋ : ℝ) ∧ a - N * (⌊a / N⌋ : ℝ) ≤ N := by
    intro a
    have h1 := Int.floor_le (a / N)
    have h2 := Int.lt_floor_add_one (a / N)
    rw [le_div_iff₀ hN0] at h1
    rw [div_lt_iff₀ hN0] at h2
    constructor <;> nlinarith
  have hre : |(toC y * (starRingEnd ℂ) (toC q)).re| ≤ N := by
    rw [hyq, Complex.sub_re, Complex.re_ofReal_mul, hz0, abs_of_nonneg (frac _).1]
    exact (frac _).2
  have him : |(toC y * (starRingEnd ℂ) (toC q)).im| ≤ N := by
    rw [hyq, Complex.sub_im, Complex.im_ofReal_mul, hz1, abs_of_nonneg (frac _).1]
    exact (frac _).2
  have hnorm : ‖toC y‖ ≤ 2 * ‖toC q‖ := by
    have h1 : ‖toC y * (starRingEnd ℂ) (toC q)‖ ≤ 2 * N :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    rw [norm_mul, Complex.norm_conj] at h1
    have h2 : 0 < ‖toC q‖ := norm_pos_iff.2 hq
    have h3 : N = ‖toC q‖ * ‖toC q‖ := by rw [hN, Complex.normSq_eq_norm_sq]; ring
    rw [h3] at h1
    exact le_of_mul_le_mul_right (by linarith) h2
  have coord : ∀ i : Fin 2, |(y i : ℝ)| ≤ M := by
    intro i
    have hr : (toC y).re = (y 0 : ℝ) := by simp [toC]
    have hi : (toC y).im = (y 1 : ℝ) := by simp [toC]
    fin_cases i
    · show |(y 0 : ℝ)| ≤ M
      rw [← hr]; exact (Complex.abs_re_le_norm _).trans (hnorm.trans hM)
    · show |(y 1 : ℝ)| ≤ M
      rw [← hi]; exact (Complex.abs_im_le_norm _).trans (hnorm.trans hM)
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have := abs_le.1 (coord i)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-! ### Simple walks from `0` -/

/-- The vertex after `i` steps. -/
private def pos (d : ℕ → Fin 4) (i : ℕ) : Z2 := ∑ j ∈ Finset.range i, step (d j)

/-- The first `n` steps meet no class twice. -/
private def Sim (q : Z2) (d : ℕ → Fin 4) (n : ℕ) : Prop :=
  ∀ i j, i ≤ n → j ≤ n → (∃ z, pos d i = pos d j + mulG q z) → i = j

private noncomputable def cost (w : Z2 → Fin 4 → ℝ) (d : ℕ → Fin 4) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, w (pos d j) (d j)

/-- The costs of the simple walks from `0` to the class of `x`. -/
private def vals (q : Z2) (w : Z2 → Fin 4 → ℝ) (x : Z2) : Set ℝ :=
  {c | ∃ d n, Sim q d n ∧ (∃ z, pos d n = x + mulG q z) ∧ c = cost w d n}

private lemma pos_succ (d : ℕ → Fin 4) (i : ℕ) : pos d (i + 1) = pos d i + step (d i) :=
  Finset.sum_range_succ _ _

private lemma pos_congr {d e : ℕ → Fin 4} {i : ℕ} (h : ∀ j < i, d j = e j) : pos d i = pos e i :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

private lemma cost_congr (w : Z2 → Fin 4 → ℝ) {d e : ℕ → Fin 4} {n : ℕ} (h : ∀ j < n, d j = e j) :
    cost w d n = cost w e n :=
  Finset.sum_congr rfl fun j hj => by
    have hj' := Finset.mem_range.1 hj
    rw [h j hj', pos_congr fun i hi => h i (hi.trans hj')]

private lemma vals_finite {q : Z2} (hq : toC q ≠ 0) (w : Z2 → Fin 4 → ℝ) (x : Z2) : (vals q w x).Finite := by
  classical
  obtain ⟨R, hR⟩ := reps hq
  choose r hr z hz using hR
  let ext : (n : ℕ) → (Fin n → Fin 4) → ℕ → Fin 4 := fun n f j => if h : j < n then f ⟨j, h⟩ else 0
  refine Set.Finite.subset (s := ⋃ n ∈ Set.Iio R.card, Set.range fun f : Fin n → Fin 4 => cost w (ext n f) n)
    ((Set.finite_Iio _).biUnion fun n _ => Set.finite_range _) ?_
  rintro c ⟨d, n, hs, -, rfl⟩
  have hinj : Set.InjOn (fun i => r (pos d i)) (Finset.range (n + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    refine hs i j (by omega) (by omega) ⟨z (pos d i) - z (pos d j), ?_⟩
    have hij' : r (pos d i) = r (pos d j) := hij
    have a := hz (pos d i)
    have b := hz (pos d j)
    rw [hij'] at a
    have hsub : mulG q (z (pos d i) - z (pos d j)) = mulG q (z (pos d i)) - mulG q (z (pos d j)) := by
      rw [sub_eq_add_neg, mulG_add, mulG_neg, ← sub_eq_add_neg]
    conv_lhs => rw [a]
    conv_rhs => arg 1; rw [b]
    rw [hsub]; abel
  have hcard : n + 1 ≤ R.card := by
    have := Finset.card_le_card_of_injOn (s := Finset.range (n + 1)) (t := R) (fun i => r (pos d i))
      (fun i _ => hr _) hinj
    simpa using this
  refine Set.mem_iUnion₂.2 ⟨n, (by simpa using (by omega : n < R.card)), fun j => d j, ?_⟩
  exact cost_congr w fun j hj => by simp [ext, hj]

/-- One more step: the walk stays simple, or it closes a simple cycle and is cut back. -/
private lemma extend {q : Z2} {w : Z2 → Fin 4 → ℝ} (hper : ∀ x z d, w (x + mulG q z) d = w x d)
    (hcyc : ∀ (h : Z2) (c : TorusCycle q h), 0 ≤ ∑ m ∈ Finset.range c.len, w (c.x m) (c.d m))
    {a : Z2} {c : ℝ} (hc : c ∈ vals q w a) (δ : Fin 4) :
    ∃ c' ∈ vals q w (a + step δ), c' ≤ c + w a δ := by
  obtain ⟨d, n, hs, ⟨z, hz⟩, rfl⟩ := hc
  set d' : ℕ → Fin 4 := Function.update d n δ with hd'
  have hlow : ∀ j < n, d' j = d j := fun j hj => Function.update_of_ne (by omega) _ _
  have hdn : d' n = δ := Function.update_self _ _ _
  have hpos : ∀ i ≤ n, pos d' i = pos d i := fun i hi => pos_congr fun j hj => hlow j (by omega)
  have hend : pos d' (n + 1) = a + step δ + mulG q z := by
    rw [pos_succ, hpos n le_rfl, hdn, hz]; abel
  have hcost : cost w d' (n + 1) = cost w d n + w a δ := by
    have e : cost w d' (n + 1) = cost w d' n + w (pos d' n) (d' n) := Finset.sum_range_succ _ _
    rw [e, cost_congr w hlow, hpos n le_rfl, hdn, hz, hper]
  by_cases hnew : ∃ j ≤ n, ∃ h, pos d' (n + 1) = pos d j + mulG q h
  · obtain ⟨j, hj, h, hjh⟩ := hnew
    refine ⟨cost w d j, ⟨d, j, fun i i' hi hi' => hs i i' (hi.trans hj) (hi'.trans hj), ⟨z - h, ?_⟩, rfl⟩, ?_⟩
    · have hsub : mulG q (z - h) = mulG q z - mulG q h := by
        rw [sub_eq_add_neg, mulG_add, mulG_neg, ← sub_eq_add_neg]
      have e : pos d j = pos d' (n + 1) - mulG q h := by rw [hjh]; abel
      rw [e, hend, hsub]; abel
    · set L : ℕ := n + 1 - j with hL
      have hL0 : 0 < L := by omega
      set e : ℕ → Fin 4 := fun m => d' (j + m % L) with he
      set X : ℕ → Z2 := fun m => pos d j + pos e m with hX
      have heL : ∀ m, e (m + L) = e m := fun m => by simp only [he, Nat.add_mod_right]
      have hXd : ∀ m ≤ L, X m = pos d' (j + m) := by
        intro m hm
        have h1 : pos d' (j + m) = pos d' j + ∑ i ∈ Finset.range m, step (d' (j + i)) :=
          Finset.sum_range_add _ _ _
        have h2 : pos e m = ∑ i ∈ Finset.range m, step (d' (j + i)) :=
          Finset.sum_congr rfl fun i hi => by
            have : i < L := lt_of_lt_of_le (Finset.mem_range.1 hi) hm
            simp only [he, Nat.mod_eq_of_lt this]
        simp only [hX]
        rw [h1, h2, hpos j hj]
      have hwind : pos e L = mulG q h := by
        have h1 := hXd L le_rfl
        have h2 : j + L = n + 1 := by omega
        rw [h2, hjh] at h1
        exact add_left_cancel h1
      have hXL : ∀ m, X (m + L) = X m + mulG q h := by
        intro m
        induction m with
        | zero =>
          have : X 0 = pos d j := by simp [hX, pos]
          rw [zero_add, this]; simp only [hX, hwind]
        | succ m ih =>
          have h1 : ∀ i, X (i + 1) = X i + step (e i) := fun i => by
            simp only [hX, pos_succ, add_assoc]
          rw [show m + 1 + L = (m + L) + 1 by omega, h1, h1, ih, heL]; abel
      let cyc : TorusCycle q h :=
        { len := L
          pos := hL0
          x := X
          d := e
          next := fun m => by simp only [hX, pos_succ, add_assoc]
          dper := heL
          winding := hXL
          simple := by
            intro m k hm hk ⟨z', hz'⟩
            rw [hXd m hm.le, hXd k hk.le, hpos (j + m) (by omega), hpos (j + k) (by omega)] at hz'
            have := hs (j + m) (j + k) (by omega) (by omega) ⟨z', hz'⟩
            omega }
      have h0 := hcyc h cyc
      have hsum : ∑ m ∈ Finset.range L, w (X m) (e m) = cost w d' (n + 1) - cost w d j := by
        have h1 : cost w d' (n + 1) = cost w d' j + ∑ m ∈ Finset.range L, w (pos d' (j + m)) (d' (j + m)) := by
          have h2 : n + 1 = j + L := by omega
          rw [h2]
          exact Finset.sum_range_add _ _ _
        have h3 : ∑ m ∈ Finset.range L, w (X m) (e m)
            = ∑ m ∈ Finset.range L, w (pos d' (j + m)) (d' (j + m)) :=
          Finset.sum_congr rfl fun m hm => by
            have hm' := Finset.mem_range.1 hm
            rw [hXd m hm'.le]
            simp only [he, Nat.mod_eq_of_lt hm']
        rw [h3, h1, cost_congr w (fun i hi => hlow i (lt_of_lt_of_le hi hj))]
        ring
      change 0 ≤ ∑ m ∈ Finset.range L, w (X m) (e m) at h0
      rw [hsum, hcost] at h0
      linarith
  · refine ⟨cost w d' (n + 1), ⟨d', n + 1, ?_, ⟨z, hend⟩, rfl⟩, hcost.le⟩
    have old : ∀ i ≤ n, ¬ ∃ h, pos d' (n + 1) = pos d' i + mulG q h := fun i hi ⟨h, hh⟩ =>
      hnew ⟨i, hi, h, by rw [← hpos i hi]; exact hh⟩
    intro i i' hi hi' ⟨z', hz'⟩
    rcases Nat.lt_or_ge i (n + 1) with a1 | a1 <;> rcases Nat.lt_or_ge i' (n + 1) with a2 | a2
    · rw [hpos i (by omega), hpos i' (by omega)] at hz'
      exact hs i i' (by omega) (by omega) ⟨z', hz'⟩
    · have e2 : i' = n + 1 := by omega
      rw [e2] at hz'
      refine absurd ⟨-z', ?_⟩ (old i (by omega))
      rw [hz', mulG_neg]; abel
    · have e1 : i = n + 1 := by omega
      rw [e1] at hz'
      exact absurd ⟨z', hz'⟩ (old i' (by omega))
    · omega

/-- Every vertex is reached by one of the steps from `0`. -/
private lemma all_of_step {p : Z2 → Prop} (h0 : p 0) (hs : ∀ a δ, p a → p (a + step δ)) (x : Z2) : p x := by
  have line : ∀ (a : Z2) (δ δ' : Fin 4), step δ' = -step δ → p a → ∀ n : ℤ, p (a + n • step δ) := by
    intro a δ δ' hδ ha n
    induction n using Int.induction_on with
    | zero => simpa using ha
    | succ m ih =>
      have := hs _ δ ih
      rwa [add_assoc, ← add_one_zsmul] at this
    | pred m ih =>
      have := hs _ δ' ih
      rwa [hδ, add_assoc, ← sub_one_zsmul] at this
  have e02 : step 2 = -step 0 := by ext i; fin_cases i <;> simp [step]
  have e13 : step 3 = -step 1 := by ext i; fin_cases i <;> simp [step]
  have h1 := line _ 1 3 e13 (line 0 0 2 e02 h0 (x 0)) (x 1)
  have e : (0 : Z2) + x 0 • step 0 + x 1 • step 1 = x := by
    ext i; fin_cases i <;> simp [step]
  rwa [e] at h1

/-- Shortest paths on the torus. -/
private lemma potential {q : Z2} (hq : toC q ≠ 0) {w : Z2 → Fin 4 → ℝ}
    (hper : ∀ x z d, w (x + mulG q z) d = w x d)
    (hcyc : ∀ (h : Z2) (c : TorusCycle q h), 0 ≤ ∑ m ∈ Finset.range c.len, w (c.x m) (c.d m)) :
    ∃ D : Z2 → ℝ, (∀ x z, D (x + mulG q z) = D x) ∧ (∀ a δ, D (a + step δ) ≤ D a + w a δ) ∧
      ∀ x, ∃ z, Relation.ReflTransGen (fun a b => ∃ δ, b = a + step δ ∧ D b = D a + w a δ) 0 (x + mulG q z) := by
  have zero_mem : (0 : ℝ) ∈ vals q w 0 := by
    refine ⟨fun _ => 0, 0, fun i j hi hj _ => by omega, ⟨0, ?_⟩, ?_⟩
    · rw [mulG_zero]; simp [pos]
    · simp [cost]
  have ne : ∀ x, (vals q w x).Nonempty := by
    refine all_of_step (p := fun x => (vals q w x).Nonempty) ⟨0, zero_mem⟩ fun a δ ⟨c, hc⟩ => ?_
    obtain ⟨c', hc', -⟩ := extend hper hcyc hc δ
    exact ⟨c', hc'⟩
  set D : Z2 → ℝ := fun x => sInf (vals q w x) with hD
  have mem : ∀ x, D x ∈ vals q w x := fun x => (ne x).csInf_mem (vals_finite hq w x)
  have le : ∀ x, ∀ c ∈ vals q w x, D x ≤ c := fun x c hc => csInf_le (vals_finite hq w x).bddBelow hc
  have Dper : ∀ x z, D (x + mulG q z) = D x := by
    intro x z
    have : vals q w (x + mulG q z) = vals q w x := by
      ext c
      constructor
      · rintro ⟨d, n, hs, ⟨z', hz'⟩, rfl⟩
        exact ⟨d, n, hs, ⟨z + z', by rw [hz', mulG_add, add_assoc]⟩, rfl⟩
      · rintro ⟨d, n, hs, ⟨z', hz'⟩, rfl⟩
        refine ⟨d, n, hs, ⟨z' - z, ?_⟩, rfl⟩
        rw [hz', sub_eq_add_neg z', mulG_add, mulG_neg]; abel
    simp only [hD, this]
  have tri : ∀ a δ, D (a + step δ) ≤ D a + w a δ := by
    intro a δ
    obtain ⟨c', hc', hle⟩ := extend hper hcyc (mem a) δ
    exact (le _ _ hc').trans hle
  refine ⟨D, Dper, tri, fun x => ?_⟩
  obtain ⟨d, n, -, ⟨z, hz⟩, hc⟩ := mem x
  refine ⟨z, ?_⟩
  have gap : ∀ i, 0 ≤ w (pos d i) (d i) - (D (pos d (i + 1)) - D (pos d i)) := by
    intro i
    have := tri (pos d i) (d i)
    rw [pos_succ]; linarith
  have tel : ∑ i ∈ Finset.range n, (D (pos d (i + 1)) - D (pos d i)) = D (pos d n) - D (pos d 0) :=
    Finset.sum_range_sub (fun i => D (pos d i)) n
  have p0 : pos d 0 = 0 := by simp [pos]
  have hn : D (pos d n) = cost w d n := by rw [hz, Dper, hc]
  have total : ∑ i ∈ Finset.range n, (w (pos d i) (d i) - (D (pos d (i + 1)) - D (pos d i))) = D 0 := by
    rw [Finset.sum_sub_distrib, tel, p0, hn]
    unfold cost; ring
  have D0 : D 0 = 0 :=
    le_antisymm (le _ _ zero_mem) (total ▸ Finset.sum_nonneg fun i _ => gap i)
  have tight : ∀ i < n, D (pos d (i + 1)) = D (pos d i) + w (pos d i) (d i) := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => gap i).1 (total.trans D0) i (Finset.mem_range.2 hi)
    linarith
  have path : ∀ m ≤ n,
      Relation.ReflTransGen (fun a b => ∃ δ, b = a + step δ ∧ D b = D a + w a δ) 0 (pos d m) := by
    intro m
    induction m with
    | zero => intro _; rw [p0]
    | succ m ih =>
      intro hm
      exact (ih (by omega)).tail ⟨d m, pos_succ d m, tight m (by omega)⟩
  rw [← hz]
  exact path n le_rfl

end G1b

open G1b in
/-- There is a compatible potential. -/
theorem compatPotential_of (hb : cycleBound) : compatPotential := by
  intro q m c hq hc k ℓ hk F hF
  have hq0 : toC q ≠ 0 := by
    intro h0
    have h5 := hq.1
    rw [h0, norm_zero] at h5
    linarith
  set s : ℂ := (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hs
  set w : Z2 → Fin 4 → ℝ := fun x δ => 1 / 2 - stepVal F x δ - stepVal (constField s) x δ with hw
  have hper : ∀ x z δ, w (x + mulG q z) δ = w x δ := by
    intro x z δ
    simp only [hw, stepVal_periodic hF.1.per, stepVal_const]
  have hcyc : ∀ (h : Z2) (cyc : TorusCycle q h), 0 ≤ ∑ n ∈ Finset.range cyc.len, w (cyc.x n) (cyc.d n) := by
    intro h cyc
    have h1 := hb q m c hq hc k F hF h cyc
    have hsum : ∑ n ∈ Finset.range cyc.len, step (cyc.d n) = mulG q h := by
      have hx : ∀ n, cyc.x n = cyc.x 0 + ∑ i ∈ Finset.range n, step (cyc.d i) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [cyc.next, ih, Finset.sum_range_succ, add_assoc]
      have h2 := hx cyc.len
      have h3 := cyc.winding 0
      rw [zero_add] at h3
      rw [h3] at h2
      exact (add_left_cancel h2).symm
    have h2 : ∑ n ∈ Finset.range cyc.len, stepVal (constField s) (cyc.x n) (cyc.d n)
        = s.re * (mulG q h 0 : ℝ) + s.im * (mulG q h 1 : ℝ) := by
      have hco : ∀ i : Fin 2, ∑ n ∈ Finset.range cyc.len, (step (cyc.d n) i : ℝ) = (mulG q h i : ℝ) := by
        intro i
        rw [← hsum, Finset.sum_apply, Int.cast_sum]
      simp only [stepVal_const, Finset.sum_add_distrib, ← Finset.mul_sum, hco]
    have h3 := const_cycle (h := h) hq0 hk
    rw [← hs] at h3
    simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h2]
    linarith
  obtain ⟨D, Dper, tri, reach⟩ := potential hq0 hper hcyc
  have eta : ∀ a δ, stepVal (etaOf q k ℓ F (gradF D)) a δ = 1 / 2 - w a δ + (D (a + step δ) - D a) := by
    intro a δ
    have e : etaOf q k ℓ F (gradF D) = fun i x => (fun i x => F i x + gradF D i x) i x + constField s i x := rfl
    rw [e, stepVal_add, stepVal_add, stepVal_grad']
    simp only [hw]; ring
  have up : ∀ a δ, stepVal (etaOf q k ℓ F (gradF D)) a δ ≤ 1 / 2 := by
    intro a δ
    rw [eta]
    linarith [tri a δ]
  refine ⟨D, Dper, fun i x => ?_, fun x => ?_⟩
  · set η := etaOf q k ℓ F (gradF D) with hη
    have rev : ∀ δ : Fin 4, stepVal η (x + step δ) (δ + 2) = -stepVal η x δ := by
      intro δ
      have u0 : x + step 0 - unitStep 0 = x := by ext j; fin_cases j <;> simp [step, unitStep, Matrix.vecHead, Matrix.vecTail]
      have u1 : x + step 1 - unitStep 1 = x := by ext j; fin_cases j <;> simp [step, unitStep, Matrix.vecHead, Matrix.vecTail]
      have v0 : x + step 2 = x - unitStep 0 := by
        ext j; fin_cases j <;> simp [step, unitStep, sub_eq_add_neg]
      have v1 : x + step 3 = x - unitStep 1 := by
        ext j; fin_cases j <;> simp [step, unitStep, sub_eq_add_neg]
      have f2 : (2 : Fin 4) + 2 = 0 := by decide
      have f3 : (3 : Fin 4) + 2 = 1 := by decide
      have f0 : (0 : Fin 4) + 2 = 2 := by decide
      have f1 : (1 : Fin 4) + 2 = 3 := by decide
      fin_cases δ
      · simp [stepVal, f0, u0]
      · simp [stepVal, f1, u1]
      · simp [stepVal, f2, v0]
      · simp [stepVal, f3, v1]
    have key : ∀ δ : Fin 4, |stepVal η x δ| ≤ 1 / 2 := by
      intro δ
      have h1 := up x δ
      have h2 := up (x + step δ) (δ + 2)
      rw [rev] at h2
      exact abs_le.2 ⟨by linarith, h1⟩
    fin_cases i
    · simpa [stepVal] using key 0
    · simpa [stepVal] using key 1
  · obtain ⟨z, hz⟩ := reach x
    refine ⟨z, ?_⟩
    refine Relation.ReflTransGen.mono ?_ _ _ hz
    rintro a b ⟨δ, rfl, h⟩
    refine ⟨δ, rfl, ?_⟩
    rw [eta, h]; ring

#print axioms compatPotential_of

end FinalRotors
