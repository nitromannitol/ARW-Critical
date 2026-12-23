import ArwDensity.GreenBox
import ArwDensity.MuDensity
import ArwDensity.FixBelow
/-
A fixating mean loses no mass per site in the limit. The bound `KeyBound` for the lost Green mass
is a hypothesis here; it is proved in `Key.lean`.

This is a known fact: L. T. Rolla, Activated random walks on `ℤ^d`, Probab. Surv. 17 (2020), arXiv:1906.05037,
Theorem 2.11 (contrapositive) and Corollary 10.2; L. T. Rolla and L. Tournier, Non-fixation for biased activated
random walks, arXiv:1507.04732, Proposition 3.

The bound is integrated over the Poisson input. On the left the mean of the lost Green mass is at
least `(r - ρ) T`, where `ρ` is the density of the final state and `T` the Green mass of the box.
The right side is small compared with `T` if `r` fixates, and `T ≥ (n + 1) ^ 2`.
-/

open Filter MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped Topology NNReal

namespace ArwDensity

/-! ### Moments of the Poisson input -/

section Moments

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma integrable_eval (r : ℝ≥0) (y : V) :
    Integrable (fun h : V → ℕ => (h y : ℝ)) (input r) :=
  (input_eval r y).integrable_comp_of_integrable (integrable_cast_poisson r)

omit [DecidableEq V] in
lemma integral_eval (r : ℝ≥0) (y : V) : ∫ h : V → ℕ, (h y : ℝ) ∂input r = r := by
  have hmp := input_eval (V := V) r y
  have h := integral_map (μ := (input r : Measure (V → ℕ))) (φ := fun h : V → ℕ => h y)
    (f := fun k : ℕ => (k : ℝ)) hmp.measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  rw [hmp.map_eq, integral_cast_poisson] at h
  exact h.symm

lemma integrable_sq_poisson (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ) * k) (poissonMeasure r) ∧
      ∫ k, (k : ℝ) * k ∂poissonMeasure r = r ^ 2 + r := by
  have h1 : Integrable (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) (poissonMeasure r) := by
    simp only [Nat.cast_add, Nat.cast_one]
    exact (integrable_cast_poisson r).add (integrable_const _)
  have h2 := poisson_stein r (fun k => (k : ℝ)) h1
  refine ⟨h2.1, ?_⟩
  rw [h2.2]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [integral_add (integrable_cast_poisson r) (integrable_const _), integral_cast_poisson]
  simp
  ring

/-- Second moments of the input: the coordinates are independent. -/
lemma integral_eval_mul (r : ℝ≥0) (y z : V) :
    Integrable (fun h : V → ℕ => (h y : ℝ) * (h z : ℝ)) (input r) ∧
      ∫ h : V → ℕ, (h y : ℝ) * (h z : ℝ) ∂input r
        = (r : ℝ) ^ 2 + if y = z then (r : ℝ) else 0 := by
  set f : V → ℕ → ℝ := fun i k =>
    (if i = y then (k : ℝ) else 1) * (if i = z then (k : ℝ) else 1) with hf
  have e : (fun h : V → ℕ => (h y : ℝ) * (h z : ℝ)) = fun h => ∏ i, f i (h i) := by
    funext h
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hfi : ∀ i, Integrable (f i) (poissonMeasure r) := by
    intro i
    simp only [hf]
    split <;> split
    · exact (integrable_sq_poisson r).1
    · simpa only [mul_one] using integrable_cast_poisson r
    · simpa only [one_mul] using integrable_cast_poisson r
    · simp
  refine ⟨?_, ?_⟩
  · rw [e]
    exact Integrable.fintype_prod (μ := fun _ : V => poissonMeasure r) hfi
  rw [e]
  unfold input
  rw [integral_fintype_prod_eq_prod (μ := fun _ : V => poissonMeasure r) f]
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left rfl, Finset.prod_eq_single y]
    · simp only [hf, ite_true]
      exact (integrable_sq_poisson r).2
    · intro i _ hi
      simp [hf, hi]
    · simp
  · rw [ite_eq_right hyz, add_zero, ← Finset.prod_subset (Finset.subset_univ {y, z}),
      Finset.prod_pair hyz]
    · simp [hf, hyz, Ne.symm hyz, integral_cast_poisson, sq]
    · intro i _ hi
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hf, hi.1, hi.2]

omit [DecidableEq V] in
lemma integral_psi (r : ℝ≥0) (g : V → ℝ) :
    Integrable (fun h : V → ℕ => psi g (fun v => some (h v))) (input r) ∧
      ∫ h : V → ℕ, psi g (fun v => some (h v)) ∂input r = r * ∑ y, g y := by
  have hi : ∀ y : V, Integrable (fun h : V → ℕ => (h y : ℝ) * g y) (input r) :=
    fun y => (integrable_eval r y).mul_const _
  refine ⟨integrable_finsetSum _ fun y _ => hi y, ?_⟩
  unfold psi
  simp only [count]
  rw [integral_finsetSum _ fun y _ => hi y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, integral_eval]

lemma integral_psi_sq (r : ℝ≥0) (g : V → ℝ) :
    Integrable (fun h : V → ℕ => psi g (fun v => some (h v)) ^ 2) (input r) ∧
      ∫ h : V → ℕ, psi g (fun v => some (h v)) ^ 2 ∂input r
        = (r : ℝ) ^ 2 * (∑ y, g y) ^ 2 + r * ∑ y, g y ^ 2 := by
  have e : (fun h : V → ℕ => psi g (fun v => some (h v)) ^ 2)
      = fun h => ∑ y, ∑ z, ((h y : ℝ) * (h z : ℝ)) * (g y * g z) := by
    funext h
    unfold psi
    simp only [count]
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have hi : ∀ y z : V,
      Integrable (fun h : V → ℕ => ((h y : ℝ) * (h z : ℝ)) * (g y * g z)) (input r) :=
    fun y z => (integral_eval_mul r y z).1.mul_const _
  have hi' : ∀ y : V,
      Integrable (fun h : V → ℕ => ∑ z, ((h y : ℝ) * (h z : ℝ)) * (g y * g z)) (input r) :=
    fun y => integrable_finsetSum _ fun z _ => hi y z
  rw [e]
  refine ⟨integrable_finsetSum _ fun y _ => hi' y, ?_⟩
  rw [integral_finsetSum _ fun y _ => hi' y]
  have h1 : ∀ y : V, ∫ h : V → ℕ, ∑ z, ((h y : ℝ) * (h z : ℝ)) * (g y * g z) ∂input r
      = (r : ℝ) ^ 2 * (g y * ∑ z, g z) + r * g y ^ 2 := by
    intro y
    rw [integral_finsetSum _ fun z _ => hi y z]
    simp only [integral_mul_const, (integral_eval_mul r y _).2, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ y, ite_eq_left (Finset.mem_univ y),
      sq (g y), Finset.mul_sum, Finset.mul_sum]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sq (∑ y, g y)]

/-- The mean of `H_0` over the input. -/
lemma integral_quad (N : Data V) (o : V) (r : ℝ≥0) (g : V → ℝ) :
    Integrable (fun h : V → ℕ => quad N o g 0 (fun v => some (h v))) (input r) ∧
      ∫ h : V → ℕ, quad N o g 0 (fun v => some (h v)) ∂input r
        = ((r : ℝ) ^ 2 + 2 * r) * (∑ y, g y) ^ 2 := by
  unfold quad
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h1 := integral_psi_sq r g
  have h2 := integral_psi r (fun y => g y * (2 * ∑ z, g z - g y))
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1, h1.2, h2.2]
  have h3 : ∑ y, g y * (2 * ∑ z, g z - g y) = 2 * (∑ y, g y) ^ 2 - ∑ y, g y ^ 2 := by
    simp only [mul_sub, ← sq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [h3]
  ring

end Moments

/-! ### The number of instructions decreases in `K` -/

lemma reachX_succ_le {V : Type} [Fintype V] [DecidableEq V] {N : Data V} (hN : Admissible N)
    (x : V) (U : Finset V) (k : ℕ) (η : Conf V) :
    reachX N x U (k + 1) η ≤ reachX N x U k η := by
  induction k generalizing η with
  | zero => exact reachX_le_one hN x U 1 η
  | succ k ih =>
    refine stab_mono hN (fun ζ _ => ?_) η
    split
    · exact topple_mono_of hN x (ih _) (fun _ => ih _) (ih _)
    · exact le_rfl

variable {d : ℕ} {lam : ℝ}

lemma integrable_reachX {V : Finset (Site d)} (hN : Admissible (grid d lam V)) (x : V)
    (U : Finset V) (r : ℝ≥0) (K : ℕ) :
    Integrable (fun h : V → ℕ => reachX (grid d lam V) x U K (fun v => some (h v))) (input r) :=
  integrable_input r _ 1 fun _ =>
    abs_le.mpr ⟨le_trans (by norm_num) (reachX_nonneg hN _ _ _ _), reachX_le_one hN _ _ _ _⟩

lemma reachProb_le_one (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (n K : ℕ) :
    reachProb d lam r n K ≤ 1 := by
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  have := input_isProbability (V := box d n) r
  have h := integral_mono (integrable_reachX hN (origin d n) (Finset.univ.erase (origin d n)) r K)
    (integrable_const (1 : ℝ)) fun _ => reachX_le_one hN _ _ _ _
  unfold reachProb
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

lemma reachProb_antitone (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (n : ℕ) :
    Antitone (reachProb d lam r n) := by
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  refine antitone_nat_of_succ_le fun K => ?_
  exact integral_mono (integrable_reachX hN _ _ r _) (integrable_reachX hN _ _ r _)
    fun _ => reachX_succ_le hN _ _ _ _

/-! ### The integrated bound -/

/-- The mean Green mass of the final state. -/
lemma integral_stab_psi (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0)
    (g : V → ℝ) :
    Integrable (fun h : V → ℕ => stab (grid d lam V) Finset.univ (psi g) (fun v => some (h v)))
        (input r) ∧
      ∫ h : V → ℕ, stab (grid d lam V) Finset.univ (psi g) (fun v => some (h v)) ∂input r
        = ∑ x, g x * oneSite d (fun V => mu d lam V r) V x := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  set f : (V → Bool) → ℝ := fun y => ∑ x, if y x then g x else 0 with hf
  have e : ∀ h : V → ℕ, stab (grid d lam V) Finset.univ (psi g) (fun v => some (h v))
      = stab (grid d lam V) Finset.univ (fun ζ => f (pattern ζ)) (fun v => some (h v)) := by
    intro h
    refine stab_congr (fun ζ hs => ?_) _
    simp only [hf]
    unfold psi
    refine Finset.sum_congr rfl fun x _ => ?_
    have ha := hs x (Finset.mem_univ x)
    cases hx : ζ x with
    | none => simp [pattern, hx, count]
    | some k =>
      rw [hx] at ha
      simp only [actives, Option.getD_some] at ha
      simp [pattern, hx, count, ha]
  refine ⟨?_, ?_⟩
  · refine integrable_input r _ (∑ y, |f y|) fun h => ?_
    rw [e h, stab_pattern hN f]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have h1 : |lawFrom (grid d lam V) (fun v : V => some (h v)) y| ≤ 1 :=
      law_abs_le hd hlam V h y
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have h := sum_mul_muAdd hd hlam V r 0 f
  simp only [Pi.zero_apply, add_zero] at h
  simp only [e]
  rw [← h]
  unfold oneSite mu
  simp only [hf, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

/-- `KeyBound` integrated over the Poisson input. -/
lemma green_loss_le (hk : KeyBound) (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (n : ℕ)
    (g : box d n → ℝ) (hg : IsGreen (grid d lam (box d n)) (origin d n) g) (ρ : ℝ)
    (hρ : ∀ x : box d n, oneSite d (fun V => mu d lam V r) (box d n) x ≤ ρ)
    (K : ℕ) (hK : 1 ≤ K) :
    ((r : ℝ) - ρ) * ∑ y, g y ≤
      (1 - lam / (1 + lam)) * ∑ k ∈ Finset.range K, reachProb d lam r n (k + 1) +
        ((r : ℝ) ^ 2 + 2 * r) * (∑ y, g y) ^ 2 / (4 * (1 - lam / (1 + lam)) * K) := by
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  have hs : sleepProb (grid d lam (box d n)) (origin d n) = lam / (1 + lam) := rfl
  have h1 := integral_psi r g
  have h2 := integral_stab_psi hd hlam (box d n) r g
  have h3 : ∀ k ∈ Finset.range K, Integrable (fun h : box d n → ℕ =>
      reachX (grid d lam (box d n)) (origin d n) (Finset.univ.erase (origin d n)) (k + 1)
        (fun v => some (h v))) (input r) := fun k _ => integrable_reachX hN _ _ r _
  have h4 := integral_quad (grid d lam (box d n)) (origin d n) r g
  have h5 := (integrable_finsetSum _ h3).const_mul (1 - lam / (1 + lam))
  have h6 := h4.1.div_const (4 * (1 - lam / (1 + lam)) * K)
  have key := integral_mono (h1.1.sub h2.1) (h5.add h6) fun h => by
    have := hk (box d n) (grid d lam (box d n)) hN (origin d n) g hg K hK (fun v => some (h v))
    rwa [hs] at this
  simp only [Pi.sub_apply, Pi.add_apply] at key
  rw [integral_sub h1.1 h2.1, integral_add h5 h6, h1.2, h2.2, integral_const_mul,
    integral_finsetSum _ h3, integral_div, h4.2] at key
  refine le_trans ?_ key
  have h7 : ∑ x, g x * oneSite d (fun V => mu d lam V r) (box d n) x ≤ ρ * ∑ y, g y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (hρ x) (hg.1 x)
  linarith

/-! ### The loss per site -/

theorem lossOfFixates_of (hk : KeyBound) : LossOfFixates := by
  intro d lam hd hlam r hr
  obtain ⟨ρ, hρ0, hρ1, hρr, hρ, ht⟩ := muDensity_holds d lam hd hlam r
  -- the density of the final state is the input mean
  have hle : (r : ℝ) ≤ ρ := by
    by_contra hlt
    push Not at hlt
    set c : ℝ := (r : ℝ) - ρ with hc
    have c0 : 0 < c := sub_pos.mpr hlt
    have r0 : (0 : ℝ) < r := lt_of_le_of_lt hρ0 hlt
    set q : ℝ := 1 - lam / (1 + lam) with hq
    have q0 : 0 < q := by
      have : lam / (1 + lam) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    set M : ℝ := (r : ℝ) ^ 2 + 2 * r with hM
    have M0 : 0 < M := by positivity
    set A : ℝ := M / (q * c) with hA
    have A0 : 0 < A := by positivity
    set ε : ℝ := c / (4 * q * (A + 1)) with hε
    have ε0 : 0 < ε := by positivity
    obtain ⟨K0, hK0⟩ := hr ε ε0
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * q * K0 / c)
    obtain ⟨g, hg, hT⟩ := greenBox_holds d lam n hd hlam
    set T : ℝ := ∑ y, g y with hTdef
    have hTn : (n : ℝ) + 1 ≤ T := by
      refine le_trans ?_ hT
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have T1 : 1 ≤ T := le_trans (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) hTn
    have T0 : 0 < T := lt_of_lt_of_le one_pos T1
    set K : ℕ := ⌈A * T⌉₊ with hKdef
    have hKlow : A * T ≤ K := Nat.le_ceil _
    have hKup : (K : ℝ) ≤ (A + 1) * T := by
      have := Nat.ceil_lt_add_one (show 0 ≤ A * T by positivity)
      rw [← hKdef] at this
      nlinarith
    have K1 : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by positivity)
    have Kpos : (0 : ℝ) < K := by exact_mod_cast K1
    have main := green_loss_le hk hd hlam r n g hg ρ (fun x => hρ _ x) K K1
    rw [← hTdef, ← hq, ← hM, ← hc] at main
    have hsum : ∑ k ∈ Finset.range K, reachProb d lam r n (k + 1) ≤ K0 + K * ε := by
      have h1 : ∀ k ∈ Finset.range K,
          reachProb d lam r n (k + 1) ≤ (if k < K0 then 1 else 0) + ε := by
        intro k _
        split
        · exact (reachProb_le_one hd hlam r n _).trans (by linarith)
        · rw [zero_add]
          exact (reachProb_antitone hd hlam r n (show K0 ≤ k + 1 by omega)).trans (hK0 n).le
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_boole]
      have h2 : ((Finset.range K).filter fun k => k < K0).card ≤ K0 := by
        refine (Finset.card_le_card fun k hk => ?_).trans_eq (Finset.card_range K0)
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      have : (((Finset.range K).filter fun k => k < K0).card : ℝ) ≤ K0 := by exact_mod_cast h2
      linarith
    have first : q * ∑ k ∈ Finset.range K, reachProb d lam r n (k + 1) ≤ q * K0 + c * T / 4 := by
      refine (mul_le_mul_of_nonneg_left hsum q0.le).trans ?_
      have h1 : q * ((K : ℝ) * ε) ≤ c * T / 4 := by
        have h2 : q * (((A + 1) * T) * ε) = c * T / 4 := by
          rw [hε]
          field_simp
        rw [← h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKup ε0.le) q0.le
      linarith
    have second : M * T ^ 2 / (4 * q * K) ≤ c * T / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : c * T / 4 * (4 * q * (A * T)) = M * T ^ 2 := by
        rw [hA]
        field_simp
      rw [← h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hKlow (by positivity)) (by positivity)
    have h8 : c * ((n : ℝ) + 1) ≤ c * T := mul_le_mul_of_nonneg_left hTn c0.le
    have h9 : 2 * q * K0 < (n : ℝ) * c := (div_lt_iff₀ c0).mp hn
    nlinarith
  have hrρ : (r : ℝ) = ρ := le_antisymm hle hρr
  refine ⟨by exact_mod_cast hle.trans hρ1, ?_⟩
  have h := ht.const_sub (r : ℝ)
  rw [hrρ, sub_self] at h
  refine h.congr fun n => ?_
  have hcard : ((box d n).card : ℝ) ≠ 0 := by
    have : (box d n).Nonempty := ⟨_, (origin d n).2⟩
    exact_mod_cast this.card_pos.ne'
  unfold lossM
  rw [sub_div, hrρ, mul_div_assoc, div_self hcard, mul_one]

theorem lossBelow_of_key (hk : KeyBound) {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    LossBelow d lam :=
  lossBelow_of (lossOfFixates_of hk) hd hlam (fixBelow_holds d lam hd hlam)

end ArwDensity
