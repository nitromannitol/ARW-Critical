/-
A20 (l.373-378): the two-edge path, degree four.

Put weight `y` on the edges of `E' ⊆ E`. No specification has one slot, so the coefficient of
degree four of `log Phic` is `a₄ - a₂² / 2`, where `aₙ` collects the families with `n` slots.
Summing over `E'` with signs keeps the terms which use all four oriented edges. The families with
two slots are single two-cycles and give `-α(t)^4`. The families with the four slots
`(0,k₀,1)`, `(1,k₁,0)`, `(1,k₂,2)`, `(2,k₃,1)`, `k₁ ≠ k₂`, are built from the two two-cycles and
their union, and give `α(t)^2 (2β(t) - κ)` with `κ = 2s(1-s)`.
-/
import HighDim.CycleCoeff
import HighDim.TiltIdentity

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ### The coefficient of degree four of a logarithm -/

/-- The coefficient of degree four of `log Q` when `Q` has no term of degree one. -/
theorem path_log4 (Q R : ℝ → ℝ) (a2 a3 a4 : ℝ)
    (hQ : ∀ y, Q y = 1 + a2 * y ^ 2 + a3 * y ^ 3 + a4 * y ^ 4 + R y)
    (hR : R =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 5) (hQs : ∀ n : ℕ, ContDiffAt ℝ n Q 0) :
    iteratedDeriv 4 (fun y => Real.log (Q y)) 0 / (Nat.factorial 4 : ℝ) = a4 - a2 ^ 2 / 2 ∧
      ContDiffAt ℝ 4 (fun y => Real.log (Q y)) 0 := by
  have hpow : ∀ m n : ℕ, n ≤ m →
      (fun y : ℝ => y ^ m) =O[𝓝[≥] (0 : ℝ)] fun y => y ^ n := by
    intro m n h
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num)] with y hy
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg hy.1 _),
      Real.norm_of_nonneg (pow_nonneg hy.1 _)]
    exact pow_le_pow_of_le_one hy.1 hy.2 h
  set u : ℝ → ℝ := fun y => Q y - 1 with hu
  have hR4 : R =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 4 := hR.trans (hpow 5 4 (by norm_num))
  have hu2 : u =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 2 := by
    have h : u = fun y => a2 * y ^ 2 + a3 * y ^ 3 + a4 * y ^ 4 + R y := by
      funext y
      simp only [hu, hQ y]
      ring
    rw [h]
    exact (((Asymptotics.isBigO_refl _ _).const_mul_left a2).add
      ((hpow 3 2 (by norm_num)).const_mul_left a3) |>.add
      ((hpow 4 2 (by norm_num)).const_mul_left a4)).add (hR4.trans (hpow 4 2 (by norm_num)))
  have hu0 : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    refine hu2.trans_tendsto ?_
    have h : Tendsto (fun y : ℝ => y ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlog : (fun y => Real.log (1 + u y) - u y + u y ^ 2 / 2)
      =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 5 := by
    have h1 : (fun y => Real.log (1 + u y) - u y + u y ^ 2 / 2)
        =O[𝓝[≥] (0 : ℝ)] fun y => u y ^ 3 := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      have hsm := Metric.tendsto_nhds.mp hu0 (1 / 2) (by norm_num)
      filter_upwards [hsm] with y hy
      rw [Real.dist_eq, sub_zero] at hy
      have h := Real.abs_log_sub_add_sum_range_le (x := -u y) (by rw [abs_neg]; linarith) 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
      have e : Real.log (1 + u y) - u y + u y ^ 2 / 2 =
          0 + (-u y) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) + (-u y) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1)
            + Real.log (1 + u y) := by
        push_cast
        ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_pow]
      refine h.trans ?_
      rw [show (2 : ℕ) + 1 = 3 from rfl, div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg (abs_nonneg (u y)) 3]
    refine h1.trans ((hu2.pow 3).trans ?_)
    have e : (fun y : ℝ => (y ^ 2) ^ 3) = fun y => y ^ 6 := funext fun y => by ring
    rw [e]
    exact hpow 6 5 (by norm_num)
  have hsq : (fun y => u y ^ 2 - a2 ^ 2 * y ^ 4) =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 5 := by
    have h1 : (fun y => u y - a2 * y ^ 2) =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 3 := by
      have h : (fun y => u y - a2 * y ^ 2) = fun y => a3 * y ^ 3 + a4 * y ^ 4 + R y := by
        funext y
        simp only [hu, hQ y]
        ring
      rw [h]
      exact (((Asymptotics.isBigO_refl _ _).const_mul_left a3).add
        ((hpow 4 3 (by norm_num)).const_mul_left a4)).add (hR4.trans (hpow 4 3 (by norm_num)))
    have h2 : (fun y => u y + a2 * y ^ 2) =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 2 :=
      hu2.add ((Asymptotics.isBigO_refl _ _).const_mul_left a2)
    have h := h1.mul h2
    have e1 : (fun y => (u y - a2 * y ^ 2) * (u y + a2 * y ^ 2))
        = fun y => u y ^ 2 - a2 ^ 2 * y ^ 4 := funext fun y => by ring
    have e2 : (fun y : ℝ => y ^ 3 * y ^ 2) = fun y => y ^ 5 := funext fun y => by ring
    rwa [e1, e2] at h
  set P : ℝ → ℝ := fun y => a2 * y ^ 2 + a3 * y ^ 3 + (a4 - a2 ^ 2 / 2) * y ^ 4 with hP
  have hH : (fun y => Real.log (Q y) - P y) =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 5 := by
    have h : (fun y => Real.log (Q y) - P y) = fun y =>
        (Real.log (1 + u y) - u y + u y ^ 2 / 2) + R y
          - (1 / 2) * (u y ^ 2 - a2 ^ 2 * y ^ 4) := by
      funext y
      have e1 : (1 : ℝ) + u y = Q y := by simp only [hu]; ring
      have e2 : R y = u y - (a2 * y ^ 2 + a3 * y ^ 3 + a4 * y ^ 4) := by
        simp only [hu, hQ y]
        ring
      rw [e1, e2]
      simp only [hP]
      ring
    rw [h]
    exact (hlog.add hR).sub (hsq.const_mul_left _)
  have hQ0 : Q 0 ≠ 0 := by
    have h5 : R =O[𝓝[Set.Ici 0] 0] fun y : ℝ => ‖y - 0‖ ^ 5 :=
      hR.norm_right.congr_right fun y => by rw [sub_zero, norm_pow]
    have h := h5.eq_zero_of_norm_pow_within (Set.self_mem_Ici) (by norm_num)
    rw [hQ 0, h]
    norm_num
  have hlQ : ContDiffAt ℝ 4 (fun y => Real.log (Q y)) 0 := (hQs 4).log hQ0
  have hPs : ContDiffAt ℝ 4 P 0 := by
    simp only [hP]
    exact ((contDiffAt_const.mul (contDiffAt_id.pow 2)).add
      (contDiffAt_const.mul (contDiffAt_id.pow 3))).add
      (contDiffAt_const.mul (contDiffAt_id.pow 4))
  obtain ⟨K, hK⟩ := hH.bound
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hK
  have hz := iteratedDeriv_eq_zero_of_le_pow (fun y => Real.log (Q y) - P y) 4 (hlQ.sub hPs) K δ hδ
    (by
    intro y hy
    have h := hsub hy
    rwa [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hy.1 5)] at h)
  have h2 : ContDiffAt ℝ 4 (fun y : ℝ => a2 * y ^ 2) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow 2)
  have h3 : ContDiffAt ℝ 4 (fun y : ℝ => a3 * y ^ 3) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow 3)
  have h4 : ContDiffAt ℝ 4 (fun y : ℝ => (a4 - a2 ^ 2 / 2) * y ^ 4) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow 4)
  have hPd : iteratedDeriv 4 P 0 = (a4 - a2 ^ 2 / 2) * (Nat.factorial 4 : ℝ) := by
    have h23 : ContDiffAt ℝ 4 (fun y : ℝ => a2 * y ^ 2 + a3 * y ^ 3) 0 := h2.add h3
    simp only [hP]
    rw [iteratedDeriv_fun_add h23 h4, iteratedDeriv_fun_add h2 h3,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero,
      iteratedDeriv_fun_pow_zero, ite_eq_right (by norm_num : (4 : ℕ) ≠ 2),
      ite_eq_right (by norm_num : (4 : ℕ) ≠ 3), ite_eq_left rfl]
    ring
  refine ⟨?_, hlQ⟩
  rw [iteratedDeriv_fun_sub hlQ hPs, hPd, sub_eq_zero] at hz
  rw [hz, mul_div_cancel_right₀]
  exact_mod_cast Nat.factorial_ne_zero 4

section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-- The sum of the terms of `Phic` over the families with `n` slots and edges in `E'`. -/
noncomputable def pathA (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) (E E' : Finset (V × V))
    (n ℓ : ℕ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset.filter (fun F => (slots F).card = n),
    if usedEdges F ⊆ E' then cycleCo β t E F else 0

theorem path_restrict (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) {E E' : Finset (V × V)}
    (h : E' ⊆ E) (F : Finset (Spec V ℓ)) :
    cycleCo β t E' F = if usedEdges F ⊆ E' then cycleCo β t E F else 0 := by
  unfold cycleCo edgeWt
  by_cases hu : usedEdges F ⊆ E'
  · simp only [hu, hu.trans h, ite_true]
  · simp [hu]

theorem path_coef (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (E E' : Finset (V × V)) (hE : E' ⊆ E) (t : ℝ)
    (hlow : ∀ F : Finset (Spec V ℓ), F.Nonempty → cycleCo β t E F ≠ 0 → 2 ≤ (slots F).card) :
    coef (fun y => Real.log (Phic β ℓ (ind E' y) t)) 4
      = pathA β t E E' 4 ℓ - pathA β t E E' 2 ℓ ^ 2 / 2 := by
  set U := (Finset.univ : Finset (Spec V ℓ)).powerset with hU
  set w : Finset (Spec V ℓ) → ℝ := cycleCo β t E' with hw
  have ha : ∀ n, pathA β t E E' n ℓ = ∑ F ∈ U, if (slots F).card = n then w F else 0 := by
    intro n
    unfold pathA
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hw, path_restrict β t hE]
  set Q : ℝ → ℝ := fun y => ∑ F ∈ U, w F * y ^ (slots F).card with hQ
  set R : ℝ → ℝ := fun y => ∑ F ∈ U, if 5 ≤ (slots F).card then w F * y ^ (slots F).card else 0
    with hRdef
  have hw0 : w ∅ = 1 := by
    have hc : Consistent (∅ : Finset (Spec V ℓ)) ∧ usedEdges (∅ : Finset (Spec V ℓ)) ⊆ E' := by
      constructor
      · intro a ha
        simp [slots] at ha
      · simp [usedEdges, slots]
    have hb : bitP β (∅ : Finset (Spec V ℓ)) t = 1 := by
      have : IsProbabilityMeasure (bitsT (V := V) β t) := by
        unfold bitsT; infer_instance
      simp [bitP]
    simp only [hw, cycleCo, edgeWt, ite_eq_left hc, hb, Finset.card_empty, pow_zero, one_mul]
  have hs0 : (slots (∅ : Finset (Spec V ℓ))).card = 0 := by simp [slots]
  have hsplit : ∀ y, Q y = 1 + pathA β t E E' 2 ℓ * y ^ 2 + pathA β t E E' 3 ℓ * y ^ 3
      + pathA β t E E' 4 ℓ * y ^ 4 + R y := by
    intro y
    have e1 : (1 : ℝ) = ∑ F ∈ U, if F = ∅ then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_eq' U ∅, ite_eq_left (Finset.empty_mem_powerset _)]
    have e : ∀ n, pathA β t E E' n ℓ * y ^ n
        = ∑ F ∈ U, (if (slots F).card = n then w F else 0) * y ^ n := by
      intro n
      rw [ha, Finset.sum_mul]
    rw [e 2, e 3, e 4, e1, hQ, hRdef]
    dsimp only
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h0 : F = ∅
    · subst h0
      simp [hw0, hs0]
    rw [ite_eq_right h0]
    by_cases hz : w F = 0
    · simp [hz]
    have h2 : 2 ≤ (slots F).card := by
      refine hlow F (Finset.nonempty_iff_ne_empty.mpr h0) fun h => hz ?_
      rw [hw, path_restrict β t hE, h, ite_self]
    obtain h | h | h | h : (slots F).card = 2 ∨ (slots F).card = 3 ∨ (slots F).card = 4 ∨
        5 ≤ (slots F).card := by omega
    · simp [h]
    · simp [h]
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
      ring
  have hRo : R =O[𝓝[≥] (0 : ℝ)] fun y => y ^ 5 := by
    refine Asymptotics.IsBigO.of_bound (∑ F ∈ U, |w F|) ?_
    filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num)] with y hy
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hy.1 _), Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun F _ => ?_)
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.1 hy.2 h) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (pow_nonneg hy.1 _)
  have hQs : ∀ n : ℕ, ContDiffAt ℝ n Q 0 := fun n => by
    simp only [hQ]
    exact ContDiffAt.sum fun F _ => contDiffAt_const.mul (contDiffAt_id.pow _)
  obtain ⟨hval, hsm⟩ := path_log4 Q R _ _ _ hsplit hRo hQs
  set y1 : ℝ := 1 / ((Fintype.card V : ℝ) + 1) with hy1
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
  have hy10 : 0 < y1 := by positivity
  have hPQ : ∀ y ∈ Set.Icc (0 : ℝ) y1, Phic β ℓ (ind E' y) t = Q y := by
    intro y hy
    have hsub : Sub (ind E' y) := by
      constructor
      · intro i j
        simp only [ind, Matrix.of_apply]
        split_ifs
        exacts [hy.1, le_rfl]
      · intro i
        refine le_trans (Finset.sum_le_sum fun j _ => show ind E' y i j ≤ y from ?_) ?_
        · simp only [ind, Matrix.of_apply]
          split_ifs
          exacts [le_rfl, hy.1]
        · have h1 := hy.2
          rw [hy1, le_div_iff₀ hN] at h1
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          nlinarith [hy.1]
    exact cycle_Phic_poly β E' y t hsub
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y1 := ⟨le_rfl, hy10.le⟩
  have heq : (fun y => Real.log (Phic β ℓ (ind E' y) t))
      =ᶠ[𝓝[Set.Ici 0] 0] fun y => Real.log (Q y) := by
    filter_upwards [Icc_mem_nhdsGE hy10] with y hy
    rw [hPQ y hy]
  unfold coef
  rw [heq.iteratedDerivWithin_eq (by rw [hPQ 0 h0mem]),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hsm Set.self_mem_Ici]
  exact hval

end

/-! ### The path -/

def pathE : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 1)}

theorem path_mem_E (p q : Fin 3) : (p, q) ∈ pathE ↔
    (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by
  simp [pathE]

theorem path_noloop (p q : Fin 3) (h : (p, q) ∈ pathE) : q ≠ p := by
  revert p q
  unfold pathE
  decide

def pathLs (k k' : Fin 5) : Finset (Slot (Fin 3) 4) := {(0, k, 1), (1, k', 0)}

def pathRs (k k' : Fin 5) : Finset (Slot (Fin 3) 4) := {(1, k, 2), (2, k', 1)}

def pathUs (k0 k1 k2 k3 : Fin 5) : Finset (Slot (Fin 3) 4) :=
  {(0, k0, 1), (1, k1, 0), (1, k2, 2), (2, k3, 1)}

theorem path_allL (k k' : Fin 5) (P : Slot (Fin 3) 4 → Prop) :
    (∀ a ∈ pathLs k k', P a) ↔ P (0, k, 1) ∧ P (1, k', 0) := by
  simp [pathLs]

theorem path_allR (k k' : Fin 5) (P : Slot (Fin 3) 4 → Prop) :
    (∀ a ∈ pathRs k k', P a) ↔ P (1, k, 2) ∧ P (2, k', 1) := by
  simp [pathRs]

theorem path_allU (k0 k1 k2 k3 : Fin 5) (P : Slot (Fin 3) 4 → Prop) :
    (∀ a ∈ pathUs k0 k1 k2 k3, P a)
      ↔ P (0, k0, 1) ∧ P (1, k1, 0) ∧ P (1, k2, 2) ∧ P (2, k3, 1) := by
  simp [pathUs]

theorem path_isSpecL (k k' : Fin 5) : IsSpec (pathLs k k') := by
  refine ⟨⟨(0, k, 1), by simp [pathLs]⟩, le_trans (Finset.card_insert_le _ _) (by simp), ?_, ?_⟩
  · intro a ha b hb h1 _
    simp only [pathLs, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first
        | rfl
        | exact absurd h1 (by simp)
  · intro u hu v hv
    have h : ∀ w ∈ sverts (pathLs k k'), w = 0 ∨ w = 1 := by
      intro w hw
      simp [sverts, pathLs] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl) <;> simp
    rcases h u hu with rfl | rfl <;> rcases h v hv with rfl | rfl
    · exact .refl
    · exact .single ⟨(0, k, 1), by simp [pathLs], rfl, rfl⟩
    · exact .single ⟨(1, k', 0), by simp [pathLs], rfl, rfl⟩
    · exact .refl

theorem path_isSpecR (k k' : Fin 5) : IsSpec (pathRs k k') := by
  refine ⟨⟨(1, k, 2), by simp [pathRs]⟩, le_trans (Finset.card_insert_le _ _) (by simp), ?_, ?_⟩
  · intro a ha b hb h1 _
    simp only [pathRs, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first
        | rfl
        | exact absurd h1 (by simp [Fin.ext_iff])
  · intro u hu v hv
    have h : ∀ w ∈ sverts (pathRs k k'), w = 1 ∨ w = 2 := by
      intro w hw
      simp [sverts, pathRs] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl) <;> simp
    rcases h u hu with rfl | rfl <;> rcases h v hv with rfl | rfl
    · exact .refl
    · exact .single ⟨(1, k, 2), by simp [pathRs], rfl, rfl⟩
    · exact .single ⟨(2, k', 1), by simp [pathRs], rfl, rfl⟩
    · exact .refl

theorem path_isSpecU (k0 k1 k2 k3 : Fin 5) (h : k1 ≠ k2) :
    IsSpec (pathUs k0 k1 k2 k3) := by
  have m0 : ((0, k0, 1) : Slot (Fin 3) 4) ∈ pathUs k0 k1 k2 k3 := by simp [pathUs]
  have m1 : ((1, k1, 0) : Slot (Fin 3) 4) ∈ pathUs k0 k1 k2 k3 := by simp [pathUs]
  have m2 : ((1, k2, 2) : Slot (Fin 3) 4) ∈ pathUs k0 k1 k2 k3 := by simp [pathUs]
  have m3 : ((2, k3, 1) : Slot (Fin 3) 4) ∈ pathUs k0 k1 k2 k3 := by simp [pathUs]
  refine ⟨⟨_, m0⟩, ?_, ?_, ?_⟩
  · refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  · intro a ha b hb h1 h2
    simp only [pathUs, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd h2 h
        | exact absurd h2.symm h
        | exact absurd h1 (by simp [Fin.ext_iff])
  · intro u _ v _
    let step : Fin 3 → Fin 3 → Prop := fun p q =>
      ∃ a ∈ pathUs k0 k1 k2 k3, a.1 = p ∧ a.2.2 = q
    have hto : ∀ w : Fin 3, Relation.ReflTransGen step w 1 := by
      intro w
      fin_cases w
      · exact .single ⟨_, m0, rfl, rfl⟩
      · exact .refl
      · exact .single ⟨_, m3, rfl, rfl⟩
    have hfrom : ∀ w : Fin 3, Relation.ReflTransGen step 1 w := by
      intro w
      fin_cases w
      · exact .single ⟨_, m1, rfl, rfl⟩
      · exact .refl
      · exact .single ⟨_, m2, rfl, rfl⟩
    exact (hto u).trans (hfrom v)

def pathL (k k' : Fin 5) : Spec (Fin 3) 4 := ⟨pathLs k k', path_isSpecL k k'⟩

def pathR (k k' : Fin 5) : Spec (Fin 3) 4 := ⟨pathRs k k', path_isSpecR k k'⟩

/-- Every slot of a specification without loops is followed and preceded by one. -/
theorem path_next (S : Spec (Fin 3) 4) (a : Slot (Fin 3) 4) (ha : a ∈ S.1)
    (hne : a.2.2 ≠ a.1) : (∃ b ∈ S.1, b.1 = a.2.2) ∧ ∃ b ∈ S.1, b.2.2 = a.1 := by
  have h1 : a.2.2 ∈ sverts S.1 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have h2 : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have h := S.2.strong _ h1 _ h2
  constructor
  · rcases h.cases_head with h | ⟨c, ⟨b, hb, hbv, _⟩, _⟩
    · exact absurd h hne
    · exact ⟨b, hb, hbv⟩
  · rcases h.cases_tail with h | ⟨c, _, ⟨b, hb, _, hbv⟩⟩
    · exact absurd h.symm hne
    · exact ⟨b, hb, hbv⟩

theorem path_two (S : Spec (Fin 3) 4) (hS : ∀ a ∈ S.1, (a.1, a.2.2) ∈ pathE) :
    2 ≤ S.1.card := by
  obtain ⟨a, ha⟩ := S.2.nonempty
  have hne := path_noloop _ _ (hS a ha)
  obtain ⟨⟨b, hb, hb1⟩, _⟩ := path_next S a ha hne
  refine Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun h => hne ?_⟩
  rw [← hb1, ← h]

theorem path_nonzero (β : ℝ → Measure (ℤ → Bool)) (t : ℝ)
    (F : Finset (Spec (Fin 3) 4)) (h : cycleCo β t pathE F ≠ 0) :
    Consistent F ∧ usedEdges F ⊆ pathE := by
  by_contra hc
  exact h (by rw [cycleCo, edgeWt, ite_eq_right hc, mul_zero])

theorem path_edges (F : Finset (Spec (Fin 3) 4)) (h : usedEdges F ⊆ pathE)
    (S : Spec (Fin 3) 4) (hS : S ∈ F) : ∀ a ∈ S.1, (a.1, a.2.2) ∈ pathE := fun a ha =>
  h (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩, rfl⟩)

theorem path_sub_slots (F : Finset (Spec (Fin 3) 4)) (S : Spec (Fin 3) 4) (hS : S ∈ F) :
    S.1 ⊆ slots F := fun _ ha => Finset.mem_biUnion.mpr ⟨S, hS, ha⟩

theorem path_low (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) (F : Finset (Spec (Fin 3) 4))
    (hF : F.Nonempty) (h : cycleCo β t pathE F ≠ 0) : 2 ≤ (slots F).card := by
  obtain ⟨S, hS⟩ := hF
  exact le_trans (path_two S (path_edges F (path_nonzero β t F h).2 S hS))
    (Finset.card_le_card (path_sub_slots F S hS))

/-- A family with two slots is one two-cycle. -/
theorem path_pairs (F : Finset (Spec (Fin 3) 4)) (hu : usedEdges F ⊆ pathE)
    (hc : (slots F).card = 2) :
    (∃ k k', F = {pathL k k'}) ∨ ∃ k k', F = {pathR k k'} := by
  have hne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [slots] at hc
  obtain ⟨S, hS⟩ := hne
  have heq : ∀ T ∈ F, T.1 = slots F := fun T hT =>
    Finset.eq_of_subset_of_card_le (path_sub_slots F T hT)
      (by rw [hc]; exact path_two T (path_edges F hu T hT))
  have hF : F = {S} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hS, fun T hT => Subtype.ext (by rw [heq T hT, heq S hS])⟩
  have hE := path_edges F hu S hS
  have hS2 : S.1.card = 2 := by rw [heq S hS, hc]
  obtain ⟨a, ha⟩ := S.2.nonempty
  have hne := path_noloop _ _ (hE a ha)
  obtain ⟨⟨b, hb, hb1⟩, ⟨b', hb', hb'2⟩⟩ := path_next S a ha hne
  have hab : a ≠ b := fun h => hne (by rw [← hb1, ← h])
  have hpair : S.1 = {a, b} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS2, Finset.card_pair hab])
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hbb : b' = b := by
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hb'
    rcases hb' with rfl | h
    · exact absurd hb'2 hne
    · exact h
  rw [hbb] at hb'2
  have hEa := hE a ha
  obtain ⟨u, k, v⟩ := a
  obtain ⟨u', k', v'⟩ := b
  dsimp only at hb1 hb'2 hEa
  subst hb1 hb'2
  rw [path_mem_E] at hEa
  rcases hEa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨k, k', hF.trans (congrArg _ (Subtype.ext ?_))⟩
    exact hpair
  · refine Or.inl ⟨k', k, hF.trans (congrArg _ (Subtype.ext ?_))⟩
    exact hpair.trans (Finset.pair_comm _ _)
  · refine Or.inr ⟨k, k', hF.trans (congrArg _ (Subtype.ext ?_))⟩
    exact hpair
  · refine Or.inr ⟨k', k, hF.trans (congrArg _ (Subtype.ext ?_))⟩
    exact hpair.trans (Finset.pair_comm _ _)

/-! ### The bits of the three sites -/

/-- An event on the three bits `-2`, `-1`, `0` of one site. -/
def pathEv (f : Bool → Bool → Bool → Bool) : Set (ℤ → Bool) :=
  {c | f (c (-2)) (c (-1)) (c 0) = true}

theorem path_meas3 : Measurable fun c : ℤ → Bool => (c (-2), c (-1), c 0) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem path_measEv (f : Bool → Bool → Bool → Bool) : MeasurableSet (pathEv f) :=
  path_meas3 (MeasurableSet.of_discrete (s := {p : Bool × Bool × Bool | f p.1 p.2.1 p.2.2 = true}))

/-- The weight of the values `x` of the three bits `-2`, `-1`, `0` of one site. -/
noncomputable def pathW (μ : Measure (ℤ → Bool)) (x : Bool × Bool × Bool) : ℝ :=
  μ.real {c | (c (-2), c (-1), c 0) = x}

theorem path_ev (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ]
    (f : Bool → Bool → Bool → Bool) :
    (μ (pathEv f)).toReal
      = ∑ x : Bool × Bool × Bool, if f x.1 x.2.1 x.2.2 then pathW μ x else 0 := by
  set g : (ℤ → Bool) → Bool × Bool × Bool := fun c => (c (-2), c (-1), c 0) with hg
  have hpre : pathEv f = g ⁻¹' ((Finset.univ.filter fun x : Bool × Bool × Bool =>
      f x.1 x.2.1 x.2.2 = true : Finset _) : Set (Bool × Bool × Bool)) := by
    ext c
    simp [pathEv, hg]
  rw [← measureReal_def, hpre,
    ← sum_measureReal_preimage_singleton _ (fun y _ => path_meas3 (MeasurableSet.of_discrete
      (s := {y}))), Finset.sum_filter]
  rfl

/-- The weights under the law of the walk. -/
theorem path_W_arw {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) (x : Bool × Bool × Bool) :
    pathW (arwSite s t) x = (if x.1 then s else 1 - s)
      * ((if x.2.1 then s else 1 - s) * (if x.2.2 then tilt s t else 1 - tilt s t)) := by
  obtain ⟨a, b, d⟩ := x
  have hq := tilt_mem hs hs1 t
  have hset : {c : ℤ → Bool | (c (-2), c (-1), c 0) = (a, b, d)}
      = Set.pi (({-2, -1, 0} : Finset ℤ) : Set ℤ)
        (fun k => if k = 0 then {d} else if k = -1 then {b} else {a}) := by
    ext c
    simp
  rw [pathW, measureReal_def, hset, arwSite,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_insert (by decide), Finset.prod_pair (show (-1 : ℤ) ≠ 0 by decide),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ -1 by decide,
    show (-1 : ℤ) ≠ 0 by decide, ite_false, ite_true]
  rw [coin_toReal hs.le hs1.le, coin_toReal hs.le hs1.le, coin_toReal hq.1 hq.2]

/-- `k < r(1)`. -/
def pathI (k : Fin 5) (b d : Bool) : Bool :=
  decide ((k.val : ℤ) < 1 + (if b then 1 else 0) - (if d then 1 else 0))

/-- `k < r(2)`. -/
def pathJ (k : Fin 5) (a d : Bool) : Bool :=
  decide ((k.val : ℤ) < 2 + (if a then 1 else 0) - (if d then 1 else 0))

theorem path_rr1 (b : Bits (Fin 3)) (i : Fin 3) (k : Fin 5) :
    (k.val : ℤ) < rr b i 1 ↔ pathI k (b i (-1)) (b i 0) = true := by
  simp [rr, pathI]

theorem path_rr2 (b : Bits (Fin 3)) (i : Fin 3) (k : Fin 5) :
    (k.val : ℤ) < rr b i 2 ↔ pathJ k (b i (-2)) (b i 0) = true := by
  simp [rr, pathJ]

/-- The probability that `r(1) > k` at one site. -/
noncomputable def pathP (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) (k : Fin 5) : ℝ :=
  (β t {c | (k.val : ℤ) < cycleR c}).toReal

theorem path_P (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) (k : Fin 5) :
    (β t (pathEv fun _ b d => pathI k b d)).toReal = pathP β t k := by
  unfold pathP
  congr 2
  ext c
  simp [pathEv, pathI, cycleR]

theorem path_bitP (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (t : ℝ) (F : Finset (Spec (Fin 3) 4))
    (f0 f1 f2 : Bool → Bool → Bool → Bool)
    (h : ∀ b : Bits (Fin 3),
      (∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)) ↔
        b 0 ∈ pathEv f0 ∧ b 1 ∈ pathEv f1 ∧ b 2 ∈ pathEv f2) :
    bitP β F t = (β t (pathEv f0)).toReal
      * (β t (pathEv f1)).toReal * (β t (pathEv f2)).toReal := by
  have hset : {b : Bits (Fin 3) | ∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)}
      = Set.pi ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
          (fun i => pathEv (![f0, f1, f2] i)) := by
    ext b
    rw [Set.mem_ofPred_eq, h b, Set.mem_pi]
    constructor
    · intro hb i _
      fin_cases i
      exacts [hb.1, hb.2.1, hb.2.2]
    · intro hb
      exact ⟨hb 0 (by simp), hb 1 (by simp), hb 2 (by simp)⟩
  unfold bitP bitsT
  rw [hset, Measure.infinitePi_pi _ (fun i _ => path_measEv _), ENNReal.toReal_prod,
    Fin.prod_univ_three]
  rfl

theorem path_slots1 (S : Spec (Fin 3) 4) : slots {S} = S.1 := by
  simp [slots]

/-- The weight of a single two-cycle on the edge `{0, 1}`. -/
theorem path_coL (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (t : ℝ) (k k' : Fin 5) :
    cycleCo β t pathE {pathL k k'} = -(pathP β t k * pathP β t k')
      ∧ usedEdges {pathL k k'} = {(0, 1), (1, 0)} ∧ (slots {pathL k k'}).card = 2 := by
  have hsl : slots {pathL k k'} = pathLs k k' := path_slots1 _
  have hu : usedEdges {pathL k k'} = {(0, 1), (1, 0)} := by
    unfold usedEdges
    rw [hsl]
    simp [pathLs]
  have hc : Consistent {pathL k k'} := by
    intro a ha b hb h1 h2
    rw [hsl] at ha hb
    exact congrArg (fun a => a.2.2) ((path_isSpecL k k').slot_inj a ha b hb h1 h2)
  refine ⟨?_, hu, by rw [hsl]; exact Finset.card_pair (by simp)⟩
  have hsubE : usedEdges {pathL k k'} ⊆ pathE := by
    rw [hu]
    unfold pathE
    decide
  have h0 : nin (pathLs k k') 0 = 1 := by
    simp [nin, pathLs, Finset.filter_insert, Finset.filter_singleton]
  have h1 : nin (pathLs k k') 1 = 1 := by
    simp [nin, pathLs, Finset.filter_insert, Finset.filter_singleton]
  have hb : bitP β {pathL k k'} t = pathP β t k * pathP β t k' := by
    rw [path_bitP β t _ (fun _ b d => pathI k b d) (fun _ b d => pathI k' b d)
      (fun _ _ _ => true), path_P, path_P]
    · have : pathEv (fun _ _ _ => true) = Set.univ := by
        ext c
        simp [pathEv]
      rw [this, measure_univ, ENNReal.toReal_one, mul_one]
    · intro b
      simp only [Finset.mem_singleton, forall_eq]
      change (∀ a ∈ pathLs k k', (a.2.1.val : ℤ) < rr b a.1 (nin (pathLs k k') a.1)) ↔ _
      simp only [path_allL]
      rw [h0, h1, path_rr1, path_rr1]
      simp [pathEv]
  rw [cycleCo, edgeWt, ite_eq_left ⟨hc, hsubE⟩, hb, Finset.card_singleton, pow_one, neg_one_mul]

theorem path_coR (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (t : ℝ) (k k' : Fin 5) :
    cycleCo β t pathE {pathR k k'} = -(pathP β t k * pathP β t k')
      ∧ usedEdges {pathR k k'} = {(1, 2), (2, 1)} ∧ (slots {pathR k k'}).card = 2 := by
  have hsl : slots {pathR k k'} = pathRs k k' := path_slots1 _
  have hu : usedEdges {pathR k k'} = {(1, 2), (2, 1)} := by
    unfold usedEdges
    rw [hsl]
    simp [pathRs]
  have hc : Consistent {pathR k k'} := by
    intro a ha b hb h1 h2
    rw [hsl] at ha hb
    exact congrArg (fun a => a.2.2) ((path_isSpecR k k').slot_inj a ha b hb h1 h2)
  refine ⟨?_, hu, by rw [hsl]; exact Finset.card_pair (by simp)⟩
  have hsubE : usedEdges {pathR k k'} ⊆ pathE := by
    rw [hu]
    unfold pathE
    decide
  have h1 : nin (pathRs k k') 1 = 1 := by
    simp [nin, pathRs, Finset.filter_insert, Finset.filter_singleton]
  have h2 : nin (pathRs k k') 2 = 1 := by
    simp [nin, pathRs, Finset.filter_insert, Finset.filter_singleton]
  have hb : bitP β {pathR k k'} t = pathP β t k * pathP β t k' := by
    rw [path_bitP β t _ (fun _ _ _ => true) (fun _ b d => pathI k b d)
      (fun _ b d => pathI k' b d), path_P, path_P]
    · have : pathEv (fun _ _ _ => true) = Set.univ := by
        ext c
        simp [pathEv]
      rw [this, measure_univ, ENNReal.toReal_one, one_mul]
    · intro b
      simp only [Finset.mem_singleton, forall_eq]
      change (∀ a ∈ pathRs k k', (a.2.1.val : ℤ) < rr b a.1 (nin (pathRs k k') a.1)) ↔ _
      simp only [path_allR]
      rw [h1, h2, path_rr1, path_rr1]
      simp [pathEv]
  rw [cycleCo, edgeWt, ite_eq_left ⟨hc, hsubE⟩, hb, Finset.card_singleton, pow_one, neg_one_mul]

private theorem path_sum_P {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) :
    ∑ k : Fin 5 × Fin 5, pathP (arwSite s) t k.1 * pathP (arwSite s) t k.2 = (1 + s - tilt s t) ^ 2 := by
  have h : ∑ k : Fin 5, pathP (arwSite s) t k = 1 + s - tilt s t := cycle_alpha hs hs1 t
  rw [Fintype.sum_prod_type, sq, ← h, Finset.sum_mul_sum]

/-- `a₂(E') = -α² (the number of edges of the path inside `E'`)`. -/
private theorem path_a2 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ)
    (E' : Finset (Fin 3 × Fin 3)) :
    pathA (arwSite s) t pathE E' 2 4 = -(1 + s - tilt s t) ^ 2 *
      ((if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0)
        + (if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0)) := by
  set L : Finset (Finset (Spec (Fin 3) 4)) :=
    Finset.univ.image fun k : Fin 5 × Fin 5 => {pathL k.1 k.2} with hL
  set R : Finset (Finset (Spec (Fin 3) 4)) :=
    Finset.univ.image fun k : Fin 5 × Fin 5 => {pathR k.1 k.2} with hR
  set f : Finset (Spec (Fin 3) 4) → ℝ := fun F =>
    if usedEdges F ⊆ E' then cycleCo (arwSite s) t pathE F else 0 with hf
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro F h1 h2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp h2
    have h3 := congrArg usedEdges h
    rw [(path_coL (arwSite s) t k.1 k.2).2.1, (path_coR (arwSite s) t j.1 j.2).2.1] at h3
    exact absurd h3 (by decide)
  have hmain : pathA (arwSite s) t pathE E' 2 4 = ∑ F ∈ L ∪ R, f F := by
    unfold pathA
    symm
    refine Finset.sum_subset ?_ ?_
    · intro F hF
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rcases Finset.mem_union.mp hF with h | h
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact (path_coL (arwSite s) t k.1 k.2).2.2
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact (path_coR (arwSite s) t k.1 k.2).2.2
    · intro F hF hnot
      change f F = 0
      by_contra h
      apply hnot
      have h' : cycleCo (arwSite s) t pathE F ≠ 0 := by
        intro h0
        exact h (by simp only [hf, h0, ite_self])
      rcases path_pairs F (path_nonzero _ t F h').2 (Finset.mem_filter.mp hF).2 with
        ⟨k, k', rfl⟩ | ⟨k, k', rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(k, k'), Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(k, k'), Finset.mem_univ _, rfl⟩)
  have hinjL : Set.InjOn (fun k : Fin 5 × Fin 5 => ({pathL k.1 k.2} : Finset (Spec (Fin 3) 4)))
      (Finset.univ : Finset (Fin 5 × Fin 5)) := by
    intro k _ j _ h
    have h1 : pathLs k.1 k.2 = pathLs j.1 j.2 :=
      congrArg Subtype.val (Finset.singleton_injective h)
    have h2 : (0, k.1, 1) ∈ pathLs j.1 j.2 := h1 ▸ by simp [pathLs]
    have h3 : (1, k.2, 0) ∈ pathLs j.1 j.2 := h1 ▸ by simp [pathLs]
    simp [pathLs] at h2 h3
    exact Prod.ext h2 h3
  have hinjR : Set.InjOn (fun k : Fin 5 × Fin 5 => ({pathR k.1 k.2} : Finset (Spec (Fin 3) 4)))
      (Finset.univ : Finset (Fin 5 × Fin 5)) := by
    intro k _ j _ h
    have h1 : pathRs k.1 k.2 = pathRs j.1 j.2 :=
      congrArg Subtype.val (Finset.singleton_injective h)
    have h2 : (1, k.1, 2) ∈ pathRs j.1 j.2 := h1 ▸ by simp [pathRs]
    have h3 : (2, k.2, 1) ∈ pathRs j.1 j.2 := h1 ▸ by simp [pathRs]
    simp [pathRs, Fin.ext_iff] at h2 h3
    exact Prod.ext (Fin.ext h2) (Fin.ext h3)
  rw [hmain, Finset.sum_union hdis, hL, hR, Finset.sum_image hinjL, Finset.sum_image hinjR]
  have hsum : ∀ (c : Prop) [Decidable c], (∑ k : Fin 5 × Fin 5,
      if c then -(pathP (arwSite s) t k.1 * pathP (arwSite s) t k.2) else 0)
        = -(1 + s - tilt s t) ^ 2 * (if c then 1 else 0) := by
    intro c _
    split_ifs
    · rw [Finset.sum_neg_distrib, path_sum_P hs hs1, mul_one]
    · simp
  have eL : ∀ k : Fin 5 × Fin 5, f {pathL k.1 k.2} =
      if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E'
        then -(pathP (arwSite s) t k.1 * pathP (arwSite s) t k.2) else 0 := by
    intro k
    simp only [hf]
    rw [(path_coL (arwSite s) t k.1 k.2).1, (path_coL (arwSite s) t k.1 k.2).2.1]
  have eR : ∀ k : Fin 5 × Fin 5, f {pathR k.1 k.2} =
      if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E'
        then -(pathP (arwSite s) t k.1 * pathP (arwSite s) t k.2) else 0 := by
    intro k
    simp only [hf]
    rw [(path_coR (arwSite s) t k.1 k.2).1, (path_coR (arwSite s) t k.1 k.2).2.1]
  simp only [eL, eR]
  rw [hsum, hsum, mul_add]

/-! ### The families which use all four edges -/

/-- The families built from the two two-cycles and their union with exactly these four slots. -/
noncomputable def pathFam (k0 k1 k2 k3 : Fin 5) : Finset (Finset (Spec (Fin 3) 4)) :=
  if h : k1 ≠ k2 then
    ({pathL k0 k1, pathR k2 k3, ⟨pathUs k0 k1 k2 k3, path_isSpecU k0 k1 k2 k3 h⟩} :
      Finset (Spec (Fin 3) 4)).powerset.filter fun F => slots F = pathUs k0 k1 k2 k3
  else ∅

theorem path_used_U (F : Finset (Spec (Fin 3) 4)) (k0 k1 k2 k3 : Fin 5)
    (h : slots F = pathUs k0 k1 k2 k3) : usedEdges F = pathE := by
  unfold usedEdges
  rw [h]
  simp [pathUs, pathE]

theorem path_card_U (k0 k1 k2 k3 : Fin 5) (h : k1 ≠ k2) :
    (pathUs k0 k1 k2 k3).card = 4 := by
  unfold pathUs
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp [h]),
    Finset.card_pair (by simp)]

theorem path_fam_sum (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (t : ℝ) (k0 k1 k2 k3 : Fin 5)
    (h : k1 ≠ k2) :
    ∑ F ∈ pathFam k0 k1 k2 k3, cycleCo β t pathE F
      = (pathP β t k0 * pathP β t k3) * ∑ x : Bool × Bool × Bool, pathW (β t) x *
          (((if pathI k1 x.2.1 x.2.2 && pathI k2 x.2.1 x.2.2 then (1 : ℤ) else 0)
            - (if pathJ k1 x.1 x.2.2 && pathJ k2 x.1 x.2.2
                && !pathI k1 x.2.1 x.2.2 && !pathI k2 x.2.1 x.2.2 then 1 else 0) : ℤ) : ℝ) := by
  set A := pathL k0 k1 with hA
  set B := pathR k2 k3 with hB
  set C : Spec (Fin 3) 4 := ⟨pathUs k0 k1 k2 k3, path_isSpecU k0 k1 k2 k3 h⟩ with hC
  have hAU : pathLs k0 k1 ⊆ pathUs k0 k1 k2 k3 := by
    intro a ha
    simp only [pathLs, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [pathUs]
  have hBU : pathRs k2 k3 ⊆ pathUs k0 k1 k2 k3 := by
    intro a ha
    simp only [pathRs, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [pathUs]
  have hABU : pathLs k0 k1 ∪ pathRs k2 k3 = pathUs k0 k1 k2 k3 := by
    ext a
    simp only [pathLs, pathRs, pathUs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have m2 : ((1, k2, 2) : Slot (Fin 3) 4) ∉ pathLs k0 k1 := by
    simp [pathLs, Fin.ext_iff]
  have m0 : ((0, k0, 1) : Slot (Fin 3) 4) ∉ pathRs k2 k3 := by
    simp [pathRs, Fin.ext_iff]
  have nA : slots {A} ≠ pathUs k0 k1 k2 k3 := by
    rw [path_slots1]
    intro e
    change pathLs k0 k1 = _ at e
    exact m2 (by rw [e]; simp [pathUs])
  have nB : slots {B} ≠ pathUs k0 k1 k2 k3 := by
    rw [path_slots1]
    intro e
    change pathRs k2 k3 = _ at e
    exact m0 (by rw [e]; simp [pathUs])
  have n0 : slots (∅ : Finset (Spec (Fin 3) 4)) ≠ pathUs k0 k1 k2 k3 := by
    intro e
    have : ((0, k0, 1) : Slot (Fin 3) 4) ∈ slots (∅ : Finset (Spec (Fin 3) 4)) := by
      rw [e]; simp [pathUs]
    simp [slots] at this
  have yC : slots {C} = pathUs k0 k1 k2 k3 := path_slots1 _
  have yAB : slots {A, B} = pathUs k0 k1 k2 k3 := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    exact hABU
  have yAC : slots {A, C} = pathUs k0 k1 k2 k3 := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_eq_right.mpr hAU
  have yBC : slots {B, C} = pathUs k0 k1 k2 k3 := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_eq_right.mpr hBU
  have yABC : slots {A, B, C} = pathUs k0 k1 k2 k3 := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    change pathLs k0 k1 ∪ (pathRs k2 k3 ∪ pathUs k0 k1 k2 k3) = _
    rw [Finset.union_eq_right.mpr hBU, Finset.union_eq_right.mpr hAU]
  have ne_of : ∀ {S T : Spec (Fin 3) 4} (a : Slot (Fin 3) 4), a ∈ T.1 → a ∉ S.1 → S ≠ T :=
    fun a h1 h2 e => h2 (e ▸ h1)
  have dAB : A ≠ B := ne_of (1, k2, 2) (by simp [hB, pathR, pathRs]) m2
  have dAC : A ≠ C := ne_of (1, k2, 2) (by simp [hC, pathUs]) m2
  have dBC : B ≠ C := ne_of (0, k0, 1) (by simp [hC, pathUs]) m0
  have hsum : ∑ F ∈ pathFam k0 k1 k2 k3, cycleCo β t pathE F
      = cycleCo β t pathE {C} + cycleCo β t pathE {A, B}
        + cycleCo β t pathE {A, C} + cycleCo β t pathE {B, C}
        + cycleCo β t pathE {A, B, C} := by
    unfold pathFam
    rw [dite_eq_left h, Finset.sum_filter, ← hA, ← hB, ← hC,
      Finset.sum_powerset_insert (s := {B, C}) (a := A)
        (by rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨dAB, dAC⟩)]
    have one : ∀ f : Finset (Spec (Fin 3) 4) → ℝ,
        ∑ u ∈ ({C} : Finset (Spec (Fin 3) 4)).powerset, f u = f ∅ + f {C} := by
      intro f
      rw [← insert_empty_eq C, Finset.sum_powerset_insert (Finset.notMem_empty C),
        Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Finset.sum_powerset_insert (s := {C}) (a := B) (Finset.notMem_singleton.mpr dBC),
      one, insert_empty_eq]
    rw [ite_eq_right n0, ite_eq_left yC, ite_eq_right nB, ite_eq_left yBC,
      ite_eq_right nA, ite_eq_left yAC,
      ite_eq_left yAB,
      ite_eq_left yABC]
    ring
  have hco : ∀ F : Finset (Spec (Fin 3) 4), slots F = pathUs k0 k1 k2 k3 →
      cycleCo β t pathE F = (-1 : ℝ) ^ F.card * bitP β F t := by
    intro F hF
    have hc : Consistent F ∧ usedEdges F ⊆ pathE := by
      refine ⟨fun a ha b hb h1 h2 => ?_, (path_used_U F _ _ _ _ hF).le⟩
      rw [hF] at ha hb
      exact congrArg (fun a => a.2.2) ((path_isSpecU k0 k1 k2 k3 h).slot_inj a ha b hb h1 h2)
    rw [cycleCo, edgeWt, ite_eq_left hc]
  -- the numbers of chosen arrows
  have a0 : nin A.1 0 = 1 := by
    simp [hA, pathL, nin, pathLs, Finset.filter_insert, Finset.filter_singleton]
  have a1 : nin A.1 1 = 1 := by
    simp [hA, pathL, nin, pathLs, Finset.filter_insert, Finset.filter_singleton]
  have b1 : nin B.1 1 = 1 := by
    simp [hB, pathR, nin, pathRs, Finset.filter_insert, Finset.filter_singleton]
  have b2 : nin B.1 2 = 1 := by
    simp [hB, pathR, nin, pathRs, Finset.filter_insert, Finset.filter_singleton]
  have c0 : nin C.1 0 = 1 := by
    simp [hC, nin, pathUs, Finset.filter_insert, Finset.filter_singleton]
  have c2 : nin C.1 2 = 1 := by
    simp [hC, nin, pathUs, Finset.filter_insert, Finset.filter_singleton]
  have c1 : nin C.1 1 = 2 := by
    have e : C.1.filter (fun a => a.2.2 = 1) = {(0, k0, 1), (2, k3, 1)} := by
      simp [hC, pathUs, Finset.filter_insert, Finset.filter_singleton]
    rw [nin, e]
    exact Finset.card_pair (by simp)
  -- the conditions on the bits
  set Ok : (Fin 3 → ℤ → Bool) → Spec (Fin 3) 4 → Prop := fun b S =>
    ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1) with hOk
  have okA : ∀ b, Ok b A ↔ pathI k0 (b 0 (-1)) (b 0 0) = true
      ∧ pathI k1 (b 1 (-1)) (b 1 0) = true := by
    intro b
    have e : Ok b A ↔ (k0.val : ℤ) < rr b 0 (nin A.1 0) ∧ (k1.val : ℤ) < rr b 1 (nin A.1 1) := by
      simp only [hOk]
      change (∀ a ∈ pathLs k0 k1, (a.2.1.val : ℤ) < rr b a.1 (nin A.1 a.1)) ↔ _
      simp only [path_allL]
    rw [e, a0, a1, path_rr1, path_rr1]
  have okB : ∀ b, Ok b B ↔ pathI k2 (b 1 (-1)) (b 1 0) = true
      ∧ pathI k3 (b 2 (-1)) (b 2 0) = true := by
    intro b
    have e : Ok b B ↔ (k2.val : ℤ) < rr b 1 (nin B.1 1) ∧ (k3.val : ℤ) < rr b 2 (nin B.1 2) := by
      simp only [hOk]
      change (∀ a ∈ pathRs k2 k3, (a.2.1.val : ℤ) < rr b a.1 (nin B.1 a.1)) ↔ _
      simp only [path_allR]
    rw [e, b1, b2, path_rr1, path_rr1]
  have okC : ∀ b, Ok b C ↔ pathI k0 (b 0 (-1)) (b 0 0) = true
      ∧ pathJ k1 (b 1 (-2)) (b 1 0) = true ∧ pathJ k2 (b 1 (-2)) (b 1 0) = true
      ∧ pathI k3 (b 2 (-1)) (b 2 0) = true := by
    intro b
    have e : Ok b C ↔ (k0.val : ℤ) < rr b 0 (nin C.1 0) ∧ (k1.val : ℤ) < rr b 1 (nin C.1 1)
        ∧ (k2.val : ℤ) < rr b 1 (nin C.1 1) ∧ (k3.val : ℤ) < rr b 2 (nin C.1 2) := by
      simp only [hOk]
      change (∀ a ∈ pathUs k0 k1 k2 k3, (a.2.1.val : ℤ) < rr b a.1 (nin C.1 a.1)) ↔ _
      simp only [path_allU]
    rw [e, c0, c1, c2, path_rr1, path_rr2, path_rr2, path_rr1]
  have hbit : ∀ (F : Finset (Spec (Fin 3) 4)) (f : Bool → Bool → Bool → Bool),
      (∀ b : Bits (Fin 3), (∀ S ∈ F, Ok b S) ↔ pathI k0 (b 0 (-1)) (b 0 0) = true
        ∧ f (b 1 (-2)) (b 1 (-1)) (b 1 0) = true ∧ pathI k3 (b 2 (-1)) (b 2 0) = true) →
      bitP β F t = pathP β t k0 * (β t (pathEv f)).toReal * pathP β t k3 := by
    intro F f hf
    rw [path_bitP β t F (fun _ b d => pathI k0 b d) f (fun _ b d => pathI k3 b d), path_P, path_P]
    intro b
    exact hf b
  have vC := hbit {C} (fun a _ d => pathJ k1 a d && pathJ k2 a d) (fun b => by
    simp only [Finset.mem_singleton, forall_eq, okC, Bool.and_eq_true, and_assoc])
  have vAB := hbit {A, B} (fun _ b d => pathI k1 b d && pathI k2 b d) (fun b => by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, okA, okB,
      Bool.and_eq_true,
      and_assoc])
  have vAC := hbit {A, C} (fun a b d => pathI k1 b d && (pathJ k1 a d && pathJ k2 a d))
    (fun b => by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, okA, okC,
      Bool.and_eq_true]
    exact ⟨fun ⟨⟨h0, h1⟩, _, j1, j2, h3⟩ => ⟨h0, ⟨h1, j1, j2⟩, h3⟩,
      fun ⟨h0, ⟨h1, j1, j2⟩, h3⟩ => ⟨⟨h0, h1⟩, h0, j1, j2, h3⟩⟩)
  have vBC := hbit {B, C} (fun a b d => pathI k2 b d && (pathJ k1 a d && pathJ k2 a d))
    (fun b => by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, okB, okC,
      Bool.and_eq_true]
    exact ⟨fun ⟨⟨h2, _⟩, h0, j1, j2, h3⟩ => ⟨h0, ⟨h2, j1, j2⟩, h3⟩,
      fun ⟨h0, ⟨h2, j1, j2⟩, h3⟩ => ⟨⟨h2, h3⟩, h0, j1, j2, h3⟩⟩)
  have vABC := hbit {A, B, C} (fun a b d => pathI k1 b d && pathI k2 b d
      && (pathJ k1 a d && pathJ k2 a d)) (fun b => by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, okA, okB, okC,
      Bool.and_eq_true]
    exact ⟨fun ⟨⟨h0, h1⟩, ⟨h2, _⟩, _, j1, j2, h3⟩ => ⟨h0, ⟨⟨h1, h2⟩, j1, j2⟩, h3⟩,
      fun ⟨h0, ⟨⟨h1, h2⟩, j1, j2⟩, h3⟩ => ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h0, j1, j2, h3⟩⟩)
  have card2 : ∀ {S T : Spec (Fin 3) 4}, S ≠ T → ({S, T} : Finset _).card = 2 :=
    fun h => Finset.card_pair h
  have card3 : ({A, B, C} : Finset (Spec (Fin 3) 4)).card = 3 :=
    Finset.card_eq_three.mpr ⟨A, B, C, dAB, dAC, dBC, rfl⟩
  rw [hsum, hco _ yC, hco _ yAB, hco _ yAC, hco _ yBC, hco _ yABC, vC, vAB, vAC, vBC, vABC,
    Finset.card_singleton, card2 dAB, card2 dAC, card2 dBC, card3]
  simp only [path_ev (β t)]
  set p0 := pathP β t k0
  set p3 := pathP β t k3
  set W := pathW (β t)
  have key : ∀ x : Bool × Bool × Bool,
      W x * (((if pathI k1 x.2.1 x.2.2 && pathI k2 x.2.1 x.2.2 then (1 : ℤ) else 0)
            - (if pathJ k1 x.1 x.2.2 && pathJ k2 x.1 x.2.2
                && !pathI k1 x.2.1 x.2.2 && !pathI k2 x.2.1 x.2.2 then 1 else 0) : ℤ) : ℝ)
        = -(if pathJ k1 x.1 x.2.2 && pathJ k2 x.1 x.2.2 then W x else 0)
          + (if pathI k1 x.2.1 x.2.2 && pathI k2 x.2.1 x.2.2 then W x else 0)
          + (if pathI k1 x.2.1 x.2.2 && (pathJ k1 x.1 x.2.2 && pathJ k2 x.1 x.2.2)
              then W x else 0)
          + (if pathI k2 x.2.1 x.2.2 && (pathJ k1 x.1 x.2.2 && pathJ k2 x.1 x.2.2)
              then W x else 0)
          - (if pathI k1 x.2.1 x.2.2 && pathI k2 x.2.1 x.2.2
              && (pathJ k1 x.1 x.2.2 && pathJ k2 x.1 x.2.2) then W x else 0) := by
    intro x
    cases pathI k1 x.2.1 x.2.2 <;> cases pathI k2 x.2.1 x.2.2 <;>
      cases pathJ k1 x.1 x.2.2 <;> cases pathJ k2 x.1 x.2.2 <;> simp
  rw [Finset.sum_congr rfl fun x _ => key x]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The number of ordered pairs of distinct slots: `r(1)(r(1)-1) - m(m-1)`, `m = r(2) - r(1)`. -/
theorem path_count (a b d : Bool) :
    (∑ k : Fin 5 × Fin 5, if k.1 ≠ k.2 then
        (((if pathI k.1 b d && pathI k.2 b d then (1 : ℤ) else 0)
          - (if pathJ k.1 a d && pathJ k.2 a d && !pathI k.1 b d && !pathI k.2 b d
              then 1 else 0) : ℤ)) else 0)
      = (if b && !d then 2 else 0) - (if a && !b then 2 else 0) := by
  revert a b d
  decide

/-- The families with four slots and all four edges which have a non-zero weight are those of the
`pathFam`. -/
theorem path_four_fam (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (t : ℝ) :
    (∑ F ∈ (Finset.univ : Finset (Spec (Fin 3) 4)).powerset.filter (fun F => (slots F).card = 4),
      if usedEdges F = pathE then cycleCo β t pathE F else 0)
      = ∑ k : (Fin 5 × Fin 5) × (Fin 5 × Fin 5),
          ∑ F ∈ pathFam k.1.1 k.2.1 k.2.2 k.1.2, cycleCo β t pathE F := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Finset (Spec (Fin 3) 4)),
      T = (Finset.univ : Finset (Spec (Fin 3) 4)).powerset.filter (fun F => (slots F).card = 4) :=
    ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨Fam, hFam⟩ : ∃ Fam : (Fin 5 × Fin 5) × (Fin 5 × Fin 5)
        → Finset (Finset (Spec (Fin 3) 4)),
      Fam = fun k => pathFam k.1.1 k.2.1 k.2.2 k.1.2 := ⟨_, rfl⟩
  have hmem : ∀ k F, F ∈ Fam k → k.2.1 ≠ k.2.2 ∧ slots F = pathUs k.1.1 k.2.1 k.2.2 k.1.2 := by
    intro k F hF
    simp only [hFam, pathFam] at hF
    split_ifs at hF with h
    · exact ⟨h, (Finset.mem_filter.mp hF).2⟩
    · simp at hF
  have hdis : ((Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin 5 × Fin 5))) :
      Set ((Fin 5 × Fin 5) × (Fin 5 × Fin 5))).PairwiseDisjoint Fam := by
    intro k _ j _ hkj
    change Disjoint (Fam k) (Fam j)
    rw [Finset.disjoint_left]
    intro F h1 h2
    have e := (hmem k F h1).2.symm.trans (hmem j F h2).2
    have m : ∀ a ∈ pathUs k.1.1 k.2.1 k.2.2 k.1.2, a ∈ pathUs j.1.1 j.2.1 j.2.2 j.1.2 :=
      fun a ha => e ▸ ha
    have h0 := m (0, k.1.1, 1) (by simp [pathUs])
    have h1' := m (1, k.2.1, 0) (by simp [pathUs])
    have h2' := m (1, k.2.2, 2) (by simp [pathUs])
    have h3 := m (2, k.1.2, 1) (by simp [pathUs])
    simp [pathUs] at h0 h1' h2' h3
    exact hkj (Prod.ext (Prod.ext h0 h3) (Prod.ext h1' h2'))
  have hmain : (∑ F ∈ T, if usedEdges F = pathE then cycleCo β t pathE F else 0)
      = ∑ F ∈ Finset.univ.biUnion Fam, cycleCo β t pathE F := by
    have h1 : ∀ F ∈ Finset.univ.biUnion Fam, cycleCo β t pathE F =
        if usedEdges F = pathE then cycleCo β t pathE F else 0 := by
      intro F hF
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hF
      rw [ite_eq_left (path_used_U F _ _ _ _ (hmem k F hk).2)]
    rw [Finset.sum_congr rfl h1]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro F hF
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hF
      rw [hT, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [(hmem k F hk).2]
      exact path_card_U _ _ _ _ (hmem k F hk).1
    · intro F hF hnot
      by_contra hne
      apply hnot
      have hu : usedEdges F = pathE := by
        by_contra hc
        exact hne (ite_eq_right hc)
      rw [ite_eq_left hu] at hne
      have hcons := (path_nonzero _ t F hne).1
      have hc4 : (slots F).card = 4 := by
        rw [hT] at hF
        exact (Finset.mem_filter.mp hF).2
      have hget : ∀ p q : Fin 3, (p, q) ∈ pathE → ∃ k : Fin 5, (p, k, q) ∈ slots F := by
        intro p q hpq
        rw [← hu, usedEdges, Finset.mem_image] at hpq
        obtain ⟨a, ha, h⟩ := hpq
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        exact ⟨a.2.1, ha⟩
      obtain ⟨k0, h0⟩ := hget 0 1 (by decide)
      obtain ⟨k1, h1'⟩ := hget 1 0 (by decide)
      obtain ⟨k2, h2⟩ := hget 1 2 (by decide)
      obtain ⟨k3, h3⟩ := hget 2 1 (by decide)
      have h12 : k1 ≠ k2 := by
        rintro rfl
        have := hcons _ h1' _ h2 rfl rfl
        exact absurd this (by simp)
      have hsl : slots F = pathUs k0 k1 k2 k3 := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [path_card_U _ _ _ _ h12, hc4])
        intro a ha
        simp only [pathUs, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      refine Finset.mem_biUnion.mpr ⟨((k0, k3), (k1, k2)), Finset.mem_univ _, ?_⟩
      simp only [hFam, pathFam]
      rw [dite_eq_left h12, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun S hS => ?_, hsl⟩
      have hsub : S.1 ⊆ pathUs k0 k1 k2 k3 := hsl ▸ path_sub_slots F S hS
      have hE : ∀ a ∈ S.1, a.2.2 ≠ a.1 := fun a ha =>
        path_noloop _ _ (path_edges F hu.le S hS a ha)
      have cases : ∀ a ∈ S.1, a = (0, k0, 1) ∨ a = (1, k1, 0) ∨ a = (1, k2, 2) ∨
          a = (2, k3, 1) := fun a ha => by simpa [pathUs] using hsub ha
      have l01 : (0, k0, 1) ∈ S.1 → (1, k1, 0) ∈ S.1 := by
        intro h
        obtain ⟨b, hb, hb2⟩ := (path_next S _ h (hE _ h)).2
        rcases cases b hb with rfl | rfl | rfl | rfl
        · exact absurd hb2 (by simp)
        · exact hb
        · exact absurd hb2 (by simp)
        · exact absurd hb2 (by simp)
      have l10 : (1, k1, 0) ∈ S.1 → (0, k0, 1) ∈ S.1 := by
        intro h
        obtain ⟨b, hb, hb1⟩ := (path_next S _ h (hE _ h)).1
        rcases cases b hb with rfl | rfl | rfl | rfl
        · exact hb
        · exact absurd hb1 (by simp)
        · exact absurd hb1 (by simp)
        · exact absurd hb1 (by simp)
      have r12 : (1, k2, 2) ∈ S.1 → (2, k3, 1) ∈ S.1 := by
        intro h
        obtain ⟨b, hb, hb1⟩ := (path_next S _ h (hE _ h)).1
        rcases cases b hb with rfl | rfl | rfl | rfl
        · exact absurd hb1 (by simp)
        · exact absurd hb1 (by simp)
        · exact absurd hb1 (by simp)
        · exact hb
      have r21 : (2, k3, 1) ∈ S.1 → (1, k2, 2) ∈ S.1 := by
        intro h
        obtain ⟨b, hb, hb2⟩ := (path_next S _ h (hE _ h)).2
        rcases cases b hb with rfl | rfl | rfl | rfl
        · exact absurd hb2 (by simp)
        · exact absurd hb2 (by simp)
        · exact hb
        · exact absurd hb2 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hL : (0, k0, 1) ∈ S.1
      · by_cases hR : (1, k2, 2) ∈ S.1
        · refine Or.inr (Or.inr (Subtype.ext (Finset.Subset.antisymm hsub fun a ha => ?_)))
          simp only [pathUs, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          exacts [hL, l01 hL, hR, r12 hR]
        · refine Or.inl (Subtype.ext (Finset.Subset.antisymm (fun a ha => ?_) fun a ha => ?_))
          · change a ∈ pathLs k0 k1
            rcases cases a ha with rfl | rfl | rfl | rfl
            · simp [pathLs]
            · simp [pathLs]
            · exact absurd ha hR
            · exact absurd (r21 ha) hR
          · change a ∈ pathLs k0 k1 at ha
            simp only [pathLs, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            exacts [hL, l01 hL]
      · have hR : (1, k2, 2) ∈ S.1 := by
          obtain ⟨a, ha⟩ := S.2.nonempty
          rcases cases a ha with rfl | rfl | rfl | rfl
          exacts [absurd ha hL, absurd (l10 ha) hL, ha, r21 ha]
        refine Or.inr (Or.inl (Subtype.ext (Finset.Subset.antisymm (fun a ha => ?_)
          fun a ha => ?_)))
        · change a ∈ pathRs k2 k3
          rcases cases a ha with rfl | rfl | rfl | rfl
          · exact absurd ha hL
          · exact absurd (l10 ha) hL
          · simp [pathRs]
          · simp [pathRs]
        · change a ∈ pathRs k2 k3 at ha
          simp only [pathRs, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          exacts [hR, r12 hR]
  rw [hmain, Finset.sum_biUnion hdis]
  simp only [hFam]

/-- The part of `a₄` which uses all four edges. -/
private theorem path_full {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) :
    (∑ F ∈ (Finset.univ : Finset (Spec (Fin 3) 4)).powerset.filter (fun F => (slots F).card = 4),
      if usedEdges F = pathE then cycleCo (arwSite s) t pathE F else 0)
      = (1 + s - tilt s t) ^ 2 * (2 * s * (1 - tilt s t) - 2 * s * (1 - s)) := by
  rw [path_four_fam (arwSite s) t]
  set h : Fin 5 × Fin 5 → Bool × Bool × Bool → ℤ := fun k x =>
    (if pathI k.1 x.2.1 x.2.2 && pathI k.2 x.2.1 x.2.2 then (1 : ℤ) else 0)
      - (if pathJ k.1 x.1 x.2.2 && pathJ k.2 x.1 x.2.2
          && !pathI k.1 x.2.1 x.2.2 && !pathI k.2 x.2.1 x.2.2 then 1 else 0) with hh
  have hfam : ∀ k : (Fin 5 × Fin 5) × (Fin 5 × Fin 5),
      ∑ F ∈ pathFam k.1.1 k.2.1 k.2.2 k.1.2, cycleCo (arwSite s) t pathE F
        = (pathP (arwSite s) t k.1.1 * pathP (arwSite s) t k.1.2) *
          ∑ x, pathW (arwSite s t) x * ((if k.2.1 ≠ k.2.2 then h k.2 x else 0 : ℤ) : ℝ) := by
    intro k
    by_cases hk : k.2.1 ≠ k.2.2
    · simp only [ite_eq_left hk, hh]
      exact path_fam_sum (arwSite s) t _ _ _ _ hk
    · have : pathFam k.1.1 k.2.1 k.2.2 k.1.2 = ∅ := by simp only [pathFam, dite_eq_right hk]
      simp [this, hk]
  have hN : ∀ x : Bool × Bool × Bool,
      (∑ k : Fin 5 × Fin 5, ((if k.1 ≠ k.2 then h k x else 0 : ℤ) : ℝ))
        = (if x.2.1 && !x.2.2 then 2 else 0) - (if x.1 && !x.2.1 then 2 else 0) := by
    intro x
    rw [← Int.cast_sum]
    simp only [hh]
    rw [path_count x.1 x.2.1 x.2.2]
    push_cast
    ring
  have hW : ∑ x : Bool × Bool × Bool, pathW (arwSite s t) x *
      ((if x.2.1 && !x.2.2 then (2 : ℝ) else 0) - (if x.1 && !x.2.1 then 2 else 0))
        = 2 * s * (1 - tilt s t) - 2 * s * (1 - s) := by
    simp [path_W_arw hs hs1, Fintype.sum_prod_type]
    ring
  rw [Finset.sum_congr rfl fun k _ => hfam k, Fintype.sum_prod_type]
  dsimp only
  have fin : ∑ i : Fin 5 × Fin 5, ∑ x : Bool × Bool × Bool,
      pathW (arwSite s t) x * ((if i.1 ≠ i.2 then h i x else 0 : ℤ) : ℝ)
        = 2 * s * (1 - tilt s t) - 2 * s * (1 - s) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hN]
    exact hW
  simp only [← Finset.mul_sum] at fin ⊢
  simp only [fin]
  rw [← path_sum_P hs hs1 t]
  exact (Finset.sum_mul _ _ _).symm

/-! ### The signed sum over the subsets of the edges -/

set_option maxRecDepth 20000 in
theorem path_sign_sub (U : Finset (Fin 3 × Fin 3)) (hU : U ⊆ pathE) :
    ∑ E' ∈ pathE.powerset, (if U ⊆ E' then (-1 : ℤ) ^ (pathE.card - E'.card) else 0)
      = if U = pathE then 1 else 0 := by
  have h : ∀ V ∈ pathE.powerset, ∑ E' ∈ pathE.powerset,
      (if V ⊆ E' then (-1 : ℤ) ^ (pathE.card - E'.card) else 0)
        = if V = pathE then 1 else 0 := by
    unfold pathE
    decide
  exact h U (Finset.mem_powerset.mpr hU)

theorem path_sign_sq :
    ∑ E' ∈ pathE.powerset, (-1 : ℤ) ^ (pathE.card - E'.card) *
      ((if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0)
        + (if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0)) ^ 2 = 2 := by
  unfold pathE
  decide

/-- A20 (l.373-378), given the tilt identity. -/
theorem pathCoeff_of (hT : TiltIdentity) : PathCoeff := by
  intro lam hlam s
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    show lam / (1 + lam) < 1
    rw [div_lt_one (by positivity)]
    linarith
  show kappa lam 4 pathE = 2 * s * (1 - s) * (2 - s)
  have hOD : OffDiag pathE := by
    unfold OffDiag pathE
    decide
  obtain ⟨hdiff, hk⟩ := cycle_kappa hT lam hlam pathE hOD 4 4 (by decide) le_rfl
  rw [hk]
  have hsum : (fun t => ∑ E' ∈ pathE.powerset, (-1 : ℝ) ^ (pathE.card - E'.card) *
        coef (fun y => Real.log (Phic (arwSite s) 4 (ind E' y) t)) 4)
      = fun t => (1 + s - tilt s t) ^ 2 * (2 * s * (1 - tilt s t) - 2 * s * (1 - s))
          - (1 + s - tilt s t) ^ 4 := by
    funext t
    set a := 1 + s - tilt s t with ha
    set i : Finset (Fin 3 × Fin 3) → ℤ := fun E' =>
      (if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0)
        + (if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0) with hi
    have h1 : ∀ E' ∈ pathE.powerset, (-1 : ℝ) ^ (pathE.card - E'.card) *
          coef (fun y => Real.log (Phic (arwSite s) 4 (ind E' y) t)) 4
        = (-1 : ℝ) ^ (pathE.card - E'.card) * pathA (arwSite s) t pathE E' 4 4
          - a ^ 4 / 2 * (((-1 : ℤ) ^ (pathE.card - E'.card) * i E' ^ 2 : ℤ) : ℝ) := by
      intro E' hE'
      have h2 : pathA (arwSite s) t pathE E' 2 4 = -a ^ 2 * ((i E' : ℤ) : ℝ) := by
        rw [path_a2 hs0 hs1]
        simp only [hi, ← ha]
        push_cast
        ring
      rw [path_coef (arwSite s) pathE E' (Finset.mem_powerset.mp hE') t
        (path_low (arwSite s) t), h2]
      push_cast
      ring
    have h4 : ∑ E' ∈ pathE.powerset, (-1 : ℝ) ^ (pathE.card - E'.card) *
          pathA (arwSite s) t pathE E' 4 4
        = a ^ 2 * (2 * s * (1 - tilt s t) - 2 * s * (1 - s)) := by
      rw [ha, ← path_full hs0 hs1 t]
      unfold pathA
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases h0 : cycleCo (arwSite s) t pathE F = 0
      · simp [h0]
      have hU := (path_nonzero _ t F h0).2
      have h5 := congrArg (fun z : ℤ => (z : ℝ) * cycleCo (arwSite s) t pathE F)
        (path_sign_sub _ hU)
      simp only [Int.cast_sum, Finset.sum_mul] at h5
      convert h5 using 1
      · refine Finset.sum_congr rfl fun E' _ => ?_
        split_ifs <;> simp
      · split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, h4, ← Finset.mul_sum, ← Int.cast_sum]
    simp only [hi]
    rw [path_sign_sq]
    push_cast
    ring
  have hder : ∑ E' ∈ pathE.powerset, (-1 : ℝ) ^ (pathE.card - E'.card) *
        deriv (fun t => coef (fun y => Real.log (Phic (arwSite s) 4 (ind E' y) t)) 4) 0
      = deriv (fun t => ∑ E' ∈ pathE.powerset, (-1 : ℝ) ^ (pathE.card - E'.card) *
          coef (fun y => Real.log (Phic (arwSite s) 4 (ind E' y) t)) 4) 0 := by
    rw [deriv_fun_sum fun E' hE' => (hdiff E' hE').const_mul _]
    exact Finset.sum_congr rfl fun E' _ => (deriv_const_mul_field _).symm
  refine hder.trans ?_
  rw [hsum]
  have h0 := cycle_tilt_hasDerivAt s
  have hd := (((h0.const_sub (1 + s)).pow 2).mul
    (((h0.const_sub 1).const_mul (2 * s)).sub_const (2 * s * (1 - s)))).sub
    ((h0.const_sub (1 + s)).pow 4)
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply]
  rw [tilt_zero]
  push_cast
  ring

theorem PathCoeff_holds : PathCoeff := pathCoeff_of TiltIdentity_holds

end ArwHighDim
