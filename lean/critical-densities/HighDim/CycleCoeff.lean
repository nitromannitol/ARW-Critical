/-
A21 (l.380-384): one oriented square, degree four.

Put weight `y` on the edges of `E' ⊆ E`. A strongly connected specification with edges in the
directed square uses all four of them, so `Phic = 1` for a proper part `E'`, and for `E' = E` the
lowest term is of degree four: one slot at each corner, of total probability `α(t)^4`.

One part of the argument is not special to the square: `kappa` as the `t`-derivative of the coefficients of
`log Phic`, the coefficient of the lowest degree of `log Phic`, and `α`, `β` with their derivatives.
-/
import HighDim.Pieces
import HighDim.Shared
import HighDim.CutAgree
import HighDim.Violations
import HighDim.Factorization
import HighDim.TiltIdentity

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-! ### `Phic` with weight `y` on the edges of `E` -/

/-- The coefficient of `y ^ (slots F).card` in `Phic β ℓ (ind E y) t`. -/
noncomputable def cycleCo (β : ℝ → Measure (ℤ → Bool)) (t : ℝ) (E : Finset (V × V))
    (F : Finset (Spec V ℓ)) : ℝ :=
  (-1 : ℝ) ^ F.card * edgeWt β t E F

theorem cycle_Phic_poly (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (E : Finset (V × V)) (y t : ℝ) (hsub : Sub (ind E y)) :
    Phic β ℓ (ind E y) t = ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset,
      cycleCo β t E F * y ^ (slots F).card := by
  rw [Phic_eq_sum Violations_holds]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [probI_ind Factorization_holds β E y t hsub, cycleCo, mul_assoc]

/-- The opening step of A19, A20 and A21: `kappa` through the `t`-derivatives of the coefficients
of `log Phic`. -/
theorem cycle_kappa (hT : TiltIdentity) (lam : ℝ) (hlam : 0 < lam) (E : Finset (V × V))
    (hOD : OffDiag E) (ℓ n : ℕ) (hn : n ≠ 0) (hnℓ : n ≤ ℓ) :
    let s := lam / (1 + lam)
    let g : Finset (V × V) → ℝ → ℝ := fun E' t =>
      coef (fun y => Real.log (Phic (arwSite s) ℓ (ind E' y) t)) n
    (∀ E' ∈ E.powerset, DifferentiableAt ℝ (g E') 0) ∧
    kappa lam n E = ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) * deriv (g E') 0 := by
  intro s g
  have h : ∀ E' ∈ E.powerset, DifferentiableAt ℝ (g E') 0 ∧
      coef (fun y => meanW lam (ind E' y)) n = deriv (g E') 0 := by
    intro E' hE'
    have h0 : ∀ i j, 0 ≤ ind E' 1 i j := by
      intro i j
      simp only [ind, Matrix.of_apply]
      split_ifs <;> norm_num
    have h1 : ∀ i, ind E' 1 i i = 0 := by
      intro i
      have : (i, i) ∉ E' := fun h => hOD _ (Finset.mem_powerset.mp hE' h) rfl
      simp [ind, this]
    have h := cutAgree_holds hT lam hlam V (ind E' 1) h0 h1 ℓ n hnℓ
    simp only [← ind_eq_smul, ite_eq_right hn, zero_add] at h
    exact ⟨h.1, h.2.1⟩
  refine ⟨fun E' hE' => (h E' hE').1, ?_⟩
  unfold kappa
  refine Finset.sum_congr rfl fun E' hE' => ?_
  rw [(h E' hE').2]

/-- The coefficient of the lowest degree of `log Phic`. -/
theorem cycle_leading (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (E : Finset (V × V)) (t : ℝ) (n : ℕ) (hn : n ≠ 0)
    (hlow : ∀ F : Finset (Spec V ℓ), F.Nonempty → cycleCo β t E F ≠ 0 → n ≤ (slots F).card) :
    coef (fun y => Real.log (Phic β ℓ (ind E y) t)) n
      = ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset.filter (fun F => (slots F).card = n),
          cycleCo β t E F := by
  set U := (Finset.univ : Finset (Spec V ℓ)).powerset with hU
  set w : Finset (Spec V ℓ) → ℝ := cycleCo β t E with hw
  set a := ∑ F ∈ U.filter (fun F => (slots F).card = n), w F with ha
  set Q : ℝ → ℝ := fun y => ∑ F ∈ U, w F * y ^ (slots F).card with hQ
  set K := ∑ F ∈ U, |w F| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw0 : w ∅ = 1 := by
    have hc : Consistent (∅ : Finset (Spec V ℓ)) ∧ usedEdges (∅ : Finset (Spec V ℓ)) ⊆ E := by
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
  have han : |a| ≤ K := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => abs_nonneg _
  have hQn : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Q y - 1 - a * y ^ n| ≤ K * y ^ (n + 1) := by
    intro y hy
    have e1 : (1 : ℝ) = ∑ F ∈ U, if F = ∅ then w F * y ^ (slots F).card else 0 := by
      rw [Finset.sum_ite_eq' U ∅, ite_eq_left (Finset.empty_mem_powerset _), hw0, hs0, pow_zero,
        one_mul]
    have e2 : a * y ^ n = ∑ F ∈ U, if (slots F).card = n then w F * y ^ (slots F).card else 0 := by
      rw [ha, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ => ?_
      split_ifs with h
      · rw [h]
      · rfl
    rw [e2, e1, hQ, hK, Finset.sum_mul]
    dsimp only
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun F _ => ?_)
    have hR : 0 ≤ |w F| * y ^ (n + 1) := mul_nonneg (abs_nonneg _) (pow_nonneg hy.1 _)
    by_cases h0 : F = ∅
    · subst h0
      rw [ite_eq_left rfl, ite_eq_right (by rw [hs0]; exact hn.symm), sub_self, sub_zero, abs_zero]
      exact hR
    rw [ite_eq_right h0, sub_zero]
    by_cases h1 : (slots F).card = n
    · rw [ite_eq_left h1, sub_self, abs_zero]
      exact hR
    rw [ite_eq_right h1, sub_zero]
    by_cases h2 : w F = 0
    · rw [h2, zero_mul, abs_zero, zero_mul]
    have h3 := hlow F (Finset.nonempty_iff_ne_empty.mpr h0) h2
    rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.1 hy.2 (by omega)) (abs_nonneg _)
  -- the logarithm
  set M := 2 * K with hM
  have hM0 : 0 ≤ M := by positivity
  set δ := min 1 (1 / (2 * (M + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  set H : ℝ → ℝ := fun y => Real.log (Q y) - a * y ^ n with hH
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) δ, |H y| ≤ (2 * M ^ 2 + K) * y ^ (n + 1) := by
    intro y hy
    have hy1 : y ≤ 1 := le_trans hy.2 (min_le_left _ _)
    have h := hQn y ⟨hy.1, hy1⟩
    set u := Q y - 1 with hu
    have huM : |u| ≤ M * y ^ n := by
      have h1 : |a * y ^ n| ≤ K * y ^ n := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
        exact mul_le_mul_of_nonneg_right han (pow_nonneg hy.1 _)
      have h2 : K * y ^ (n + 1) ≤ K * y ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.1 hy1 (by omega)) hK0
      have h3 := abs_add_le (u - a * y ^ n) (a * y ^ n)
      rw [sub_add_cancel] at h3
      rw [hM]
      linarith
    have hMy : M * y ≤ 1 / 2 := by
      have h1 : y ≤ 1 / (2 * (M + 1)) := le_trans hy.2 (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [hy.1]
    have hu2 : |u| ≤ 1 / 2 := by
      have h1 : y ^ n ≤ y := by
        simpa using pow_le_pow_of_le_one hy.1 hy1 (Nat.one_le_iff_ne_zero.mpr hn)
      exact le_trans huM (le_trans (mul_le_mul_of_nonneg_left h1 hM0) hMy)
    have hpos : 0 < 1 + u := by
      have := (abs_le.mp hu2).1
      linarith
    have hlog : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 := Real.one_sub_inv_le_log_of_pos hpos
      have h3 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
        have e : 1 - (1 + u)⁻¹ = u / (1 + u) := by
          rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne']
          ring
        rw [e, le_div_iff₀ hpos]
        have := (abs_le.mp hu2).1
        nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 1 + 2 * u by linarith)]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u]
    have hsq : u ^ 2 ≤ M ^ 2 * y ^ (n + 1) := by
      have h1 : u ^ 2 ≤ (M * y ^ n) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg _) huM 2
      have h2 : (M * y ^ n) ^ 2 = M ^ 2 * y ^ (n + n) := by rw [mul_pow, ← pow_mul, mul_two]
      refine le_trans h1 (h2.le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
      exact pow_le_pow_of_le_one hy.1 hy1 (by omega)
    have hHy : H y = (Real.log (1 + u) - u) + (u - a * y ^ n) := by
      rw [hH, hu]
      dsimp only
      rw [add_sub_cancel]
      ring
    rw [hHy]
    refine le_trans (abs_add_le _ _) ?_
    have := le_trans hlog (mul_le_mul_of_nonneg_left hsq zero_le_two)
    linarith
  have hQ0 : Q 0 ≠ 0 := by
    have h := hQn 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_pow hn, zero_pow (Nat.succ_ne_zero n), mul_zero, mul_zero, sub_zero, abs_nonpos_iff,
      sub_eq_zero] at h
    rw [h]
    exact one_ne_zero
  have hQs : ContDiffAt ℝ n (fun y => Real.log (Q y)) 0 := by
    refine ContDiffAt.log ?_ hQ0
    simp only [hQ]
    exact ContDiffAt.sum fun F _ => contDiffAt_const.mul (contDiffAt_id.pow _)
  have hmono : ContDiffAt ℝ n (fun y : ℝ => a * y ^ n) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow _)
  have hz := iteratedDeriv_eq_zero_of_le_pow H n (hQs.sub hmono) _ δ hδ0 hbound
  have hder : iteratedDeriv n (fun y => Real.log (Q y)) 0 = a * n.factorial := by
    have h1 : iteratedDeriv n H 0
        = iteratedDeriv n (fun y => Real.log (Q y)) 0 - iteratedDeriv n (fun y => a * y ^ n) 0 :=
      iteratedDeriv_fun_sub hQs hmono
    rw [hz, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl] at h1
    linarith
  -- back to `Phic`
  set y1 : ℝ := 1 / ((Fintype.card V : ℝ) + 1) with hy1
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
  have hy10 : 0 < y1 := by positivity
  have hPQ : ∀ y ∈ Set.Icc (0 : ℝ) y1, Phic β ℓ (ind E y) t = Q y := by
    intro y hy
    refine cycle_Phic_poly β E y t (sub_ind E y hy.1 ?_)
    have h1 := hy.2
    rw [hy1, le_div_iff₀ hN] at h1
    nlinarith [hy.1]
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y1 := ⟨le_rfl, hy10.le⟩
  have heq : (fun y => Real.log (Phic β ℓ (ind E y) t))
      =ᶠ[𝓝[Set.Ici 0] 0] fun y => Real.log (Q y) := by
    filter_upwards [Icc_mem_nhdsGE hy10] with y hy
    rw [hPQ y hy]
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold coef
  rw [heq.iteratedDerivWithin_eq (by rw [hPQ 0 h0mem]),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hQs Set.self_mem_Ici, hder,
    mul_div_cancel_right₀ _ hfac]

end

/-! ### One site: `α`, `β` and their derivatives (l.343-355) -/

/-- `r(1)` as a function of the bits of one site. -/
def cycleR (c : ℤ → Bool) : ℤ := 1 + (if c (-1) then 1 else 0) - (if c 0 then 1 else 0)

/-- The law of the two bits which `r(1)` reads. -/
theorem cycle_two_bits {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) (a b : Bool) :
    (arwSite s t {c : ℤ → Bool | c (-1) = a ∧ c 0 = b}).toReal
      = (if a then s else 1 - s) * (if b then tilt s t else 1 - tilt s t) := by
  have hset : {c : ℤ → Bool | c (-1) = a ∧ c 0 = b}
      = Set.pi (({-1, 0} : Finset ℤ) : Set ℤ) (fun k => if k = 0 then {b} else {a}) := by
    ext c
    simp
  have hq := tilt_mem hs hs1 t
  rw [hset, arwSite, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_pair (show (-1 : ℤ) ≠ 0 by decide), ENNReal.toReal_mul]
  simp only [show (-1 : ℤ) ≠ 0 by decide, ite_false, ite_true]
  rw [coin_toReal hs.le hs1.le, coin_toReal hq.1 hq.2]

/-- `β(t) = P_t(r(1) = 2)`. -/
theorem cycle_beta {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) :
    (arwSite s t {c | (1 : ℤ) < cycleR c}).toReal = s * (1 - tilt s t) := by
  have h : {c : ℤ → Bool | (1 : ℤ) < cycleR c} = {c | c (-1) = true ∧ c 0 = false} := by
    ext c
    simp only [cycleR, Set.mem_ofPred_eq]
    cases c (-1) <;> cases c 0 <;> simp
  rw [h, cycle_two_bits hs hs1]
  simp

/-- `α(t) = E_t r(1)`, written as `P_t(r(1) > 0) + P_t(r(1) > 1)`. -/
theorem cycle_alpha {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (t : ℝ) :
    ∑ k : Fin 5, (arwSite s t {c | (k.val : ℤ) < cycleR c}).toReal = 1 + s - tilt s t := by
  have h0 : (arwSite s t {c | (0 : ℤ) < cycleR c}).toReal = 1 - (1 - s) * tilt s t := by
    have h : {c : ℤ → Bool | (0 : ℤ) < cycleR c} = {c | c (-1) = false ∧ c 0 = true}ᶜ := by
      ext c
      simp only [cycleR, Set.mem_ofPred_eq, Set.mem_compl_iff]
      cases c (-1) <;> cases c 0 <;> simp
    have hm : MeasurableSet {c : ℤ → Bool | c (-1) = false ∧ c 0 = true} := by
      have h : Measurable fun c : ℤ → Bool => (c (-1), c 0) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact h (MeasurableSet.of_discrete (s := {p : Bool × Bool | p.1 = false ∧ p.2 = true}))
    have h2 := probReal_compl_eq_one_sub (μ := arwSite s t) hm
    simp only [measureReal_def] at h2
    rw [h, h2, cycle_two_bits hs hs1]
    simp
  have h2 : ∀ k : ℕ, 2 ≤ k → (arwSite s t {c | (k : ℤ) < cycleR c}).toReal = 0 := by
    intro k hk
    have h : {c : ℤ → Bool | (k : ℤ) < cycleR c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun c hc => ?_
      simp only [cycleR, Set.mem_ofPred_eq] at hc
      split_ifs at hc <;> omega
    rw [h, measure_empty, ENNReal.toReal_zero]
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one]
  rw [h0, cycle_beta hs hs1, h2 2 le_rfl, h2 _ (show 2 ≤ ((3 : Fin 5).val) by decide),
    h2 _ (show 2 ≤ ((4 : Fin 5).val) by decide)]
  ring

theorem cycle_tilt_hasDerivAt (s : ℝ) : HasDerivAt (tilt s) (s * (1 - s)) 0 := by
  have h1 : HasDerivAt (fun t => s * Real.exp t) s 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul s
  have h2 : HasDerivAt (fun t => 1 - s + s * Real.exp t) s 0 := h1.const_add _
  have h3 := h1.div h2 (by rw [Real.exp_zero, mul_one, sub_add_cancel]; exact one_ne_zero)
  have e : (s * (1 - s + s * Real.exp 0) - s * Real.exp 0 * s) / (1 - s + s * Real.exp 0) ^ 2
      = s * (1 - s) := by
    rw [Real.exp_zero, mul_one, sub_add_cancel, one_pow, div_one]
    ring
  rw [e] at h3
  exact h3

/-! ### The square -/

def cycleE : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3), (3, 0)}

theorem cycle_mem_E (p q : Fin 4) : (p, q) ∈ cycleE ↔ q = p + 1 := by
  revert p q
  decide

/-- The specification with slot `k i` at the corner `i`. -/
def cycleS (k : Fin 4 → Fin 5) : Finset (Slot (Fin 4) 4) :=
  Finset.univ.image fun i => (i, k i, i + 1)

theorem cycle_mem_S (k : Fin 4 → Fin 5) (a : Slot (Fin 4) 4) :
    a ∈ cycleS k ↔ ∃ i, (i, k i, i + 1) = a := by
  simp [cycleS]

theorem cycle_card_S (k : Fin 4 → Fin 5) : (cycleS k).card = 4 := by
  rw [cycleS, Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.mp h).1]
  rfl

theorem cycle_round (P : Fin 4 → Prop) (hstep : ∀ v, P v → P (v + 1)) (v0 : Fin 4)
    (h0 : P v0) (i : Fin 4) : P i := by
  have h1 := hstep _ h0
  have h2 := hstep _ h1
  have h3 := hstep _ h2
  have : ∀ v i : Fin 4, i = v ∨ i = v + 1 ∨ i = v + 1 + 1 ∨ i = v + 1 + 1 + 1 := by decide
  rcases this v0 i with rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3]

theorem cycle_isSpec (k : Fin 4 → Fin 5) : IsSpec (cycleS k) := by
  refine ⟨⟨(0, k 0, 0 + 1), (cycle_mem_S k _).mpr ⟨0, rfl⟩⟩, (cycle_card_S k).le, ?_, ?_⟩
  · intro a ha b hb h1 _
    obtain ⟨i, rfl⟩ := (cycle_mem_S k a).mp ha
    obtain ⟨j, rfl⟩ := (cycle_mem_S k b).mp hb
    obtain rfl : i = j := h1
    rfl
  · intro u _ v _
    exact cycle_round (fun v => Relation.ReflTransGen
        (fun p q => ∃ a ∈ cycleS k, a.1 = p ∧ a.2.2 = q) u v)
      (fun v hv => hv.tail ⟨(v, k v, v + 1), (cycle_mem_S k _).mpr ⟨v, rfl⟩, rfl, rfl⟩)
      u Relation.ReflTransGen.refl v

def cycleSpec (k : Fin 4 → Fin 5) : Spec (Fin 4) 4 := ⟨cycleS k, cycle_isSpec k⟩

/-- A specification with edges in the directed square has a slot at every corner. -/
theorem cycle_all (S : Spec (Fin 4) 4) (hS : ∀ a ∈ S.1, a.2.2 = a.1 + 1) :
    ∀ i : Fin 4, ∃ a ∈ S.1, a.1 = i := by
  obtain ⟨a, ha⟩ := S.2.nonempty
  have hne : ∀ v : Fin 4, v + 1 ≠ v := by decide
  have hstep : ∀ v ∈ sverts S.1, (∃ b ∈ S.1, b.1 = v) ∧ v + 1 ∈ sverts S.1 := by
    intro v hv
    have hw : ∃ w ∈ sverts S.1, w ≠ v := by
      by_cases h : a.1 = v
      · refine ⟨a.2.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha), ?_⟩
        rw [hS a ha, h]
        exact hne v
      · exact ⟨a.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha), h⟩
    obtain ⟨w, hw, hwv⟩ := hw
    rcases (S.2.strong v hv w hw).cases_head with h | ⟨c, ⟨b, hb, hbv, _⟩, _⟩
    · exact absurd h.symm hwv
    · refine ⟨⟨b, hb, hbv⟩, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, ?_⟩)⟩
      rw [hS b hb, hbv]
  intro i
  refine (hstep i ?_).1
  exact cycle_round (fun v => v ∈ sverts S.1) (fun v hv => (hstep v hv).2) a.1
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)) i

theorem cycle_four (S : Spec (Fin 4) 4) (hS : ∀ a ∈ S.1, a.2.2 = a.1 + 1) :
    4 ≤ S.1.card := by
  have h : (Finset.univ : Finset (Fin 4)) ⊆ S.1.image fun a => a.1 := by
    intro i _
    exact Finset.mem_image.mpr (cycle_all S hS i)
  exact le_trans (Finset.card_le_card h) Finset.card_image_le

theorem cycle_eq_spec (S : Spec (Fin 4) 4) (hS : ∀ a ∈ S.1, a.2.2 = a.1 + 1)
    (hc : S.1.card = 4) : ∃ k, cycleSpec k = S := by
  choose b hb hbi using cycle_all S hS
  refine ⟨fun i => (b i).2.1, Subtype.ext ?_⟩
  refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) (by
    show S.1.card ≤ (cycleS _).card
    rw [cycle_card_S, hc])
  obtain ⟨i, rfl⟩ := (cycle_mem_S _ c).mp hc'
  have : (i, (b i).2.1, i + 1) = b i := by
    have h2 : (b i).2.2 = i + 1 := by rw [hS _ (hb i), hbi i]
    exact Prod.ext (hbi i).symm (Prod.ext rfl h2.symm)
  rw [this]
  exact hb i

theorem cycle_nin (k : Fin 4 → Fin 5) (j : Fin 4) : nin (cycleS k) j = 1 := by
  have : ∀ i j : Fin 4, i + 1 = j ↔ i = j - 1 := by decide
  unfold nin cycleS
  rw [Finset.filter_image, Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.mp h).1]
  simp only [this, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton]

theorem cycle_bitP (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (k : Fin 4 → Fin 5) (t : ℝ) :
    bitP β {cycleSpec k} t = ∏ i, (β t {c | ((k i).val : ℤ) < cycleR c}).toReal := by
  have hset : {b : Bits (Fin 4) | ∀ S ∈ ({cycleSpec k} : Finset (Spec (Fin 4) 4)), ∀ a ∈ S.1,
        (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)}
      = Set.pi ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
          (fun i => {c : ℤ → Bool | ((k i).val : ℤ) < cycleR c}) := by
    ext b
    have hr : ∀ i, rr b i 1 = cycleR (b i) := fun i => by simp [rr, cycleR]
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Set.mem_pi, Finset.coe_univ,
      Set.mem_univ, true_implies, cycleSpec]
    constructor
    · intro h i
      have h1 := h _ ((cycle_mem_S k _).mpr ⟨i, rfl⟩)
      rwa [cycle_nin, hr] at h1
    · intro h a ha
      obtain ⟨i, rfl⟩ := (cycle_mem_S k a).mp ha
      rw [cycle_nin, hr]
      exact h i
  unfold bitP bitsT
  rw [hset, Measure.infinitePi_pi, ENNReal.toReal_prod]
  intro i _
  have hm : Measurable fun c : ℤ → Bool => (c (-1), c 0) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact hm (MeasurableSet.of_discrete (s := {p : Bool × Bool |
    ((k i).val : ℤ) < 1 + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}))

/-- `log P_t(G_4)` on the directed square: the coefficient of degree four. -/
theorem cycle_square (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (t : ℝ) :
    coef (fun y => Real.log (Phic β 4 (ind cycleE y) t)) 4
      = -(∑ k : Fin 5, (β t {c | (k.val : ℤ) < cycleR c}).toReal) ^ 4 := by
  have hspec : ∀ F : Finset (Spec (Fin 4) 4), cycleCo β t cycleE F ≠ 0 →
      Consistent F ∧ ∀ S ∈ F, ∀ a ∈ S.1, a.2.2 = a.1 + 1 := by
    intro F h
    have h' : Consistent F ∧ usedEdges F ⊆ cycleE := by
      by_contra hc
      exact h (by rw [cycleCo, edgeWt, ite_eq_right hc, mul_zero])
    refine ⟨h'.1, fun S hS a ha => (cycle_mem_E _ _).mp (h'.2 ?_)⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩, rfl⟩
  have hsub : ∀ F : Finset (Spec (Fin 4) 4), ∀ S ∈ F, S.1 ⊆ slots F :=
    fun F S hS a ha => Finset.mem_biUnion.mpr ⟨S, hS, ha⟩
  rw [cycle_leading β cycleE t 4 (by decide)]
  swap
  · intro F hF h
    obtain ⟨S, hS⟩ := hF
    exact le_trans (cycle_four S ((hspec F h).2 S hS)) (Finset.card_le_card (hsub F S hS))
  have hco : ∀ k, cycleCo β t cycleE {cycleSpec k} = -bitP β {cycleSpec k} t := by
    intro k
    have hsl : slots {cycleSpec k} = cycleS k := by
      simp [slots, cycleSpec]
    have hc : Consistent {cycleSpec k} ∧ usedEdges {cycleSpec k} ⊆ cycleE := by
      constructor
      · intro a ha b hb h1 _
        rw [hsl] at ha hb
        obtain ⟨i, rfl⟩ := (cycle_mem_S k a).mp ha
        obtain ⟨j, rfl⟩ := (cycle_mem_S k b).mp hb
        obtain rfl : i = j := h1
        rfl
      · intro e he
        unfold usedEdges at he
        rw [hsl] at he
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨i, rfl⟩ := (cycle_mem_S k a).mp ha
        exact (cycle_mem_E _ _).mpr rfl
    rw [cycleCo, edgeWt, ite_eq_left hc, Finset.card_singleton, pow_one, neg_one_mul]
  have hsum : ∑ F ∈ (Finset.univ : Finset (Spec (Fin 4) 4)).powerset.filter
        (fun F => (slots F).card = 4), cycleCo β t cycleE F
      = ∑ k : Fin 4 → Fin 5, -bitP β {cycleSpec k} t := by
    symm
    refine Finset.sum_of_injOn (fun k => {cycleSpec k}) ?_ ?_ ?_ fun k _ => (hco k).symm
    · intro k _ k' _ h
      have h1 : cycleS k = cycleS k' := congrArg Subtype.val (Finset.singleton_injective h)
      funext i
      have h2 : (i, k i, i + 1) ∈ cycleS k' := h1 ▸ (cycle_mem_S k _).mpr ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (cycle_mem_S k' _).mp h2
      obtain rfl : j = i := (Prod.ext_iff.mp hj).1
      exact ((Prod.ext_iff.mp (Prod.ext_iff.mp hj).2).1).symm
    · intro k _
      have hsl : slots {cycleSpec k} = cycleS k := by
        simp [slots, cycleSpec]
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by rw [hsl, cycle_card_S]⟩
    · intro F hF hnot
      by_contra h
      apply hnot
      have hc4 := (Finset.mem_filter.mp hF).2
      have h' := (hspec F h).2
      have hne : F.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp [slots] at hc4
      obtain ⟨S, hS⟩ := hne
      have heq : ∀ T ∈ F, T.1 = slots F := fun T hT =>
        Finset.eq_of_subset_of_card_le (hsub F T hT) (by rw [hc4]; exact cycle_four T (h' T hT))
      obtain ⟨k, hk⟩ := cycle_eq_spec S (h' S hS) (by rw [heq S hS, hc4])
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      show {cycleSpec k} = F
      rw [hk]
      symm
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hS, fun T hT => Subtype.ext ?_⟩
      rw [heq T hT, heq S hS]
  rw [hsum, Finset.sum_neg_distrib, neg_inj, ← Fin.prod_const 4,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun k _ => cycle_bitP β k t

/-- A proper part of the square carries no specification. -/
theorem cycle_proper (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (E' : Finset (Fin 4 × Fin 4)) (hE' : E' ⊆ cycleE) (hne : E' ≠ cycleE) (t : ℝ) :
    coef (fun y => Real.log (Phic β 4 (ind E' y) t)) 4 = 0 := by
  have h : ∀ F : Finset (Spec (Fin 4) 4), F.Nonempty → cycleCo β t E' F = 0 := by
    intro F hF
    rw [cycleCo, edgeWt, ite_eq_right, mul_zero]
    rintro ⟨_, hu⟩
    obtain ⟨S, hS⟩ := hF
    have hmem : ∀ a ∈ S.1, (a.1, a.2.2) ∈ E' := fun a ha =>
      hu (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩, rfl⟩)
    have hstep : ∀ a ∈ S.1, a.2.2 = a.1 + 1 := fun a ha => (cycle_mem_E _ _).mp (hE' (hmem a ha))
    refine hne (Finset.Subset.antisymm hE' fun e he => ?_)
    obtain ⟨a, ha, hai⟩ := cycle_all S hstep e.1
    have : (a.1, a.2.2) = e := by
      refine Prod.ext hai ?_
      show a.2.2 = e.2
      rw [hstep a ha, hai]
      exact ((cycle_mem_E _ _).mp he).symm
    exact this ▸ hmem a ha
  rw [cycle_leading β E' t 4 (by decide) fun F hF hc => absurd (h F hF) hc]
  refine Finset.sum_eq_zero fun F hF => h F ?_
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp [slots] at hF

/-- A21 (l.380-384), given the tilt identity. -/
theorem cycleCoeff_of (hT : TiltIdentity) : CycleCoeff := by
  intro lam hlam s
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    show lam / (1 + lam) < 1
    rw [div_lt_one (by positivity)]
    linarith
  show kappa lam 4 cycleE = 4 * s * (1 - s)
  have hOD : OffDiag cycleE := by
    unfold OffDiag cycleE
    decide
  rw [(cycle_kappa hT lam hlam cycleE hOD 4 4 (by decide) le_rfl).2,
    Finset.sum_eq_single cycleE]
  rotate_left
  · intro E' hE' hne
    have h : (fun t => coef (fun y => Real.log (Phic (arwSite s) 4 (ind E' y) t)) 4)
        = fun _ => (0 : ℝ) :=
      funext fun t => cycle_proper (arwSite s) E' (Finset.mem_powerset.mp hE') hne t
    change _ * deriv (fun t => coef (fun y => Real.log (Phic (arwSite s) 4 (ind E' y) t)) 4) 0 = 0
    rw [h, deriv_const, mul_zero]
  · intro h
    exact absurd (Finset.mem_powerset_self _) h
  rw [Nat.sub_self, pow_zero, one_mul]
  change deriv (fun t => coef (fun y => Real.log (Phic (arwSite s) 4 (ind cycleE y) t)) 4) 0 = _
  have h : (fun t => coef (fun y => Real.log (Phic (arwSite s) 4 (ind cycleE y) t)) 4)
      = fun t => -(1 + s - tilt s t) ^ 4 := funext fun t => by
    rw [cycle_square (arwSite s) t, cycle_alpha hs0 hs1 t]
  have hd := (((cycle_tilt_hasDerivAt s).const_sub (1 + s)).pow 4).neg
  rw [h]
  refine hd.deriv.trans ?_
  rw [tilt_zero]
  push_cast
  ring

theorem CycleCoeff_holds : CycleCoeff := cycleCoeff_of TiltIdentity_holds

end ArwHighDim
