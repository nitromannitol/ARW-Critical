-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma heat (i), the Gaussian bound of the walk.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.local_clt
import DirectedSandpile.Proofs.WalkBasics

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem walk_gauss_nonneg (k : ℕ) (x : Site d) : 0 ≤ walk d k x :=
  (walk_basic k).1 x

private theorem walk_gauss_summable (k : ℕ) (f : Site d → ℝ) :
    Summable fun x => walk d k x * f x :=
  summable_of_hasFiniteSupport ((walk_basic k).2.1.subset (Function.support_mul_subset_left _ _))

private theorem walk_gauss_le_one (k : ℕ) (x : Site d) : walk d k x ≤ 1 := by
  have h : Summable (walk d k) := by
    simpa using walk_gauss_summable k (fun _ : Site d => (1 : ℝ))
  exact (h.le_tsum x fun y _ => walk_gauss_nonneg k y).trans (walk_basic k).2.2.le

/-- The peak of `p_k`, from the local limit theorem. -/
private theorem walk_gauss_peak (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ y : Site d,
      walk d k y ≤ C * (k : ℝ) ^ (-(d : ℝ) / 2) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (local_clt hd 1 one_pos)
  set G : ℝ := ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) with hG
  have hG0 : 0 ≤ G := Real.rpow_nonneg (by have := Real.pi_pos; positivity) _
  have hK0 : 0 ≤ (K : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨G + 1 + (K : ℝ) ^ ((d : ℝ) / 2), by linarith, fun k hk y => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hk0 _
  have key : (k : ℝ) ^ ((d : ℝ) / 2) * walk d k y ≤ G + 1 + (K : ℝ) ^ ((d : ℝ) / 2) := by
    rcases le_or_gt K k with h | h
    · have h1 := (abs_le.1 (hK k h y)).2
      have h2 : gaussG d ((Real.sqrt k)⁻¹ • toRd y) ≤ G := by
        unfold gaussG
        rw [← hG]
        refine mul_le_of_le_one_right hG0 (Real.exp_le_one_iff.2 ?_)
        have : 0 ≤ (2 * (d : ℝ) + 1) * ‖(Real.sqrt k)⁻¹ • toRd y‖ ^ 2 := by positivity
        linarith
      linarith
    · have h1 : (k : ℝ) ^ ((d : ℝ) / 2) ≤ (K : ℝ) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow hk0.le (by exact_mod_cast h.le) (by positivity)
      have h2 := mul_le_of_le_one_right hpos.le (walk_gauss_le_one k y)
      linarith
  rw [neg_div, Real.rpow_neg hk0.le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact key

/-- The exponential moment of one coordinate. -/
private theorem walk_gauss_mgf (j : Fin d) (s : ℝ) (k : ℕ) :
    ∑' x : Site d, walk d k x * Real.exp (s * x j) ≤ Real.exp (k * (s ^ 2 / 2)) := by
  induction k with
  | zero =>
    rw [tsum_eq_single 0 fun x hx => by simp [walk, hx]]
    simp [walk]
  | succ k ih =>
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑' x : Site d, walk d k x * Real.exp (s * x j) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by
      rw [hM]
      exact tsum_nonneg fun x => mul_nonneg (walk_gauss_nonneg k x) (Real.exp_pos _).le
    have hshift : ∀ v : Site d,
        HasSum (fun x : Site d => walk d k (x + v) * Real.exp (s * x j))
          (Real.exp (-(s * v j)) * M) := by
      intro v
      have h0 : HasSum (fun z : Site d => walk d k z * Real.exp (s * z j)) M :=
        hM ▸ (walk_gauss_summable k _).hasSum
      have h1 := (Equiv.addRight v).hasSum_iff.2 (h0.mul_left (Real.exp (-(s * v j))))
      refine h1.congr_fun fun x => ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have h0 : HasSum (fun x : Site d => walk d k x * Real.exp (s * x j)) M :=
      hM ▸ (walk_gauss_summable k _).hasSum
    have hstep : HasSum (fun x : Site d => walk d (k + 1) x * Real.exp (s * x j))
        ((M + ∑ i : Fin d, (Real.exp (-(s * (unit i : Site d) j)) * M
          + Real.exp (-(s * (-unit i : Site d) j)) * M)) / (2 * (d : ℝ) + 1)) := by
      have h := (h0.add (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
        (hshift (unit i)).add (hshift (-unit i)))).div_const (2 * (d : ℝ) + 1)
      refine h.congr_fun fun x => ?_
      simp only [walk, nbr, ← sub_eq_add_neg]
      rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by rw [add_mul]
    have hsum : ∑ i : Fin d, (Real.exp (-(s * (unit i : Site d) j)) * M
          + Real.exp (-(s * (-unit i : Site d) j)) * M)
        = (2 * (d : ℝ) + (2 * Real.cosh s - 2)) * M := by
      have h : ∀ i : Fin d, Real.exp (-(s * (unit i : Site d) j)) * M
            + Real.exp (-(s * (-unit i : Site d) j)) * M
          = 2 * M + if j = i then (2 * Real.cosh s - 2) * M else 0 := by
        intro i
        rcases eq_or_ne j i with h | h
        · subst h
          simp only [LatticeProb.unit, Pi.neg_apply, Pi.single_eq_same, Int.cast_one, mul_one,
            Int.cast_neg, mul_neg, neg_neg, ite_true, Real.cosh_eq]
          ring
        · simp only [LatticeProb.unit, Pi.neg_apply, Pi.single_eq_of_ne h, Int.cast_zero,
            neg_zero, mul_zero, Real.exp_zero, one_mul, ite_eq_right h, add_zero, two_mul]
      rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hfac : M + (2 * (d : ℝ) + (2 * Real.cosh s - 2)) * M
        ≤ M * Real.exp (s ^ 2 / 2) * (2 * d + 1) := by
      have h1 : Real.cosh s ≤ Real.exp (s ^ 2 / 2) := Real.cosh_le_exp_half_sq s
      have h2 : 1 ≤ Real.exp (s ^ 2 / 2) := Real.one_le_exp (by positivity)
      have hd1 : (1 : ℝ) ≤ d := by
        have : 0 < d := j.pos
        exact_mod_cast this
      have h3 : 1 + (2 * (d : ℝ) + (2 * Real.cosh s - 2))
          ≤ Real.exp (s ^ 2 / 2) * (2 * d + 1) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * d - 1) (sub_nonneg.2 h2)]
      have h4 := mul_le_mul_of_nonneg_left h3 hM0
      linarith
    rw [hstep.tsum_eq, hsum, div_le_iff₀ (by positivity)]
    refine hfac.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have e : Real.exp ((k + 1 : ℕ) * (s ^ 2 / 2))
        = Real.exp (k * (s ^ 2 / 2)) * Real.exp (s ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hM ▸ ih) (Real.exp_pos _).le

/-- Hoeffding for the norm of the walk. -/
private theorem walk_gauss_tail (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) (l : ℝ) (hl : 0 ≤ l)
    (S : Finset (Site d)) (hS : ∀ x ∈ S, l ≤ ‖toRd x‖) :
    ∑ x ∈ S, walk d k x ≤ 2 * d * Real.exp (-l ^ 2 / (2 * d * k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set a : ℝ := l / Real.sqrt d with ha
  have ha0 : 0 ≤ a := div_nonneg hl (Real.sqrt_nonneg _)
  set s : ℝ := a / k with hs
  have hs0 : 0 ≤ s := div_nonneg ha0 hk0.le
  have ha2 : a ^ 2 = l ^ 2 / d := by rw [ha, div_pow, Real.sq_sqrt hd0.le]
  set B : ℝ := Real.exp (-(s * a)) with hB
  have hpt : ∀ x ∈ S, walk d k x ≤ ∑ j : Fin d,
      B * (walk d k x * Real.exp (s * x j) + walk d k x * Real.exp ((-s) * x j)) := by
    intro x hx
    have hcoord : ∃ j : Fin d, a ≤ |(x j : ℝ)| := by
      by_contra hcon
      have hlt : ∀ j : Fin d, (x j : ℝ) ^ 2 < a ^ 2 := by
        intro j
        have h : |(x j : ℝ)| < a := lt_of_not_ge fun h => hcon ⟨j, h⟩
        rw [← sq_abs]
        exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have h1 : ∑ j : Fin d, (x j : ℝ) ^ 2 < ∑ _j : Fin d, a ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hlt j
      have h2 : ‖toRd x‖ ^ 2 = ∑ j : Fin d, (x j : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [toRd]
      have h3 : (d : ℝ) * a ^ 2 = l ^ 2 := by
        rw [ha2]; field_simp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h3, ← h2] at h1
      exact absurd (pow_le_pow_left₀ hl (hS x hx) 2) (not_le.2 h1)
    obtain ⟨j, hj⟩ := hcoord
    have h1 : 1 ≤ B * (Real.exp (s * x j) + Real.exp ((-s) * x j)) := by
      rw [hB, mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases le_abs.1 hj with h | h
      · refine le_add_of_le_of_nonneg (Real.one_le_exp ?_) (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left h hs0
        linarith
      · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.one_le_exp ?_)
        have := mul_le_mul_of_nonneg_left h hs0
        linarith
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ j))
    · have h2 := mul_le_mul_of_nonneg_left h1 (walk_gauss_nonneg k x)
      rw [mul_one] at h2
      exact h2.trans (le_of_eq (by ring))
    · exact mul_nonneg (Real.exp_pos _).le (add_nonneg
        (mul_nonneg (walk_gauss_nonneg k x) (Real.exp_pos _).le)
        (mul_nonneg (walk_gauss_nonneg k x) (Real.exp_pos _).le))
  have hmgf : ∀ (j : Fin d) (t : ℝ), t ^ 2 = s ^ 2 →
      ∑ x ∈ S, walk d k x * Real.exp (t * x j) ≤ Real.exp (k * (s ^ 2 / 2)) := by
    intro j t ht
    refine ((walk_gauss_summable k _).sum_le_tsum S fun x _ =>
      mul_nonneg (walk_gauss_nonneg k x) (Real.exp_pos _).le).trans ?_
    rw [← ht]
    exact walk_gauss_mgf j t k
  have hexp : B * Real.exp (k * (s ^ 2 / 2)) = Real.exp (-l ^ 2 / (2 * d * k)) := by
    rw [hB, ← Real.exp_add]
    congr 1
    have h : -(s * a) + k * (s ^ 2 / 2) = -(a ^ 2) / (2 * k) := by
      rw [hs]; field_simp; ring
    rw [h, ha2]
    field_simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin d, ∑ x ∈ S,
      B * (walk d k x * Real.exp (s * x j) + walk d k x * Real.exp ((-s) * x j))
        ≤ 2 * Real.exp (-l ^ 2 / (2 * d * k)) := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hexp]
    have h := mul_le_mul_of_nonneg_left (add_le_add (hmgf j s rfl) (hmgf j (-s) (neg_sq s)))
      (Real.exp_pos (-(s * a))).le
    rw [← hB] at h
    exact h.trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Splitting the time in two, lines 387-393. -/
private theorem walk_gauss_split (hd : 1 ≤ d) (C1 : ℝ) (hC1 : 0 < C1)
    (hpeak : ∀ k : ℕ, 1 ≤ k → ∀ y : Site d, walk d k y ≤ C1 * (k : ℝ) ^ (-(d : ℝ) / 2))
    (k : ℕ) (hk : 2 ≤ k) (y : Site d) :
    walk d k y ≤ 4 * d * C1 * (3 : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ (-(d : ℝ) / 2)
      * Real.exp (-‖toRd y‖ ^ 2 / (8 * d * k)) := by
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℕ, k1 = k / 2 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℕ, k2 = k - k / 2 := ⟨_, rfl⟩
  have hk12 : k1 + k2 = k := by omega
  have h11 : 1 ≤ k1 := by omega
  have h21 : 1 ≤ k2 := by omega
  have h13 : k ≤ 3 * k1 := by omega
  have h23 : k ≤ 3 * k2 := by omega
  have hk0 : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-‖toRd y‖ ^ 2 / (8 * d * k)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C1 * (3 : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ (-(d : ℝ) / 2) :=
    ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hk0.le _)
  have hQle : ∀ m : ℕ, 1 ≤ m → k ≤ 3 * m → ∀ z : Site d, walk d m z ≤ Q := by
    intro m hm h3 z
    refine (hpeak m hm z).trans ?_
    have h4 : (k : ℝ) / 3 ≤ m := by
      have : (k : ℝ) ≤ 3 * m := by exact_mod_cast h3
      linarith
    have h5 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < k / 3) h4
      (show -(d : ℝ) / 2 ≤ 0 by linarith)
    have h6 : ((k : ℝ) / 3) ^ (-(d : ℝ) / 2)
        = (3 : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow hk0.le (by norm_num), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
    rw [h6] at h5
    rw [hQ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 hC1.le
  have htail : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ S : Finset (Site d),
      (∀ x ∈ S, ‖toRd y‖ / 2 ≤ ‖toRd x‖) → ∑ x ∈ S, walk d m x ≤ 2 * d * E := by
    intro m hm hmk S hS
    refine (walk_gauss_tail hd m hm (‖toRd y‖ / 2) (by positivity) S hS).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hE, Real.exp_le_exp]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : -(‖toRd y‖ / 2) ^ 2 / (2 * d * m) = -‖toRd y‖ ^ 2 / (8 * d * m) := by ring
    rw [e, neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmk) (by positivity)
  have hfin := (walk_basic (d := d) k1).2.1
  set F : Finset (Site d) := hfin.toFinset with hF
  have hsum : walk d k y = ∑ w ∈ F, walk d k1 w * walk d k2 (y - w) := by
    rw [← hk12, ← walk_add k1 k2 y]
    refine tsum_eq_sum fun w hw => ?_
    have h : walk d k1 w = 0 := by
      by_contra h
      exact hw (by rw [hF, Set.Finite.mem_toFinset]; exact h)
    rw [h, zero_mul]
  set P : Site d → Prop := fun w => ‖toRd y‖ / 2 ≤ ‖toRd w‖ with hP
  classical
  have hA : ∑ w ∈ F.filter P, walk d k1 w * walk d k2 (y - w) ≤ Q * (2 * d * E) := by
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hQle k2 h21 h23 (y - w))
      (walk_gauss_nonneg k1 w)).trans ?_
    rw [← Finset.sum_mul, mul_comm Q]
    refine mul_le_mul_of_nonneg_right (htail k1 h11 (by omega) _ fun x hx => ?_) hQ0
    exact (Finset.mem_filter.1 hx).2
  have hB : ∑ w ∈ F.filter (fun w => ¬ P w), walk d k1 w * walk d k2 (y - w)
      ≤ Q * (2 * d * E) := by
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hQle k1 h11 h13 w)
      (walk_gauss_nonneg k2 (y - w))).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hQ0
    have hinj : Set.InjOn (fun w : Site d => y - w) (F.filter fun w => ¬ P w) :=
      fun a _ b _ h => sub_right_injective h
    rw [← Finset.sum_image (f := fun z => walk d k2 z) hinj]
    refine htail k2 h21 (by omega) _ fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have h1 : ‖toRd w‖ < ‖toRd y‖ / 2 := not_le.1 (Finset.mem_filter.1 hw).2
    have h2 : toRd (y - w) = toRd y - toRd w := by
      ext i
      simp [toRd]
    have h3 := norm_sub_norm_le (toRd y) (toRd w)
    rw [h2]
    linarith
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not F P, ← hE]
  refine (add_le_add hA hB).trans (le_of_eq ?_)
  rw [hQ]
  ring

private theorem walk_gauss_one (y : Site d) (h : walk d 1 y ≠ 0) : ‖toRd y‖ ^ 2 ≤ 1 := by
  have h2 : ‖toRd y‖ ^ 2 = ∑ j : Fin d, (y j : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [toRd]
  have hunit : ∀ i : Fin d, ∑ j : Fin d, (((unit i : Site d) j : ℤ) : ℝ) ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [LatticeProb.unit]
    · intro j _ hj
      simp [LatticeProb.unit, Pi.single_eq_of_ne hj]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  by_cases h0 : y = 0
  · subst h0
    rw [h2]
    simp
  obtain ⟨i, hi⟩ : ∃ i : Fin d, y + unit i = 0 ∨ y - unit i = 0 := by
    by_contra hcon
    refine h ?_
    have hz : ∀ i : Fin d, walk d 0 (y + unit i) + walk d 0 (y - unit i) = 0 := by
      intro i
      have h1 : y + unit i ≠ 0 := fun e => hcon ⟨i, Or.inl e⟩
      have h3 : y - unit i ≠ 0 := fun e => hcon ⟨i, Or.inr e⟩
      simp only [walk, ite_eq_right h1, ite_eq_right h3, add_zero]
    have e : walk d 1 y = (walk d 0 y + nbr (walk d 0) y) / (2 * (d : ℝ) + 1) := rfl
    rw [e, nbr, Finset.sum_eq_zero fun i _ => hz i]
    simp [walk, h0]
  rw [h2]
  refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hunit i))
  rcases hi with hi | hi
  · rw [eq_neg_of_add_eq_zero_left hi, Pi.neg_apply, Int.cast_neg, neg_sq]
  · rw [sub_eq_zero.1 hi]

theorem walk_gauss (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ k : ℕ, 1 ≤ k → ∀ y : Site d,
        walk d k y ≤ C * (k : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-‖toRd y‖ ^ 2 / (8 * d * k))) ∧
      ∀ (k : ℕ) (y : Site d), y ≠ 0 → walk d k y ≤ C / ‖toRd y‖ ^ d := by
  obtain ⟨C1, hC1, hpeak⟩ := walk_gauss_peak hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 4 * d * C1 * (3 : ℝ) ^ ((d : ℝ) / 2) + Real.exp 1 := ⟨_, rfl⟩
  have hA0 : 0 ≤ 4 * (d : ℝ) * C1 * (3 : ℝ) ^ ((d : ℝ) / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
  have hC20 : 0 < C2 := by
    rw [hC2]; linarith [Real.exp_pos 1]
  have first : ∀ k : ℕ, 1 ≤ k → ∀ y : Site d,
      walk d k y ≤ C2 * (k : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-‖toRd y‖ ^ 2 / (8 * d * k)) := by
    intro k hk y
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hrk : 0 ≤ (k : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hk0.le _
    rcases hk.eq_or_lt with h1 | h2
    · subst h1
      rw [Nat.cast_one, Real.one_rpow, mul_one, mul_one]
      by_cases hz : walk d 1 y = 0
      · rw [hz]
        exact mul_nonneg hC20.le (Real.exp_pos _).le
      have hy := walk_gauss_one y hz
      refine (walk_gauss_le_one 1 y).trans ?_
      have h3 : ‖toRd y‖ ^ 2 / (8 * d) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have h4 : 1 ≤ Real.exp 1 * Real.exp (-‖toRd y‖ ^ 2 / (8 * d)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        rw [neg_div]
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_right (by rw [hC2]; linarith) (Real.exp_pos _).le)
    · refine (walk_gauss_split hd C1 hC1 hpeak k h2 y).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hrk) (Real.exp_pos _).le
      rw [hC2]; linarith [Real.exp_pos 1]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (8 * (d : ℝ) * ((d : ℝ) / 2)) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]; exact Real.rpow_nonneg (by positivity) _
  refine ⟨C2 + C2 * M, by linarith [mul_nonneg hC20.le hM0], fun k hk y => ?_, fun k y hy => ?_⟩
  · refine (first k hk y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le)
    linarith [mul_nonneg hC20.le hM0]
  have hr : 0 < ‖toRd y‖ := by
    refine norm_pos_iff.2 fun h => hy (funext fun i => ?_)
    have h1 := congrArg (fun v : Rd d => v i) h
    simpa [toRd] using h1
  have hrd : 0 < ‖toRd y‖ ^ d := pow_pos hr d
  rw [le_div_iff₀ hrd]
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    have : walk d 0 y = 0 := by simp [walk, hy]
    rw [this, zero_mul]
    linarith [mul_nonneg hC20.le hM0]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖toRd y‖ ^ 2 / k := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hur : ‖toRd y‖ ^ d = u ^ ((d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow hu0 hk0.le, hu, div_mul_cancel₀ _ hk0.ne', ← Real.rpow_natCast_mul hr.le,
      ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hbound : u ^ ((d : ℝ) / 2) * Real.exp (-u / (8 * d)) ≤ M := by
    set p : ℝ := (d : ℝ) / 2 with hp
    have hp0 : 0 < p := by positivity
    set v : ℝ := u / (8 * d) with hv
    have hv0 : 0 ≤ v := by positivity
    have h1 : v / p ≤ Real.exp (v / p) := by
      have := Real.add_one_le_exp (v / p)
      linarith
    have h2 := Real.rpow_le_rpow (div_nonneg hv0 hp0.le) h1 hp0.le
    rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne', Real.div_rpow hv0 hp0.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hp0 _)] at h2
    have e : u = 8 * d * v := by
      rw [hv]; field_simp
    have e2 : -u / (8 * d) = -v := by rw [hv, neg_div]
    rw [e2, hM, e, Real.mul_rpow (by positivity) hv0, Real.mul_rpow (by positivity) hp0.le,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-v)).le
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
    exact h3
  have h := first k hk y
  have e3 : -‖toRd y‖ ^ 2 / (8 * d * k) = -u / (8 * d) := by
    rw [hu]
    field_simp
  have e4 : (k : ℝ) ^ (-(d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hk0, neg_div, neg_add_cancel, Real.rpow_zero]
  rw [e3] at h
  calc walk d k y * ‖toRd y‖ ^ d
      ≤ C2 * (k : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-u / (8 * d)) * ‖toRd y‖ ^ d :=
        mul_le_mul_of_nonneg_right h hrd.le
    _ = C2 * (u ^ ((d : ℝ) / 2) * Real.exp (-u / (8 * d)))
          * ((k : ℝ) ^ (-(d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2)) := by rw [hur]; ring
    _ ≤ C2 + C2 * M := by
        rw [e4, mul_one]
        have := mul_le_mul_of_nonneg_left hbound hC20.le
        linarith

end DirectedSandpile
