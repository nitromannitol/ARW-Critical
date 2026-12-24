/-
A good walk is rarely hit (l. 161). One step: a site has at most three neighbours on a good walk,
and this bound survives further steps. Late times: the heat bound at each of the vertices.
-/
import Threshold.Heat

open ArwMonotonicity ArwDensity
open scoped Nat

namespace ArwThreshold

namespace ShortHit

variable {b n : ℕ}

lemma sum_natAbs_step (a : Fin b × Bool) : ∑ k, (Heat.step a k).natAbs = 1 := by
  rw [Finset.sum_eq_single a.1]
  · rcases a with ⟨i, s⟩
    cases s <;> simp [Heat.step, nbr]
  · intro k _ hk
    simp [Heat.step, nbr, hk]
  · simp

lemma nbr_injective (x : Site b) : Function.Injective (nbr x) := by
  intro p q h
  rw [Heat.nbr_eq_add, Heat.nbr_eq_add] at h
  have h1 := congrFun (add_left_cancel h) p.1
  rcases p with ⟨i, s⟩
  rcases q with ⟨j, t⟩
  by_cases hij : i = j
  · subst hij
    cases s <;> cases t <;> simp [Heat.step, nbr] at h1 ⊢
  · cases s <;> simp [Heat.step, nbr, hij] at h1

/-- A site has at most three neighbours among the vertices of a good walk. -/
lemma adjacent_le_three {w : Fin n → Fin b × Bool} (hw : GoodSeg w) (x : Site b) :
    (Finset.univ.filter fun p => nbr x p ∈ vset w).card ≤ 3 := by
  classical
  set P := Finset.univ.filter fun p => nbr x p ∈ vset w with hP
  set I := (Finset.range (n + 1)).filter fun i => ∃ p, pos w i = nbr x p with hI
  have h1 : P.card ≤ I.card := by
    have hsub : P.image (nbr x) ⊆ I.image (pos w) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).2
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, p, e⟩, e⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Finset.card_image_of_injective _ (nbr_injective x)] at this
  refine h1.trans ?_
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  set m := I.min' h with hm
  have hwin : I ⊆ Finset.Icc m (m + 2) := by
    intro i hi
    refine Finset.mem_Icc.2 ⟨I.min'_le i hi, ?_⟩
    by_contra hfar
    obtain ⟨-, p, hp⟩ := Finset.mem_filter.1 (I.min'_mem h)
    obtain ⟨hin, q, hq⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_range] at hin
    have h2 := hw.2 m i (by omega) (by omega)
    rw [← hm] at hp
    rw [hp, hq, Heat.nbr_eq_add, Heat.nbr_eq_add] at h2
    have h3 : ∑ k, ((x + Heat.step p) k - (x + Heat.step q) k).natAbs ≤ 2 := by
      calc ∑ k, ((x + Heat.step p) k - (x + Heat.step q) k).natAbs
          ≤ ∑ k, ((Heat.step p k).natAbs + (Heat.step q k).natAbs) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
            exact Int.natAbs_sub_le _ _
        _ = 2 := by rw [Finset.sum_add_distrib, sum_natAbs_step, sum_natAbs_step]
    omega
  exact (Finset.card_le_card hwin).trans (by rw [Nat.card_Icc]; omega)

lemma hit_zero (x : Site b) (S : Finset (Site b)) : hit x S 0 = if x ∈ S then 1 else 0 := by
  classical
  have e : ∀ w : Fin 0 → Fin b × Bool, x + pos w 0 = x := fun w => by
    show x + 0 = x
    rw [add_zero]
  unfold hit
  simp only [e, pow_zero, div_one]
  split <;> simp [*]

/-- One step of the walk, on the hitting probability. -/
lemma hit_succ (x : Site b) (S : Finset (Site b)) (j : ℕ) :
    hit x S (j + 1) = (∑ p : Fin b × Bool, hit (nbr x p) S j) / (2 * b) := by
  classical
  have key : (Finset.univ.filter fun w : Fin (j + 1) → Fin b × Bool =>
        x + pos w (j + 1) ∈ S).card
      = ∑ p : Fin b × Bool,
        (Finset.univ.filter fun w : Fin j → Fin b × Bool => nbr x p + pos w j ∈ S).card := by
    simp only [Finset.card_filter]
    rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Fin b × Bool).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
    have e : x + pos (Fin.cons p w : Fin (j + 1) → Fin b × Bool) (j + 1)
        = nbr x p + pos w j := by
      rw [Heat.pos_length, Heat.pos_length, Heat.nbr_eq_add]
      simp [Heat.ep, Fin.sum_univ_succ, add_assoc]
    exact if_congr (by
      rw [show (Fin.consEquiv fun _ : Fin (j + 1) => Fin b × Bool) (p, w) = Fin.cons p w
        from rfl, e]) rfl rfl
  unfold hit
  rw [key, ← Finset.sum_div, div_div, pow_succ, Nat.cast_sum]

/-- From the first step on, the hitting probability of a good walk is at most `3 / (2 b)`. -/
lemma hit_le_three (hb : 1 ≤ b) {w : Fin n → Fin b × Bool} (hw : GoodSeg w) (j : ℕ)
    (hj : 1 ≤ j) (x : Site b) : hit x (vset w) j ≤ 3 / (2 * b) := by
  classical
  have hb0 : (0 : ℝ) < 2 * b := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  induction j, hj using Nat.le_induction generalizing x with
  | base =>
    rw [hit_succ]
    refine div_le_div_of_nonneg_right ?_ hb0.le
    simp only [hit_zero, Finset.sum_boole]
    exact_mod_cast adjacent_le_three hw x
  | succ j _ ih =>
    rw [hit_succ, div_le_iff₀ hb0]
    refine (Finset.sum_le_sum fun p _ => ih (nbr x p)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring

/-- The heat bound at each of the vertices. -/
lemma hit_le_heat (hH : HeatPiece) (hb : 1 ≤ b) (x : Site b) (S : Finset (Site b)) (r j : ℕ)
    (h : 2 * r ≤ j) : hit x S j ≤ S.card * ((2 * r - 1)‼ : ℝ) / (2 * b) ^ r := by
  classical
  have hb0 : (0 : ℝ) < 2 * b := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set F := Finset.univ.filter fun w : Fin j → Fin b × Bool => x + pos w j ∈ S with hF
  have hsub : F ⊆ S.biUnion fun s =>
      Finset.univ.filter fun w : Fin j → Fin b × Bool => pos w j = s - x := by
    intro w hw
    exact Finset.mem_biUnion.2 ⟨_, (Finset.mem_filter.1 hw).2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (add_sub_cancel_left _ _).symm⟩⟩
  have hN : F.card * (2 * b) ^ r ≤ S.card * ((2 * r - 1)‼ * (2 * b) ^ j) := by
    calc F.card * (2 * b) ^ r
        ≤ (∑ s ∈ S, (Finset.univ.filter fun w : Fin j → Fin b × Bool =>
            pos w j = s - x).card) * (2 * b) ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ ∑ _s ∈ S, (2 * r - 1)‼ * (2 * b) ^ j := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun s _ => hH b hb r j (s - x) h
      _ = S.card * ((2 * r - 1)‼ * (2 * b) ^ j) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hR : (F.card : ℝ) * (2 * b) ^ r ≤ S.card * ((2 * r - 1)‼ * (2 * b) ^ j) := by
    exact_mod_cast hN
  unfold hit
  rw [← hF, div_le_div_iff₀ (pow_pos hb0 _) (pow_pos hb0 _)]
  exact hR.trans (le_of_eq (by ring))

end ShortHit

open ShortHit in
theorem ShortHitPiece_holds : ShortHitPiece := by
  classical
  intro hH
  refine ⟨15, by norm_num, fun ε hε hε4 => ⟨⌈20 / ε⌉₊ + 1, fun b hb ℓ hℓ h1 h2 n hn w hw => ?_⟩⟩
  have hb1 : 1 ≤ b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
  have h20 : 20 / ε ≤ b :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hb)
  rw [div_le_iff₀ hε] at h20
  have hℓ10 : 10 ≤ ℓ := by
    have : (10 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hℓb : 2 * (ℓ : ℝ) ≤ b / 2 := by
    have := mul_le_mul_of_nonneg_right hε4 hbR.le
    linarith
  have hS : ((vset w).card : ℝ) ≤ b / 2 := by
    have h3 : (vset w).card ≤ 2 * ℓ := by
      have h4 : (vset w).card ≤ n + 1 := Finset.card_image_le.trans (Finset.card_range _).le
      have := (Finset.mem_Ico.1 hn).2
      omega
    have h5 : ((vset w).card : ℝ) ≤ 2 * ℓ := by exact_mod_cast h3
    exact h5.trans hℓb
  -- the heat bound with the number of vertices replaced by `b / 2`
  have heat : ∀ (x : Site b) (r j : ℕ), 2 * r ≤ j →
      hit x (vset w) j ≤ b / 2 * ((2 * r - 1)‼ : ℝ) / (2 * b) ^ r := by
    intro x r j h
    refine (hit_le_heat hH hb1 x _ r j h).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _))
      (by positivity)
  refine ⟨fun x => ?_, fun x j hj => ?_⟩
  · have hterm : ∀ j ∈ Finset.Icc 1 (2 * ℓ), hit x (vset w) j
        ≤ (if j ≤ 5 then 3 / (2 * (b : ℝ)) else 0) + 15 / (16 * b ^ 2) := by
      intro j hj
      split
      · have := hit_le_three hb1 hw j (Finset.mem_Icc.1 hj).1 x
        have h0 : (0 : ℝ) ≤ 15 / (16 * b ^ 2) := by positivity
        linarith
      · rw [zero_add]
        refine (heat x 3 j (by omega)).trans (le_of_eq ?_)
        rw [show (2 * 3 - 1)‼ = 15 from rfl]
        push_cast
        field_simp
        ring
    have hfirst : ∑ j ∈ Finset.Icc 1 (2 * ℓ), (if j ≤ 5 then 3 / (2 * (b : ℝ)) else 0)
        ≤ 5 * (3 / (2 * (b : ℝ))) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((Finset.Icc 1 (2 * ℓ)).filter fun j => j ≤ 5).card ≤ 5 := by
        refine (Finset.card_le_card (t := Finset.Icc 1 5) fun j hj => ?_).trans (by simp)
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        exact Finset.mem_Icc.2 ⟨hj.1.1, hj.2⟩
      exact_mod_cast this
    have hrest : (∑ _j ∈ Finset.Icc 1 (2 * ℓ), 15 / (16 * (b : ℝ) ^ 2)) ≤ 15 / (32 * (b : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have h6 : ((2 * ℓ : ℕ) : ℝ) ≤ b / 2 := by exact_mod_cast hℓb
      refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add hfirst hrest).trans ?_
    have e : 5 * (3 / (2 * (b : ℝ))) + 15 / (32 * b) = (255 / 32) / b := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) hbR.le
  · refine (heat x 5 j (by omega)).trans ?_
    rw [show (2 * 5 - 1)‼ = 945 from rfl]
    have e : (b : ℝ) / 2 * ((945 : ℕ) : ℝ) / (2 * b) ^ 5 = (945 / 64) / b ^ 4 := by
      push_cast
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end ArwThreshold
