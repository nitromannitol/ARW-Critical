/-
Step 5 of the steering lemma: blocks aimed at the target bring the walk to it, and the walk
never goes farther than `17 L` from the target.
-/
import HighDimSeeded.Proofs.Moment

set_option autoImplicit false

namespace ArwHighDim.Seeded

namespace Steer

variable {S : Type} [Fintype S] {T : Matrix S S ℝ} {ξ : S → ℤ × ℤ}

/-! ## Three properties of the walk -/

theorem walkE_nonneg (hT0 : ∀ s t, 0 ≤ T s t) {G : ℤ × ℤ → Prop} {Φ : S → ℤ × ℤ → ℝ}
    (hΦ : ∀ t y, 0 ≤ Φ t y) (k : ℕ) (s : S) (x : ℤ × ℤ) : 0 ≤ walkE T ξ G Φ k s x := by
  induction k generalizing s x with
  | zero =>
    simp only [walkE]
    split_ifs
    exacts [hΦ s x, le_rfl]
  | succ k ih =>
    simp only [walkE]
    split_ifs
    exacts [Finset.sum_nonneg fun t _ => mul_nonneg (hT0 s t) (ih _ _), le_rfl]

theorem walkE_mono (hT0 : ∀ s t, 0 ≤ T s t) {G G' : ℤ × ℤ → Prop} {Φ Φ' : S → ℤ × ℤ → ℝ}
    (hG : ∀ x, G x → G' x) (hΦ0 : ∀ t y, 0 ≤ Φ' t y) (hΦ : ∀ t y, G y → Φ t y ≤ Φ' t y)
    (k : ℕ) (s : S) (x : ℤ × ℤ) : walkE T ξ G Φ k s x ≤ walkE T ξ G' Φ' k s x := by
  induction k generalizing s x with
  | zero =>
    by_cases hx : G x
    · simp only [walkE, ite_eq_left hx, ite_eq_left (hG x hx)]
      exact hΦ s x hx
    · have := walkE_nonneg (ξ := ξ) (G := G') hT0 hΦ0 0 s x
      simpa only [walkE, ite_eq_right hx] using this
  | succ k ih =>
    by_cases hx : G x
    · simp only [walkE, ite_eq_left hx, ite_eq_left (hG x hx)]
      exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _) (hT0 s t)
    · have := walkE_nonneg (ξ := ξ) (G := G') hT0 hΦ0 (k + 1) s x
      refine le_trans (le_of_eq ?_) this
      simp only [walkE, ite_eq_right hx]

theorem walkE_smul {G : ℤ × ℤ → Prop} {Φ : S → ℤ × ℤ → ℝ} (c : ℝ) (k : ℕ) (s : S) (x : ℤ × ℤ) :
    walkE T ξ G (fun t y => c * Φ t y) k s x = c * walkE T ξ G Φ k s x := by
  induction k generalizing s x with
  | zero => simp only [walkE]; split_ifs <;> simp
  | succ k ih =>
    simp only [walkE, ih]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
    · simp

/-- The Markov property. -/
theorem walkE_add {G : ℤ × ℤ → Prop} {Φ : S → ℤ × ℤ → ℝ} (k m : ℕ) (s : S) (x : ℤ × ℤ) :
    walkE T ξ G Φ (k + m) s x = walkE T ξ G (walkE T ξ G Φ m) k s x := by
  induction k generalizing s x with
  | zero =>
    rw [zero_add]
    cases m with
    | zero => simp only [walkE]; split_ifs <;> rfl
    | succ m => simp only [walkE]; split_ifs <;> rfl
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [walkE, ih]

/-- Translation. -/
theorem walkE_shift {G : ℤ × ℤ → Prop} {Φ : S → ℤ × ℤ → ℝ} (x : ℤ × ℤ) (k : ℕ) (s : S)
    (z : ℤ × ℤ) :
    walkE T ξ (fun w => G (x + w)) (fun t w => Φ t (x + w)) k s z
      = walkE T ξ G Φ k s (x + z) := by
  induction k generalizing s z with
  | zero => simp only [walkE]
  | succ k ih => simp only [walkE, ih, add_assoc]

/-- The distance to the target in the sup norm. -/
noncomputable def far (y : ℝ × ℝ) (x : ℤ × ℤ) : ℝ := nrm (((x.1 : ℝ), (x.2 : ℝ)) - y)

/-- A few steps from a point near the target stay near the target. -/
theorem walkE_near (hT1 : ∀ s, ∑ t, T s t = 1)
    (hξ : ∀ s, (ξ s).1.natAbs + (ξ s).2.natAbs ≤ 1) (y : ℝ × ℝ) (R R' : ℝ) (hR : R ≤ R')
    (k : ℕ) (s : S) (x : ℤ × ℤ) (hx : far y x + k ≤ R) :
    walkE T ξ (fun w => far y w ≤ R') (fun _ w => if far y w ≤ R then 1 else 0) k s x = 1 := by
  induction k generalizing s x with
  | zero =>
    have h1 : far y x ≤ R := by simpa using hx
    simp only [walkE, ite_eq_left h1, ite_eq_left (h1.trans hR)]
  | succ k ih =>
    have h1 : far y x ≤ R' := by
      have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    have step : ∀ t, far y (x + ξ t) ≤ far y x + 1 := by
      intro t
      have hn := hξ t
      have b1 : |((ξ t).1 : ℝ)| ≤ 1 := by
        have : |(ξ t).1| ≤ 1 := by rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega)
        exact_mod_cast this
      have b2 : |((ξ t).2 : ℝ)| ≤ 1 := by
        have : |(ξ t).2| ≤ 1 := by rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega)
        exact_mod_cast this
      unfold far nrm
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Int.cast_add]
      refine max_le ?_ ?_
      · rw [add_sub_right_comm]
        exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) b1)
      · rw [add_sub_right_comm]
        exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) b2)
    have e : ∀ t, walkE T ξ (fun w => far y w ≤ R') (fun _ w => if far y w ≤ R then 1 else 0)
        k t (x + ξ t) = 1 := fun t => ih t _ (by
      have := step t
      push_cast at hx
      linarith)
    simp only [walkE, ite_eq_left h1, e, mul_one, hT1]

/-- One block aimed at the target brings the walk closer. -/
theorem closer (a b u v θ₁ θ₂ α A ρ β B : ℝ) (hα : 0 < α) (hA : α ≤ A) (hρ : 0 ≤ ρ)
    (hβ : β = 4 * A ^ 2 / α) (hu : |u| ≤ A * ρ) (hv : |v| ≤ A * ρ)
    (ha : a = Real.sqrt (a ^ 2 + b ^ 2) * θ₁)
    (hb : b = Real.sqrt (a ^ 2 + b ^ 2) * θ₂) (hadv : α * ρ ≤ θ₁ * u + θ₂ * v)
    (hB : Real.sqrt (a ^ 2 + b ^ 2) ≤ max (β * ρ) B) :
    Real.sqrt ((a - u) ^ 2 + (b - v) ^ 2) ≤ max (β * ρ) (B - α * ρ / 2) := by
  set D := Real.sqrt (a ^ 2 + b ^ 2) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hA0 : 0 < A := hα.trans_le hA
  have huv : u ^ 2 + v ^ 2 ≤ 2 * A ^ 2 * ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    have h2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs, mul_pow] at h1 h2
    linarith
  have key : (a - u) ^ 2 + (b - v) ^ 2 ≤ D ^ 2 - 2 * D * (α * ρ) + 2 * A ^ 2 * ρ ^ 2 := by
    have h1 : D * (α * ρ) ≤ a * u + b * v := by
      refine (mul_le_mul_of_nonneg_left hadv hD0).trans_eq ?_
      rw [ha, hb]; ring
    nlinarith
  have hβA : β * ρ = 4 * A ^ 2 * ρ / α := by rw [hβ]; ring
  rcases le_or_gt (2 * A ^ 2 * ρ / α) D with hbig | hsmall
  · have h1 : 2 * A ^ 2 * ρ ≤ D * α := by rwa [div_le_iff₀ hα] at hbig
    have h2 : α * ρ / 2 ≤ D := by
      refine le_trans ?_ hbig
      rw [le_div_iff₀ hα]
      nlinarith [mul_le_mul hA hA hα.le hA0.le, sq_nonneg A]
    have h3 : Real.sqrt ((a - u) ^ 2 + (b - v) ^ 2) ≤ D - α * ρ / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, key.trans ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right h1 hρ, sq_nonneg (α * ρ)]
    refine h3.trans ?_
    rcases le_total (β * ρ) B with hc | hc
    · rw [max_eq_right hc] at hB
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left hc] at hB
      have : 0 ≤ α * ρ := mul_nonneg hα.le hρ
      exact le_trans (by linarith) (le_max_left _ _)
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : D * α ≤ 2 * A ^ 2 * ρ := by
      have := hsmall.le
      rwa [le_div_iff₀ hα] at this
    have h2 : D + 2 * A * ρ ≤ β * ρ := by
      rw [hβA, le_div_iff₀ hα]
      have : α * (A * ρ) ≤ A * (A * ρ) :=
        mul_le_mul_of_nonneg_right hA (mul_nonneg hA0.le hρ)
      nlinarith
    have hAρ : 0 ≤ A * ρ := mul_nonneg hA0.le hρ
    refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, key.trans ?_⟩) h2
    nlinarith [mul_nonneg hD0 (mul_nonneg hα.le hρ), mul_nonneg hD0 hAρ, sq_nonneg (A * ρ)]

/-- A unit vector in the direction of `(a, b)`. -/
theorem direction (a b : ℝ) : ∃ θ : ℝ × ℝ, θ.1 ^ 2 + θ.2 ^ 2 = 1 ∧
    a = Real.sqrt (a ^ 2 + b ^ 2) * θ.1 ∧ b = Real.sqrt (a ^ 2 + b ^ 2) * θ.2 := by
  have hD2 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h0 : Real.sqrt (a ^ 2 + b ^ 2) = 0
  · rw [h0] at hD2
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨(1, 0), by norm_num, by rw [h0, ha, zero_mul], by rw [h0, hb, zero_mul]⟩
  · refine ⟨(a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2)), ?_,
      (mul_div_cancel₀ _ h0).symm, (mul_div_cancel₀ _ h0).symm⟩
    simp only [div_pow]
    rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h0)]
    exact hD2.symm

end Steer

open Steer in
set_option maxHeartbeats 400000 in
theorem SteerStmt_holds : SteerStmt := by
  intro block h C₁ hh hC
  obtain ⟨α, p₁, A₀, ρ₀, hα, hp₁, hA₀, hρ₀, hblock⟩ := block h C₁ hh hC
  -- a larger guard is harmless, so `α ≤ A`
  set A : ℝ := max A₀ α with hAdef
  have hAα : α ≤ A := le_max_right _ _
  have hA0 : 0 < A := hα.trans_le hAα
  have hA₀A : A₀ ≤ A := le_max_left _ _
  clear_value A
  set β : ℝ := 4 * A ^ 2 / α with hβ
  have hβ0 : 0 < β := by rw [hβ]; positivity
  set m : ℕ := ⌈max (16 * β ^ 2) (2048 / α ^ 2)⌉₊ with hm
  have hm1 : 16 * β ^ 2 ≤ m := (le_max_left _ _).trans (Nat.le_ceil _)
  have hm2 : 2048 / α ^ 2 ≤ m := (le_max_right _ _).trans (Nat.le_ceil _)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have hmN : 0 < m := by exact_mod_cast hm0
  clear_value β m
  set L₁ : ℝ := max (ρ₀ * Real.sqrt (2 * m)) (4 * (m + h)) with hL₁
  refine ⟨p₁ ^ m, L₁, pow_pos hp₁ _, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro S _ _ _ T ξ ϖ d H n hn y hy s
  have hT0 := H.1
  have hT1 := H.2.1
  have hξ := H.2.2.1
  have hd1 : 1 ≤ d := H.2.2.2.2.2.2.2.1
  have hd : (0 : ℝ) < d := by exact_mod_cast hd1
  set L : ℝ := Real.sqrt (n / d) with hL
  have hLm : 4 * ((m : ℝ) + h) ≤ L := (le_max_right _ _).trans hn
  have hLρ : ρ₀ * Real.sqrt (2 * m) ≤ L := (le_max_left _ _).trans hn
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL2 : L ^ 2 = n / d := Real.sq_sqrt (by positivity)
  clear_value L L₁
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLm
  -- the length of a block
  set q : ℕ := (n - h) / m with hq
  set ρ : ℝ := Real.sqrt (q / d) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = q / d := Real.sq_sqrt (by positivity)
  have hnbig : 2 * (h + m) ≤ n := by
    have h2 : 4 * ((m : ℝ) + h) ≤ L ^ 2 := by
      have : 1 ≤ L := le_trans
        (by linarith only [h1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ 4 * ((m : ℝ) + h)) hLm
      exact hLm.trans (le_self_pow₀ this two_ne_zero)
    rw [hL2, le_div_iff₀ hd] at h2
    have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h4 : 2 * ((h : ℝ) + m) ≤ n := by
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 4 * ((m : ℝ) + h) by positivity) h3
      linarith only [this, h2, h1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact_mod_cast h4
  have hdiv : m * q + (n - h) % m = n - h := by rw [hq]; exact Nat.div_add_mod _ _
  clear_value q ρ
  have hmod : (n - h) % m < m := Nat.mod_lt _ hmN
  have hmq : (m : ℝ) * q ≤ n := by
    have : m * q ≤ n := by omega
    exact_mod_cast this
  have hmq' : (n : ℝ) ≤ 2 * (m * q) := by
    have : n ≤ 2 * (m * q) := by omega
    exact_mod_cast this
  have hρup : (m : ℝ) * ρ ^ 2 ≤ L ^ 2 := by
    rw [hρ2, hL2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmq hd.le
  have hρlow : L ^ 2 ≤ 2 * m * ρ ^ 2 := by
    rw [hρ2, hL2, ← mul_div_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right hmq' hd.le
  have hρge : ρ₀ ≤ ρ := by
    have h2 := pow_le_pow_left₀ (by positivity) hLρ 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    have h3 : ρ₀ ^ 2 ≤ ρ ^ 2 := by
      refine le_of_mul_le_mul_right (h2.trans (hρlow.trans_eq ?_)) (by positivity : (0:ℝ) < 2 * m)
      ring
    exact le_of_pow_le_pow_left₀ two_ne_zero hρ0 h3
  have hβρ : β * ρ ≤ L / 4 := by
    have h2 : (4 * β * ρ) ^ 2 ≤ L ^ 2 := by
      refine le_trans ?_ hρup
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith only [hm1]
    have := le_of_pow_le_pow_left₀ two_ne_zero hL0.le h2
    linarith only [this]
  have hreach : 16 * L ≤ m * (α * ρ / 2) := by
    have h2 : (32 * L) ^ 2 ≤ (m * (α * ρ)) ^ 2 := by
      have h3 : 2048 ≤ (m : ℝ) * α ^ 2 := by
        rwa [div_le_iff₀ (by positivity)] at hm2
      calc (32 * L) ^ 2 = 1024 * L ^ 2 := by ring
        _ ≤ 1024 * (2 * m * ρ ^ 2) := by linarith only [hρlow]
        _ = 2048 * (m * ρ ^ 2) := by ring
        _ ≤ (m * α ^ 2) * (m * ρ ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (m * (α * ρ)) ^ 2 := by ring
    have := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
    linarith only [this]
  have hAρ : A * ρ ≤ L := by
    have h2 : A * ρ ≤ β * ρ := by
      refine mul_le_mul_of_nonneg_right ?_ hρ0
      rw [hβ, le_div_iff₀ hα]
      nlinarith only [mul_le_mul_of_nonneg_left hAα hA0.le, sq_nonneg A]
    linarith only [h2, hβρ, hL0]
  -- the induction over the blocks
  set G : ℤ × ℤ → Prop := fun x => far y x ≤ 17 * L with hG
  set F : S → ℤ × ℤ → ℝ := fun _ x => if far y x ≤ L / 2 - h then 1 else 0 with hF
  set dist : ℤ × ℤ → ℝ := fun x => Real.sqrt ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) with hdist
  have hfar : ∀ x, far y x ≤ dist x := by
    intro x
    unfold far nrm
    simp only [Prod.fst_sub, Prod.snd_sub, hdist]
    refine max_le (Real.abs_le_sqrt ?_) (Real.abs_le_sqrt ?_)
    · linarith only [sq_nonneg (y.2 - x.2)]
    · linarith only [sq_nonneg (y.1 - x.1)]
  clear_value dist F G
  have main : ∀ r ≤ m, ∀ (t : S) (x : ℤ × ℤ),
      dist x ≤ max (β * ρ) (16 * L - (m - r : ℕ) * (α * ρ / 2)) →
      p₁ ^ r ≤ walkE T ξ G F (r * q + (n - h) % m) t x := by
    intro r
    induction r with
    | zero =>
      intro _ t x hx
      rw [pow_zero, Nat.zero_mul, Nat.zero_add, hG, hF]
      refine le_of_eq (walkE_near hT1 hξ y (L / 2 - h) (17 * L) (by linarith only [hL0, h1]) _ t x ?_).symm
      have h2 : dist x ≤ L / 4 := by
        refine hx.trans (max_le hβρ ?_)
        rw [Nat.sub_zero]
        linarith only [hreach, hL0]
      have h3 : (((n - h) % m : ℕ) : ℝ) ≤ m := by exact_mod_cast hmod.le
      linarith only [hfar x, h2, h3, hLm]
    | succ r ih =>
      intro hr t x hx
      have e : (r + 1) * q + (n - h) % m = q + (r * q + (n - h) % m) := by ring
      rw [e, walkE_add]
      obtain ⟨θ, hθ, hθ1, hθ2⟩ := direction (y.1 - x.1) (y.2 - x.2)
      have hx16 : dist x ≤ 16 * L := by
        refine hx.trans (max_le (by linarith only [hβρ, hL0]) ?_)
        have : (0 : ℝ) ≤ (m - (r + 1) : ℕ) * (α * ρ / 2) := by positivity
        linarith only [this]
      have hb := hblock S T ξ ϖ d H q (by rw [← hρ]; exact hρge) θ hθ t
      rw [← hρ] at hb
      have e2 := walkE_shift (T := T) (ξ := ξ) (G := G)
        (Φ := walkE T ξ G F (r * q + (n - h) % m)) x q t 0
      rw [add_zero] at e2
      rw [← e2]
      have hmono : walkE T ξ (fun z => nrm (z.1, z.2) ≤ A₀ * ρ)
            (fun _ z => p₁ ^ r * (if α * ρ ≤ vdot θ z then 1 else 0)) q t 0
          ≤ walkE T ξ (fun z => G (x + z))
              (fun u z => walkE T ξ G F (r * q + (n - h) % m) u (x + z)) q t 0 := by
        have hguard : ∀ z : ℤ × ℤ, nrm ((z.1 : ℝ), (z.2 : ℝ)) ≤ A₀ * ρ → G (x + z) := by
          intro z hz
          have hz' : nrm ((z.1 : ℝ), (z.2 : ℝ)) ≤ A * ρ :=
            hz.trans (mul_le_mul_of_nonneg_right hA₀A hρ0)
          have h2 := (hfar x).trans hx16
          unfold far nrm at h2
          unfold nrm at hz'
          simp only [max_le_iff, Prod.fst_sub, Prod.snd_sub] at h2 hz'
          rw [hG]
          show far y (x + z) ≤ 17 * L
          unfold far nrm
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Int.cast_add]
          refine max_le ?_ ?_
          · rw [add_sub_right_comm]
            exact (abs_add_le _ _).trans (by linarith only [h2.1, hz'.1, hAρ])
          · rw [add_sub_right_comm]
            exact (abs_add_le _ _).trans (by linarith only [h2.2, hz'.2, hAρ])
        have hgoodnext : ∀ z : ℤ × ℤ, nrm ((z.1 : ℝ), (z.2 : ℝ)) ≤ A₀ * ρ → α * ρ ≤ vdot θ z →
            dist (x + z) ≤ max (β * ρ) (16 * L - (m - r : ℕ) * (α * ρ / 2)) := by
          intro z hz hadv
          have hz' : nrm ((z.1 : ℝ), (z.2 : ℝ)) ≤ A * ρ :=
            hz.trans (mul_le_mul_of_nonneg_right hA₀A hρ0)
          unfold nrm at hz'
          rw [max_le_iff] at hz'
          have := closer (y.1 - x.1) (y.2 - x.2) z.1 z.2 θ.1 θ.2 α A ρ β
            (16 * L - (m - (r + 1) : ℕ) * (α * ρ / 2)) hα hAα hρ0 hβ hz'.1 hz'.2 hθ1 hθ2
            hadv (by rw [hdist] at hx; exact hx)
          have ec : 16 * L - (m - (r + 1) : ℕ) * (α * ρ / 2) - α * ρ / 2
              = 16 * L - (m - r : ℕ) * (α * ρ / 2) := by
            have : m - r = (m - (r + 1)) + 1 := by omega
            rw [this]; push_cast; ring
          rw [ec] at this
          simp only [hdist, Prod.fst_add, Prod.snd_add, Int.cast_add, sub_add_eq_sub_sub]
          exact this
        refine walkE_mono hT0 hguard
          (fun u z => walkE_nonneg hT0 (fun _ _ => by simp only [hF]; split_ifs <;> norm_num)
            _ _ _)
          (fun u z hz => ?_) q t 0
        split_ifs with hadv
        · rw [mul_one]
          exact ih (by omega) u (x + z) (hgoodnext z hz hadv)
        · rw [mul_zero]
          exact walkE_nonneg hT0 (fun _ _ => by simp only [hF]; split_ifs <;> norm_num) _ _ _
      rw [walkE_smul] at hmono
      refine le_trans ?_ hmono
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hb (pow_nonneg hp₁.le _)
  have hstart : dist 0 ≤ max (β * ρ) (16 * L - (m - m : ℕ) * (α * ρ / 2)) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
    simp only [hdist, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero]
    unfold nrm at hy
    rw [max_le_iff] at hy
    have a := pow_le_pow_left₀ (abs_nonneg _) hy.1 2
    have b := pow_le_pow_left₀ (abs_nonneg _) hy.2 2
    rw [sq_abs, mul_pow] at a b
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith only [a, b, sq_nonneg L]
  have := main m le_rfl s 0 hstart
  rw [hdiv, hG, hF] at this
  exact this

end ArwHighDim.Seeded
