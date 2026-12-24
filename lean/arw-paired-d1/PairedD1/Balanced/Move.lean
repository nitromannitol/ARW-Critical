/-
Moving the box (lines 787-792): the bound over a box of inputs about zero, carried to a box of
`H` times the size about any point of the same size, by the shift lemma and a covering.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity

namespace ArwHyper

namespace MoveStmtAux

/-- A change of `(d + n j - Δ) / (n + 1)` in the responses and in the affine parts. -/
lemma resAt_shift (lam : Model) (θ : ℝ) (ω ω' : LineEnv) (n : ℕ) (a c d j Δ : ℤ)
    (h : resp lam θ ω 0 n (a + d - j) (c + Δ)
      = resp lam θ ω' 0 n a c + (-(j : ℝ), (j : ℝ))) :
    resAt lam θ ω 0 n (a + d - j) (c + Δ)
      ≤ resAt lam θ ω' 0 n a c + |(Δ : ℝ) - d - n * j| / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set e : ℝ := ((Δ : ℝ) - d - n * j) / (n + 1) with he
  have habs : |(Δ : ℝ) - d - n * j| / (n + 1) = |e| := by
    rw [he, abs_div, abs_of_pos hn]
  have h1 : (resp lam θ ω 0 n (a + d - j) (c + Δ)).1
      - (((a + d - j : ℤ) : ℝ) - ((c + Δ : ℤ) : ℝ)) / (n + 1)
      = ((resp lam θ ω' 0 n a c).1 - ((a : ℝ) - c) / (n + 1)) + e := by
    rw [h, he]
    simp only [Prod.fst_add]
    push_cast
    field_simp
    ring
  have h2 : (resp lam θ ω 0 n (a + d - j) (c + Δ)).2
      - (((c + Δ : ℤ) : ℝ) - ((a + d - j : ℤ) : ℝ)) / (n + 1)
      = ((resp lam θ ω' 0 n a c).2 - ((c : ℝ) - a) / (n + 1)) + -e := by
    rw [h, he]
    simp only [Prod.snd_add]
    push_cast
    field_simp
    ring
  rw [habs]
  unfold resAt bigger
  dsimp only
  rw [h1, h2]
  refine max_le ?_ ?_
  · exact le_trans (abs_add_le _ _) (add_le_add (le_max_left _ _) le_rfl)
  · refine le_trans (abs_add_le _ _) (add_le_add (le_max_right _ _) ?_)
    rw [abs_neg]

/-- The index of the sub-box of side `s` which holds `x`. -/
lemma index_mem (x p s H : ℝ) (hs : 0 < s) (h : |x - p| ≤ H * s) :
    round ((x - p) / s) ∈ Finset.Icc (-⌈H⌉) ⌈H⌉ ∧ |x - (p + round ((x - p) / s) * s)| ≤ s := by
  set y := (x - p) / s with hy
  have hys : y * s = x - p := by rw [hy]; field_simp
  have hyH : |y| ≤ H := by
    rw [hy, abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact h
  have hr := abs_sub_round y
  have hH := Int.le_ceil H
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  obtain ⟨hy1, hy2⟩ := abs_le.1 hyH
  refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : ((-⌈H⌉ - 1 : ℤ) : ℝ) < (round y : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  · have : (round y : ℝ) < ((⌈H⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  · have e : x - (p + round y * s) = (y - round y) * s := by
      rw [sub_mul, hys]; ring
    rw [e, abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_left hs.le (le_trans hr (by norm_num))

/-- The number of sub-boxes times the failure of one is small. -/
lemma count_bound (H t : ℝ) (hH : 1 ≤ H) (N : ℕ) (hN : (N : ℝ) ≤ 9 * (2 + H) ^ 2) :
    (N : ℝ) * (3 * Real.exp (-(t + 5 * Real.log (2 + H)))) ≤ Real.exp (-t) := by
  have h2 : (0 : ℝ) < 2 + H := by linarith
  have e : Real.exp (-(t + 5 * Real.log (2 + H))) = Real.exp (-t) / (2 + H) ^ 5 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (5 * Real.log (2 + H)), ← div_eq_mul_inv]
    congr 2
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log h2]
  have h27 : (27 : ℝ) ≤ (2 + H) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (3 : ℝ) ≤ 2 + H) 3
    norm_num at this
    exact this
  have key : (N : ℝ) * 3 ≤ (2 + H) ^ 5 := by
    calc (N : ℝ) * 3 ≤ 9 * (2 + H) ^ 2 * 3 := by linarith
      _ = 27 * (2 + H) ^ 2 := by ring
      _ ≤ (2 + H) ^ 3 * (2 + H) ^ 2 := mul_le_mul_of_nonneg_right h27 (by positivity)
      _ = (2 + H) ^ 5 := by ring
  rw [e, show (N : ℝ) * (3 * (Real.exp (-t) / (2 + H) ^ 5))
      = ((N : ℝ) * 3 / (2 + H) ^ 5) * Real.exp (-t) by ring]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  rw [div_le_one (by positivity)]
  exact key

end MoveStmtAux

set_option maxHeartbeats 1600000 in
open MoveStmtAux in
theorem MoveStmt_holds (𝓜 : Set Model) : MoveStmt 𝓜 := by
  intro change lam b B hK
  obtain ⟨hlam, hb, _, _⟩ := hK
  obtain ⟨C, hC, hch⟩ := change lam hlam
  refine ⟨30, by norm_num, fun H C0 hH hC0 => ?_⟩
  refine ⟨max (10 * H * C ^ 2) (max C 1), fun n Q hn hQ hQ1 hbox θ t p₁ p₂ ht hp₁ hp₂ => ?_⟩
  -- the scale
  have hQn0 : 0 < Q n := hQ.pos n hn le_rfl
  have hQn : max (10 * H * C ^ 2) (max C 1) ≤ Q n := by
    refine le_trans hQ1 ?_
    have h1 := (hQ.ratio 1 n le_rfl hn le_rfl).2
    have h2 : (((1 : ℕ) : ℝ) / n) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hb.le
      rw [Nat.cast_one, div_le_one (by exact_mod_cast hn)]
      exact_mod_cast hn
    exact (div_le_one hQn0).1 (le_trans h1 h2)
  have hQbig : 10 * H * C ^ 2 ≤ Q n := le_trans (le_max_left _ _) hQn
  have hQC : C ≤ Q n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQn
  have hQone : 1 ≤ Q n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQn
  set D : ℝ := bigD Q n with hD
  have hDQ : D = ((n : ℝ) + 1) * Q n := rfl
  have hDn : (n : ℝ) + 1 ≤ D := by
    rw [hDQ]; exact le_mul_of_one_le_right (by positivity) hQone
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 < D := by linarith
  have ht0 : 0 < t := by linarith
  -- the confidence used for each sub-box
  set L : ℝ := Real.log (2 + H) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    exact le_trans Real.exp_one_lt_three.le (by linarith)
  set t' : ℝ := t + 5 * L with ht'
  have htt' : t ≤ t' := by linarith
  have ht'1 : 1 ≤ t' := le_trans ht htt'
  set s : ℝ := t * D with hs
  have hs0 : 0 < s := mul_pos ht0 hD0
  have hDs : D ≤ s := le_mul_of_one_le_left hD0.le ht
  have hst' : s ≤ t' * D := mul_le_mul_of_nonneg_right htt' hD0.le
  have hDt' : D ≤ t' * D := le_mul_of_one_le_left hD0.le ht'1
  -- the sub-boxes
  set K : Finset (ℤ × ℤ) := Finset.Icc (-⌈H⌉) ⌈H⌉ ×ˢ Finset.Icc (-⌈H⌉) ⌈H⌉ with hKdef
  have hceil0 : (0 : ℤ) ≤ ⌈H⌉ := Int.ceil_nonneg (by linarith)
  have hcard : (K.card : ℝ) ≤ 9 * (2 + H) ^ 2 := by
    have h1 : ((Finset.Icc (-⌈H⌉) ⌈H⌉).card : ℤ) = 2 * ⌈H⌉ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have h2 : ((Finset.Icc (-⌈H⌉) ⌈H⌉).card : ℝ) = 2 * (⌈H⌉ : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (⌈H⌉ : ℝ) < H + 1 := Int.ceil_lt_add_one H
    have h4 : (0 : ℝ) ≤ (⌈H⌉ : ℝ) := by exact_mod_cast hceil0
    rw [hKdef, Finset.card_product, Nat.cast_mul, h2]
    nlinarith
  set q₁ : ℤ × ℤ → ℝ := fun k => p₁ + k.1 * s with hq₁
  set q₂ : ℤ × ℤ → ℝ := fun k => p₂ + k.2 * s with hq₂
  set j : ℤ × ℤ → ℤ := fun k => round ((q₂ k - q₁ k) / ((n : ℝ) + 1)) with hj
  set d : ℤ × ℤ → ℤ := fun k => round (q₁ k) + j k with hd
  choose T Δ hT hΔ hid htail using fun k => hch n hn θ (d k) (j k)
  set bad : Set LineEnv := {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ 4 * t' * D ∧ |(c : ℝ)| ≤ 4 * t' * D ∧
    C0 * (4 * t') * Q n < resAt lam θ ω 0 n a c} with hbad
  have hbadle : lawLeft lam bad ≤ ENNReal.ofReal (Real.exp (-(4 * t'))) :=
    hbox θ (4 * t') (by linarith)
  set far : ℤ × ℤ → Set LineEnv := fun k => {ω |
    C * (Real.sqrt (n * t' * (|(d k : ℝ)| + n * |(j k : ℝ)|)) + n * t')
      < |(Δ k ω : ℝ) - d k - n * j k|} with hfar
  set null : Set LineEnv := {ω | ¬ ∀ k ∈ K, ∀ a c : ℤ,
    resp lam θ ω 0 n (a + d k - j k) (c + Δ k ω)
      = resp lam θ (T k ω) 0 n a c + (-(j k : ℝ), (j k : ℝ))} with hnull
  have hnull0 : lawLeft lam null = 0 := by
    have : ∀ᵐ ω ∂lawLeft lam, ∀ k ∈ K, ∀ a c : ℤ,
        resp lam θ ω 0 n (a + d k - j k) (c + Δ k ω)
          = resp lam θ (T k ω) 0 n a c + (-(j k : ℝ), (j k : ℝ)) :=
      (Finset.eventually_all K).2 fun k _ => hid k
    exact ae_iff.1 this
  have hcover : {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * D ∧ |(c : ℝ) - p₂| ≤ H * t * D ∧
        30 * C0 * (t + L) * Q n < resAt lam θ ω 0 n a c}
      ⊆ null ∪ ⋃ k ∈ K, (far k ∪ T k ⁻¹' bad) := by
    rintro ω ⟨a', c', ha', hc', hres⟩
    by_cases hω : ω ∈ null
    · exact Or.inl hω
    refine Or.inr ?_
    have hid' := not_not.1 hω
    have hHs : H * t * D = H * s := by rw [hs]; ring
    obtain ⟨hk1, hsub1⟩ := index_mem (a' : ℝ) p₁ s H hs0 (hHs ▸ ha')
    obtain ⟨hk2, hsub2⟩ := index_mem (c' : ℝ) p₂ s H hs0 (hHs ▸ hc')
    set k : ℤ × ℤ := (round (((a' : ℝ) - p₁) / s), round (((c' : ℝ) - p₂) / s)) with hk
    have hkK : k ∈ K := Finset.mem_product.2 ⟨hk1, hk2⟩
    refine Set.mem_iUnion₂.2 ⟨k, hkK, ?_⟩
    by_cases hfk : ω ∈ far k
    · exact Or.inl hfk
    refine Or.inr ?_
    have hΔk : |(Δ k ω : ℝ) - d k - n * j k|
        ≤ C * (Real.sqrt (n * t' * (|(d k : ℝ)| + n * |(j k : ℝ)|)) + n * t') := not_lt.1 hfk
    replace hsub1 : |(a' : ℝ) - q₁ k| ≤ s := hsub1
    replace hsub2 : |(c' : ℝ) - q₂ k| ≤ s := hsub2
    -- the sizes of the centre and of the integers of the shift
    have hround1 := abs_sub_round (q₁ k)
    have hround2 := abs_sub_round ((q₂ k - q₁ k) / ((n : ℝ) + 1))
    have hjk : (j k : ℝ) = (round ((q₂ k - q₁ k) / ((n : ℝ) + 1)) : ℝ) := rfl
    have hdk : (d k : ℝ) = (round (q₁ k) : ℝ) + j k := by
      change ((round (q₁ k) + j k : ℤ) : ℝ) = _
      push_cast; rfl
    have hcentre : |q₂ k - q₁ k - ((n : ℝ) + 1) * j k| ≤ ((n : ℝ) + 1) / 2 := by
      have e : q₂ k - q₁ k - ((n : ℝ) + 1) * j k
          = ((n : ℝ) + 1) * ((q₂ k - q₁ k) / ((n : ℝ) + 1) - j k) := by
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1), hjk]
      have := mul_le_mul_of_nonneg_left hround2 (by positivity : (0 : ℝ) ≤ n + 1)
      linarith
    have hq : ∀ (p : ℝ) (i : ℤ), |p| ≤ H * t * D → i ∈ Finset.Icc (-⌈H⌉) ⌈H⌉ →
        |p + i * s| ≤ (2 * H + 1) * s := by
      intro p i hp hi
      have h3 : (⌈H⌉ : ℝ) < H + 1 := Int.ceil_lt_add_one H
      have hi' : |(i : ℝ)| ≤ (⌈H⌉ : ℝ) := by
        rw [Finset.mem_Icc] at hi
        rw [abs_le]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos hs0]
      have h5 : |(i : ℝ)| * s ≤ (H + 1) * s :=
        mul_le_mul_of_nonneg_right (by linarith) hs0.le
      have h6 : |p| ≤ H * s := by rw [hs, ← mul_assoc]; exact hp
      linarith
    have hq1s : |q₁ k| ≤ (2 * H + 1) * s := hq p₁ k.1 hp₁ hk1
    have hq2s : |q₂ k| ≤ (2 * H + 1) * s := hq p₂ k.2 hp₂ hk2
    have hV : |(d k : ℝ)| + n * |(j k : ℝ)| ≤ 10 * H * s := by
      have h1 : |(d k : ℝ)| ≤ |q₁ k| + 1 / 2 + |(j k : ℝ)| := by
        rw [hdk]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
        have := abs_sub_abs_le_abs_sub (round (q₁ k) : ℝ) (q₁ k)
        rw [abs_sub_comm] at this
        linarith
      have h2 : ((n : ℝ) + 1) * |(j k : ℝ)| ≤ |q₂ k - q₁ k| + ((n : ℝ) + 1) / 2 := by
        have := abs_sub_abs_le_abs_sub (((n : ℝ) + 1) * j k) (q₂ k - q₁ k)
        rw [abs_sub_comm (((n : ℝ) + 1) * j k), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at this
        linarith
      have h3 : |q₂ k - q₁ k| ≤ |q₂ k| + |q₁ k| := abs_sub _ _
      have h4 : s ≤ H * s := le_mul_of_one_le_left hs0.le hH
      have h5 : (n : ℝ) + 1 ≤ s := le_trans hDn hDs
      linarith
    -- the error of the shift
    have herr : |(Δ k ω : ℝ) - d k - n * j k| ≤ ((n : ℝ) + 1) * (2 * t' * Q n) := by
      refine le_trans hΔk ?_
      have hsq : Real.sqrt (n * t' * (|(d k : ℝ)| + n * |(j k : ℝ)|))
          ≤ ((n : ℝ) + 1) * t' * Real.sqrt (10 * H * Q n) := by
        have h1 : (n : ℝ) * t' * (|(d k : ℝ)| + n * |(j k : ℝ)|)
            ≤ (((n : ℝ) + 1) * t') ^ 2 * (10 * H * Q n) := by
          have h2 : |(d k : ℝ)| + n * |(j k : ℝ)| ≤ 10 * H * (t' * (((n : ℝ) + 1) * Q n)) := by
            refine le_trans hV (mul_le_mul_of_nonneg_left ?_ (by linarith))
            rw [← hDQ]; exact hst'
          have h3 : (n : ℝ) * t' ≤ ((n : ℝ) + 1) * t' :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          refine le_trans (mul_le_mul h3 h2 (by positivity) (by positivity)) (le_of_eq ?_)
          ring
        refine le_trans (Real.sqrt_le_sqrt h1) (le_of_eq ?_)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hroot : C * Real.sqrt (10 * H * Q n) ≤ Q n := by
        have h1 : C * Real.sqrt (10 * H * Q n) = Real.sqrt (C ^ 2 * (10 * H * Q n)) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
        rw [h1, Real.sqrt_le_left hQn0.le]
        have := mul_le_mul_of_nonneg_right hQbig hQn0.le
        nlinarith
      have hA : C * Real.sqrt (n * t' * (|(d k : ℝ)| + n * |(j k : ℝ)|))
          ≤ ((n : ℝ) + 1) * t' * Q n := by
        refine le_trans (mul_le_mul_of_nonneg_left hsq hC.le) ?_
        have := mul_le_mul_of_nonneg_left hroot
          (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * t')
        linarith
      have hB : C * (n * t') ≤ ((n : ℝ) + 1) * t' * Q n := by
        have h1 : (n : ℝ) * t' ≤ ((n : ℝ) + 1) * t' :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 := mul_le_mul h1 hQC hC.le (by positivity)
        linarith
      rw [mul_add]
      linarith
    have herrD : |(Δ k ω : ℝ) - d k - n * j k| ≤ 2 * t' * D := by
      refine le_trans herr (le_of_eq ?_)
      rw [hDQ]; ring
    -- the inputs seen by the other copy
    set a : ℤ := a' - d k + j k with ha
    set c : ℤ := c' - Δ k ω with hc
    have haR : (a : ℝ) = (a' : ℝ) - round (q₁ k) := by
      rw [ha]; push_cast; rw [hdk]; ring
    have hcR : (c : ℝ) = (c' : ℝ) - Δ k ω := by rw [hc]; push_cast; ring
    have haD : |(a : ℝ)| ≤ 4 * t' * D := by
      have e : (a : ℝ) = ((a' : ℝ) - q₁ k) + (q₁ k - round (q₁ k)) := by rw [haR]; ring
      have h1 : |(a : ℝ)| ≤ s + 1 / 2 := by
        rw [e]; exact le_trans (abs_add_le _ _) (add_le_add hsub1 hround1)
      have : (1 : ℝ) / 2 ≤ D := by linarith
      linarith
    have hcD : |(c : ℝ)| ≤ 4 * t' * D := by
      have e : (c : ℝ) = ((c' : ℝ) - q₂ k) + ((q₂ k - q₁ k - ((n : ℝ) + 1) * j k)
          + (q₁ k - round (q₁ k)) - ((Δ k ω : ℝ) - d k - n * j k)) := by
        rw [hcR, hdk]; ring
      have h1 : |(c : ℝ)| ≤ s + (((n : ℝ) + 1) / 2 + 1 / 2 + 2 * t' * D) := by
        rw [e]
        refine le_trans (abs_add_le _ _) (add_le_add hsub2 ?_)
        exact le_trans (abs_sub _ _)
          (add_le_add (le_trans (abs_add_le _ _) (add_le_add hcentre hround1)) herrD)
      have : ((n : ℝ) + 1) / 2 + 1 / 2 ≤ D := by linarith
      linarith
    have hshift := resAt_shift lam θ ω (T k ω) n a c (d k) (j k) (Δ k ω) (hid' k hkK a c)
    have ea : a + d k - j k = a' := by rw [ha]; ring
    have ec : c + Δ k ω = c' := by rw [hc]; ring
    rw [ea, ec] at hshift
    have hdiv : |(Δ k ω : ℝ) - d k - n * j k| / (n + 1) ≤ 2 * t' * Q n := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine ⟨a, c, haD, hcD, ?_⟩
    have h1 : 30 * C0 * (t + L) * Q n < resAt lam θ (T k ω) 0 n a c + 2 * t' * Q n :=
      lt_of_lt_of_le hres (le_trans hshift (add_le_add le_rfl hdiv))
    have h2 : C0 * (4 * t') * Q n + 2 * t' * Q n ≤ 30 * C0 * (t + L) * Q n := by
      have h3 : t' ≤ 5 * (t + L) := by rw [ht']; linarith
      have h4 : C0 * (4 * t') + 2 * t' ≤ 30 * C0 * (t + L) := by
        have h5 : 2 * t' ≤ 2 * C0 * t' := by nlinarith
        have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 6 * C0)
        linarith
      have := mul_le_mul_of_nonneg_right h4 hQn0.le
      linarith
    linarith
  -- the probability
  have hone : ∀ k ∈ K, lawLeft lam (far k ∪ T k ⁻¹' bad)
      ≤ ENNReal.ofReal (3 * Real.exp (-t')) := by
    intro k _
    have h1 : lawLeft lam (far k) ≤ ENNReal.ofReal (2 * Real.exp (-t')) := htail k t' ht'1
    have h2 : lawLeft lam (T k ⁻¹' bad) ≤ ENNReal.ofReal (Real.exp (-t')) := by
      refine le_trans (Measure.le_map_apply (hT k).measurable.aemeasurable bad) ?_
      rw [(hT k).map_eq]
      exact le_trans hbadle (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add h1 h2) (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  refine le_trans (measure_mono hcover) (le_trans (measure_union_le _ _) ?_)
  rw [hnull0, zero_add]
  refine le_trans (measure_biUnion_finset_le _ _) (le_trans (Finset.sum_le_sum hone) ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (count_bound H t hH K.card hcard)

end ArwHyper
