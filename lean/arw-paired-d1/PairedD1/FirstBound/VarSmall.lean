/-
The averages of the responses concentrate (lines 626-631 and 686-690).

The conditional variance estimate is applied to `K` intervals of equal length. The boxes of the
intervals make each interval good off a probability of order `K ^ (-20)`, the uniform estimate
gives the fourth moment of the supremum, and the sum of the `K` terms tends to zero with `1 / K`
because `β > 1 / 2`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics
import PairedD1.FirstBound.TailMoment

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The intervals of a cut into `K` parts. -/
private lemma P1_VarSmall_cut {N K i : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (hi : i < K) :
    cutAt N K i < cutAt N K (i + 1) ∧ N ≤ 2 * K * (cutAt N K (i + 1) - cutAt N K i) ∧
      cutAt N K (i + 1) - cutAt N K i ≤ N / K + 1 ∧ cutAt N K (i + 1) ≤ N := by
  have hq : 2 ≤ N / K := (Nat.le_div_iff_mul_le hK).2 hN
  have hNq : N < K * (N / K + 1) := Nat.lt_mul_div_succ N hK
  have hNq' : N ≤ 2 * K * (N / K) := by
    have h1 : K * (N / K + 1) ≤ K * (2 * (N / K)) := Nat.mul_le_mul_left _ (by omega)
    have h2 : K * (2 * (N / K)) = 2 * K * (N / K) := by ring
    omega
  have h4 : cutAt N K (i + 1) ≤ N := by
    refine (Nat.div_le_div_right (Nat.mul_le_mul_right N (show i + 1 ≤ K by omega))).trans_eq ?_
    exact Nat.mul_div_cancel_left N hK
  have h5 : cutAt N K i + N / K ≤ cutAt N K (i + 1) := by
    refine (Nat.le_div_iff_mul_le hK).2 ?_
    have h6 : cutAt N K i * K ≤ i * N := Nat.div_mul_le_self _ _
    have h7 : N / K * K ≤ N := Nat.div_mul_le_self _ _
    rw [add_mul, add_mul, one_mul]
    omega
  have h8 : cutAt N K (i + 1) ≤ cutAt N K i + N / K + 1 := by
    unfold cutAt
    rw [add_mul, one_mul, Nat.add_div hK]
    split_ifs <;> omega
  have h9 : N / K ≤ cutAt N K (i + 1) - cutAt N K i := by omega
  exact ⟨by omega, hNq'.trans (Nat.mul_le_mul_left _ h9), by omega, h4⟩

/-- The choice of the number of intervals. -/
private lemma P1_VarSmall_choose {β : ℝ} (hβ : 1 / 2 < β) (C ε C' : ℝ) (hε : 0 < ε)
    (_ : 0 < C') : ∃ K : ℕ, 2 ≤ K ∧ C * (Real.log (2 + K) ^ 4 * (2 + (K : ℝ)) ^ (1 - 2 * β)) ≤ ε
      ∧ C' * Real.log (2 + K) ≤ K := by
  have hx : Tendsto (fun K : ℕ => 2 + (K : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => C * (Real.log x / x ^ ((2 * β - 1) / 4)) ^ 4) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (2 * β - 1) / 4) (by linarith)).tendsto_div_nhds_zero
    simpa using (h.pow 4).const_mul C
  have h2 : Tendsto (fun x : ℝ => (2 * C') * (Real.log x / x ^ (1 : ℝ))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero
    simpa using h.const_mul (2 * C')
  have e1 := hx.eventually (h1.eventually_le_const hε)
  have e2 := hx.eventually (h2.eventually_le_const one_pos)
  obtain ⟨K, ⟨a, b⟩, hK⟩ := ((e1.and e2).and (eventually_ge_atTop 2)).exists
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hx0 : (0 : ℝ) < 2 + K := by linarith
  refine ⟨K, hK, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ a
    have h3 : ((2 + (K : ℝ)) ^ ((2 * β - 1) / 4)) ^ 4 = (2 + (K : ℝ)) ^ (2 * β - 1) := by
      rw [← Real.rpow_mul_natCast hx0.le]
      congr 1
      push_cast; ring
    rw [div_pow, h3, show 1 - 2 * β = -(2 * β - 1) by ring, Real.rpow_neg hx0.le, div_eq_mul_inv]
  · rw [Real.rpow_one, mul_div_assoc', div_le_one hx0] at b
    linarith

set_option maxHeartbeats 600000 in
-- one long chain of estimates
theorem P1_VarSmall_holds (𝓜 : Set Model) : P1_VarSmall 𝓜 := by
  intro _ _ _ hUni hBox hVar lam hl β hβ hβ1 δ hδ hδ4 ε hε
  obtain ⟨C1, hC1, hU⟩ := hUni lam hl β hβ hβ1
  obtain ⟨C, hC, hB1, hB2⟩ := hBox lam hl β hβ hβ1
  obtain ⟨C2, hC2, hB2'⟩ := hB2 1 le_rfl
  obtain ⟨Cs, hCs, hV⟩ := hVar
  obtain ⟨c4, hc4, htail⟩ := Lib_Tail_fourth
  set C3 : ℝ := 42 * C2 + 1 with hC3
  have hC30 : 0 < C3 := by positivity
  set M0 : ℝ := c4 * ((3 * C1 + 2) * (31 * (C3 + 1))) with hM0
  have hM00 : 0 < M0 := by
    have : 0 < c4 := by linarith
    positivity
  set Cb : ℝ := (C3 + 1) ^ 2 + ((C3 + 1) * M0 / δ) ^ 2 + 2 * M0 ^ 2 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set Ct : ℝ := 4000 * Cb * ((2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (2 * β - 1) + 1) with hCt
  obtain ⟨K, hK2, hKε, hKlog⟩ := P1_VarSmall_choose hβ Ct ε (18 * (C3 + 1)) hε (by positivity)
  have hK0 : 0 < K := by omega
  have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hK1 : (1 : ℝ) ≤ K := by linarith
  set x : ℝ := 2 + (K : ℝ) with hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  set B : ℝ := 31 * (C3 + 1) * L with hB
  have hB1' : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  obtain ⟨AU, -, hUA⟩ := hU B hB1'
  obtain ⟨Aa, Na, hBa⟩ := hB1 K hK2
  obtain ⟨Ab, Nb, hBb⟩ := hB2' K hK2
  set AL : ℝ := (1920 * (K : ℝ) ^ 2 * Cs ^ 2 + 4 * K * Cs) * (20 * L) with hAL
  refine ⟨max (max AU AL) (max (max Aa Ab) 1), max (max Na Nb) (2 * K),
    fun A hA N hN hrec => ?_⟩
  have hAU : AU ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hAL' : AL ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hAa : Aa ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hA))
  have hAb : Ab ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hA))
  have hA1 : 1 ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  have hNa : Na ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNb : Nb ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNK : 2 * K ≤ N := (le_max_right _ _).trans hN
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hβ0 : 0 ≤ β := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set Q : ℝ := Qs β A N with hQ
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow hN1' hβ0)
  have hQ0 : 0 ≤ Q := by linarith
  set DN : ℝ := bigD (Qs β A) N with hDN
  have hDNv : DN = ((N : ℝ) + 1) * Q := rfl
  have hDN0 : 0 ≤ DN := by rw [hDNv]; positivity
  set W : ℕ := ⌊δ * DN⌋₊ with hW
  have hWD : (W : ℝ) ≤ DN :=
    (Nat.floor_le (mul_nonneg hδ.le hDN0)).trans (mul_le_of_le_one_left hDN0 (by linarith))
  have hW1 : δ * DN ≤ (W : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  set m : ℕ → ℕ := fun i => cutAt N K (i + 1) - cutAt N K i with hm
  set E : ℕ → ℤ := fun i => ⌈C3 * Qs β A (m i) * L⌉ with hE
  set Emax : ℕ := ⌈C3 * Q * L⌉₊ with hEmax
  set D : ℕ := W + 30 * (N + 1) * Emax with hD
  set t : ℝ := 20 * L with ht
  have ht1 : 1 ≤ t := by linarith
  -- one interval
  set θ : ℝ := (2 / (K : ℝ)) ^ β with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 hK2') hβ0
  have hstep : ∀ i < K, 1 ≤ m i ∧ m i ≤ N ∧ (m i : ℝ) + 1 ≤ 3 * N / K ∧
      1 ≤ Qs β A (m i) ∧ Qs β A (m i) ≤ θ * Q ∧ A ≤ Qs β A (m i) ∧
      C3 * Qs β A (m i) * L ≤ E i ∧ (E i : ℝ) ≤ (C3 + 1) * Qs β A (m i) * L ∧
      E i ≤ Emax := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := P1_VarSmall_cut hK0 hNK hi
    have hm1 : 1 ≤ m i := by simp only [hm]; omega
    have hmN : m i ≤ N := by simp only [hm]; omega
    have hm1' : (1 : ℝ) ≤ m i := by exact_mod_cast hm1
    have hmq : (m i : ℝ) ≤ N / K + 1 := by
      have h5 : (m i : ℝ) ≤ ((N / K : ℕ) : ℝ) + 1 := by exact_mod_cast h3
      have h6 : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / K := Nat.cast_div_le
      linarith
    have hNK' : 2 ≤ (N : ℝ) / K := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast hNK
    have hmq2 : (m i : ℝ) ≤ 2 / K * N := by
      have : 2 / (K : ℝ) * N = 2 * ((N : ℝ) / K) := by ring
      linarith
    have hQm1 : 1 ≤ Qs β A (m i) :=
      one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow hm1' hβ0)
    have hQmA : A ≤ Qs β A (m i) := le_mul_of_one_le_right hA0 (Real.one_le_rpow hm1' hβ0)
    have hQmθ : Qs β A (m i) ≤ θ * Q := by
      have h5 : (m i : ℝ) ^ β ≤ θ * (N : ℝ) ^ β := by
        rw [hθ, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hmq2 hβ0
      refine (mul_le_mul_of_nonneg_left h5 hA0).trans_eq ?_
      rw [hQ]; unfold Qs; ring
    have hEl : C3 * Qs β A (m i) * L ≤ E i := Int.le_ceil _
    have hEu : (E i : ℝ) ≤ (C3 + 1) * Qs β A (m i) * L := by
      have h5 := (Int.ceil_lt_add_one (C3 * Qs β A (m i) * L)).le
      have h6 : 1 ≤ Qs β A (m i) * L := one_le_mul_of_one_le_of_one_le hQm1 hL1
      have h7 : (C3 + 1) * Qs β A (m i) * L = C3 * Qs β A (m i) * L + Qs β A (m i) * L := by ring
      change (E i : ℝ) ≤ C3 * Qs β A (m i) * L + 1 at h5
      linarith
    have hEmax' : E i ≤ Emax := by
      refine Int.ceil_le.2 ?_
      have h5 : Qs β A (m i) ≤ Q := hQmθ.trans (mul_le_of_le_one_left hQ0 hθ1)
      push_cast
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC30.le) hL0).trans
        (Nat.le_ceil _)
    refine ⟨hm1, hmN, ?_, hQm1, hQmθ, hQmA, hEl, hEu, hEmax'⟩
    have h8 : 3 * (N : ℝ) / K = 3 * ((N : ℝ) / K) := by ring
    linarith
  -- the supremum
  set h0 : ℝ × ℝ := (fmean lam N, gmean lam N) with hh0
  set M : ℝ := M0 * L * Q with hM
  have hDB : (D : ℝ) ≤ B * DN := by
    have h1 : (Emax : ℝ) ≤ (C3 + 1) * Q * L := by
      have h2 := (Nat.ceil_lt_add_one (show 0 ≤ C3 * Q * L by positivity)).le
      have h3 : 1 ≤ Q * L := one_le_mul_of_one_le_of_one_le hQ1 hL1
      have h4 : (C3 + 1) * Q * L = C3 * Q * L + Q * L := by ring
      rw [← hEmax] at h2
      linarith
    have h5 : (D : ℝ) = W + 30 * ((N : ℝ) + 1) * Emax := by rw [hD]; push_cast; ring
    have h6 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 30 * ((N : ℝ) + 1) by positivity)
    have h7 : 30 * ((N : ℝ) + 1) * ((C3 + 1) * Q * L) = 30 * (C3 + 1) * L * DN := by
      rw [hDNv]; ring
    have h8 : DN ≤ (C3 + 1) * L * DN :=
      le_mul_of_one_le_left hDN0 (one_le_mul_of_one_le_of_one_le (by linarith) hL1)
    have h9 : B * DN = 30 * (C3 + 1) * L * DN + (C3 + 1) * L * DN := by rw [hB]; ring
    linarith
  have hsup : ∫⁻ σ, ENNReal.ofReal (supDev 0 σ N D h0 ^ 4) ∂lawLeft lam
      ≤ ENNReal.ofReal (M ^ 4) := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    set a : ℝ := C1 * Real.log (2 + B) * Q + 2 * D / ((N : ℝ) + 1) with ha
    set b : ℝ := C1 * Q with hb
    have hlB : 0 ≤ Real.log (2 + B) := Real.log_nonneg (by linarith)
    have ha0 : 0 ≤ a := add_nonneg (mul_nonneg (mul_nonneg hC1.le hlB) hQ0) (by positivity)
    have hb0 : 0 < b := mul_pos hC1 (by linarith)
    have hne : Nonempty (Finset.Icc (-(D : ℤ)) D) := ⟨⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩⟩
    have hS0 : ∀ σ, 0 ≤ supDev 0 σ N D h0 := fun σ =>
      Real.iSup_nonneg fun _ => (abs_nonneg _).trans (le_max_left _ _)
    have h1 := htail (lawLeft lam) (fun σ => supDev 0 σ N D h0) hS0 a b ha0 hb0 (by
      intro u hu
      refine le_trans (measure_mono ?_) (hUA A hAU N hrec.1 N hN1 le_rfl u (0, 0) hu ?_ ?_)
      · intro σ hσ
        change a + b * u < supDev 0 σ N D h0 at hσ
        by_contra hbad
        refine absurd hσ (not_lt.2 (ciSup_le fun y => ?_))
        obtain ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ := y
        rw [Finset.mem_Icc] at hy1 hy2
        have c1 : |(y1 : ℝ)| ≤ D := abs_le.2 ⟨by exact_mod_cast hy1.1, by exact_mod_cast hy1.2⟩
        have c2 : |(y2 : ℝ)| ≤ D := abs_le.2 ⟨by exact_mod_cast hy2.1, by exact_mod_cast hy2.2⟩
        have hbox : (D : ℝ) ≤ B * u * DN := by
          refine hDB.trans (mul_le_mul_of_nonneg_right ?_ hDN0)
          exact le_mul_of_one_le_right (by linarith) hu
        have herr : errS lam σ 0 N y1 y2 ≤ C1 * (u + Real.log (2 + B)) * Q := by
          refine not_lt.1 fun h => hbad ⟨y1, y2, ?_, ?_, h⟩
          · rw [sub_zero]; exact c1.trans hbox
          · rw [sub_zero]; exact c2.trans hbox
        have haff : ∀ z1 z2 : ℤ, |(z1 : ℝ)| ≤ D → |(z2 : ℝ)| ≤ D →
            |((z1 : ℝ) - z2) / ((N : ℝ) + 1)| ≤ 2 * D / ((N : ℝ) + 1) := by
          intro z1 z2 d1 d2
          rw [abs_div, abs_of_pos hNpos]
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          have := abs_sub (z1 : ℝ) z2
          linarith
        have htot : a + b * u
            = C1 * (u + Real.log (2 + B)) * Q + 2 * D / ((N : ℝ) + 1) := by rw [ha, hb]; ring
        change bigger (respS 0 σ 0 N y1 y2 - h0) ≤ a + b * u
        rw [htot]
        obtain ⟨d1, d2⟩ := max_le_iff.1 herr
        dsimp only [residS, Prod.fst_sub, Prod.snd_sub] at d1 d2
        refine max_le ?_ ?_
        · have := abs_add_le ((respS 0 σ 0 N y1 y2).1 - ((y1 : ℝ) - y2) / ((N : ℝ) + 1)
            - fmean lam N) (((y1 : ℝ) - y2) / ((N : ℝ) + 1))
          have := haff y1 y2 c1 c2
          rw [Prod.fst_sub, hh0]
          refine le_trans (le_of_eq ?_) (le_trans ‹_ ≤ _ + _› (add_le_add d1 this))
          congr 1; ring
        · have := abs_add_le ((respS 0 σ 0 N y1 y2).2 - ((y2 : ℝ) - y1) / ((N : ℝ) + 1)
            - gmean lam N) (((y2 : ℝ) - y1) / ((N : ℝ) + 1))
          have := haff y2 y1 c2 c1
          rw [Prod.snd_sub, hh0]
          refine le_trans (le_of_eq ?_) (le_trans ‹_ ≤ _ + _› (add_le_add d2 this))
          congr 1; ring
      · rw [abs_zero]; exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) hDN0))
      · rw [abs_zero]; exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) hDN0)))
    refine h1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 4))
    · exact mul_nonneg (by linarith) (by linarith)
    have h2 : 2 * (D : ℝ) / ((N : ℝ) + 1) ≤ 2 * B * Q := by
      rw [div_le_iff₀ hNpos]
      have : 2 * B * Q * ((N : ℝ) + 1) = 2 * (B * DN) := by rw [hDNv]; ring
      linarith
    have h3 : Real.log (2 + B) ≤ 2 * B := by
      have := Real.log_le_sub_one_of_pos (x := 2 + B) (by linarith)
      linarith
    have h4 : a + b ≤ (3 * C1 + 2) * B * Q := by
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC1.le) hQ0
      have h6 : C1 * Q ≤ C1 * B * Q :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC1.le hB1') hQ0
      have h7 : (3 * C1 + 2) * B * Q = C1 * (2 * B) * Q + C1 * B * Q + 2 * B * Q := by ring
      rw [ha, hb]
      linarith
    refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans_eq ?_
    rw [hM, hM0, hB]; ring
  -- the bad blocks
  set q : ℝ := 2 * Real.exp (-t) with hq
  have hgood : ∀ i < K, lawLeft lam {σ | ¬ GoodBlock 0 σ N (cutAt N K i) (m i) (E i)
      (centre lam N K i) (C * (K : ℝ) ^ 3 * t * DN) (fmean lam (m i), gmean lam (m i)) W}
      ≤ ENNReal.ofReal q := by
    intro i hi
    obtain ⟨hm1, hmN, hm3, hQm1, hQmθ, hQmA, hEl, hEu, -⟩ := hstep i hi
    have hsm : cutAt N K i + m i = cutAt N K (i + 1) := by
      have := (P1_VarSmall_cut hK0 hNK hi).1
      simp only [hm]; omega
    have ha := hBa A hAa N hNa hrec t ht1
    have hb := hBb A hAb N hNb hrec i hi t t ht1 (Or.inr (by linarith)) ht1
    have h6 : 6 * ((m i : ℝ) + 1) * E i ≤ DN := by
      have h1 : (E i : ℝ) ≤ (C3 + 1) * Q * L := by
        refine hEu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hQmθ.trans (mul_le_of_le_one_left hQ0 hθ1)) (by linarith)) hL0)
      have hE0 : (0 : ℝ) ≤ E i :=
        le_trans (mul_nonneg (mul_nonneg hC30.le (by linarith)) hL0) hEl
      have h2 : 6 * ((m i : ℝ) + 1) * E i ≤ 6 * (3 * N / K) * ((C3 + 1) * Q * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm3 (by norm_num)) h1 hE0 (by positivity)
      have h3 : 6 * (3 * (N : ℝ) / K) * ((C3 + 1) * Q * L)
          = (18 * (C3 + 1) * L / K) * (N * Q) := by ring
      have h4 : 18 * (C3 + 1) * L / K ≤ 1 := (div_le_one (by positivity)).2 hKlog
      have h5 : (N : ℝ) * Q ≤ DN := by
        rw [hDNv]; exact mul_le_mul_of_nonneg_right (by linarith) hQ0
      refine h2.trans (h3.trans_le ?_)
      exact (mul_le_of_le_one_left (by positivity) h4).trans h5
    have hthr : C2 * Qs β A (m i) * (t + Real.log (2 + K) + Real.log (2 + t)) ≤ E i := by
      refine le_trans ?_ hEl
      have h1 : Real.log (2 + t) ≤ 21 * L := by
        have := Real.log_le_sub_one_of_pos (x := 2 + t) (by linarith)
        linarith
      have h2 : t + Real.log (2 + K) + Real.log (2 + t) ≤ 42 * L := by
        rw [← hx, ← hL]; linarith
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC2.le (by linarith))).trans ?_
      have h3 : 0 ≤ Qs β A (m i) * L := mul_nonneg (by linarith) hL0
      have h4 : C3 * Qs β A (m i) * L
          = C2 * Qs β A (m i) * (42 * L) + Qs β A (m i) * L := by rw [hC3]; ring
      linarith
    have hsub : {σ | ¬ GoodBlock 0 σ N (cutAt N K i) (m i) (E i)
        (centre lam N K i) (C * (K : ℝ) ^ 3 * t * DN) (fmean lam (m i), gmean lam (m i)) W}
        ⊆ {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ DN ∧ |(c : ℝ)| ≤ DN ∧ ∃ i < K,
            C * (K : ℝ) ^ 3 * t * DN
              < bigger (((cutR 0 ω 0 N a c (cutAt N K i) : ℝ),
                  (cutL 0 ω 0 N a c (cutAt N K (i + 1)) : ℝ)) - centre lam N K i)} ∪
          boxBad lam (cutAt N K i) (m i) (centre lam N K i) (C * (K : ℝ) ^ 3 * t * DN + DN)
            (C2 * Qs β A (m i) * (t + Real.log (2 + K) + Real.log (2 + t))) := by
      intro σ hσ
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      obtain ⟨c1, c2⟩ := hcon
      refine hσ ⟨fun a ha' c hc' => ?_, fun a c ha' hc' => ?_⟩
      · refine not_lt.1 fun h => c1 ⟨a, c, ?_, ?_, i, hi, ?_⟩
        · rw [Finset.mem_Icc] at ha'
          have h1 : (a : ℝ) ≤ W := by exact_mod_cast ha'.2
          have h2 : (0 : ℝ) ≤ a := by exact_mod_cast ha'.1
          rw [abs_of_nonneg h2]; exact h1.trans hWD
        · rw [Finset.mem_Icc] at hc'
          have h1 : (c : ℝ) ≤ W := by exact_mod_cast hc'.2
          have h2 : (0 : ℝ) ≤ c := by exact_mod_cast hc'.1
          rw [abs_of_nonneg h2]; exact h1.trans hWD
        · rw [← hsm]; exact h
      · refine le_trans (not_lt.1 fun h => c2 ⟨a, c, ?_, ?_, h⟩) hthr
        · exact ha'.trans (add_le_add le_rfl h6)
        · exact hc'.trans (add_le_add le_rfl h6)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add ha hb).trans_eq ?_))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, hq, two_mul]
  -- the variance estimate
  have hcut0 : cutAt N K 0 = 0 := by simp [cutAt]
  have hcutK : cutAt N K K = N := Nat.mul_div_cancel_left N hK0
  have hmain := hV lam hl 0 N K (cutAt N K) hcut0 hcutK
    (fun i hi => (P1_VarSmall_cut hK0 hNK hi).1) E
    (fun i hi => by
      have h := (hstep i hi).2.2.2.2.2.2.1
      have h1 : (0 : ℝ) < E i := by
        have h2 := (hstep i hi).2.2.2.1
        refine lt_of_lt_of_le ?_ h
        exact mul_pos (mul_pos hC30 (by linarith)) (by linarith)
      have h3 : (0 : ℤ) < E i := by exact_mod_cast h1
      omega)
    W D t ht1 (centre lam N K) (C * (K : ℝ) ^ 3 * t * DN)
    (fun i => (fmean lam (m i), gmean lam (m i))) h0 q M (by positivity)
    (mul_nonneg (mul_nonneg hM00.le hL0) hQ0)
    (fun i hi => by
      obtain ⟨hm1, hmN, hm3, hQm1, hQmθ, hQmA, hEl, hEu, -⟩ := hstep i hi
      change Cs * ((N + 1) * Real.sqrt (30 * t * E i) + N * t) ≤ ((m i : ℕ) + 1) * E i
      have hEA : AL ≤ (E i : ℝ) := by
        have h1 : A ≤ C3 * Qs β A (m i) * L := by
          have h2 : 1 ≤ C3 * L := by
            have h3 : 1 ≤ C3 := by rw [hC3]; linarith
            exact one_le_mul_of_one_le_of_one_le h3 hL1
          have h4 := le_mul_of_one_le_right (show 0 ≤ Qs β A (m i) by linarith) h2
          have h5 : Qs β A (m i) * (C3 * L) = C3 * Qs β A (m i) * L := by ring
          linarith
        exact (hAL'.trans h1).trans hEl
      set e : ℝ := (E i : ℝ) with he
      have he0 : 0 ≤ e := by
        refine le_trans ?_ hEA
        positivity
      have hmi : (N : ℝ) ≤ 2 * K * m i := by exact_mod_cast (P1_VarSmall_cut hK0 hNK hi).2.1
      set y : ℝ := Real.sqrt (30 * t * e) with hy
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have h1 : 4 * K * Cs * y ≤ e / 2 := by
        have h2 : 8 * K * Cs * y ≤ e := by
          refine (pow_le_pow_iff_left₀ (by positivity) he0 two_ne_zero).1 ?_
          have h3 : (8 * K * Cs * y) ^ 2 = (1920 * (K : ℝ) ^ 2 * Cs ^ 2 * t) * e := by
            rw [mul_pow, hy, Real.sq_sqrt (mul_nonneg (by linarith) he0)]; ring
          have h4 : 1920 * (K : ℝ) ^ 2 * Cs ^ 2 * t ≤ e := by
            refine le_trans ?_ hEA
            rw [hAL]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by linarith)
          rw [h3, sq e]
          exact mul_le_mul_of_nonneg_right h4 he0
        linarith
      have h5 : 2 * K * Cs * t ≤ e / 2 := by
        have h6 : 4 * K * Cs * t ≤ e := by
          refine le_trans ?_ hEA
          rw [hAL]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by linarith)
        linarith
      have h7 : ((N : ℝ) + 1) * y + N * t ≤ N * (2 * y + t) := by
        have := mul_le_mul_of_nonneg_right (show (N : ℝ) + 1 ≤ 2 * N by linarith) hy0
        linarith
      have h8 : Cs * (N * (2 * y + t)) ≤ (m i : ℝ) * e := by
        have h9 := mul_le_mul_of_nonneg_right hmi (show 0 ≤ Cs * (2 * y + t) by
          exact mul_nonneg hCs.le (by linarith))
        have h10 : 2 * (K : ℝ) * m i * (Cs * (2 * y + t))
            = m i * (4 * K * Cs * y + 2 * K * Cs * t) := by ring
        have h11 := mul_le_mul_of_nonneg_left (show 4 * K * Cs * y + 2 * K * Cs * t ≤ e by linarith)
          (Nat.cast_nonneg (α := ℝ) (m i))
        linarith
      have h12 : (m i : ℝ) * e ≤ ((m i : ℝ) + 1) * e :=
        mul_le_mul_of_nonneg_right (by linarith) he0
      exact ((mul_le_mul_of_nonneg_left h7 hCs.le).trans h8).trans h12)
    (fun i hi => by
      have h := (hstep i hi).2.2.2.2.2.2.2.2
      have h1 : 30 * ((N : ℤ) + 1) * E i ≤ 30 * ((N : ℤ) + 1) * Emax :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : (D : ℤ) = W + 30 * ((N : ℤ) + 1) * Emax := by rw [hD]; push_cast; ring
      omega)
    hgood hsup
  refine hmain.trans ?_
  -- the sum of the terms
  set T : ℝ := Cb * (θ ^ 2 * L ^ 4 + x ^ (-10 : ℝ) * L ^ 4) * Q ^ 2 with hT
  have hterm : ∀ i ∈ Finset.range K, 4000 * ((E i : ℝ) ^ 2
      + ((N + 1) * E i / (W + 1)) ^ 2 * M ^ 2 + Real.sqrt (q + Real.exp (-t)) * M ^ 2)
      ≤ 4000 * T := by
    intro i hi
    obtain ⟨hm1, hmN, hm3, hQm1, hQmθ, hQmA, hEl, hEu, -⟩ := hstep i (Finset.mem_range.1 hi)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hE0 : (0 : ℝ) ≤ E i := le_trans (mul_nonneg (mul_nonneg hC30.le (by linarith)) hL0) hEl
    have h1 : (E i : ℝ) ≤ (C3 + 1) * θ * Q * L := by
      refine hEu.trans ?_
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQmθ (show 0 ≤ C3 + 1 by linarith)) hL0
      refine this.trans_eq (by ring)
    have h2 : ((N : ℝ) + 1) * E i / (W + 1) ≤ (C3 + 1) * θ * L / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ]
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((N : ℝ) + 1) * δ by positivity)
      have h4 := mul_le_mul_of_nonneg_left hW1 (show 0 ≤ (C3 + 1) * θ * L by positivity)
      have h5 : (C3 + 1) * θ * L * (δ * DN) = ((N : ℝ) + 1) * δ * ((C3 + 1) * θ * Q * L) := by
        rw [hDNv]; ring
      linarith
    have h6 : Real.sqrt (q + Real.exp (-t)) ≤ 2 * x ^ (-10 : ℝ) := by
      have h7 : Real.exp (-t) = (x ^ (-10 : ℝ)) ^ 2 := by
        rw [sq, ← Real.rpow_add hx0, Real.rpow_def_of_pos hx0, ← hL, ht]
        congr 1; ring
      rw [Real.sqrt_le_left (by positivity), hq, mul_pow, h7]
      have := sq_nonneg (x ^ (-10 : ℝ))
      linarith
    have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have a1 : (E i : ℝ) ^ 2 ≤ (C3 + 1) ^ 2 * (θ ^ 2 * L ^ 4 * Q ^ 2) := by
      refine (pow_le_pow_left₀ hE0 h1 2).trans ?_
      have := mul_le_mul_of_nonneg_left hL24
        (show 0 ≤ (C3 + 1) ^ 2 * θ ^ 2 * Q ^ 2 by positivity)
      refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
    have a2 : (((N : ℝ) + 1) * E i / (W + 1)) ^ 2 * M ^ 2
        ≤ ((C3 + 1) * M0 / δ) ^ 2 * (θ ^ 2 * L ^ 4 * Q ^ 2) := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (div_nonneg (mul_nonneg (by positivity) hE0) (by positivity)) h2 2)
        (sq_nonneg M)).trans_eq ?_
      rw [hM]; ring
    have a3 : Real.sqrt (q + Real.exp (-t)) * M ^ 2
        ≤ 2 * M0 ^ 2 * (x ^ (-10 : ℝ) * L ^ 4 * Q ^ 2) := by
      refine (mul_le_mul_of_nonneg_right h6 (sq_nonneg M)).trans ?_
      have := mul_le_mul_of_nonneg_left hL24
        (show 0 ≤ 2 * M0 ^ 2 * x ^ (-10 : ℝ) * Q ^ 2 by positivity)
      rw [hM]
      refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
    have hu : 0 ≤ θ ^ 2 * L ^ 4 * Q ^ 2 := by positivity
    have hv : 0 ≤ x ^ (-10 : ℝ) * L ^ 4 * Q ^ 2 := by positivity
    have hsplit : T = Cb * (θ ^ 2 * L ^ 4 * Q ^ 2) + Cb * (x ^ (-10 : ℝ) * L ^ 4 * Q ^ 2) := by
      rw [hT]; ring
    have b1 := mul_le_mul_of_nonneg_right (show (C3 + 1) ^ 2 + ((C3 + 1) * M0 / δ) ^ 2 ≤ Cb by
      rw [hCb]; exact le_add_of_nonneg_right (by positivity)) hu
    have b2 := mul_le_mul_of_nonneg_right (show 2 * M0 ^ 2 ≤ Cb by
      rw [hCb]; exact le_add_of_nonneg_left (by positivity)) hv
    rw [add_mul] at b1
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKθ : (K : ℝ) * θ ^ 2 ≤ (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (2 * β - 1) * x ^ (1 - 2 * β) := by
    have hK0' : (0 : ℝ) < K := by linarith
    have h1 : (K : ℝ) * θ ^ 2 = (2 : ℝ) ^ (2 * β) * (K : ℝ) ^ (1 - 2 * β) := by
      rw [hθ, ← Real.rpow_mul_natCast (by positivity), Real.div_rpow (by norm_num) hK0'.le,
        Real.rpow_sub hK0', Real.rpow_one, mul_comm β]
      push_cast
      ring
    have h2 : (K : ℝ) ^ (1 - 2 * β) ≤ (x / 2) ^ (1 - 2 * β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h3 : (x / 2) ^ (1 - 2 * β) = (2 : ℝ) ^ (2 * β - 1) * x ^ (1 - 2 * β) := by
      rw [Real.div_rpow hx0.le (by norm_num), show 2 * β - 1 = -(1 - 2 * β) by ring,
        Real.rpow_neg (by norm_num), div_eq_inv_mul]
    rw [h1, mul_assoc, ← h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hKx : (K : ℝ) * x ^ (-10 : ℝ) ≤ x ^ (1 - 2 * β) := by
    have h1 : (K : ℝ) * x ^ (-10 : ℝ) ≤ x * x ^ (-10 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : x * x ^ (-10 : ℝ) = x ^ (-9 : ℝ) := by
      rw [show (-9 : ℝ) = 1 + -10 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have h1 : (K : ℝ) * (4000 * T) ≤ Ct * (L ^ 4 * x ^ (1 - 2 * β)) * Q ^ 2 := by
    have h2 : (K : ℝ) * (4000 * T)
        = 4000 * Cb * (K * θ ^ 2 + K * x ^ (-10 : ℝ)) * (L ^ 4 * Q ^ 2) := by rw [hT]; ring
    have h3 : Ct * (L ^ 4 * x ^ (1 - 2 * β)) * Q ^ 2
        = 4000 * Cb * ((2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (2 * β - 1) * x ^ (1 - 2 * β)
          + x ^ (1 - 2 * β)) * (L ^ 4 * Q ^ 2) := by rw [hCt]; ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hKθ hKx) (by positivity)) (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right hKε (sq_nonneg Q))

end ArwHyper
