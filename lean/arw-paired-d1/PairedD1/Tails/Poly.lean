/-
`co:poly` (l.1797-1799): cut `{1, ..., n}` into the interval and its two complements
(`WindowProduct`), apply `th:full` on a chain of length `m`, and pay the factor
`(m + 1) (m ^ K + 1)` with a larger exponent.
-/
import PairedD1.Tails.EndStatements

open Filter MeasureTheory ArwHyper
open scoped Topology

namespace ArwPaired

/-- The count in an interval inside `{1, ..., n}` is the count of the pattern of the window. -/
lemma PolyPiece_count (n m : ℕ) (x : ℤ) (h1 : 1 ≤ x) (h2 : x + m ≤ n + 1) (y : seg 1 n → Bool) :
    countIn (seg 1 n) (seg x m) y
      = (Finset.univ.filter fun i : Fin m => window n x m y i = true).card := by
  have hmem : ∀ i : Fin m, (fun _ => x + (i.1 : ℤ)) ∈ seg 1 n := fun i =>
    Finset.mem_map.2 ⟨x + i.1, Finset.mem_Ico.2 ⟨by omega, by have := i.2; omega⟩, rfl⟩
  symm
  unfold countIn
  refine Finset.card_bij (fun i _ => ⟨_, hmem i⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    unfold window at hi
    rw [dite_eq_left (hmem i)] at hi
    exact ⟨Finset.mem_map.2 ⟨x + i.1, Finset.mem_Ico.2 ⟨by omega, by have := i.2; omega⟩, rfl⟩, hi⟩
  · intro i _ j _ hij
    have h := congrFun (congrArg Subtype.val hij) 0
    exact Fin.ext (by exact_mod_cast add_left_cancel h)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvI, hvy⟩ := hv
    obtain ⟨z, hz, hzv⟩ := Finset.mem_map.1 hvI
    rw [Finset.mem_Ico] at hz
    have hi : (z - x).toNat < m := by omega
    have e : (⟨_, hmem ⟨(z - x).toNat, hi⟩⟩ : seg 1 n) = v := by
      refine Subtype.ext ?_
      rw [← hzv]
      funext k
      show x + (((z - x).toNat : ℕ) : ℤ) = z
      omega
    refine ⟨⟨(z - x).toNat, hi⟩, ?_, e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold window
    rw [dite_eq_left (hmem _), e]
    exact hvy

theorem PolyPiece_holds : PolyPiece := by
  intro hChain hWin hFull K
  obtain ⟨β, c, C, hβ0, hβ, hc, hC, hfull⟩ := hFull
  set β' : ℝ := (β + 1 / 2) / 2 with hβ'
  set δ : ℝ := β' - β with hδdef
  have hδ : 0 < δ := by rw [hδdef, hβ']; linarith
  set K' : ℝ := max K 0 with hK'
  -- the factor of the window is paid by the larger exponent
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (K' + 1) * Real.exp (-(c / 2) * (m : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((K' + 1) / δ) (c / 2)
      (half_pos hc)).comp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
    refine h1.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg m), mul_div_cancel₀ _ hδ.ne']
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  have hB0 : 0 < B := by
    have h1 := hB ⟨1, rfl⟩
    simp only [Nat.cast_one, Real.one_rpow, one_mul] at h1
    exact lt_of_lt_of_le (Real.exp_pos _) h1
  refine ⟨β', c / 2, 4 * C * B, by rw [hβ']; linarith, by rw [hβ']; linarith, half_pos hc,
    by positivity, ?_⟩
  intro n m x hm hx hxm hmin p hp t ht
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  obtain ⟨q, hq, -⟩ := hChain m hm
  set s : ℝ := t * (m : ℝ) ^ δ with hsdef
  have hM : 1 ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1 hδ.le
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le ht hM
  have hts : t * (m : ℝ) ^ β' = s * (m : ℝ) ^ β := by
    rw [hsdef, mul_assoc, ← Real.rpow_add hm0, show δ + β = β' by rw [hδdef]; ring]
  set μ : ℝ := (ArwPoint.rhoCS 1 : ℝ) * m with hμ
  set E : Set (Fin m → Bool) :=
    {w | s * (m : ℝ) ^ β < |((Finset.univ.filter fun i : Fin m => w i = true).card : ℝ) - μ|}
    with hE
  have e1 : tailP n p (seg x m) μ (t * (m : ℝ) ^ β') = probP n p x m E := by
    unfold tailP probP
    refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
    rw [PolyPiece_count n m x hx hxm, hts, hE]
    rfl
  have e2 : tailP m q (seg 1 m) μ (s * (m : ℝ) ^ β) = probP m q 1 m E := by
    unfold tailP probP
    refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
    rw [PolyPiece_count m m 1 le_rfl (by omega), hE]
    rfl
  have hw := hWin n m x hm hx hxm p hp q hq E
  have hf : probP m q 1 m E ≤ C * Real.exp (-(c * s)) := e2 ▸ hfull m hm q hq s hs
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxm' : (x : ℝ) + m ≤ n + 1 := by exact_mod_cast hxm
  have hb : (0 : ℝ) ≤ (n : ℝ) - x - m + 2 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hP : 1 ≤ (m : ℝ) ^ K' := Real.one_le_rpow hm1 (le_max_right _ _)
  have hd : (x : ℝ) * ((n : ℝ) - x - m + 2) / ((n : ℝ) + 1) ≤ (m : ℝ) ^ K' + 1 := by
    rw [div_le_iff₀ hn1]
    have hmin' := le_trans hmin (Real.rpow_le_rpow_of_exponent_le hm1 (le_max_left K 0))
    rw [← hK'] at hmin'
    rcases min_le_iff.1 hmin' with h | h
    · exact mul_le_mul (by linarith) (by linarith) hb (by positivity)
    · rw [mul_comm]
      exact mul_le_mul (by linarith) (by linarith : (x : ℝ) ≤ n + 1) (by linarith)
        (by positivity)
  have hpref0 : 0 ≤ ((m : ℝ) + 1) * (x : ℝ) * ((n : ℝ) - x - m + 2) / ((n : ℝ) + 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one hx1)) hb) hn1.le
  have hpref : ((m : ℝ) + 1) * (x : ℝ) * ((n : ℝ) - x - m + 2) / ((n : ℝ) + 1)
      ≤ 4 * (m : ℝ) ^ (K' + 1) := by
    rw [Real.rpow_add_one hm0.ne',
      show ((m : ℝ) + 1) * (x : ℝ) * ((n : ℝ) - x - m + 2) / ((n : ℝ) + 1)
        = ((m : ℝ) + 1) * ((x : ℝ) * ((n : ℝ) - x - m + 2) / ((n : ℝ) + 1)) by ring]
    refine le_trans (mul_le_mul (show (m : ℝ) + 1 ≤ 2 * m by linarith)
      (show _ ≤ 2 * (m : ℝ) ^ K' from le_trans hd (by linarith))
      (div_nonneg (mul_nonneg (le_trans zero_le_one hx1) hb) hn1.le) (by positivity))
      (le_of_eq (by ring))
  have hexp : Real.exp (-(c * s))
      ≤ Real.exp (-(c / 2 * t)) * Real.exp (-(c / 2) * (m : ℝ) ^ δ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : t ≤ s := le_mul_of_one_le_right (le_trans zero_le_one ht) hM
    have h2 : (m : ℝ) ^ δ ≤ s := le_mul_of_one_le_left (le_trans zero_le_one hM) ht
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (half_pos hc).le
    linarith
  have hBm : (m : ℝ) ^ (K' + 1) * Real.exp (-(c / 2) * (m : ℝ) ^ δ) ≤ B := hB ⟨m, rfl⟩
  rw [e1]
  refine le_trans hw (le_trans (mul_le_mul_of_nonneg_left hf hpref0) ?_)
  refine le_trans (mul_le_mul hpref (mul_le_mul_of_nonneg_left hexp hC.le)
    (mul_nonneg hC.le (Real.exp_pos _).le) (by positivity)) ?_
  have h4 := mul_le_mul_of_nonneg_left hBm
    (show 0 ≤ 4 * C * Real.exp (-(c / 2 * t)) by positivity)
  refine le_trans (le_of_eq (by ring)) (le_trans h4 (le_of_eq (by ring)))

end ArwPaired
