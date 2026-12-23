/-
The dynamic reduction on the regions near a face: at a site of the region and at all its
neighbours the odometer is the one-dimensional one up to time `M²/2`.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

private theorem dynRegion_off (d N : ℕ) (s0 : Site d → ℤ) (t : ℕ) (y : Site d)
    (h : ¬ inCube d N y) : odo d N s0 t y = 0 := by
  cases t with
  | zero => rfl
  | succ t => simp [odo, h]

private theorem dynRegion_value (hF : FirstDeviation) (m N t : ℕ) (hM : 100 ≤ sideHalf N)
    (ht : t ≤ sideHalf N ^ 2 / 2) (y : Site (m + 1)) (hy : Folded N y)
    (h : ∀ k, k ≠ 0 → extDist N y 0 ≤ extDist N y k ∧
      9 * (sideHalf N : ℤ) ≤ 10 * extDist N y k + 10) :
    odoUnif (m + 1) N t y = odoUnif 1 N t (fun _ => y 0) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine congrArg (odoUnif 1 N t) (funext fun i => ?_)
    rw [Subsingleton.elim (α := Fin 1) i 0]
  have hne : (Finset.univ.erase (0 : Fin (m + 1))).Nonempty := by
    refine ⟨Fin.last m, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ (extDist N y) hne
  have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
  have hline : lineOdo N t (extDist N y 0) = odoUnif 1 N t (fun _ => y 0) := by
    refine congrArg (odoUnif 1 N t) (funext fun _ => ?_)
    unfold extDist
    ring
  have hfd := hF (m + 1) N y hy 0 b hb0.symm (h b hb0).1
    (fun k hk => hmin k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩))
  by_cases hr : extDist N y b = (sideHalf N : ℤ)
  · rw [hfd.1 hr t, hline]
  · rw [(hfd.2 hr).1 t ?_, hline]
    have h1 := (h b hb0).1
    have h2 := (h b hb0).2
    set r := extDist N y b
    set s := extDist N y 0
    have hMz : (100 : ℤ) ≤ sideHalf N := by exact_mod_cast hM
    have htz : 2 * (t : ℤ) ≤ (sideHalf N : ℤ) ^ 2 := by
      have : 2 * t ≤ sideHalf N ^ 2 := by omega
      exact_mod_cast this
    have hr8 : 8 * (sideHalf N : ℤ) ≤ 10 * r := by omega
    have hsq := mul_le_mul hr8 hr8 (by omega : (0 : ℤ) ≤ 8 * (sideHalf N : ℤ))
      (by omega : (0 : ℤ) ≤ 10 * r)
    have hbig : (t : ℤ) < r ^ 2 + 2 := by nlinarith
    omega

/-- The Laplacian at a site of the region is the one-dimensional one. -/
private theorem dynRegion_lap (hF : FirstDeviation) (hN : FoldNeighbor) (m N t : ℕ)
    (hM : 100 ≤ sideHalf N) (ht : t ≤ sideHalf N ^ 2 / 2) (x : Site (m + 1)) (hx : Folded N x)
    (h0 : ((sideHalf N : ℤ) + 1 - x 0) * 10 ≤ sideHalf N)
    (h1 : ∀ k, k ≠ 0 → (x k - 1) * 10 ≤ sideHalf N) :
    odoUnif (m + 1) N t x = odoUnif 1 N t (fun _ => x 0) ∧
    DimRed.lap (odo (m + 1) N (fun _ => 2 * ((m + 1 : ℕ) : ℤ)) t) x
      = odoUnif 1 N t (fun _ => x 0 + 1) + odoUnif 1 N t (fun _ => x 0 - 1)
        - 2 * odoUnif 1 N t (fun _ => x 0) := by
  have hMz : (100 : ℤ) ≤ sideHalf N := by exact_mod_cast hM
  -- the values at sites near `x`
  have val : ∀ y : Site (m + 1), Folded N y → ((sideHalf N : ℤ) + 1 - y 0) * 10
        ≤ (sideHalf N : ℤ) + 10 → (∀ k, k ≠ 0 → (y k - 1) * 10 ≤ (sideHalf N : ℤ) + 10) →
      odoUnif (m + 1) N t y = odoUnif 1 N t (fun _ => y 0) := by
    intro y hy hy0 hy1
    refine dynRegion_value hF m N t hM ht y hy fun k hk => ?_
    have h := hy1 k hk
    unfold extDist
    omega
  have hx0 := hx 0
  have hcentre : odoUnif (m + 1) N t x = odoUnif 1 N t (fun _ => x 0) :=
    val x hx (by omega) fun k hk => by
      have := h1 k hk
      omega
  refine ⟨hcentre, ?_⟩
  have hplus0 : odoUnif (m + 1) N t (x + unit 0) = odoUnif 1 N t (fun _ => x 0 + 1) := by
    have e0 : (x + unit 0 : Site (m + 1)) 0 = x 0 + 1 := by simp [unit]
    have ek : ∀ k : Fin (m + 1), k ≠ 0 → (x + unit 0 : Site (m + 1)) k = x k :=
      fun k hk => by simp [unit, hk]
    rcases hx0.2.lt_or_eq with h | h
    · rw [← e0]
      refine val _ (fun k => ?_) (by rw [e0]; omega) (fun k hk => ?_)
      · by_cases hk : k = 0
        · rw [hk, e0]
          omega
        · rw [ek k hk]
          exact hx k
      · rw [ek k hk]
        have := h1 k hk
        omega
    · have hout1 : ¬ inCube (m + 1) N (x + unit 0) := by
        intro hc
        have h2 := (hc 0).2
        rw [e0] at h2
        unfold hiCoord at h2
        omega
      have hout2 : ¬ inCube 1 N (fun _ => x 0 + 1) := by
        intro hc
        have h2 : x 0 + 1 ≤ hiCoord N := (hc 0).2
        unfold hiCoord at h2
        omega
      unfold odoUnif
      rw [dynRegion_off _ _ _ _ _ hout1, dynRegion_off _ _ _ _ _ hout2]
  have hminus0 : odoUnif (m + 1) N t (x - unit 0) = odoUnif 1 N t (fun _ => x 0 - 1) := by
    have e0 : (x - unit 0 : Site (m + 1)) 0 = x 0 - 1 := by simp [unit]
    have ek : ∀ k : Fin (m + 1), k ≠ 0 → (x - unit 0 : Site (m + 1)) k = x k :=
      fun k hk => by simp [unit, hk]
    rw [← e0]
    refine val _ (fun k => ?_) (by rw [e0]; omega) (fun k hk => ?_)
    · by_cases hk : k = 0
      · rw [hk, e0]
        omega
      · rw [ek k hk]
        exact hx k
    · rw [ek k hk]
      have := h1 k hk
      omega
  have hplus : ∀ i : Fin (m + 1), i ≠ 0 →
      odoUnif (m + 1) N t (x + unit i) = odoUnif 1 N t (fun _ => x 0) := by
    intro i hi
    have e0 : (x + unit i : Site (m + 1)) 0 = x 0 := by simp [unit, Ne.symm hi]
    have ei : (x + unit i : Site (m + 1)) i = x i + 1 := by simp [unit]
    have ek : ∀ k : Fin (m + 1), k ≠ i → (x + unit i : Site (m + 1)) k = x k :=
      fun k hk => by simp [unit, hk]
    have hxi := hx i
    have h1i := h1 i hi
    rw [← e0]
    refine val _ (fun k => ?_) (by rw [e0]; omega) (fun k hk => ?_)
    · by_cases hk : k = i
      · rw [hk, ei]
        omega
      · rw [ek k hk]
        exact hx k
    · by_cases hki : k = i
      · rw [hki, ei]
        omega
      · rw [ek k hki]
        have := h1 k hk
        omega
  have hminus : ∀ i : Fin (m + 1), i ≠ 0 →
      odoUnif (m + 1) N t (x - unit i) = odoUnif 1 N t (fun _ => x 0) := by
    intro i hi
    have hxi := hx i
    rcases hxi.1.lt_or_eq with h | h
    · have e0 : (x - unit i : Site (m + 1)) 0 = x 0 := by simp [unit, Ne.symm hi]
      have ei : (x - unit i : Site (m + 1)) i = x i - 1 := by simp [unit]
      have ek : ∀ k : Fin (m + 1), k ≠ i → (x - unit i : Site (m + 1)) k = x k :=
        fun k hk => by simp [unit, hk]
      have h1i := h1 i hi
      rw [← e0]
      refine val _ (fun k => ?_) (by rw [e0]; omega) (fun k hk => ?_)
      · by_cases hk : k = i
        · rw [hk, ei]
          omega
        · rw [ek k hk]
          exact hx k
      · by_cases hki : k = i
        · rw [hki, ei]
          omega
        · rw [ek k hki]
          have := h1 k hk
          omega
    · have hfold := hN (m + 1) N (2 * ((m + 1 : ℕ) : ℤ)) t x i h.symm
      unfold odoUnif at hplus hcentre ⊢
      rw [hfold]
      split
      · exact hcentre
      · exact hplus i hi
  have hsum : DimRed.nbrSum (odo (m + 1) N (fun _ => 2 * ((m + 1 : ℕ) : ℤ)) t) x
      = odoUnif 1 N t (fun _ => x 0 + 1) + odoUnif 1 N t (fun _ => x 0 - 1)
        + (m : ℤ) * (2 * odoUnif 1 N t (fun _ => x 0)) := by
    change ∑ i : Fin (m + 1), (odoUnif (m + 1) N t (x + unit i)
      + odoUnif (m + 1) N t (x - unit i)) = _
    rw [Fin.sum_univ_succ, hplus0, hminus0]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => 2 * odoUnif 1 N t (fun _ => x 0))
      (fun i _ => by rw [hplus _ (Fin.succ_ne_zero i), hminus _ (Fin.succ_ne_zero i), two_mul])]
    simp
  have hc : odo (m + 1) N (fun _ => 2 * ((m + 1 : ℕ) : ℤ)) t x
      = odoUnif 1 N t (fun _ => x 0) := hcentre
  unfold DimRed.lap
  rw [hsum, hc]
  push_cast
  ring

theorem dynamicRegion_holds : FirstDeviation → LineCompare → FoldNeighbor → DynamicRegion := by
  intro hF _ hN n hn c _ hc
  refine ⟨200, fun N hN200 x hx j hj t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM : 100 ≤ sideHalf N := by
    have : sideHalf N = (N + 1) / 2 := rfl
    omega
  obtain ⟨hfold, hreg⟩ := hx
  set T : ℤ := (sideHalf N : ℤ) + 1 - x 0 + ∑ i : Fin (m + 1), (x i.succ - 1) with hT
  have hT10 : T * 10 ≤ sideHalf N := by
    have h1 : (T : ℝ) * 10 ≤ (sideHalf N : ℝ) := by
      have h2 : c * (sideHalf N : ℝ) ≤ 1 / 10 * (sideHalf N : ℝ) :=
        mul_le_mul_of_nonneg_right hc.le (by positivity)
      linarith
    exact_mod_cast h1
  have hnn : ∀ i : Fin (m + 1), 0 ≤ x i.succ - 1 := fun i => by
    have := (hfold i.succ).1
    omega
  have hsum0 : 0 ≤ ∑ i : Fin (m + 1), (x i.succ - 1) := Finset.sum_nonneg fun i _ => hnn i
  have h0 : ((sideHalf N : ℤ) + 1 - x 0) * 10 ≤ sideHalf N := by omega
  have h1 : ∀ k : Fin (m + 1 + 1), k ≠ 0 → (x k - 1) * 10 ≤ sideHalf N := by
    intro k hk
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hk
    have h2 : x i.succ - 1 ≤ ∑ i : Fin (m + 1), (x i.succ - 1) :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => x i.succ - 1) (fun i _ => hnn i)
        (Finset.mem_univ i)
    have h3 := (hfold 0).2
    omega
  have hj0 : j.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero hj
  set x' : Site (m + 1) := fun i => x (j.succAbove i) with hx'
  have hx'0 : x' 0 = x 0 := by simp only [hx', hj0]
  have h1' : ∀ k : Fin (m + 1), k ≠ 0 → (x' k - 1) * 10 ≤ sideHalf N := by
    intro k hk
    refine h1 _ fun e => hk ?_
    exact Fin.succAbove_right_injective (e.trans hj0.symm)
  have big := dynRegion_lap hF hN (m + 1) N t hM ht x hfold h0 h1
  have mid' := dynRegion_lap hF hN m N t hM ht x' (fun i => hfold _) (by rw [hx'0]; exact h0) h1'
  have one := dynRegion_lap hF hN 0 N t hM ht (fun _ => x 0) (fun _ => hfold 0) h0
    (fun k hk => absurd (Subsingleton.elim (α := Fin 1) k 0) hk)
  rw [hx'0] at mid'
  refine ⟨big.1.trans mid'.1.symm, ?_, ?_, ?_⟩
  · rw [big.1]
    refine congrArg (odoUnif 1 N t) (funext fun _ => ?_)
    unfold extDist
    ring
  · unfold sandpUnif sandp
    rw [big.2, mid'.2]
    push_cast
    ring
  · unfold sandpUnif sandp
    rw [big.2, one.2]
    push_cast
    ring

end DimRed.Later
