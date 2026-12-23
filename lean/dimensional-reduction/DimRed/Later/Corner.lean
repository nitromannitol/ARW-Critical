/-
The facts on the difference near the face, and its vanishing by induction on the dimension.
-/
module

public import DimRed.Later.Edge
public import DimRed.Later.FormulaStep

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

lemma termOdo_eq_zero_of_out (hd : 1 ≤ d) {N : ℕ} {y : Site d} (hy : ¬ inCube d N y) :
    termOdo d N (fun _ => 2 * (d : ℤ)) y = 0 := by
  obtain ⟨T, hT⟩ := exists_termOdo d N hd
  rw [← hT T le_rfl y, odoUnif_eq_zero_of_out _ hy]

/-- Stability of the terminal odometer. -/
lemma termOdo_stable (hd : 1 ≤ d) {N : ℕ} {y : Site d} (hy : inCube d N y) :
    nbrSum (termOdo d N (fun _ => 2 * (d : ℤ))) y + 1
      ≤ 2 * (d : ℤ) * termOdo d N (fun _ => 2 * (d : ℤ)) y := by
  obtain ⟨T, hT⟩ := exists_termOdo d N hd
  have h1 := hT (T + 1) (Nat.le_succ T) y
  have h2 : odoUnif d N T = termOdo d N (fun _ => 2 * (d : ℤ)) := funext fun z => hT T le_rfl z
  rw [odoUnif_succ_of hy, h2] at h1
  by_contra hc
  rw [ite_eq_left (by omega)] at h1
  omega

lemma inCube_of_foldedSite {N : ℕ} {y : Site d} (hy : Folded N y) : inCube d N y := fun k => by
  have h1 : loCoord N ≤ 1 := by simp only [loCoord]; omega
  exact ⟨h1.trans (hy k).1, (hy k).2⟩

section

variable {n N : ℕ}

lemma cornerPoint_zero (M : ℕ) (a : Site (n + 1)) :
    DimRed.Later.cornerPoint M a 0 = (M : ℤ) + 1 - a 0 := by
  simp [DimRed.Later.cornerPoint]

lemma cornerPoint_ne (M : ℕ) (a : Site (n + 1)) {i : Fin (n + 1)} (hi : i ≠ 0) :
    DimRed.Later.cornerPoint M a i = a i + 1 := by
  simp [DimRed.Later.cornerPoint, hi]

lemma cornerDiff_of_zero (a : Site (n + 1)) (ha : a 0 = 0) : cornerDiff n N a = 0 := by
  have hout : ¬ inCube (n + 1) N (DimRed.Later.cornerPoint (sideHalf N) a) := by
    intro h
    have := (h 0).2
    rw [cornerPoint_zero, ha] at this
    have e : hiCoord N = (sideHalf N : ℤ) := rfl
    omega
  unfold cornerDiff
  rw [termOdo_eq_zero_of_out (by omega) hout, ha]
  simp

lemma cornerPoint_folded {a : Site (n + 1)} (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ≤ (sideHalf N : ℤ)) (h0 : 1 ≤ a 0) :
    Folded N (DimRed.Later.cornerPoint (sideHalf N) a) := by
  intro i
  by_cases hi : i = 0
  · have h1 : a 0 ≤ ∑ l, a l := Finset.single_le_sum (fun l _ => ha l) (Finset.mem_univ 0)
    rw [hi, cornerPoint_zero]
    omega
  · have h1 : a i + a 0 ≤ ∑ l, a l := by
      rw [← Finset.sum_pair hi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => ha l)
    rw [cornerPoint_ne _ _ hi]
    have := ha i
    omega

end

theorem cornerDiffFacts_holds : UpperBarrier → EdgeBound → SquareLower → CornerDiffFacts := by
  intro hbar hedge hsq n N K hn hKM hface
  have hd : 1 ≤ n + 1 := by omega
  have hKM' : (K : ℤ) ≤ (sideHalf N : ℤ) := by exact_mod_cast hKM
  have htri := fun z : ℤ => tri_mul_two_aux z
  obtain ⟨T, hT⟩ := exists_termOdo (n + 1) N hd
  set U : Site (n + 1) → ℤ :=
    termOdo (n + 1) N (fun _ => 2 * ((n + 1 : ℕ) : ℤ)) with hU
  have hDdef : ∀ a : Site (n + 1), cornerDiff n N a
      = tri (sideHalf N) - tri ((sideHalf N : ℤ) - a 0)
        - U (DimRed.Later.cornerPoint (sideHalf N) a) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- subharmonic
    intro a ha hsum
    have ha0 : ∀ i, 0 ≤ a i := fun i => (ha i).le
    have hsum' : ∑ i, a i ≤ (sideHalf N : ℤ) := by omega
    set x := DimRed.Later.cornerPoint (sideHalf N) a with hx
    have hfold : Folded N x := cornerPoint_folded ha0 hsum' (ha 0)
    have hstab := termOdo_stable hd (inCube_of_foldedSite hfold)
    rw [← hU] at hstab
    set P : ℤ → ℤ := fun s => tri (sideHalf N) - tri ((sideHalf N : ℤ) - s) with hP
    have hD : ∀ b : Site (n + 1), cornerDiff n N b
        = P (b 0) - U (DimRed.Later.cornerPoint (sideHalf N) b) := fun b => hDdef b
    have hplus : ∀ i, DimRed.Later.cornerPoint (sideHalf N) (a + unit i)
        = if i = 0 then x - unit i else x + unit i := by
      intro i
      funext l
      by_cases hl : l = 0
      · subst hl
        by_cases hi : i = 0
        · subst hi
          rw [ite_eq_left rfl, cornerPoint_zero, Pi.sub_apply, hx, cornerPoint_zero, Pi.add_apply,
            unit_self]
          ring
        · rw [ite_eq_right hi, cornerPoint_zero, Pi.add_apply, Pi.add_apply, hx, cornerPoint_zero,
            unit_ne (Ne.symm hi), add_zero, add_zero]
      · by_cases hi : i = 0
        · subst hi
          rw [ite_eq_left rfl, cornerPoint_ne _ _ hl, Pi.sub_apply, hx, cornerPoint_ne _ _ hl,
            Pi.add_apply, unit_ne hl, add_zero, sub_zero]
        · rw [ite_eq_right hi, cornerPoint_ne _ _ hl, Pi.add_apply, Pi.add_apply, hx,
            cornerPoint_ne _ _ hl]
          ring
    have hminus : ∀ i, DimRed.Later.cornerPoint (sideHalf N) (a - unit i)
        = if i = 0 then x + unit i else x - unit i := by
      intro i
      funext l
      by_cases hl : l = 0
      · subst hl
        by_cases hi : i = 0
        · subst hi
          rw [ite_eq_left rfl, cornerPoint_zero, Pi.add_apply, hx, cornerPoint_zero, Pi.sub_apply,
            unit_self]
          ring
        · rw [ite_eq_right hi, cornerPoint_zero, Pi.sub_apply, Pi.sub_apply, hx, cornerPoint_zero,
            unit_ne (Ne.symm hi), sub_zero, sub_zero]
      · by_cases hi : i = 0
        · subst hi
          rw [ite_eq_left rfl, cornerPoint_ne _ _ hl, Pi.add_apply, hx, cornerPoint_ne _ _ hl,
            Pi.sub_apply, unit_ne hl, add_zero, sub_zero]
        · rw [ite_eq_right hi, cornerPoint_ne _ _ hl, Pi.sub_apply, Pi.sub_apply, hx,
            cornerPoint_ne _ _ hl]
          ring
    have hterm : ∀ i, cornerDiff n N (a + unit i) + cornerDiff n N (a - unit i)
        = (P ((a + unit i) 0) + P ((a - unit i) 0)) - (U (x + unit i) + U (x - unit i)) := by
      intro i
      rw [hD, hD, hplus, hminus]
      by_cases hi : i = 0
      · rw [ite_eq_left hi, ite_eq_left hi]; ring
      · rw [ite_eq_right hi, ite_eq_right hi]; ring
    have hP0 : P (a 0 + 1) + P (a 0 - 1) = 2 * P (a 0) - 1 := by
      simp only [hP]
      have h1 := htri ((sideHalf N : ℤ) - (a 0 + 1))
      have h2 := htri ((sideHalf N : ℤ) - (a 0 - 1))
      have h3 := htri ((sideHalf N : ℤ) - a 0)
      have e : ((sideHalf N : ℤ) - (a 0 + 1)) * ((sideHalf N : ℤ) - (a 0 + 1) + 1)
          + ((sideHalf N : ℤ) - (a 0 - 1)) * ((sideHalf N : ℤ) - (a 0 - 1) + 1)
          = 2 * (((sideHalf N : ℤ) - a 0) * ((sideHalf N : ℤ) - a 0 + 1)) + 2 := by ring
      omega
    have hPsum : ∑ i : Fin (n + 1), (P ((a + unit i) 0) + P ((a - unit i) 0))
        = 2 * ((n + 1 : ℕ) : ℤ) * P (a 0) - 1 := by
      rw [Fin.sum_univ_succ]
      have h1 : ∀ i : Fin n, P ((a + unit i.succ) 0) + P ((a - unit i.succ) 0)
          = 2 * P (a 0) := by
        intro i
        rw [Pi.add_apply, Pi.sub_apply, unit_ne (Fin.succ_ne_zero i).symm, add_zero, sub_zero,
          two_mul]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Pi.add_apply, Pi.sub_apply, unit_self, hP0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hsumD : nbrSum (cornerDiff n N) a
        = (2 * ((n + 1 : ℕ) : ℤ) * P (a 0) - 1) - nbrSum U x := by
      unfold DimRed.nbrSum
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, hPsum]
    rw [hsumD, hD a, ← hx, mul_sub]
    omega
  · -- nonnegative
    intro a ha hsum
    have hsum' : ∑ i, a i ≤ (sideHalf N : ℤ) := by omega
    rcases lt_or_eq_of_le (ha 0) with h | h
    swap
    · rw [cornerDiff_of_zero a h.symm]
    have hfold : Folded N (DimRed.Later.cornerPoint (sideHalf N) a) :=
      cornerPoint_folded ha hsum' h
    have hb := hbar n N T _ hfold
    rw [hT T le_rfl, cornerPoint_zero] at hb
    rw [hDdef]
    have e : (sideHalf N : ℤ) + 1 - a 0 - 1 = (sideHalf N : ℤ) - a 0 := by ring
    rw [e] at hb
    omega
  · -- the transverse bound
    intro a ha hsum i hi
    have hsum' : ∑ i, a i ≤ (sideHalf N : ℤ) := by omega
    have htri0 : ∀ z : ℤ, 0 ≤ z → 0 ≤ tri z := by
      intro z hz
      have h1 := htri z
      have : 0 ≤ z * (z + 1) := mul_nonneg hz (by omega)
      omega
    rcases lt_or_eq_of_le (ha 0) with h | h
    swap
    · rw [cornerDiff_of_zero a h.symm]; exact htri0 _ (ha i)
    set a' := Function.update a i 0 with ha'
    have ha'0 : a' 0 = a 0 := by rw [ha', Function.update_of_ne (Ne.symm hi)]
    have ha'nn : ∀ l, 0 ≤ a' l := by
      intro l
      by_cases hl : l = i
      · rw [hl, ha', Function.update_self]
      · rw [ha', Function.update_of_ne hl]; exact ha l
    have ha'le : ∑ l, a' l ≤ ∑ l, a l := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, ha', Function.update_self]; exact ha i
      · rw [ha', Function.update_of_ne hl]
    have hzero : cornerDiff n N a' = 0 :=
      hface a' ha'nn (ha'le.trans hsum) ⟨i, by rw [ha', Function.update_self]⟩
    set x' := DimRed.Later.cornerPoint (sideHalf N) a' with hx'
    have hfold' : Folded N x' :=
      cornerPoint_folded ha'nn (ha'le.trans hsum') (by rw [ha'0]; exact h)
    have hfold : Folded N (DimRed.Later.cornerPoint (sideHalf N) a) :=
      cornerPoint_folded ha hsum' h
    have hai : a i + 1 ≤ (sideHalf N : ℤ) := by
      have := (hfold i).2
      rwa [cornerPoint_ne _ _ hi] at this
    have htel : ∀ k : ℕ, (k : ℤ) ≤ a i →
        U x' - tri (k : ℤ) ≤ U (x' + (k : ℤ) • unit i) := by
      intro k
      induction k with
      | zero =>
        intro _
        have : tri 0 = 0 := by decide
        simp [this]
      | succ k ih =>
        intro hk
        have h1 := ih (by push_cast at hk; omega)
        set z := x' + (k : ℤ) • unit i with hz
        have hzi : z i = (k : ℤ) + 1 := by
          rw [hz, Pi.add_apply, hx', cornerPoint_ne _ _ hi, ha', Function.update_self,
            Pi.smul_apply, unit_self]
          simp [add_comm]
        have hzfold : Folded N z := by
          intro l
          by_cases hl : l = i
          · rw [hl, hzi]; push_cast at hk; omega
          · rw [hz, Pi.add_apply, Pi.smul_apply, unit_ne hl, smul_zero, add_zero]
            exact hfold' l
        have h2 := hedge (n + 1) N T z i hzfold
        rw [hT T le_rfl, hT T le_rfl, hzi] at h2
        have e : x' + ((k + 1 : ℕ) : ℤ) • unit i = z + unit i := by
          rw [hz]; push_cast; rw [add_smul, one_smul, add_assoc]
        rw [e]
        have h3 := htri (k : ℤ)
        have h4 := htri (((k + 1 : ℕ) : ℤ))
        have e2 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1)
            = (k : ℤ) * ((k : ℤ) + 1) + 2 * ((k : ℤ) + 1) := by push_cast; ring
        omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = a i := ⟨(a i).toNat, Int.toNat_of_nonneg (ha i)⟩
    have h1 := htel m hm.le
    have e : x' + (m : ℤ) • unit i = DimRed.Later.cornerPoint (sideHalf N) a := by
      funext l
      by_cases hl : l = i
      · rw [hl, Pi.add_apply, Pi.smul_apply, unit_self, hx', cornerPoint_ne _ _ hi,
          cornerPoint_ne _ _ hi, ha', Function.update_self, hm]
        simp [add_comm]
      · rw [Pi.add_apply, Pi.smul_apply, unit_ne hl, smul_zero, add_zero, hx']
        by_cases hl0 : l = 0
        · rw [hl0, cornerPoint_zero, cornerPoint_zero, ha'0]
        · rw [cornerPoint_ne _ _ hl0, cornerPoint_ne _ _ hl0, ha', Function.update_of_ne hl]
    rw [e, hm] at h1
    rw [hDdef] at hzero
    rw [← hx', ha'0] at hzero
    rw [hDdef]
    omega
  · -- the last diagonal in the square
    intro hn1 a ha hsum
    subst hn1
    have hsum' : ∑ i, a i ≤ (sideHalf N : ℤ) := hsum.le
    rcases lt_or_eq_of_le (ha 0) with h | h
    swap
    · rw [cornerDiff_of_zero a h.symm, ← h]
      simp
    have hfold : Folded N (DimRed.Later.cornerPoint (sideHalf N) a) :=
      cornerPoint_folded ha hsum' h
    have hs2 : a 0 + a 1 = (sideHalf N : ℤ) := by rw [← hsum, Fin.sum_univ_two]
    have hlow := hsq 2 N (by norm_num) _ hfold (a 0) (ha 0) (fun i => by
      unfold extDist
      fin_cases i
      · show a 0 ≤ _
        simp only [Fin.zero_eta, cornerPoint_zero]
        omega
      · show a 0 ≤ _
        have e : DimRed.Later.cornerPoint (sideHalf N) a (1 : Fin (1 + 1)) = a 1 + 1 :=
          cornerPoint_ne _ _ (by decide)
        simp only [Fin.mk_one]
        rw [e]
        omega)
    have eU : termOdo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) = U := by rw [hU]
    have e2 : (fun _ : Site 2 => (2 : ℤ) * ((2 : ℕ) : ℤ))
        = fun _ => 2 * ((1 + 1 : ℕ) : ℤ) := rfl
    have hlow' : ((a 0 : ℤ) : ℝ) ^ 2 / 4 ≤ (U (DimRed.Later.cornerPoint (sideHalf N) a) : ℝ) := by
      have e4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
      rw [e4] at hlow
      exact hlow
    rw [hDdef]
    push_cast
    linarith

/-- The difference vanishes on the whole segment. -/
lemma cornerDiff_line (hline : LineDynamic) (N : ℕ) (a : Site (0 + 1)) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ (sideHalf N : ℤ)) : cornerDiff 0 N a = 0 := by
  have hsum' : a 0 ≤ (sideHalf N : ℤ) := by rwa [Fin.sum_univ_one] at hsum
  rcases lt_or_eq_of_le (ha 0) with h | h
  swap
  · exact cornerDiff_of_zero a h.symm
  obtain ⟨T, hT⟩ := exists_termOdo 1 N le_rfl
  have hl := hline N (max T ((sideHalf N) ^ 2)) (a 0) (by omega) hsum'
  rw [lineFormula_stable (le_max_right _ _)] at hl
  unfold lineOdo at hl
  rw [hT _ (le_max_left _ _)] at hl
  have e : DimRed.Later.cornerPoint (sideHalf N) a
      = fun _ => (sideHalf N : ℤ) + 1 - a 0 := by
    funext i
    rw [show i = 0 from Fin.fin_one_eq_zero i, cornerPoint_zero]
  unfold cornerDiff
  rw [e]
  change _ - _ - termOdo 1 N (fun _ => 2 * ((1 : ℕ) : ℤ)) _ = 0
  rw [hl]
  have h1 := tri_mul_two_aux (sideHalf N : ℤ)
  have h2 := tri_mul_two_aux ((sideHalf N : ℤ) - a 0)
  have h3 : linP (sideHalf N) (a 0) * 2
      = 2 * (sideHalf N : ℤ) * a 0 - a 0 * (a 0 - 1) := by
    have := Int.ediv_mul_cancel (Int.even_mul_pred_self (a 0)).two_dvd
    unfold linP
    linear_combination (-1 : ℤ) * this
  have e2 : (sideHalf N : ℤ) * ((sideHalf N : ℤ) + 1)
      - ((sideHalf N : ℤ) - a 0) * ((sideHalf N : ℤ) - a 0 + 1)
      = 2 * (sideHalf N : ℤ) * a 0 - a 0 * (a 0 - 1) := by ring
  omega

/-- On the face `a i = 0`, `i ≠ 0`, the difference is the one of dimension one less. -/
lemma cornerDiff_face (hcentral : CentralAll) {m N : ℕ} (hN : 1 ≤ N) (a : Site (m + 2))
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i ≤ (sideHalf N : ℤ)) (h0 : 1 ≤ a 0)
    {i : Fin (m + 2)} (hi : i ≠ 0) (hai : a i = 0) :
    cornerDiff (m + 1) N a = cornerDiff m N (fun k => a (i.succAbove k)) := by
  have hfold : Folded N (DimRed.Later.cornerPoint (sideHalf N) a) :=
    cornerPoint_folded ha hsum h0
  have h1 : DimRed.Later.cornerPoint (sideHalf N) a i = 1 := by
    rw [cornerPoint_ne _ _ hi, hai, zero_add]
  have h00 : i.succAbove (0 : Fin (m + 1)) = 0 := Fin.succAbove_ne_zero_zero hi
  have e : (fun k => DimRed.Later.cornerPoint (sideHalf N) a (i.succAbove k))
      = DimRed.Later.cornerPoint (sideHalf N) (fun k => a (i.succAbove k)) := by
    funext k
    by_cases hk : k = 0
    · rw [hk, h00, cornerPoint_zero, cornerPoint_zero, h00]
    · have hk' : i.succAbove k ≠ 0 := fun h =>
        hk (Fin.succAbove_right_injective (h.trans h00.symm))
      rw [cornerPoint_ne _ _ hk', cornerPoint_ne _ _ hk]
  obtain ⟨T1, hT1⟩ := exists_termOdo (m + 2) N (by omega)
  obtain ⟨T2, hT2⟩ := exists_termOdo (m + 1) N (by omega)
  have hc := hcentral (m + 1) N (max T1 T2) (by omega) hN _ i hfold h1
  rw [e, hT1 _ (le_max_left _ _), hT2 _ (le_max_right _ _)] at hc
  have h0' : (fun k => a (i.succAbove k)) 0 = a 0 := by
    change a (i.succAbove 0) = a 0
    rw [h00]
  unfold cornerDiff
  rw [h0']
  exact congrArg _ hc

theorem cornerZero_holds :
    CornerDiffFacts → TiltHalfTwo → TiltHalfStep → TiltZero → CentralAll → LineDynamic →
      CornerZero := by
  intro hfacts htwo hstep hzero hcentral hline
  -- the statement for the difference, in every dimension, the line included
  have main : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ a : Site (n + 1), (∀ i, 0 ≤ a i) → ((∑ i, a i : ℤ) : ℝ) ≤ b * (sideHalf N : ℝ) →
      cornerDiff n N a = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, one_pos, le_rfl, 0, fun N _ a ha hsum => cornerDiff_line hline N a ha ?_⟩
      rw [one_mul] at hsum
      exact_mod_cast hsum
    | succ m ih =>
      obtain ⟨b', hb'0, hb'1, N0, hN0⟩ := ih
      -- the threshold of the second use of the tilt and of the first half bound
      obtain ⟨L0, hL0⟩ := hzero (m + 2) (by omega)
      obtain ⟨K0, hhalf⟩ : ∃ K0 : ℕ, ∀ N K : ℕ, K0 ≤ K → N0 ≤ N → K ≤ sideHalf N →
          (m = 0 → K = sideHalf N) →
          FaceZeroOn K (cornerDiff (m + 1) N) →
          ∀ a : Site (m + 2), (∀ i, 0 ≤ a i) → 64 * ∑ i, a i ≤ (K : ℤ) →
            (cornerDiff (m + 1) N a : ℝ) ≤ (a 1 : ℝ) / 2 := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          obtain ⟨K0, hK0⟩ := htwo
          refine ⟨K0, fun N K hK _ hKM hKeq hface => ?_⟩
          obtain ⟨hsub, _, htrans, hdiag⟩ := hfacts 1 N K le_rfl hKM hface
          refine hK0 K hK _ hsub hface fun s hs0 hsK => ?_
          have hnn : ∀ i : Fin 2, 0 ≤ (![s, (K : ℤ) - s] : Site 2) i := by
            intro i
            fin_cases i
            · exact hs0
            · show (0 : ℤ) ≤ (K : ℤ) - s
              omega
          have hsum : ∑ i : Fin 2, (![s, (K : ℤ) - s] : Site 2) i = (K : ℤ) := by
            rw [Fin.sum_univ_two]; simp
          have h1 := htrans _ hnn hsum.le 1 (by decide)
          have h2 := hdiag rfl _ hnn (by rw [hsum, hKeq rfl])
          rw [← hKeq rfl] at h2
          exact ⟨h1, h2⟩
        · obtain ⟨K0, hK0⟩ := hstep m hm
          refine ⟨K0, fun N K hK _ hKM _ hface => ?_⟩
          obtain ⟨hsub, _, htrans, _⟩ := hfacts (m + 1) N K (by omega) hKM hface
          exact hK0 K hK _ hsub hface fun a ha hsum i hi => htrans a ha hsum.le i hi
      have hd0 : (0 : ℝ) < 256 * ((m : ℝ) + 2) := by positivity
      have h256 : (1 : ℝ) ≤ 256 * ((m : ℝ) + 2) := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        linarith
      refine ⟨b' / (256 * ((m : ℝ) + 2)), div_pos hb'0 hd0, ?_, ?_⟩
      · rw [div_le_one hd0]; exact hb'1.trans h256
      set Mbig : ℕ := ⌈(((K0 : ℝ) + 64 * (L0 : ℝ) + 200) / b')⌉₊ with hMbig
      -- in the square the first simplex is the whole side
      obtain ⟨b1, hb1def⟩ : ∃ b1 : ℝ, b1 = b' := ⟨b', rfl⟩
      refine ⟨max N0 (2 * (Mbig + K0 + 64 * L0 + 200)), fun N hN a ha hsum => ?_⟩
      have hNN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
      have hMlarge : Mbig + K0 + 64 * L0 + 200 ≤ sideHalf N := by
        have := le_trans (le_max_right _ _) hN
        unfold sideHalf
        omega
      have hbM : (K0 : ℝ) + 64 * (L0 : ℝ) + 200 ≤ b' * (sideHalf N : ℝ) := by
        have h1 := Nat.le_ceil (((K0 : ℝ) + 64 * (L0 : ℝ) + 200) / b')
        rw [← hMbig, div_le_iff₀ hb'0] at h1
        have h2 : (Mbig : ℝ) ≤ (sideHalf N : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      obtain ⟨K, hK⟩ : ∃ K : ℕ,
          K = if m = 0 then sideHalf N else ⌊b' * (sideHalf N : ℝ)⌋₊ := ⟨_, rfl⟩
      have hbMn : 0 ≤ b' * (sideHalf N : ℝ) := by positivity
      have hb'M : b' * (sideHalf N : ℝ) ≤ (sideHalf N : ℝ) := by
        have := mul_le_mul_of_nonneg_right hb'1 (Nat.cast_nonneg (α := ℝ) (sideHalf N))
        rwa [one_mul] at this
      have hKM : K ≤ sideHalf N := by
        rw [hK]; split_ifs
        · exact le_rfl
        · exact Nat.floor_le_of_le hb'M
      have hKbig : K0 + 64 * L0 + 100 ≤ K := by
        rw [hK]; split_ifs
        · omega
        · refine Nat.le_floor ?_
          push_cast
          linarith
      have hKhalf : b' * (sideHalf N : ℝ) / 2 ≤ (K : ℝ) := by
        rw [hK]; split_ifs
        · linarith
        · have := Nat.lt_floor_add_one (b' * (sideHalf N : ℝ))
          have h200 : (0 : ℝ) ≤ (K0 : ℝ) + 64 * (L0 : ℝ) := by positivity
          linarith
      -- the difference vanishes on the faces
      have hface : FaceZeroOn K (cornerDiff (m + 1) N) := by
        intro c hc hcsum ⟨i, hci⟩
        rcases lt_or_eq_of_le (hc 0) with h0 | h0
        swap
        · exact cornerDiff_of_zero c h0.symm
        have hcM : ∑ l, c l ≤ (sideHalf N : ℤ) := hcsum.trans (by exact_mod_cast hKM)
        have hi : i ≠ 0 := fun h => by rw [h] at hci; omega
        rw [cornerDiff_face hcentral (by omega) c hc hcM h0 hi hci]
        have hsum' : ∑ k, c (i.succAbove k) ≤ (K : ℤ) := by
          have := Fin.sum_univ_succAbove c i
          rw [hci, zero_add] at this
          rwa [← this]
        have hnn : ∀ k, 0 ≤ c (i.succAbove k) := fun k => hc _
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          exact cornerDiff_line hline N _ hnn (hsum'.trans (by exact_mod_cast hKM))
        · refine hN0 N hNN0 _ hnn ?_
          have h1 : (K : ℝ) ≤ b' * (sideHalf N : ℝ) := by
            rw [hK, ite_eq_right (by omega)]
            exact Nat.floor_le hbMn
          refine le_trans ?_ h1
          exact_mod_cast hsum'
      obtain ⟨hsub, hnonneg, _, _⟩ := hfacts (m + 1) N K (by omega) hKM hface
      have hb := hhalf N K (by omega) hNN0 hKM (fun h => by rw [hK, ite_eq_left h]) hface
      have hLK : ((K / 64 : ℕ) : ℤ) ≤ (K : ℤ) := by omega
      have hz := hL0 (K / 64) (by omega) (cornerDiff (m + 1) N)
        (fun c hc hcs => hsub c hc (lt_of_lt_of_le hcs hLK))
        (fun c hc hcs h => hface c hc (hcs.trans hLK) h)
        (fun c hc hcs => hnonneg c hc (hcs.trans hLK)) 1
        (fun c hc hcs => hb c hc (by omega))
      refine hz a ha ?_
      have h1 : (128 : ℝ) * (((m : ℝ) + 2) * ((∑ i, a i : ℤ) : ℝ)) ≤ (K : ℝ) := by
        refine le_trans ?_ hKhalf
        have h2 := mul_le_mul_of_nonneg_left hsum
          (show (0 : ℝ) ≤ 128 * ((m : ℝ) + 2) by positivity)
        have e : 128 * ((m : ℝ) + 2) * (b' / (256 * ((m : ℝ) + 2)) * (sideHalf N : ℝ))
            = b' * (sideHalf N : ℝ) / 2 := by
          have : (m : ℝ) + 2 ≠ 0 := by positivity
          field_simp
          ring
        rw [e] at h2
        linarith
      have h3 : 128 * (((m : ℤ) + 2) * ∑ i, a i) ≤ (K : ℤ) := by exact_mod_cast h1
      have e : 2 * ((m + 1 + 1 : ℕ) : ℤ) * ∑ i, a i = 2 * (((m : ℤ) + 2) * ∑ i, a i) := by
        push_cast; ring
      rw [e]
      generalize ((m : ℤ) + 2) * ∑ i, a i = w at h3 ⊢
      omega
  intro n hn
  obtain ⟨b, hb0, hb1, N0, h⟩ := main n
  refine ⟨b, hb0, hb1, N0, fun N hN x hx => ?_⟩
  obtain ⟨hfold, hreg⟩ := hx
  set a : Site (n + 1) := fun i => if i = 0 then (sideHalf N : ℤ) + 1 - x 0 else x i - 1 with ha
  have hann : ∀ i, 0 ≤ a i := by
    intro i
    simp only [ha]
    split_ifs
    · have := (hfold 0).2; omega
    · have := (hfold i).1; omega
  have hasum : ∑ i, a i = (sideHalf N : ℤ) + 1 - x 0 + ∑ i : Fin n, (x i.succ - 1) := by
    rw [Fin.sum_univ_succ]
    simp [ha, Fin.succ_ne_zero]
  have e : DimRed.Later.cornerPoint (sideHalf N) a = x := by
    funext i
    by_cases hi : i = 0
    · rw [hi, cornerPoint_zero]; simp [ha]
    · rw [cornerPoint_ne _ _ hi]; simp [ha, hi]
  have h0 := h N hN a hann (by rw [hasum]; exact hreg)
  unfold cornerDiff at h0
  rw [e] at h0
  have e2 : (sideHalf N : ℤ) - a 0 = x 0 - 1 := by simp [ha]; ring
  rw [e2] at h0
  omega

end DimRed.Later
