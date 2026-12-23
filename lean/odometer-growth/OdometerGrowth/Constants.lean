/-
Both cases occur. The constant height `d` is stable, so neither odometer
topples, and it passes the burning test on every set. For the constant height `2d` the sink
odometer lies above `(R² - |x - z|²) / (2d)` on every Euclidean ball of radius `R` around `z`
inside the set, by the minimum principle.
-/
import OdometerGrowth.Counts

noncomputable section

open Filter Topology
open scoped Classical

namespace OdometerGrowth

variable {d : ℕ}

/-! ## The height `d` -/

theorem pointwiseInf_eq_zero_of_zero_mem {S : Set (Site d → ℤ)} (h : (0 : Site d → ℤ) ∈ S) :
    pointwiseInf S = 0 := by
  funext x
  have h0 : sInf {n : ℕ | ∃ u ∈ S, u x = n} = 0 :=
    Nat.sInf_eq_zero.2 (Or.inl ⟨0, h, by simp⟩)
  simp [pointwiseInf, h0]

theorem zero_mem_stabilizing {η : Site d → ℤ} {A : Set (Site d)}
    (h : ∀ x ∈ A, η x ≤ 2 * (d : ℤ) - 1) : (0 : Site d → ℤ) ∈ stabilizing η A := by
  refine ⟨⟨fun _ => le_rfl, fun _ _ => rfl⟩, fun x hx => ?_⟩
  have hl : lap (0 : Site d → ℤ) x = 0 := by simp [lap]
  rw [hl, zero_add]
  exact h x hx

theorem burnTest_const (A : Set (Site d)) : BurnTest (fun _ : Site d => (d : ℤ)) A := by
  intro D hD _
  obtain ⟨x, hx, hmax⟩ := D.exists_max_image (fun y => ∑ i, y i) hD
  refine ⟨x, hx, ?_⟩
  have hsub : (D.filter fun y => Adj x y) ⊆ Finset.univ.image fun i => x - unit i := by
    intro y hy
    obtain ⟨hyD, i, h | h⟩ := Finset.mem_filter.1 hy
    · have h1 := hmax y hyD
      have h2 : ∑ j, y j = (∑ j, x j) + 1 := by
        simp [h, unit, Finset.sum_add_distrib]
      omega
    · refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
      rw [h, add_sub_cancel_right]
  have hcard : (D.filter fun y => Adj x y).card ≤ d :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  exact Int.ofNat_le.2 hcard

theorem constantHeight : ConstantHeight := by
  intro d hd
  have hstab : (d : ℤ) ≤ 2 * d - 1 := by omega
  refine ⟨hstab, burnTest_const _, ?_, ?_⟩
  · intro ε _ _
    refine Eventually.of_forall fun n => ?_
    have hw : wSink (fun _ : Site d => (d : ℤ)) (boxZ (n : ℝ)) = 0 :=
      pointwiseInf_eq_zero_of_zero_mem
        ⟨zero_mem_stabilizing fun _ _ => hstab, fun _ _ => rfl⟩
    have hs : sSink (fun _ : Site d => (d : ℤ)) (boxZ (n : ℝ)) = fun _ => (d : ℤ) := by
      funext x
      simp [sSink, hw, lap]
    rw [hs]
    exact burnTest_const _
  · intro W _ _ ε hε
    refine Eventually.of_forall fun n x => ?_
    have hv : vOpen (fun _ : Site d => (d : ℤ)) (discretize W n) = 0 := by
      refine pointwiseInf_eq_zero_of_zero_mem (zero_mem_stabilizing fun y _ => ?_)
      by_cases hy : y ∈ discretize W n
      · rw [Set.indicator_of_mem hy]
        exact hstab
      · rw [Set.indicator_of_notMem hy]
        omega
    rw [hv, Pi.zero_apply, Int.cast_zero]
    positivity

theorem constantHeight_of (_ : OpenIsCount) : ConstantHeight := constantHeight

/-! ## The height `2d` -/

/-- The minimum principle on a finite set. -/
theorem nonneg_of_lapR_nonpos (hd : 0 < d) {E : Set (Site d)} (hE : E.Finite)
    (f : Site d → ℝ) (hsup : ∀ x ∈ E, lapR f x ≤ 0) (hout : ∀ x ∉ E, 0 ≤ f x) (x : Site d) :
    0 ≤ f x := by
  by_contra hx
  rw [not_le] at hx
  have hxE : x ∈ E := by_contra fun h => not_lt.2 (hout x h) hx
  obtain ⟨m, hm, hmin⟩ := hE.toFinset.exists_min_image f ⟨x, hE.mem_toFinset.2 hxE⟩
  have hm0 : f m < 0 := (hmin x (hE.mem_toFinset.2 hxE)).trans_lt hx
  have hge : ∀ w, f m ≤ f w := fun w => by
    by_cases hw : w ∈ E
    · exact hmin w (hE.mem_toFinset.2 hw)
    · exact hm0.le.trans (hout w hw)
  -- among the minimizers take one with the largest first coordinate
  set j : Fin d := ⟨0, hd⟩ with hj
  obtain ⟨y, hy, hmax⟩ := (hE.toFinset.filter fun w => f w = f m).exists_max_image
    (fun w => w j) ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
  obtain ⟨hyE', hyf⟩ := Finset.mem_filter.1 hy
  have hyE : y ∈ E := hE.mem_toFinset.1 hyE'
  have hsum : ∑ i, ((f (y + unit i) - f m) + (f (y - unit i) - f m)) ≤ 0 := by
    have h1 : ∑ i, ((f (y + unit i) - f m) + (f (y - unit i) - f m)) =
        lapR f y + 2 * d * f y - 2 * d * f m := by
      simp only [lapR, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1, hyf]
    linarith [hsup y hyE]
  have hj0 : (f (y + unit j) - f m) + (f (y - unit j) - f m) ≤ 0 :=
    (Finset.single_le_sum (f := fun i => (f (y + unit i) - f m) + (f (y - unit i) - f m))
      (fun i _ => add_nonneg (sub_nonneg.2 (hge _)) (sub_nonneg.2 (hge _)))
      (Finset.mem_univ j)).trans hsum
  have hnext : f (y + unit j) = f m := by
    linarith [hge (y + unit j), hge (y - unit j)]
  have hnE : y + unit j ∈ E :=
    by_contra fun h => not_lt.2 (hout _ h) (by rw [hnext]; exact hm0)
  have h2 := hmax (y + unit j) (Finset.mem_filter.2 ⟨hE.mem_toFinset.2 hnE, hnext⟩)
  have h3 : (y + unit j) j = y j + 1 := by simp [unit]
  omega

theorem boxZ_finite (r : ℝ) : (boxZ r : Set (Site d)).Finite := by
  refine (Set.finite_Icc (fun _ : Fin d => -⌈r⌉) (fun _ => ⌈r⌉)).subset fun x hx => ?_
  have h : ∀ i, -⌈r⌉ ≤ x i ∧ x i ≤ ⌈r⌉ := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hx i)
    have h3 := Int.le_ceil r
    constructor
    · have : ((-⌈r⌉ : ℤ) : ℝ) ≤ (x i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (x i : ℝ) ≤ (⌈r⌉ : ℝ) := by linarith
      exact_mod_cast this
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem constantFull_of (hsink : SinkIsCount) : ConstantFull := by
  intro d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨1 / (2 * d), by positivity, fun L ε _ hε => ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro A hA z hz
  have hAfin : A.Finite := (boxZ_finite _).subset hA
  have hmem := (hsink d (by omega) (fun _ => 2 * (d : ℤ)) A hAfin).2.1
  set v : Site d → ℤ := wSink (fun _ => 2 * (d : ℤ)) A with hv
  set R : ℝ := ε * n with hR
  have hR0 : 0 < R := mul_pos hε (by exact_mod_cast hn)
  set q : Site d → ℝ := fun x => ∑ i, ((x i : ℝ) - (z i : ℝ)) ^ 2 with hq
  set E : Set (Site d) := {x | q x < R ^ 2} with hEdef
  -- the Euclidean ball lies in `A`
  have hEA : E ⊆ A := by
    intro y hy
    by_contra hyA
    have h1 := hz.2 y hyA
    have h2 : dist z y < R := by
      rw [dist_pi_lt_iff hR0]
      intro i
      rw [Int.dist_eq]
      refine abs_lt_of_sq_lt_sq ?_ hR0.le
      have h3 : ((y i : ℝ) - (z i : ℝ)) ^ 2 ≤ q y :=
        Finset.single_le_sum (f := fun j => ((y j : ℝ) - (z j : ℝ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h4 : q y < R ^ 2 := hy
      nlinarith
    exact not_lt.2 h1 h2
  have hstep : ∀ (x : Site d) (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
      q (x + s • unit j) = q x + 2 * (s : ℝ) * ((x j : ℝ) - (z j : ℝ)) + 1 := by
    intro x j s hs
    have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
    have h1 : ∀ i, (((x + s • unit j) i : ℤ) : ℝ) - (z i : ℝ) =
        ((x i : ℝ) - (z i : ℝ)) + if i = j then (s : ℝ) else 0 := fun i => by
      by_cases hij : i = j
      · subst hij
        simp [unit]
        ring
      · simp [unit, hij]
    have h2 : ∀ i, (((x i : ℝ) - (z i : ℝ)) + if i = j then (s : ℝ) else 0) ^ 2 =
        ((x i : ℝ) - (z i : ℝ)) ^ 2 +
          if i = j then 2 * (s : ℝ) * ((x j : ℝ) - (z j : ℝ)) + 1 else 0 := fun i => by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl]
        linear_combination hs2
      · simp [hij]
    simp only [hq, h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set φ : Site d → ℝ := fun x => (R ^ 2 - q x) / (2 * d) with hφ
  have hφlap : ∀ x, lapR φ x = -1 := by
    intro x
    have h1 : ∀ j : Fin d, φ (x + unit j) + φ (x - unit j) = 2 * φ x - 1 / d := by
      intro j
      have hp := hstep x j 1 (Or.inl rfl)
      have hm := hstep x j (-1) (Or.inr rfl)
      rw [one_smul] at hp
      rw [neg_one_smul, ← sub_eq_add_neg] at hm
      simp only [hφ, hp, hm]
      push_cast
      field_simp
      ring
    simp only [lapR, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hmin := nonneg_of_lapR_nonpos (by omega : 0 < d) (hAfin.subset hEA)
    (fun x => (v x : ℝ) - φ x) (fun x hx => ?_) (fun x hx => ?_) z
  · have hqz : q z = 0 := by simp [hq]
    have hφz : φ z = 1 / (2 * d) * ε ^ 2 * (n : ℝ) ^ 2 := by
      simp only [hφ, hqz, hR]
      ring
    rw [hφz] at hmin
    linarith
  · have h1 : lap v x + 2 * (d : ℤ) ≤ 2 * (d : ℤ) - 1 := hmem.1.2 x (hEA hx)
    have h2 : lap v x ≤ -1 := by omega
    have h3 : lapR (fun y => (v y : ℝ) - φ y) x = ((lap v x : ℤ) : ℝ) - lapR φ x := by
      unfold lapR lap
      push_cast
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have h4 : ((lap v x : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h2
    rw [h3, hφlap]
    linarith
  · have h1 : (0 : ℝ) ≤ (v x : ℝ) := by exact_mod_cast hmem.1.1.1 x
    have h2 : R ^ 2 ≤ q x := not_lt.1 hx
    have h3 : φ x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith

theorem constantFull : ConstantFull := constantFull_of sinkIsCount

end OdometerGrowth

#print axioms OdometerGrowth.constantHeight
#print axioms OdometerGrowth.constantHeight_of
#print axioms OdometerGrowth.constantFull_of
#print axioms OdometerGrowth.constantFull
