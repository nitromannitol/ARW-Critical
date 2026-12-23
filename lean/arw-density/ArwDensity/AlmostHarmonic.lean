import ArwDensity.Defs
/-
A square summable function on `ℤ^d` which is harmonic vanishes, and a bounded one with bounded
square sum which is almost harmonic on a large box is small at the origin.

The second statement follows from the first by compactness of `[-1, 1]^(ℤ^d)`.
-/

open Filter ArwMonotonicity
open scoped Topology

namespace ArwDensity

variable {d : ℕ}

/-- Mean over the `2 d` neighbours. -/
noncomputable def nbrAvg (d : ℕ) (D : Site d → ℝ) (y : Site d) : ℝ :=
  (∑ i : Fin d, (D (y + Pi.single i (1 : ℤ)) + D (y - Pi.single i (1 : ℤ)))) / (2 * d)

/-- A positive value of a square summable harmonic function is impossible. -/
private lemma not_pos_of_harmonic (hd : 1 ≤ d) (C : ℝ) (D : Site d → ℝ)
    (hC : ∀ F : Finset (Site d), ∑ y ∈ F, D y ^ 2 ≤ C) (hD : ∀ y, D y = nbrAvg d D y)
    (y1 : Site d) : ¬ 0 < D y1 := by
  intro hpos
  set S : Set (Site d) := {y | D y1 ≤ D y} with hS
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (C / D y1 ^ 2)
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have h1 : (n : ℝ) * D y1 ^ 2 ≤ ∑ y ∈ F, D y ^ 2 := by
      have := Finset.card_nsmul_le_sum F (fun y => D y ^ 2) (D y1 ^ 2) (fun y hy => by
        have h : D y1 ≤ D y := hF hy
        exact pow_le_pow_left₀ hpos.le h 2)
      simpa [hcard] using this
    have h2 : C < (n : ℝ) * D y1 ^ 2 := (div_lt_iff₀ (by positivity)).mp hn
    linarith [hC F]
  obtain ⟨y0, hy0, hmax⟩ := Set.exists_max_image S D hfin ⟨y1, le_refl (D y1)⟩
  have hM : D y1 ≤ D y0 := hy0
  have hglob : ∀ y, D y ≤ D y0 := fun y => by
    by_cases h : y ∈ S
    · exact hmax y h
    · exact le_trans (le_of_lt (not_le.mp h)) hM
  -- the maximum passes to the next neighbour
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  have hstep : ∀ z, D z = D y0 → D (z + Pi.single i0 (1 : ℤ)) = D y0 := by
    intro z hz
    refine le_antisymm (hglob _) ?_
    by_contra hlt
    rw [not_le] at hlt
    have h2d : (0 : ℝ) < 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hsum : ∑ i : Fin d, (D (z + Pi.single i (1 : ℤ)) + D (z - Pi.single i (1 : ℤ)))
        < ∑ _i : Fin d, (D y0 + D y0) := by
      refine Finset.sum_lt_sum (fun i _ => add_le_add (hglob _) (hglob _))
        ⟨i0, Finset.mem_univ _, ?_⟩
      exact add_lt_add_of_lt_of_le hlt (hglob _)
    have hconst : ∑ _i : Fin d, (D y0 + D y0) = D y0 * (2 * d) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have : nbrAvg d D z < D y0 := by
      unfold nbrAvg
      rw [div_lt_iff₀ h2d]
      exact hsum.trans_eq hconst
    rw [← hD z, hz] at this
    exact lt_irrefl _ this
  have hray : ∀ k : ℕ, D (y0 + Pi.single i0 (k : ℤ)) = D y0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep _ ih
      rwa [add_assoc, ← Pi.single_add, ← Nat.cast_succ] at this
  have hinj : Function.Injective (fun k : ℕ => y0 + Pi.single i0 (k : ℤ)) := by
    intro a b h
    have := congrFun h i0
    simpa using this
  refine (Set.infinite_of_injective_forall_mem hinj (s := S) fun k => ?_) hfin
  show D y1 ≤ D (y0 + Pi.single i0 (k : ℤ))
  rw [hray k]
  exact hM

private lemma nbrAvg_neg (d : ℕ) (D : Site d → ℝ) (y : Site d) :
    nbrAvg d (fun z => -D z) y = -nbrAvg d D y := by
  unfold nbrAvg
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The bound on the squares is over finite sets on purpose. -/
lemma eq_zero_of_harmonic (hd : 1 ≤ d) (C : ℝ) (D : Site d → ℝ)
    (hC : ∀ F : Finset (Site d), ∑ y ∈ F, D y ^ 2 ≤ C) (hD : ∀ y, D y = nbrAvg d D y) :
    ∀ y, D y = 0 := by
  intro y
  refine le_antisymm (not_lt.mp (not_pos_of_harmonic hd C D hC hD y)) ?_
  have h := not_pos_of_harmonic hd C (fun z => -D z) (by simpa using hC)
    (fun z => by rw [nbrAvg_neg, ← hD z]) y
  linarith [not_lt.mp h]

private lemma mem_box_of_sum_le (y : Site d) {n : ℕ} (hn : ∑ i, (y i).natAbs ≤ n) :
    y ∈ box d n := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h : (y i).natAbs ≤ n :=
    le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (y j).natAbs) (Finset.mem_univ i)) hn
  omega

lemma small_of_almost_harmonic (hd : 1 ≤ d) (C δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ∀ D : Site d → ℝ, (∀ y, |D y| ≤ 1) →
      (∀ F : Finset (Site d), ∑ y ∈ F, D y ^ 2 ≤ C) →
      (∀ y ∈ box d R, |D y - nbrAvg d D y| ≤ ε) → |D 0| ≤ δ := by
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ D : Site d → ℝ, (∀ y, |D y| ≤ 1) ∧
      (∀ F : Finset (Site d), ∑ y ∈ F, D y ^ 2 ≤ C) ∧
      (∀ y ∈ box d n, |D y - nbrAvg d D y| ≤ 1 / ((n : ℝ) + 1)) ∧ δ < |D 0| := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, n, fun D h1 h2 h3 => ?_⟩
    exact not_lt.mp fun h4 => h ⟨D, h1, h2, h3, h4⟩
  choose D h1 h2 h3 h4 using hbad
  have hK : IsCompact (Set.pi Set.univ fun _ : Site d => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨E, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := D)
    (fun n => Set.mem_univ_pi.mpr fun y => Set.mem_Icc.mpr (abs_le.mp (h1 n y)))
  have hpt : ∀ y, Tendsto (fun n => D (φ n) y) atTop (𝓝 (E y)) := fun y =>
    (tendsto_pi_nhds.mp hlim) y
  have hsq : ∀ F : Finset (Site d), ∑ y ∈ F, E y ^ 2 ≤ C := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun y _ => (hpt y).pow 2) fun n => h2 (φ n) F
  have hharm : ∀ y, E y = nbrAvg d E y := by
    intro y
    have hA : Tendsto (fun n => nbrAvg d (D (φ n)) y) atTop (𝓝 (nbrAvg d E y)) :=
      (tendsto_finsetSum _ fun i _ => (hpt _).add (hpt _)).div_const _
    have habs : Tendsto (fun n => |D (φ n) y - nbrAvg d (D (φ n)) y|) atTop
        (𝓝 |E y - nbrAvg d E y|) := ((hpt y).sub hA).abs
    have hzero : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hle : |E y - nbrAvg d E y| ≤ 0 := by
      refine le_of_tendsto_of_tendsto habs hzero ?_
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (∑ i, (y i).natAbs)] with n hn
      exact h3 (φ n) y (mem_box_of_sum_le y hn)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have h0 : δ ≤ |E 0| := ge_of_tendsto' (hpt 0).abs fun n => (h4 (φ n)).le
  rw [eq_zero_of_harmonic hd C E hsq hharm 0, abs_zero] at h0
  linarith

end ArwDensity

#print axioms ArwDensity.eq_zero_of_harmonic
#print axioms ArwDensity.small_of_almost_harmonic
