import HighDimSeeded.Proofs.Shared.FarMeet

/-!
In one trial no late vertex comes near a site which is already used (l.228-236): a union over
the trees, the used sites of the window and the generations.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

theorem HitFarStmt_holds : HitFarStmt := by
  intro hF hPB hS hP hR R m hRm lam hlam k h hk h4 hh K R₀ hK hR₀ e he hek
  have hh4 : 4 ≤ h := by omega
  obtain ⟨A, hA, H⟩ :=
    FarTools.tree_far hF hPB hS hP hR lam hlam R m hRm k h h4 hh4 K hK e he hek
  have hq : 3 * k + k + 2 ≤ h / 2 - (Bk k + 2) := by
    unfold Bk
    omega
  have hBk : Bk k + 2 ≤ h / 2 := by omega
  filter_upwards [H, FarTools.eventually_small K ((R₀ + 1) * A) (le_trans zero_le_one hK)
    (by positivity) k 3 _ hq, eventually_gt_atTop 0] with d hd hsmall hd0
  intro n L b r γ V hV F U w x _ _ _ _ _ hfin hcard
  obtain ⟨hnK, hdata⟩ := hd
  obtain ⟨-, hfar⟩ := hdata γ V hV
  have hτ : 0 < tauOf d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    unfold tauOf
    positivity
  set S := hfin.toFinset with hS_def
  set μ := bLaw d b lam r with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold bLaw
    infer_instance
  set a : ℝ := A * (n + 1) ^ 2 * tauOf d ^ (h / 2) with ha
  have ha0 : 0 ≤ a := by positivity
  have hsub : {ω | farHit R m h d n b F U w L x ω} ⊆ ⋃ i : Fin b, ⋃ y ∈ S,
      ⋃ g ∈ Finset.Ico (m h) (n + 1), ⋃ v ∈ genSet g,
        {ω : Fin b → Marks d | ω i ∈ {o | Alive false (h : ℕ∞) o v ∧
          dist1 (x i + pos o v) y ≤ R h}} := by
    rintro ω ⟨i, v, h1, h2, h3, y, h4', h5, h6⟩
    refine Set.mem_iUnion.2 ⟨i, Set.mem_biUnion (x := y) ?_
      (Set.mem_biUnion (x := gen v) ?_ (Set.mem_biUnion (FarTools.mem_genSet_gen v) ⟨h3, h6⟩))⟩
    · exact (Set.Finite.mem_toFinset hfin).2 ⟨h4', h5⟩
    · exact Finset.mem_Ico.2 (by omega)
  have hmeas : μ {ω | farHit R m h d n b F U w L x ω}
      ≤ ∑ _i : Fin b, ∑ _y ∈ S, ENNReal.ofReal a := by
    refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le _ _) ?_)
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun y _ => ?_)
    refine le_trans (measure_biUnion_finset_le _ _) (le_trans
      (Finset.sum_le_sum fun g _ => ?_) (hfar (x i) y))
    refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun v _ => le_of_eq ?_)
    exact FarTools.bLaw_tree lam r i
      (FarTools.measurableSet_vertex (h : ℕ∞) v fun p => dist1 (x i + p) y ≤ R h)
  have hreal : μ.real {ω | farHit R m h d n b F U w L x ω} ≤ b * S.card * a := by
    have h0 : (0 : ℝ) ≤ b * S.card := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg h0 ha0) (le_trans hmeas (le_of_eq ?_))
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (p := (b : ℝ) * S.card) h0,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine le_trans hreal (le_trans ?_ (hsmall n hnK))
  have hb : (b : ℝ) ≤ (R₀ + 1) * (n + 1) := by
    have h1 : (b : ℝ) < R₀ * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hSc : (S.card : ℝ) ≤ (2 * d : ℝ) ^ (Bk k + 2) := by
    rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
    have hc : S.card ≤ (2 * d) ^ (Bk k + 2) := hcard
    exact_mod_cast hc
  have hpow : (2 * d : ℝ) ^ (Bk k + 2) * tauOf d ^ (h / 2)
      = tauOf d ^ (h / 2 - (Bk k + 2)) := by
    have h1 : (2 * d : ℝ) * tauOf d = 1 := by
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      unfold tauOf
      field_simp
    conv_lhs => rw [← Nat.add_sub_cancel' hBk]
    rw [pow_add (tauOf d), ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
  calc (b : ℝ) * S.card * a
      ≤ (R₀ + 1) * (n + 1) * (2 * d : ℝ) ^ (Bk k + 2) * a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hb hSc (Nat.cast_nonneg _) (by positivity)) ha0
    _ = (R₀ + 1) * A * (n + 1) ^ 3 * ((2 * d : ℝ) ^ (Bk k + 2) * tauOf d ^ (h / 2)) := by
        rw [ha]
        ring
    _ = (R₀ + 1) * A * (n + 1) ^ 3 * tauOf d ^ (h / 2 - (Bk k + 2)) := by rw [hpow]

end ArwHighDim.Seeded
