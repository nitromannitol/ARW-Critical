/-
The odometer of `B_n` is at most of order `n²` (paired.tex l.358): `MaxAbove`, from the count of
the particles and the fixed-start form of l:walk at every site.
-/
import PairedD1.Density.Box
import PairedD1.Density.CountTail
import PairedD1.Density.Green1
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwPaired

private lemma isSeg_box (n : ℕ) : IsSeg (2 * n + 1) (box 1 n) := by
  refine ⟨fun _ => -(n : ℤ), ?_⟩
  ext x
  simp only [ArwDensity.shift, Finset.mem_map_equiv, box, cube, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_Ico]
  refine forall_congr' fun k => ?_
  have e : (Equiv.addRight (fun _ => -(n : ℤ) : Site 1)).symm x k = x k + n := by
    simp [Equiv.addRight]
  rw [e]
  push_cast
  omega

/-- The mean visit counts of the particles of an interval of `m` sites are at most `2 m` times
their number. -/
private lemma meanVisits_le (hG : Green1) (m : ℕ) (hm : 1 ≤ m) (Q : Finset (Site 1))
    (hQ : IsSeg m Q) (h : Site 1 → ℕ) (j : Q) :
    0 ≤ meanVisits 1 Q h j ∧ meanVisits 1 Q h j ≤ 2 * (m : ℝ) * ∑ x ∈ Q, (h x : ℝ) := by
  have hg := (hG m hm Q Q hQ subset_rfl).2
  have e : meanVisits 1 Q h j = ∑ i : Q, greenMat 1 Q j i * (h i : ℝ) := rfl
  rw [e]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hg j i).1 (Nat.cast_nonneg _), ?_⟩
  rw [← Finset.sum_coe_sort Q (fun x => (h x : ℝ)), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right ((hg j i).2.1.trans (hg j i).2.2) (Nat.cast_nonneg _)

/-- Topplings in `V` read the particle numbers on `V` only. -/
private lemma sRun_agree (V : Finset (Site 1)) (h h' : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (e : ∀ y ∈ V, h y = h' y) (l : List (Site 1)) :
    (∀ y ∈ V, (sRun 1 (h, a) l).1 y = (sRun 1 (h', a) l).1 y) ∧
      (sRun 1 (h, a) l).2 = (sRun 1 (h', a) l).2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨e, rfl⟩
  | append_singleton l x ih =>
    have hup : ∀ (f g : Site 1 → ℕ) (i : Site 1) (φ : ℕ → ℕ), (∀ y ∈ V, f y = g y) →
        ∀ y ∈ V, Function.update f i (φ (f i)) y = Function.update g i (φ (g i)) y := by
      intro f g i φ hfg y hy
      by_cases hyi : y = i
      · subst hyi
        simp [hfg y hy]
      · simp [Function.update_of_ne hyi, hfg y hy]
    simp only [sRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun y hy => ?_, by simp only [sTopple, h2]⟩
    simp only [sTopple, h2]
    exact hup _ _ _ (· + 1) (hup _ _ _ (· + 1) (hup _ _ _ (· - 2) h1)) y hy

private lemma sOdoV_agree (V : Finset (Site 1)) (h h' : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (e : ∀ y ∈ V, h y = h' y) (x : Site 1) :
    sOdoV 1 V (h, a) x = sOdoV 1 V (h', a) x := by
  have hl : ∀ l, SLegal 1 V (h, a) l ↔ SLegal 1 V (h', a) l := by
    intro l
    refine forall₂_congr fun k hk => and_congr_right fun hV => ?_
    rw [(sRun_agree V h h' a e (l.take k)).1 _ hV]
  unfold sOdoV
  simp only [hl]

theorem MaxAbove_holds (hW : Walk1) (hD : WalkDom) : MaxAbove := by
  intro r
  obtain ⟨c, hc, hW⟩ := hW
  set M : ℕ := ⌈18 * ((r : ℝ) + 1)⌉₊ + 9 with hM
  set κ : ℝ := c / (2 * (2 * (r : ℝ) + 3)) with hκ
  have hr : (0 : ℝ) ≤ r := r.coe_nonneg
  have hκ0 : 0 < κ := div_pos hc (by positivity)
  refine ⟨M, ?_⟩
  -- the bound for one `n`
  have key : ∀ n : ℕ, 1 ≤ n →
      pileLaw r {ω | ∃ x ∈ box 1 n, (M : ℝ) * (n : ℝ) ^ 2 < uB n ω x}
        ≤ ENNReal.ofReal ((r : ℝ) / (2 * n + 1))
          + ENNReal.ofReal (2 * (2 * n + 1) * Real.exp (-(κ * (2 * n + 1)))) := by
    intro n hn
    set m : ℕ := 2 * n + 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hmR : (m : ℝ) = 2 * n + 1 := by rw [hm]; push_cast; ring
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm3 : (m : ℝ) ≤ 3 * n := by rw [hmR]; linarith
    set many : Set (SStacks 1) :=
      {ω | ((r : ℝ) + 1) * (2 * n + 1) < ∑ x ∈ box 1 n, (ω.1 x : ℝ)} with hmany
    set few : Set (SStacks 1) := {ω | (∑ x ∈ box 1 n, (ω.1 x : ℝ)) ≤ ((r : ℝ) + 1) * m ∧
      ∃ x ∈ box 1 n, (M : ℝ) * (n : ℝ) ^ 2 < uB n ω x} with hfew
    have hcover : {ω | ∃ x ∈ box 1 n, (M : ℝ) * (n : ℝ) ^ 2 < uB n ω x} ⊆ many ∪ few := by
      intro ω hω
      by_cases h : (∑ x ∈ box 1 n, (ω.1 x : ℝ)) ≤ ((r : ℝ) + 1) * m
      · exact Or.inr ⟨h, hω⟩
      · refine Or.inl ?_
        rw [hmR] at h
        exact not_le.1 h
    set T : (Site 1 → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool) := fun h =>
      {a | (∑ x ∈ box 1 n, (h x : ℝ)) ≤ ((r : ℝ) + 1) * m ∧
        ∃ x ∈ box 1 n, (M : ℝ) * (n : ℝ) ^ 2 < uB n (h, a) x} with hT
    have hTb : ∀ h, arrowMeasure 1 (T h)
        ≤ ENNReal.ofReal (2 * (2 * n + 1) * Real.exp (-(κ * (2 * n + 1)))) := by
      intro h
      by_cases hh : (∑ x ∈ box 1 n, (h x : ℝ)) ≤ ((r : ℝ) + 1) * m
      swap
      · have e : T h = ∅ := Set.eq_empty_of_forall_notMem fun a ha => hh ha.1
        rw [e, measure_empty]
        exact zero_le
      set t : ℝ := (m : ℝ) ^ 2 with ht
      have ht0 : 0 < t := by positivity
      set B : box 1 n → Set (Site 1 → ℕ → Fin 1 × Bool) := fun j =>
        {a | ∀ k : ℕ, walkOdo 1 (box 1 n) h a j = k →
          t ≤ |(k : ℝ) - meanVisits 1 (box 1 n) h j|} with hB
      have hw : ∀ j : box 1 n, 0 ≤ meanVisits 1 (box 1 n) h j ∧
          meanVisits 1 (box 1 n) h j ≤ 2 * ((r : ℝ) + 1) * (m : ℝ) ^ 2 := by
        intro j
        have h1 := meanVisits_le Green1_holds m hm1 _ (isSeg_box n) h j
        refine ⟨h1.1, h1.2.trans ?_⟩
        have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * m)
        nlinarith
      have hsub : T h ⊆ ⋃ j ∈ (Finset.univ : Finset (box 1 n)), B j := by
        rintro a ⟨-, x, hx, hlt⟩
        refine Set.mem_iUnion₂.2 ⟨⟨x, hx⟩, Finset.mem_univ _, fun k hk => ?_⟩
        have h1 := (hD (box 1 n) (h, a) x).1
        have h2 : walkOdo 1 (box 1 n) h a x = k := hk
        rw [h2] at h1
        have h3 : (sOdoV 1 (box 1 n) (h, a) x).toNat ≤ k := ENat.toNat_le_of_le_natCast h1
        have h4 : (M : ℝ) * (n : ℝ) ^ 2 < k := by
          refine hlt.trans_le ?_
          unfold uB
          exact_mod_cast h3
        have h5 : 18 * ((r : ℝ) + 1) + 9 ≤ M := by
          rw [hM]
          push_cast
          linarith [Nat.le_ceil (18 * ((r : ℝ) + 1))]
        have h6 : (m : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by nlinarith
        have h7 := (hw ⟨x, hx⟩).2
        have h8 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (n : ℝ))
        have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * ((r : ℝ) + 1))
        refine le_trans ?_ (le_abs_self _)
        nlinarith
      have hone : ∀ j : box 1 n,
          arrowMeasure 1 (B j) ≤ ENNReal.ofReal (2 * Real.exp (-(κ * m))) := by
        intro j
        refine (hW m hm1 _ (isSeg_box n) h j t ht0).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
        have h1 := hw j
        have hden : 0 < 2 * (m : ℝ) * (meanVisits 1 (box 1 n) h j + t) :=
          mul_pos (by positivity) (by linarith [h1.1])
        rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hden]
        have h2 : meanVisits 1 (box 1 n) h j + t ≤ (2 * (r : ℝ) + 3) * (m : ℝ) ^ 2 := by
          rw [ht]
          linarith [h1.2]
        have h3 := mul_le_mul_of_nonneg_left h2
          (by positivity : (0 : ℝ) ≤ κ * m * (2 * m))
        have h4 : κ * m * (2 * m) * ((2 * (r : ℝ) + 3) * (m : ℝ) ^ 2) = c * t ^ 2 := by
          rw [hκ, ht]
          field_simp
        linarith
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      refine (Finset.sum_le_sum fun j _ => hone j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_box_line, ← hm,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hmR]
      congr 1
      ring
    have hfewb : pileLaw r few
        ≤ ENNReal.ofReal (2 * (2 * n + 1) * Real.exp (-(κ * (2 * n + 1)))) := by
      set res : (Site 1 → ℕ) → (box 1 n → ℕ) := fun h x => h x with hres
      set ext : (box 1 n → ℕ) → Site 1 → ℕ :=
        fun g x => if hx : x ∈ box 1 n then g ⟨x, hx⟩ else 0 with hext
      have hcov : few ⊆ ⋃ g, (res ⁻¹' {g}) ×ˢ T (ext g) := by
        rintro ⟨h, a⟩ ⟨hh, x, hx, hlt⟩
        have e : ∀ y ∈ box 1 n, ext (res h) y = h y := fun y hy => by simp [hext, hres, hy]
        refine Set.mem_iUnion.2 ⟨res h, rfl, ?_, x, hx, ?_⟩
        · rw [Finset.sum_congr rfl fun y hy => by rw [e y hy]]
          exact hh
        · unfold uB at hlt ⊢
          rw [sOdoV_agree _ _ h a e]
          exact hlt
      have hres_m : Measurable res := Measurable.of_eval fun x => measurable_pi_apply _
      refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
      refine (ENNReal.tsum_le_tsum (g := fun g =>
        (Measure.infinitePi fun _ : Site 1 => poissonMeasure r) (res ⁻¹' {g})
          * ENNReal.ofReal (2 * (2 * n + 1) * Real.exp (-(κ * (2 * n + 1))))) fun g => ?_).trans ?_
      · rw [pileLaw, Measure.prod_prod]
        exact mul_le_mul' le_rfl (hTb _)
      · rw [ENNReal.tsum_mul_right, ← measure_iUnion
          (fun g g' hg => (Set.disjoint_singleton.2 hg).preimage res)
          (fun g => hres_m (measurableSet_singleton g))]
        exact mul_le_of_le_one_left' prob_le_one
    exact (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add (CountTail_holds r n) hfewb))
  have hm : Tendsto (fun n : ℕ => (2 * n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have h1 : Tendsto (fun n : ℕ => (r : ℝ) / (2 * n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  have h2 : Tendsto (fun n : ℕ => 2 * (2 * n + 1) * Real.exp (-(κ * (2 * n + 1)))) atTop
      (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hm.const_mul_atTop hκ0)).const_mul (2 / κ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, pow_one]
    field_simp
  have h3 := (ENNReal.tendsto_ofReal h1).add (ENNReal.tendsto_ofReal h2)
  rw [ENNReal.ofReal_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact key n hn

end ArwPaired
