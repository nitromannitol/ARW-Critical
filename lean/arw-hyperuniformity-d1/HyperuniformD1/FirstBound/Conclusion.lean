import HyperuniformD1.FirstBound.Steps
import ArwDensity.DensityExists
import ArwDensity.FamilyWired

/-!
The first bound for the number fluctuations. The count bound about `k n` is moved to subintervals
and to the limit by restriction, and `k n` is replaced by `ρ n` after integrating the tail under one
infinite-volume limit.
-/

open MeasureTheory ArwStacks ArwMonotonicity ArwDensity

namespace ArwHyper

private lemma P1_FirstBound_mem_seg (x : ℤ) (n : ℕ) (v : Site 1) :
    v ∈ seg x n ↔ x ≤ v 0 ∧ v 0 < x + n := by
  unfold seg
  simp only [Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨v 0, h, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

private lemma P1_FirstBound_countZ (ω : Site 1 → Bool) (x : ℤ) (l : ℕ) :
    countZ (seg x l) ω = cnt (fun i : Fin l => ω fun _ => x + (i.1 : ℤ)) := by
  unfold countZ seg cnt
  rw [Finset.filter_map, Finset.card_map]
  symm
  refine Finset.card_bij (fun i _ => x + (i.1 : ℤ)) ?_ ?_ ?_
  · intro i hi
    have h2 := i.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Function.comp_apply]
    exact ⟨⟨by omega, by omega⟩, hi⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Ico, Function.comp_apply] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have hz' : x + ((z - x).toNat : ℤ) = z := by omega
    refine ⟨⟨(z - x).toNat, by omega⟩, ?_, hz'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hz']
    exact h3

private lemma P1_FirstBound_countIn (n s l : ℕ) (x : ℤ) (hx : x = 1 + (s : ℤ)) (h : s + l ≤ n)
    (y : seg 1 n → Bool) :
    countIn (seg 1 n) (seg x l) y = cnt (block s l (fun i => y (segSite n i))) := by
  unfold countIn cnt
  symm
  have hb : ∀ i : Fin l, s + i.1 < n := fun i => by have := i.2; omega
  refine Finset.card_bij (fun i _ => segSite n ⟨s + i.1, hb i⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, block, dite_eq_left (hb i)] at hi ⊢
    refine ⟨(P1_FirstBound_mem_seg _ _ _).2 ?_, hi⟩
    have := i.2
    show x ≤ 1 + ((s + i.1 : ℕ) : ℤ) ∧ 1 + ((s + i.1 : ℕ) : ℤ) < x + l
    omega
  · intro i _ j _ hij
    have := congrArg (fun v : seg 1 n => (v : Site 1) 0) hij
    simp only [segSite] at this
    exact Fin.ext (by omega)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvI, hvy⟩ := hv
    rw [P1_FirstBound_mem_seg] at hvI
    have hb' : ((v : Site 1) 0 - x).toNat < l := by omega
    have e : segSite n ⟨s + ((v : Site 1) 0 - x).toNat, hb ⟨_, hb'⟩⟩ = v := by
      apply Subtype.ext
      funext j
      rw [Subsingleton.elim j 0]
      show 1 + ((s + ((v : Site 1) 0 - x).toNat : ℕ) : ℤ) = (v : Site 1) 0
      omega
    refine ⟨⟨_, hb'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e⟩
    simp only [block, dite_eq_left (hb ⟨_, hb'⟩), e]
    exact hvy

private lemma P1_FirstBound_mono {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {A B : Set (Fin n → Bool)}
    (h : A ⊆ B) : piFin lam n A ≤ piFin lam n B := by
  unfold piFin
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
    fun y _ _ => (family_wired le_rfl hlam).nonneg _ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact h hy

private lemma P1_FirstBound_union {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (A B : Set (Fin n → Bool)) : piFin lam n (A ∪ B) ≤ piFin lam n A + piFin lam n B := by
  classical
  unfold piFin
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 := (family_wired le_rfl hlam).nonneg (seg 1 n) y
  by_cases hA : (fun i => y (segSite n i)) ∈ A <;>
    by_cases hB : (fun i => y (segSite n i)) ∈ B <;> simp [hA, hB, h0]

private lemma P1_FirstBound_le_one {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (A : Set (Fin n → Bool)) :
    piFin lam n A ≤ 1 := by
  classical
  unfold piFin
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun y _ _ => (family_wired le_rfl hlam).nonneg _ _) ?_
  exact ((family_wired le_rfl hlam).sum_one _).le

private lemma P1_FirstBound_cnt_mono {l : ℕ} {y y' : Fin l → Bool} (h : y ≤ y') :
    cnt y ≤ cnt y' := by
  unfold cnt
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := h i
  rw [hi] at this
  exact top_le_iff.1 this

/-- The polynomial prefactor is absorbed by the larger scale. -/
private lemma P1_FirstBound_absorb {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ P : ℝ, 0 < P ∧ ∀ l : ℕ, 1 ≤ l → ∀ t : ℝ, 1 ≤ t →
      (l : ℝ) * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2) ≤ P * Real.exp (-(c * t) / 4) := by
  set m : ℕ := ⌈1 / δ⌉₊ with hm
  have ha : 0 < c / 4 := by linarith
  refine ⟨(m.factorial : ℝ) / (c / 4) ^ m, by positivity, fun l hl t ht => ?_⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set L : ℝ := (l : ℝ) ^ δ with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hl1 hδ.le
  have hLm : (l : ℝ) ≤ L ^ m := by
    rw [hL, ← Real.rpow_mul_natCast (by positivity)]
    have h1 : 1 ≤ δ * (m : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      rw [← hm, div_le_iff₀ hδ] at this
      linarith
    calc (l : ℝ) = (l : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (l : ℝ) ^ (δ * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hl1 h1
  have hexp := Real.pow_div_factorial_le_exp (c / 4 * L) (by positivity) m
  have h2 : (l : ℝ) ≤ (m.factorial : ℝ) / (c / 4) ^ m * Real.exp (c / 4 * L) := by
    have h3 : (c / 4) ^ m * (l : ℝ) ≤ (m.factorial : ℝ) * Real.exp (c / 4 * L) := by
      rw [div_le_iff₀ (by positivity), mul_pow] at hexp
      calc (c / 4) ^ m * (l : ℝ) ≤ (c / 4) ^ m * L ^ m :=
            mul_le_mul_of_nonneg_left hLm (by positivity)
        _ ≤ Real.exp (c / 4 * L) * (m.factorial : ℝ) := hexp
        _ = _ := mul_comm _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h3
  have h4 : c / 4 * L + -(c * (t * L)) / 2 ≤ -(c * t) / 4 := by
    have : 0 ≤ c / 4 * ((t - 1) * L + t * (L - 1)) :=
      mul_nonneg ha.le (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith)))
    nlinarith
  calc (l : ℝ) * Real.exp (-(c * (t * L)) / 2)
      ≤ (m.factorial : ℝ) / (c / 4) ^ m * Real.exp (c / 4 * L)
          * Real.exp (-(c * (t * L)) / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (m.factorial : ℝ) / (c / 4) ^ m * Real.exp (c / 4 * L + -(c * (t * L)) / 2) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (by positivity)

theorem P1_FirstBound_holds : P1_FirstBound := by
  intro hCount hRF hRL hD lam hlam β hβ
  set β1 : ℝ := min β (3 / 4) with hβ1def
  have h1 : 1 / 2 < β1 := lt_min hβ (by norm_num)
  have h2 : β1 ≤ 3 / 4 := min_le_right _ _
  have h3 : β1 ≤ β := min_le_left _ _
  set β0 : ℝ := (1 / 2 + β1) / 2 with hβ0
  set δ : ℝ := β1 - β0 with hδdef
  have hδ : 0 < δ := by rw [hδdef, hβ0]; linarith
  obtain ⟨c, C, hc, hC, k, hk, hcount⟩ :=
    hCount lam hlam β0 (by rw [hβ0]; linarith) (by rw [hβ0]; linarith)
  obtain ⟨CF, hCF, hfin⟩ := hRF
  obtain ⟨CL, hCL, hlim⟩ := hRL
  obtain ⟨P, hP, habs⟩ := P1_FirstBound_absorb hc hδ
  set M : ℝ := 2 * (CF + CL) * Real.sqrt C * P with hM
  have hMpos : 0 < M := by
    have := Real.sqrt_pos.2 hC
    rw [hM]; positivity
  -- the two one-sided events about `k l`
  have hside : ∀ l : ℕ, 1 ≤ l → ∀ t : ℝ, 1 ≤ t → ∀ E : Set (Fin l → Bool),
      (∀ y ∈ E, t * (l : ℝ) ^ β1 < |(cnt y : ℝ) - k l|) →
      Real.sqrt (piFin lam l E) ≤ Real.sqrt C * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2) := by
    intro l hl t ht E hE
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have hT : 1 ≤ t * (l : ℝ) ^ δ :=
      one_le_mul_of_one_le_of_one_le ht (Real.one_le_rpow (by exact_mod_cast hl) hδ.le)
    have he : t * (l : ℝ) ^ β1 = t * (l : ℝ) ^ δ * (l : ℝ) ^ β0 := by
      rw [mul_assoc, ← Real.rpow_add hl0, hδdef, sub_add_cancel]
    have hle : piFin lam l E ≤ C * Real.exp (-(c * (t * (l : ℝ) ^ δ))) := by
      refine le_trans (P1_FirstBound_mono hlam fun y hy => ?_) (hcount l hl _ hT)
      show t * (l : ℝ) ^ δ * (l : ℝ) ^ β0 < |(cnt y : ℝ) - k l|
      rw [← he]
      exact hE y hy
    refine le_trans (Real.sqrt_le_sqrt hle) ?_
    rw [Real.sqrt_mul hC.le, ← Real.exp_half]
  have hup : ∀ (l : ℕ) (a : ℝ), IsUpperSet {y : Fin l → Bool | a < (cnt y : ℝ) - k l} := by
    intro l a y y' h hy
    have : (cnt y : ℝ) ≤ cnt y' := by exact_mod_cast P1_FirstBound_cnt_mono h
    have hy' : a < (cnt y : ℝ) - k l := hy
    show a < (cnt y' : ℝ) - k l
    linarith
  have hdown : ∀ (l : ℕ) (a : ℝ), IsLowerSet {y : Fin l → Bool | a < k l - (cnt y : ℝ)} := by
    intro l a y y' h hy
    have : (cnt y' : ℝ) ≤ cnt y := by exact_mod_cast P1_FirstBound_cnt_mono h
    have hy' : a < k l - (cnt y : ℝ) := hy
    show a < k l - (cnt y' : ℝ)
    linarith
  -- on a finite interval
  have hfinite : ∀ n s l : ℕ, 1 ≤ l → s + l ≤ n → ∀ t : ℝ, 1 ≤ t →
      piFin lam n {x | t * (l : ℝ) ^ β1 < |(cnt (block s l x) : ℝ) - k l|}
        ≤ M * Real.exp (-(c * t) / 4) := by
    intro n s l hl hsl t ht
    set a : ℝ := t * (l : ℝ) ^ β1 with ha
    set B : ℝ := Real.sqrt C * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2) with hB
    have hsub : {x : Fin n → Bool | a < |(cnt (block s l x) : ℝ) - k l|}
        ⊆ {x | block s l x ∈ {y : Fin l → Bool | a < (cnt y : ℝ) - k l}}
          ∪ {x | block s l x ∈ {y : Fin l → Bool | a < k l - (cnt y : ℝ)}} := by
      intro x hx
      rcases lt_abs.1 (show a < |(cnt (block s l x) : ℝ) - k l| from hx) with h | h
      · exact Or.inl h
      · rw [neg_sub] at h
        exact Or.inr h
    have hone : ∀ E : Set (Fin l → Bool), IsUpperSet E ∨ IsLowerSet E →
        (∀ y ∈ E, a < |(cnt y : ℝ) - k l|) →
        piFin lam n {x | block s l x ∈ E} ≤ CF * l * B := fun E hE hEa =>
      le_trans (hfin lam hlam n s l hl hsl E hE)
        (mul_le_mul_of_nonneg_left (hside l hl t ht E hEa) (by positivity))
    have hA := hone _ (Or.inl (hup l a)) fun y hy => lt_of_lt_of_le hy (le_abs_self _)
    have hB' := hone _ (Or.inr (hdown l a)) fun y hy =>
      lt_of_lt_of_le hy (by rw [abs_sub_comm]; exact le_abs_self _)
    have hsum := le_trans (P1_FirstBound_mono hlam hsub)
      (le_trans (P1_FirstBound_union hlam _ _) (add_le_add hA hB'))
    refine le_trans hsum ?_
    have hab := habs l hl t ht
    calc CF * l * B + CF * l * B
        = 2 * CF * Real.sqrt C * ((l : ℝ) * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2)) := by
          rw [hB]; ring
      _ ≤ 2 * (CF + CL) * Real.sqrt C * (P * Real.exp (-(c * t) / 4)) := by
          refine mul_le_mul ?_ hab (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = M * Real.exp (-(c * t) / 4) := by rw [hM]; ring
  -- in the limit
  have hlimit : ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (l : ℕ),
      1 ≤ l → ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | t * (l : ℝ) ^ β1 < |(countZ (seg x l) ω : ℝ) - k l|}
        ≤ M * Real.exp (-(c * t) / 4) := by
    intro μ hμ x l hl t ht
    have : IsProbabilityMeasure μ := hμ.1
    set a : ℝ := t * (l : ℝ) ^ β1 with ha
    set B : ℝ := Real.sqrt C * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2) with hB
    have hsub : {ω : Site 1 → Bool | a < |(countZ (seg x l) ω : ℝ) - k l|}
        ⊆ {ω | (fun i : Fin l => ω fun _ => x + (i.1 : ℤ))
              ∈ {y : Fin l → Bool | a < (cnt y : ℝ) - k l}}
          ∪ {ω | (fun i : Fin l => ω fun _ => x + (i.1 : ℤ))
              ∈ {y : Fin l → Bool | a < k l - (cnt y : ℝ)}} := by
      intro ω hω
      have hω' : a < |(countZ (seg x l) ω : ℝ) - k l| := hω
      rw [P1_FirstBound_countZ] at hω'
      rcases lt_abs.1 hω' with h | h
      · exact Or.inl h
      · rw [neg_sub] at h
        exact Or.inr h
    have hone : ∀ E : Set (Fin l → Bool), (∀ y ∈ E, a < |(cnt y : ℝ) - k l|) →
        μ.real {ω | (fun i : Fin l => ω fun _ => x + (i.1 : ℤ)) ∈ E} ≤ CL * l * B :=
      fun E hEa => le_trans (hlim lam hlam μ hμ x l hl E)
        (mul_le_mul_of_nonneg_left (hside l hl t ht E hEa) (by positivity))
    have hA := hone {y : Fin l → Bool | a < (cnt y : ℝ) - k l}
      fun y hy => lt_of_lt_of_le hy (le_abs_self _)
    have hB' := hone {y : Fin l → Bool | a < k l - (cnt y : ℝ)} fun y hy =>
      lt_of_lt_of_le hy (by rw [abs_sub_comm]; exact le_abs_self _)
    have hsum := le_trans (measureReal_mono (μ := μ) hsub)
      (le_trans (measureReal_union_le _ _) (add_le_add hA hB'))
    refine le_trans hsum ?_
    have hab := habs l hl t ht
    calc CL * l * B + CL * l * B
        = 2 * CL * Real.sqrt C * ((l : ℝ) * Real.exp (-(c * (t * (l : ℝ) ^ δ)) / 2)) := by
          rw [hB]; ring
      _ ≤ 2 * (CF + CL) * Real.sqrt C * (P * Real.exp (-(c * t) / 4)) := by
          refine mul_le_mul ?_ hab (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = M * Real.exp (-(c * t) / 4) := by rw [hM]; ring
  -- `k l` is near `ρ l`
  set r : ℝ := Real.exp (-c / 4) with hr
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  set K : ℝ := 1 + M * (r / (1 - r)) with hK
  have hK0 : 0 ≤ K := by
    have : 0 < 1 - r := by linarith
    rw [hK]; positivity
  have hnear : ∀ l : ℕ, 1 ≤ l → |(rhoC 1 lam : ℝ) * l - k l| ≤ K * (l : ℝ) ^ β1 := by
    intro l hl
    obtain ⟨μ, hμ⟩ := exists_isWiredLimit (d := 1) le_rfl hlam
    have : IsProbabilityMeasure μ := hμ.1
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    set a : ℝ := (l : ℝ) ^ β1 with ha
    have ha1 : 1 ≤ a := Real.one_le_rpow hl1 (by linarith)
    set N : (Site 1 → Bool) → ℝ := fun ω => (countZ (seg 0 l) ω : ℝ) with hN
    have hNm : Measurable N := by
      have : N = fun ω => ∑ z ∈ seg 0 l, if ω z = true then (1 : ℝ) else 0 := by
        funext ω
        simp only [hN, countZ, Finset.sum_boole]
      rw [this]
      refine Finset.measurable_sum _ fun z _ => ?_
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply z) measurable_const)
        measurable_const measurable_const
    have hNle : ∀ ω, N ω ≤ l := by
      intro ω
      have : countZ (seg 0 l) ω ≤ l := by
        refine le_trans (Finset.card_filter_le _ _) ?_
        simp [seg]
      show (countZ (seg 0 l) ω : ℝ) ≤ l
      exact_mod_cast this
    have hN0 : ∀ ω, 0 ≤ N ω := fun ω => Nat.cast_nonneg _
    have hXle : ∀ ω, |N ω - k l| ≤ l := by
      intro ω
      have := hk l
      have := hNle ω
      have := hN0 ω
      rw [abs_le]
      constructor <;> linarith
    have hNi : Integrable N μ := by
      refine Integrable.of_bound hNm.aestronglyMeasurable (l : ℝ) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hN0 ω)]
      exact hNle ω
    set S : ℕ → Set (Site 1 → Bool) := fun j => {ω | (j : ℝ) * a < |N ω - k l|} with hS
    have hSm : ∀ j, MeasurableSet (S j) := fun j =>
      measurableSet_lt measurable_const (hNm.sub measurable_const).abs
    have hpt : ∀ ω, |N ω - k l|
        ≤ a * (1 + ∑ j ∈ Finset.Icc 1 l, (S j).indicator (fun _ => (1 : ℝ)) ω) := by
      intro ω
      classical
      set F := (Finset.Icc 1 l).filter fun j : ℕ => (j : ℝ) * a < |N ω - k l| with hF
      have hsum : ∑ j ∈ Finset.Icc 1 l, (S j).indicator (fun _ => (1 : ℝ)) ω = (F.card : ℝ) := by
        rw [hF, ← Finset.sum_boole]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Set.indicator_apply, hS, Set.mem_ofPred_eq]
      rw [hsum]
      by_contra hcon
      rw [not_le] at hcon
      have hcard : ((F.card : ℝ) + 1) * a < |N ω - k l| := by linarith
      have hlt : F.card + 1 ≤ l := by
        have h5 : ((F.card : ℝ) + 1) * 1 ≤ ((F.card : ℝ) + 1) * a :=
          mul_le_mul_of_nonneg_left ha1 (by positivity)
        have h6 : ((F.card + 1 : ℕ) : ℝ) < (l : ℝ) := by
          have := hXle ω
          push_cast
          linarith
        exact le_of_lt (by exact_mod_cast h6)
      have hsub : Finset.Icc 1 (F.card + 1) ⊆ F := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj.1, le_trans hj.2 hlt⟩, ?_⟩
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by linarith)) hcard
        exact_mod_cast hj.2
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have hXi : Integrable (fun ω => |N ω - k l|) μ := (hNi.sub (integrable_const _)).abs
    have hIi : ∀ j ∈ Finset.Icc 1 l,
        Integrable (fun ω => (S j).indicator (fun _ => (1 : ℝ)) ω) μ := fun j _ =>
      (integrable_const _).indicator (hSm j)
    have hint : ∫ ω, |N ω - k l| ∂μ ≤ a * (1 + ∑ j ∈ Finset.Icc 1 l, μ.real (S j)) := by
      refine le_trans (integral_mono hXi
        (((integrable_const _).add (integrable_finsetSum _ hIi)).const_mul a) hpt) (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ hIi),
        integral_finsetSum _ hIi]
      congr 2
      · simp
      · exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hSm j)
    have hsumle : ∑ j ∈ Finset.Icc 1 l, μ.real (S j) ≤ M * (r / (1 - r)) := by
      have hterm : ∀ j ∈ Finset.Icc 1 l, μ.real (S j) ≤ M * r ^ j := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have := hlimit μ hμ 0 l hl (j : ℝ) (by exact_mod_cast hj.1)
        refine le_trans this (le_of_eq ?_)
        rw [hr, ← Real.exp_nat_mul]
        congr 2
        ring
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hMpos.le
      have hIcc : Finset.Icc 1 l = Finset.Ico 1 (l + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc]
      simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := l + 1) hr0 hr1
    have hmean : ∫ ω, (N ω - k l) ∂μ = (rhoC 1 lam : ℝ) * l - k l := by
      rw [integral_sub hNi (integrable_const _), hD lam hlam μ hμ 0 l]
      simp
    rw [← hmean]
    refine le_trans abs_integral_le_integral_abs (le_trans hint ?_)
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (by rw [hK]; linarith) (by linarith)
  -- conclusion
  set C' : ℝ := max (M * Real.exp (c * K / 4)) (Real.exp (c * (K + 1) / 4)) with hC'
  have hfinal : ∀ t p : ℝ, p ≤ 1 → (1 ≤ t - K → p ≤ M * Real.exp (-(c * (t - K)) / 4)) →
      p ≤ C' * Real.exp (-(c / 4 * t)) := by
    intro t p hp1 hp
    by_cases h : 1 ≤ t - K
    · refine le_trans (hp h) ?_
      have he : M * Real.exp (-(c * (t - K)) / 4)
          = M * Real.exp (c * K / 4) * Real.exp (-(c / 4 * t)) := by
        rw [mul_assoc M, ← Real.exp_add]; congr 2; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    · rw [not_le] at h
      have h7 : 1 ≤ Real.exp (c * (K + 1) / 4) * Real.exp (-(c / 4 * t)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_nonneg hc.le (show 0 ≤ K + 1 - t by linarith)
        linarith
      exact le_trans hp1 (le_trans h7
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
  -- the event about `ρ l` lies in an event about `k l`
  have hshift : ∀ l : ℕ, 1 ≤ l → ∀ t z : ℝ,
      t * (l : ℝ) ^ β < |z - (rhoC 1 lam : ℝ) * l| → (t - K) * (l : ℝ) ^ β1 < |z - k l|
        ∨ t < 0 := by
    intro l hl t z h
    rcases lt_or_ge t 0 with ht | ht
    · exact Or.inr ht
    refine Or.inl ?_
    have hle : (l : ℝ) ^ β1 ≤ (l : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) h3
    have h8 := mul_le_mul_of_nonneg_left hle ht
    have h9 := abs_sub_le z (k l) ((rhoC 1 lam : ℝ) * l)
    rw [abs_sub_comm (k l)] at h9
    have h10 := hnear l hl
    rw [sub_mul]
    linarith
  refine ⟨c / 4, C', by linarith, lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _), ?_, ?_⟩
  · intro n x l hl hsub t ht
    have hfirst : (fun _ => x : Site 1) ∈ seg 1 n :=
      hsub ((P1_FirstBound_mem_seg _ _ _).2 ⟨le_rfl, by show x < x + (l : ℤ); omega⟩)
    have hlast : (fun _ => x + l - 1 : Site 1) ∈ seg 1 n :=
      hsub ((P1_FirstBound_mem_seg _ _ _).2
        ⟨by show x ≤ x + (l : ℤ) - 1; omega, by show x + (l : ℤ) - 1 < x + l; omega⟩)
    rw [P1_FirstBound_mem_seg] at hfirst hlast
    have hx1 : 1 ≤ x := hfirst.1
    have hx2 : x + (l : ℤ) - 1 < 1 + (n : ℤ) := hlast.2
    set s : ℕ := (x - 1).toNat with hs
    have hx : x = 1 + (s : ℤ) := by omega
    have hsl : s + l ≤ n := by omega
    have heq : tailV lam (seg 1 n) (seg x l) ((rhoC 1 lam : ℝ) * l) (t * (l : ℝ) ^ β)
        = piFin lam n {z | t * (l : ℝ) ^ β
            < |(cnt (block s l z) : ℝ) - (rhoC 1 lam : ℝ) * l|} := by
      unfold tailV piFin
      refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
      rw [P1_FirstBound_countIn n s l x hx hsl y]
      rfl
    rw [heq]
    refine hfinal t _ (P1_FirstBound_le_one hlam _) fun htK => ?_
    refine le_trans (P1_FirstBound_mono hlam fun z hz => ?_) (hfinite n s l hl hsl (t - K) htK)
    rcases hshift l hl t _ hz with h | h
    · exact h
    · linarith
  · intro μ hμ x l hl t ht
    have : IsProbabilityMeasure μ := hμ.1
    unfold tailZ
    refine hfinal t _ measureReal_le_one fun htK => ?_
    refine le_trans (measureReal_mono (μ := μ) fun ω hω => ?_) (hlimit μ hμ x l hl (t - K) htK)
    rcases hshift l hl t _ hω with h | h
    · exact h
    · linarith

end ArwHyper
