/-
One step of the recursion for a conditional probability: the events which meet the family are
separated from the others, numerator and denominator are expanded by truncated
inclusion-exclusion, and the reciprocal of the denominator by a truncated geometric series.
-/
import HighDim.Pieces
import HighDim.Shared

namespace ArwHighDim

open MeasureTheory ProbabilityTheory ArwStacks
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

private lemma one_biInter {α β : Type*} [DecidableEq α] (s t : Finset α) (u : α → Set β) :
    ⋂ x ∈ s ∪ t, u x = (⋂ x ∈ s, u x) ∩ ⋂ x ∈ t, u x := by
  ext
  simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union, or_imp, forall_and]

/-- Every site of a specification is the origin of one of its arrows. -/
private lemma one_sverts (S : Spec V ℓ) : (sverts S.1).card ≤ ℓ := by
  have h : sverts S.1 ⊆ S.1.image fun a => a.1 := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv' | hv'
    · exact hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv'
    have hsrc : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    rcases Relation.ReflTransGen.cases_head (S.2.strong _ hv _ hsrc) with
      h | ⟨c, ⟨b, hb, hb1, _⟩, _⟩
    · exact Finset.mem_image.2 ⟨a, ha, h.symm⟩
    · exact Finset.mem_image.2 ⟨b, hb, hb1⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans S.2.card_le)

private lemma one_fverts (F : Finset (Spec V ℓ)) : (fverts F).card ≤ F.card * ℓ := by
  have h : fverts F ⊆ F.biUnion fun S => sverts S.1 := by
    intro v hv
    simp only [fverts, sverts, slots, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion] at hv ⊢
    rcases hv with ⟨a, ⟨S, hS, ha⟩, h⟩ | ⟨a, ⟨S, hS, ha⟩, h⟩
    · exact ⟨S, hS, Or.inl ⟨a, ha, h⟩⟩
    · exact ⟨S, hS, Or.inr ⟨a, ha, h⟩⟩
  exact (Finset.card_le_card h).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun S _ => one_sverts S)

/-- The error of the quotient, from the errors of numerator and denominator. -/
private lemma one_alg (n d N Na p q q1 qa eN eQ : ℝ) (K : ℕ) (hp : 0 ≤ p) (hpq : p ≤ q1)
    (hq1 : q1 ≤ 1 / 2) (hd : d = 1 - p) (hn : |n - N| ≤ eN) (hN : |N| ≤ Na)
    (hpd : |p - q| ≤ eQ) (hqa : |q| ≤ qa) :
    |n / d - N * ∑ k ∈ Finset.range (K + 1), q ^ k|
      ≤ 2 * eN + Na * (2 * q1 ^ (K + 1) + (K : ℝ) ^ 2 * (1 + qa) ^ K * eQ) := by
  have hd2 : 1 / 2 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hqa0 : 0 ≤ qa := (abs_nonneg q).trans hqa
  have heQ : 0 ≤ eQ := (abs_nonneg _).trans hpd
  have heN : 0 ≤ eN := (abs_nonneg _).trans hn
  have h1 : |n / d - N / d| ≤ 2 * eN := by
    rw [← sub_div, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    nlinarith
  have h2 : |1 / d - ∑ k ∈ Finset.range (K + 1), p ^ k| ≤ 2 * q1 ^ (K + 1) := by
    have e : 1 / d - ∑ k ∈ Finset.range (K + 1), p ^ k = p ^ (K + 1) / d := by
      have g := mul_neg_geom_sum p (K + 1)
      rw [← hd] at g
      rw [eq_div_iff hd0.ne', sub_mul, one_div_mul_cancel hd0.ne', mul_comm, g]
      ring
    have hpow : p ^ (K + 1) ≤ q1 ^ (K + 1) := pow_le_pow_left₀ hp hpq _
    have h0 : 0 ≤ p ^ (K + 1) := pow_nonneg hp _
    rw [e, abs_of_nonneg (div_nonneg h0 hd0.le), div_le_iff₀ hd0]
    nlinarith
  have h3 : |∑ k ∈ Finset.range (K + 1), p ^ k - ∑ k ∈ Finset.range (K + 1), q ^ k|
      ≤ (K : ℝ) ^ 2 * (1 + qa) ^ K * eQ := by
    have hterm : ∀ j ∈ Finset.range K,
        |p ^ (j + 1) - q ^ (j + 1)| ≤ (K : ℝ) * (1 + qa) ^ K * eQ := by
      intro j hj
      have hj' : j + 1 ≤ K := Finset.mem_range.1 hj
      have hmax : max |p| |q| ≤ 1 + qa :=
        max_le (by rw [abs_of_nonneg hp]; linarith) (by linarith)
      have hm : max |p| |q| ^ j ≤ (1 + qa) ^ K :=
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      calc |p ^ (j + 1) - q ^ (j + 1)|
          ≤ |p - q| * ((j + 1 : ℕ) : ℝ) * max |p| |q| ^ j := abs_pow_sub_pow_le _ _ _
        _ ≤ eQ * (K : ℝ) * (1 + qa) ^ K := by gcongr
        _ = (K : ℝ) * (1 + qa) ^ K * eQ := by ring
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [pow_zero, sub_self, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have e : n / d - N * ∑ k ∈ Finset.range (K + 1), q ^ k
      = (n / d - N / d) + N * ((1 / d - ∑ k ∈ Finset.range (K + 1), p ^ k)
          + (∑ k ∈ Finset.range (K + 1), p ^ k - ∑ k ∈ Finset.range (K + 1), q ^ k)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  exact mul_le_mul hN ((abs_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg _)
    ((abs_nonneg _).trans hN)

theorem OneStep_holds : OneStep := by
  intro hFac hBon β _ V _ _ x hx t ℓ B K G F hS hF hFK Γ H J N Na q qa q1 eN eQ
  have : IsProbabilityMeasure (mu β x t) := by
    unfold mu Net.law Net.dirLaw bitsT
    infer_instance
  have h0 : 0 < (mu β x t).real (avoid H) := (hS.1 H ∅ (by simp)).1
  have hfac : (mu β x t).real (inter F ∩ avoid H)
      = (mu β x t).real (inter F) * (mu β x t).real (avoid H) := by
    refine (hFac β V x hx t ℓ).2 F H fun S hS' => ?_
    simp only [H, Γ, Finset.mem_sdiff, Finset.mem_filter] at hS'
    by_contra hc
    exact hS'.2 ⟨hS'.1, fun h => hc h.symm⟩
  have hcF : condP β x t H F = probI β x t F := by
    change (mu β x t).real (inter F ∩ avoid H) / (mu β x t).real (avoid H)
      = (mu β x t).real (inter F)
    rw [hfac, mul_div_assoc, div_self h0.ne', mul_one]
  have hc0 : condP β x t H ∅ = 1 := by
    change (mu β x t).real (inter ∅ ∩ avoid H) / (mu β x t).real (avoid H) = 1
    rw [show inter (∅ : Finset (Spec V ℓ)) = Set.univ by simp [inter], Set.univ_inter,
      div_self h0.ne']
  have hcnn : ∀ A : Finset (Spec V ℓ), 0 ≤ condP β x t H A := fun A =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hterm : ∀ I : Finset (Spec V ℓ),
      (mu β x t).real (inter F ∩ avoid H ∩ ⋂ i ∈ I, Elem i) / (mu β x t).real (avoid H)
        = condP β x t H (F ∪ I) := by
    intro I
    have e : inter F ∩ avoid H ∩ (⋂ i ∈ I, Elem i) = inter (F ∪ I) ∩ avoid H := by
      rw [show inter (F ∪ I) = inter F ∩ inter I from one_biInter _ _ _]
      exact Set.inter_right_comm _ _ _
    rw [e]
    rfl
  have hterm' : ∀ I : Finset (Spec V ℓ),
      (mu β x t).real (avoid H ∩ ⋂ i ∈ I, Elem i) / (mu β x t).real (avoid H)
        = condP β x t H I := by
    intro I
    rw [Set.inter_comm]
    rfl
  have hsplit : Γ.powerset.filter (fun I => I.card ≤ K) = insert ∅ J := by
    ext I
    simp only [J, Finset.mem_filter, Finset.mem_insert, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      rcases I.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h1, h, h2⟩
    · rintro (rfl | ⟨h1, _, h2⟩)
      · simp
      · exact ⟨h1, h2⟩
  have h0J : ∅ ∉ J := by simp [J]
  have hF' : MeasurableSet (inter F) := Finset.measurableSet_biInter F fun S _ => measurableSet_Elem S
  have hH' : MeasurableSet (avoid H) :=
    Finset.measurableSet_biInter H fun S _ => (measurableSet_Elem S).compl
  have b1 := hBon _ _ (mu β x t) (fun S : Spec V ℓ => Elem S) (inter F ∩ avoid H) Γ K
    (fun i _ => measurableSet_Elem i) (hF'.inter hH')
  have b2 := hBon _ _ (mu β x t) (fun S : Spec V ℓ => Elem S) (avoid H) Γ K
    (fun i _ => measurableSet_Elem i) hH'
  change |(mu β x t).real (inter F ∩ avoid H ∩ avoid Γ) - _| ≤ _ at b1
  change |(mu β x t).real (avoid H ∩ avoid Γ) - _| ≤ _ at b2
  obtain ⟨n, hn⟩ : ∃ n, n = (mu β x t).real (inter F ∩ avoid H ∩ avoid Γ)
      / (mu β x t).real (avoid H) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (mu β x t).real (avoid H ∩ avoid Γ)
      / (mu β x t).real (avoid H) := ⟨_, rfl⟩
  have hG : condP β x t G F = n / d := by
    have e : avoid G = avoid H ∩ avoid Γ := by
      have hu : H ∪ Γ = G := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
      rw [← hu]
      exact one_biInter _ _ _
    change (mu β x t).real (inter F ∩ avoid G) / (mu β x t).real (avoid G) = n / d
    rw [e, ← Set.inter_assoc, hn, hd, div_div_div_cancel_right₀ h0.ne']
  have hnN : |n - N| ≤ eN := by
    have e1 : N = (∑ I ∈ Γ.powerset.filter (fun I => I.card ≤ K), (-1 : ℝ) ^ I.card
        * (mu β x t).real (inter F ∩ avoid H ∩ ⋂ i ∈ I, Elem i))
          / (mu β x t).real (avoid H) := by
      rw [Finset.sum_div, hsplit, Finset.sum_insert h0J]
      simp only [mul_div_assoc, hterm, Finset.card_empty, pow_zero, one_mul, Finset.union_empty,
        hcF, N]
    have e2 : eN = (∑ I ∈ Γ.powersetCard (K + 1),
        (mu β x t).real (inter F ∩ avoid H ∩ ⋂ i ∈ I, Elem i))
          / (mu β x t).real (avoid H) := by
      rw [Finset.sum_div]
      simp only [hterm, eN]
    rw [e1, e2, hn, ← sub_div, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right b1 h0.le
  have hdq : |d - (1 - q)| ≤ eQ := by
    have e1 : 1 - q = (∑ I ∈ Γ.powerset.filter (fun I => I.card ≤ K), (-1 : ℝ) ^ I.card
        * (mu β x t).real (avoid H ∩ ⋂ i ∈ I, Elem i)) / (mu β x t).real (avoid H) := by
      rw [Finset.sum_div, hsplit, Finset.sum_insert h0J]
      simp only [mul_div_assoc, hterm', Finset.card_empty, pow_zero, one_mul, hc0, q, pow_succ,
        mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    have e2 : eQ = (∑ I ∈ Γ.powersetCard (K + 1),
        (mu β x t).real (avoid H ∩ ⋂ i ∈ I, Elem i)) / (mu β x t).real (avoid H) := by
      rw [Finset.sum_div]
      simp only [hterm', eQ]
    rw [e1, e2, hd, ← sub_div, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right b2 h0.le
  have hp0 : 0 ≤ 1 - d := by
    have : d ≤ 1 := by
      rw [hd, div_le_one h0]
      exact measureReal_mono Set.inter_subset_left
    linarith
  have hpq1 : 1 - d ≤ q1 := by
    have hsub : avoid H ⊆ (avoid H ∩ avoid Γ) ∪ ⋃ S ∈ Γ, (inter {S} ∩ avoid H) := by
      intro ω hω
      by_cases hc : ω ∈ avoid Γ
      · exact Or.inl ⟨hω, hc⟩
      · right
        simp only [avoid, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hc
        obtain ⟨S, hS', hE⟩ := hc
        exact Set.mem_biUnion hS' ⟨by simpa [inter] using hE, hω⟩
    have hle := (measureReal_mono (μ := mu β x t) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    have e : q1 = (∑ S ∈ Γ, (mu β x t).real (inter {S} ∩ avoid H))
        / (mu β x t).real (avoid H) := by
      rw [Finset.sum_div]
      rfl
    rw [e, hd, one_sub_div h0.ne']
    exact div_le_div_of_nonneg_right (by linarith) h0.le
  have hq1 : q1 ≤ 1 / 2 := by
    have hB : 2 ≤ B := by
      have := hF.card_pos
      omega
    have h1 : q1 ≤ ∑ S ∈ Γ, 2 * probI β x t {S} :=
      Finset.sum_le_sum fun S _ => (hS.1 H {S} (by rw [Finset.card_singleton]; omega)).2
    have h2 : ∑ S ∈ Γ, probI β x t {S} ≤ ∑ v ∈ fverts F,
        ∑ S ∈ Finset.univ.filter (fun S : Spec V ℓ => v ∈ sverts S.1), probI β x t {S} := by
      have hnn : ∀ (S : Spec V ℓ) (v : V),
          0 ≤ if v ∈ sverts S.1 then probI β x t {S} else 0 := fun S v => by
        split_ifs
        exacts [ENNReal.toReal_nonneg, le_rfl]
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum fun S hS' => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Γ)
          fun S _ _ => Finset.sum_nonneg fun v _ => hnn S v)
      obtain ⟨v, hv, hvF⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hS').2
      exact le_trans (le_of_eq (ite_eq_left hv).symm) (Finset.single_le_sum
        (f := fun v => if v ∈ sverts S.1 then probI β x t {S} else 0) (fun w _ => hnn S w) hvF)
    have h3 := Finset.sum_le_card_nsmul (fverts F) _ _ fun v _ => hS.2 v
    rw [nsmul_eq_mul] at h3
    have h4 : ((fverts F).card : ℝ) ≤ B * ℓ := by
      exact_mod_cast (one_fverts F).trans (Nat.mul_le_mul_right ℓ (by omega))
    rw [← Finset.mul_sum] at h1
    have h5 : ((fverts F).card : ℝ) * (1 / (4 * (ℓ + 1) * (B + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      nlinarith
    linarith
  have hqa : |q| ≤ qa := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => le_of_eq ?_)
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (hcnn _)]
  have hNa : |N| ≤ Na := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ENNReal.toReal_nonneg)) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => le_of_eq ?_)
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (hcnn _)]
  have hpq : |1 - d - q| ≤ eQ := by
    rw [show 1 - d - q = -(d - (1 - q)) by ring, abs_neg]
    exact hdq
  rw [hG]
  exact one_alg n d N Na (1 - d) q q1 qa eN eQ K hp0 hpq1 hq1 (by ring) hnN hNa hpq hqa

end ArwHighDim
