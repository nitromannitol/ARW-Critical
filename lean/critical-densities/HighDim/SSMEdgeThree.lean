/-
The edge, degree three, for the stochastic sandpile: `kappaS 3` of the two opposite edges between
two sites equals `-1`.

Put weight `y` on the edges of `E' ⊆ E`. A specification on two sites has to leave both sites, so
a proper part of the edge carries no specification and contributes nothing. For the whole edge no
family has one slot, so the coefficient of degree three of `log Phic` is the sum of the weights of
the families with three slots. Such a family has two slots at one site and one at the other, and
is built from the two specifications with two slots and from their union. With the parity bits the
sum of the weights is `4 (1 - q) (1 - 2 q)`, where `q` is the tilted mean of a fair coin, and its
derivative at `0` is `-1`.
-/
import HighDim.SSMPieces
import HighDim.PathCoeff

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ### The coefficient of degree three of a logarithm -/

/-- The coefficient of degree three of `log Phic` when every non-empty family of non-zero weight
has at least two slots: it is the sum of the weights of the families with three slots. -/
private theorem e3_coef {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (E : Finset (V × V)) (t : ℝ)
    (hlow : ∀ F : Finset (Spec V ℓ), F.Nonempty → cycleCo β t E F ≠ 0 → 2 ≤ (slots F).card) :
    coef (fun y => Real.log (Phic β ℓ (ind E y) t)) 3
      = ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset.filter (fun F => (slots F).card = 3),
          cycleCo β t E F := by
  set U := (Finset.univ : Finset (Spec V ℓ)).powerset with hU
  set w : Finset (Spec V ℓ) → ℝ := cycleCo β t E with hw
  set a2 := ∑ F ∈ U.filter (fun F => (slots F).card = 2), w F
  set a3 := ∑ F ∈ U.filter (fun F => (slots F).card = 3), w F
  set Q : ℝ → ℝ := fun y => ∑ F ∈ U, w F * y ^ (slots F).card with hQ
  set K := ∑ F ∈ U, |w F| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw0 : w ∅ = 1 := by
    have hc : Consistent (∅ : Finset (Spec V ℓ)) ∧ usedEdges (∅ : Finset (Spec V ℓ)) ⊆ E := by
      constructor
      · intro a ha
        simp [slots] at ha
      · simp [usedEdges, slots]
    have hb : bitP β (∅ : Finset (Spec V ℓ)) t = 1 := by
      have : IsProbabilityMeasure (bitsT (V := V) β t) := by
        unfold bitsT; infer_instance
      simp [bitP]
    simp only [hw, cycleCo, edgeWt, ite_eq_left hc, hb, Finset.card_empty, pow_zero, one_mul]
  have hs0 : (slots (∅ : Finset (Spec V ℓ))).card = 0 := by simp [slots]
  have hab : ∀ n : ℕ, |∑ F ∈ U.filter (fun F => (slots F).card = n), w F| ≤ K := by
    intro n
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => abs_nonneg _
  have hen : ∀ (n : ℕ) (y : ℝ), (∑ F ∈ U.filter (fun F => (slots F).card = n), w F) * y ^ n
      = ∑ F ∈ U, if (slots F).card = n then w F * y ^ (slots F).card else 0 := by
    intro n y
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs with h
    · rw [h]
    · rfl
  have hQn : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Q y - 1 - a2 * y ^ 2 - a3 * y ^ 3| ≤ K * y ^ 4 := by
    intro y hy
    have e1 : (1 : ℝ) = ∑ F ∈ U, if F = ∅ then w F * y ^ (slots F).card else 0 := by
      rw [Finset.sum_ite_eq' U ∅, ite_eq_left (Finset.empty_mem_powerset _), hw0, hs0, pow_zero,
        one_mul]
    have e2 : a2 * y ^ 2 = _ := hen 2 y
    have e3 : a3 * y ^ 3 = _ := hen 3 y
    rw [e2, e3, e1, hQ, hK, Finset.sum_mul]
    dsimp only
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun F _ => ?_)
    have hR : 0 ≤ |w F| * y ^ 4 := mul_nonneg (abs_nonneg _) (pow_nonneg hy.1 _)
    by_cases h0 : F = ∅
    · subst h0
      rw [ite_eq_left rfl, ite_eq_right (by rw [hs0]; norm_num),
        ite_eq_right (by rw [hs0]; norm_num), sub_self, sub_zero, sub_zero, abs_zero]
      exact hR
    rw [ite_eq_right h0, sub_zero]
    by_cases h2 : (slots F).card = 2
    · rw [ite_eq_left h2, ite_eq_right (by rw [h2]; norm_num), sub_self, sub_zero, abs_zero]
      exact hR
    rw [ite_eq_right h2, sub_zero]
    by_cases h3 : (slots F).card = 3
    · rw [ite_eq_left h3, sub_self, abs_zero]
      exact hR
    rw [ite_eq_right h3, sub_zero]
    by_cases h4 : w F = 0
    · rw [h4, zero_mul, abs_zero, zero_mul]
    have h5 := hlow F (Finset.nonempty_iff_ne_empty.mpr h0) h4
    rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.1 hy.2 (by omega)) (abs_nonneg _)
  -- the logarithm
  set M := 3 * K with hM
  have hM0 : 0 ≤ M := by positivity
  set δ := min 1 (1 / (2 * (M + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  set H : ℝ → ℝ := fun y => Real.log (Q y) - (a2 * y ^ 2 + a3 * y ^ 3) with hH
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) δ, |H y| ≤ (2 * M ^ 2 + K) * y ^ (3 + 1) := by
    intro y hy
    have hy1 : y ≤ 1 := le_trans hy.2 (min_le_left _ _)
    have h := hQn y ⟨hy.1, hy1⟩
    set u := Q y - 1 with hu
    have huM : |u| ≤ M * y ^ 2 := by
      have h1 : |a2 * y ^ 2| ≤ K * y ^ 2 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
        exact mul_le_mul_of_nonneg_right (hab 2) (pow_nonneg hy.1 _)
      have h1' : |a3 * y ^ 3| ≤ K * y ^ 2 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
        exact le_trans (mul_le_mul_of_nonneg_right (hab 3) (pow_nonneg hy.1 _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.1 hy1 (by omega)) hK0)
      have h2 : K * y ^ 4 ≤ K * y ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.1 hy1 (by omega)) hK0
      have g1 := abs_le.mp h
      have g2 := abs_le.mp h1
      have g3 := abs_le.mp h1'
      rw [hM, abs_le]
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
    have hMy : M * y ≤ 1 / 2 := by
      have h1 : y ≤ 1 / (2 * (M + 1)) := le_trans hy.2 (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [hy.1]
    have hu2 : |u| ≤ 1 / 2 := by
      have h1 : y ^ 2 ≤ y := by
        simpa using pow_le_pow_of_le_one hy.1 hy1 (show 1 ≤ 2 by norm_num)
      exact le_trans huM (le_trans (mul_le_mul_of_nonneg_left h1 hM0) hMy)
    have hpos : 0 < 1 + u := by
      have := (abs_le.mp hu2).1
      linarith
    have hlog : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 := Real.one_sub_inv_le_log_of_pos hpos
      have h3 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
        have e : 1 - (1 + u)⁻¹ = u / (1 + u) := by
          rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne']
          ring
        rw [e, le_div_iff₀ hpos]
        have := (abs_le.mp hu2).1
        nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 1 + 2 * u by linarith)]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u]
    have hsq : u ^ 2 ≤ M ^ 2 * y ^ 4 := by
      have h1 : u ^ 2 ≤ (M * y ^ 2) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg _) huM 2
      have h2 : (M * y ^ 2) ^ 2 = M ^ 2 * y ^ 4 := by ring
      exact le_trans h1 h2.le
    have hHy : H y = (Real.log (1 + u) - u) + (u - a2 * y ^ 2 - a3 * y ^ 3) := by
      rw [hH, hu]
      dsimp only
      rw [add_sub_cancel]
      ring
    rw [hHy]
    refine le_trans (abs_add_le _ _) ?_
    have := le_trans hlog (mul_le_mul_of_nonneg_left hsq zero_le_two)
    have e4 : y ^ (3 + 1) = y ^ 4 := rfl
    rw [e4]
    linarith
  have hQ0 : Q 0 ≠ 0 := by
    have h := hQn 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_pow two_ne_zero, zero_pow three_ne_zero, zero_pow four_ne_zero, mul_zero, mul_zero,
      mul_zero, sub_zero, sub_zero, abs_nonpos_iff, sub_eq_zero] at h
    rw [h]
    exact one_ne_zero
  have hQs : ContDiffAt ℝ 3 (fun y => Real.log (Q y)) 0 := by
    refine ContDiffAt.log ?_ hQ0
    simp only [hQ]
    exact ContDiffAt.sum fun F _ => contDiffAt_const.mul (contDiffAt_id.pow _)
  have hm2 : ContDiffAt ℝ 3 (fun y : ℝ => a2 * y ^ 2) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow _)
  have hm3 : ContDiffAt ℝ 3 (fun y : ℝ => a3 * y ^ 3) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow _)
  have hz := iteratedDeriv_eq_zero_of_le_pow H 3 (hQs.sub (hm2.add hm3)) _ δ hδ0 hbound
  have hder : iteratedDeriv 3 (fun y => Real.log (Q y)) 0 = a3 * (Nat.factorial 3 : ℝ) := by
    have h1 : iteratedDeriv 3 H 0 = iteratedDeriv 3 (fun y => Real.log (Q y)) 0
        - iteratedDeriv 3 (fun y => a2 * y ^ 2 + a3 * y ^ 3) 0 :=
      iteratedDeriv_fun_sub hQs (hm2.add hm3)
    have h2 : iteratedDeriv 3 (fun y => a2 * y ^ 2 + a3 * y ^ 3) 0
        = iteratedDeriv 3 (fun y => a2 * y ^ 2) 0 + iteratedDeriv 3 (fun y => a3 * y ^ 3) 0 :=
      iteratedDeriv_fun_add hm2 hm3
    rw [h2, hz, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
      ite_eq_right (by norm_num : (3 : ℕ) ≠ 2), ite_eq_left rfl, Nat.cast_zero, mul_zero,
      zero_add] at h1
    linarith
  -- back to `Phic`
  set y1 : ℝ := 1 / ((Fintype.card V : ℝ) + 1) with hy1
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
  have hy10 : 0 < y1 := by positivity
  have hPQ : ∀ y ∈ Set.Icc (0 : ℝ) y1, Phic β ℓ (ind E y) t = Q y := by
    intro y hy
    refine cycle_Phic_poly β E y t (sub_ind E y hy.1 ?_)
    have h1 := hy.2
    rw [hy1, le_div_iff₀ hN] at h1
    nlinarith [hy.1]
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y1 := ⟨le_rfl, hy10.le⟩
  have heq : (fun y => Real.log (Phic β ℓ (ind E y) t))
      =ᶠ[𝓝[Set.Ici 0] 0] fun y => Real.log (Q y) := by
    filter_upwards [Icc_mem_nhdsGE hy10] with y hy
    rw [hPQ y hy]
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 3
  unfold coef
  rw [heq.iteratedDerivWithin_eq (by rw [hPQ 0 h0mem]),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hQs Set.self_mem_Ici, hder,
    mul_div_cancel_right₀ _ hfac]

/-! ### Two sites -/

/-- The two opposite edges between the sites `0` and `1`. -/
private def e3E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}

private theorem e3_ne (o : Fin 2) : o + 1 ≠ o := by
  revert o
  decide

private theorem e3_ne' (o : Fin 2) : o ≠ o + 1 := by
  revert o
  decide

private theorem e3_add (o : Fin 2) : o + 1 + 1 = o := by
  revert o
  decide

private theorem e3_cases (o u : Fin 2) : u = o ∨ u = o + 1 := by
  revert o u
  decide

private theorem e3_01 (o : Fin 2) : o = 0 ∨ o = 1 := by
  revert o
  decide

private theorem e3_mem_E (p q : Fin 2) : (p, q) ∈ e3E ↔ q = p + 1 := by
  revert p q
  decide

/-- A set of at most three slots along the edge which leaves both sites is a specification. -/
private theorem e3_isSpec (S : Finset (Slot (Fin 2) 3)) (hc : S.card ≤ 3)
    (hE : ∀ a ∈ S, a.2.2 = a.1 + 1) (h : ∀ u : Fin 2, ∃ a ∈ S, a.1 = u) : IsSpec S := by
  obtain ⟨a0, ha0, -⟩ := h 0
  refine ⟨⟨a0, ha0⟩, hc, ?_, ?_⟩
  · intro a ha b hb h1 h2
    exact Prod.ext h1 (Prod.ext h2 (by rw [hE a ha, hE b hb, h1]))
  · intro u _ v _
    rcases e3_cases u v with rfl | rfl
    · exact .refl
    · obtain ⟨b, hb, hbu⟩ := h u
      exact .single ⟨b, hb, hbu, by rw [hE b hb, hbu]⟩

/-- A specification along the edge leaves both sites. -/
private theorem e3_both (S : Spec (Fin 2) 3) (hS : ∀ a ∈ S.1, a.2.2 = a.1 + 1) (u : Fin 2) :
    ∃ a ∈ S.1, a.1 = u := by
  obtain ⟨a, ha⟩ := S.2.nonempty
  rcases e3_cases a.1 u with h | h
  · exact ⟨a, ha, h.symm⟩
  · have h1 : a.2.2 ∈ sverts S.1 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    have h2 : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    rcases (S.2.strong _ h1 _ h2).cases_head with h3 | ⟨c, ⟨b, hb, hbv, _⟩, _⟩
    · exact absurd ((hS a ha).symm.trans h3) (e3_ne _)
    · exact ⟨b, hb, by rw [hbv, hS a ha, h]⟩

private theorem e3_two (S : Spec (Fin 2) 3) (hS : ∀ a ∈ S.1, a.2.2 = a.1 + 1) :
    2 ≤ S.1.card := by
  obtain ⟨a, ha, h0⟩ := e3_both S hS 0
  obtain ⟨b, hb, h1⟩ := e3_both S hS 1
  refine Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun h => ?_⟩
  rw [h, h1] at h0
  exact absurd h0 (by decide)

private theorem e3_edges (E' : Finset (Fin 2 × Fin 2)) (t : ℝ)
    (F : Finset (Spec (Fin 2) 3)) (h : cycleCo ssmSite t E' F ≠ 0) :
    Consistent F ∧ ∀ S ∈ F, ∀ a ∈ S.1, (a.1, a.2.2) ∈ E' := by
  by_contra hc
  apply h
  rw [cycleCo, edgeWt, ite_eq_right, mul_zero]
  rintro ⟨h1, h2⟩
  exact hc ⟨h1, fun S hS a ha =>
    h2 (Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩, rfl⟩)⟩

/-- A proper part of the edge carries no specification. -/
private theorem e3_proper (E' : Finset (Fin 2 × Fin 2)) (hE' : E' ⊆ e3E) (hne : E' ≠ e3E)
    (t : ℝ) : coef (fun y => Real.log (Phic ssmSite 3 (ind E' y) t)) 3 = 0 := by
  have h : ∀ F : Finset (Spec (Fin 2) 3), F.Nonempty → cycleCo ssmSite t E' F = 0 := by
    intro F hF
    by_contra hc
    obtain ⟨-, hmem⟩ := e3_edges E' t F hc
    obtain ⟨S, hS⟩ := hF
    have hstep : ∀ a ∈ S.1, a.2.2 = a.1 + 1 := fun a ha =>
      (e3_mem_E _ _).mp (hE' (hmem S hS a ha))
    refine hne (Finset.Subset.antisymm hE' fun e he => ?_)
    obtain ⟨a, ha, hai⟩ := e3_both S hstep e.1
    have : (a.1, a.2.2) = e := by
      refine Prod.ext hai ?_
      show a.2.2 = e.2
      rw [hstep a ha, hai]
      exact ((e3_mem_E _ _).mp he).symm
    exact this ▸ hmem S hS a ha
  rw [cycle_leading ssmSite E' t 3 (by decide) fun F hF hc => absurd (h F hF) hc]
  refine Finset.sum_eq_zero fun F hF => h F ?_
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp [slots] at hF

private theorem e3_low (t : ℝ) (F : Finset (Spec (Fin 2) 3)) (hF : F.Nonempty)
    (h : cycleCo ssmSite t e3E F ≠ 0) : 2 ≤ (slots F).card := by
  obtain ⟨S, hS⟩ := hF
  have hmem := (e3_edges e3E t F h).2 S hS
  have h2 := e3_two S fun a ha => (e3_mem_E _ _).mp (hmem a ha)
  exact le_trans h2 (Finset.card_le_card fun x hx => Finset.mem_biUnion.mpr ⟨S, hS, hx⟩)

/-! ### The families with three slots -/

/-- Two slots at `o` and one slot at `o + 1`. -/
private def e3U (o : Fin 2) (s s' r : Fin 4) : Finset (Slot (Fin 2) 3) :=
  {(o, s, o + 1), (o, s', o + 1), (o + 1, r, o)}

/-- One slot at each site. -/
private def e3A (o : Fin 2) (s r : Fin 4) : Finset (Slot (Fin 2) 3) :=
  {(o, s, o + 1), (o + 1, r, o)}

private theorem e3_allA (o : Fin 2) (s r : Fin 4) (P : Slot (Fin 2) 3 → Prop) :
    (∀ a ∈ e3A o s r, P a) ↔ P (o, s, o + 1) ∧ P (o + 1, r, o) := by
  simp only [e3A, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

private theorem e3_allU (o : Fin 2) (s s' r : Fin 4) (P : Slot (Fin 2) 3 → Prop) :
    (∀ a ∈ e3U o s s' r, P a) ↔ P (o, s, o + 1) ∧ P (o, s', o + 1) ∧ P (o + 1, r, o) := by
  simp only [e3U, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

private theorem e3_edgeA (o : Fin 2) (s r : Fin 4) : ∀ a ∈ e3A o s r, a.2.2 = a.1 + 1 := by
  rw [e3_allA]
  exact ⟨rfl, (e3_add o).symm⟩

private theorem e3_edgeU (o : Fin 2) (s s' r : Fin 4) : ∀ a ∈ e3U o s s' r, a.2.2 = a.1 + 1 := by
  rw [e3_allU]
  exact ⟨rfl, rfl, (e3_add o).symm⟩

private theorem e3_isSpecA (o : Fin 2) (s r : Fin 4) : IsSpec (e3A o s r) := by
  refine e3_isSpec _ (Finset.card_le_two.trans (by norm_num)) (e3_edgeA o s r) fun u => ?_
  rcases e3_cases o u with rfl | rfl
  · exact ⟨_, Finset.mem_insert_self _ _, rfl⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩

private theorem e3_isSpecU (o : Fin 2) (s s' r : Fin 4) : IsSpec (e3U o s s' r) := by
  refine e3_isSpec _ Finset.card_le_three (e3_edgeU o s s' r) fun u => ?_
  rcases e3_cases o u with rfl | rfl
  · exact ⟨_, Finset.mem_insert_self _ _, rfl⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)), rfl⟩

private def e3spA (o : Fin 2) (s r : Fin 4) : Spec (Fin 2) 3 := ⟨e3A o s r, e3_isSpecA o s r⟩

private def e3spU (o : Fin 2) (s s' r : Fin 4) : Spec (Fin 2) 3 :=
  ⟨e3U o s s' r, e3_isSpecU o s s' r⟩

private theorem e3_memU {o : Fin 2} {s s' r : Fin 4} {a : Slot (Fin 2) 3}
    (h : a ∈ e3U o s s' r) : (a.1 = o → a.2.1 = s ∨ a.2.1 = s') ∧ (a.1 = o + 1 → a.2.1 = r) := by
  simp only [e3U, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨fun _ => Or.inl rfl, fun h => absurd h (e3_ne' o)⟩
  · exact ⟨fun _ => Or.inr rfl, fun h => absurd h (e3_ne' o)⟩
  · exact ⟨fun h => absurd h (e3_ne o), fun _ => rfl⟩

private theorem e3_pair : ∀ s s' s2 s2' : Fin 4, s < s' → s2 < s2' →
    (s = s2 ∨ s = s2') → (s' = s2 ∨ s' = s2') → s = s2 ∧ s' = s2' := by
  decide

private theorem e3_injU {o o2 : Fin 2} {s s' r s2 s2' r2 : Fin 4} (h : s < s') (h2 : s2 < s2')
    (e : e3U o s s' r = e3U o2 s2 s2' r2) : o = o2 ∧ s = s2 ∧ s' = s2' ∧ r = r2 := by
  have m : ∀ x ∈ e3U o s s' r,
      (x.1 = o2 → x.2.1 = s2 ∨ x.2.1 = s2') ∧ (x.1 = o2 + 1 → x.2.1 = r2) :=
    fun x hx => e3_memU (e ▸ hx)
  have i1 : (o, s, o + 1) ∈ e3U o s s' r := Finset.mem_insert_self _ _
  have i2 : (o, s', o + 1) ∈ e3U o s s' r :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have i3 : (o + 1, r, o) ∈ e3U o s s' r :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ho : o = o2 := by
    rcases e3_cases o2 o with h' | h'
    · exact h'
    · exact absurd (((m _ i1).2 h').trans ((m _ i2).2 h').symm) (ne_of_lt h)
  subst ho
  obtain ⟨hs1, hs2⟩ := e3_pair s s' s2 s2' h h2 ((m _ i1).1 rfl) ((m _ i2).1 rfl)
  exact ⟨rfl, hs1, hs2, (m _ i3).2 rfl⟩

private theorem e3_cardU {o : Fin 2} {s s' r : Fin 4} (h : s ≠ s') : (e3U o s s' r).card = 3 := by
  refine Finset.card_eq_three.mpr ⟨_, _, _, fun e => h (congrArg (fun a => a.2.1) e),
    fun e => e3_ne' o (congrArg Prod.fst e), fun e => e3_ne' o (congrArg Prod.fst e), rfl⟩

private theorem e3_toU (o : Fin 2) (x y z : Slot (Fin 2) 3) (hxy : x ≠ y)
    (hx : x.1 = o) (hy : y.1 = o) (hz : z.1 = o + 1)
    (ex : x.2.2 = x.1 + 1) (ey : y.2.2 = y.1 + 1) (ez : z.2.2 = z.1 + 1) :
    ∃ s s' r, s < s' ∧ ({x, y, z} : Finset (Slot (Fin 2) 3)) = e3U o s s' r := by
  obtain ⟨x1, xs, x2⟩ := x
  obtain ⟨y1, ys, y2⟩ := y
  obtain ⟨z1, zs, z2⟩ := z
  dsimp only at hx hy hz ex ey ez
  subst ex ey ez hz hx hy
  have hne : xs ≠ ys := fun e => hxy (by rw [e])
  rw [e3_add]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨xs, ys, zs, h, rfl⟩
  · exact ⟨ys, xs, zs, h, Finset.insert_comm _ _ _⟩

/-- Three slots along the edge which leave both sites. -/
private theorem e3_slotsU (T : Finset (Slot (Fin 2) 3)) (hc : T.card = 3)
    (hE : ∀ a ∈ T, a.2.2 = a.1 + 1) (hcov : ∀ u : Fin 2, ∃ a ∈ T, a.1 = u) :
    ∃ o s s' r, s < s' ∧ T = e3U o s s' r := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
  have ex := hE x (by simp)
  have ey := hE y (by simp)
  have ez := hE z (by simp)
  rcases e3_cases x.1 y.1 with h1 | h1 <;> rcases e3_cases x.1 z.1 with h2 | h2
  · obtain ⟨a, ha, hau⟩ := hcov (x.1 + 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha <;> rw [ha] at hau
    · exact absurd hau (e3_ne' _)
    · rw [h1] at hau
      exact absurd hau (e3_ne' _)
    · rw [h2] at hau
      exact absurd hau (e3_ne' _)
  · obtain ⟨s, s', r, h, e⟩ := e3_toU x.1 x y z hxy rfl h1 h2 ex ey ez
    exact ⟨x.1, s, s', r, h, e⟩
  · obtain ⟨s, s', r, h, e⟩ := e3_toU x.1 x z y hxz rfl h2 h1 ex ez ey
    refine ⟨x.1, s, s', r, h, ?_⟩
    rw [Finset.pair_comm y z]
    exact e
  · obtain ⟨s, s', r, h, e⟩ :=
      e3_toU (x.1 + 1) y z x hyz h1 h2 (e3_add _).symm ey ez ex
    refine ⟨x.1 + 1, s, s', r, h, ?_⟩
    rw [Finset.insert_comm x y, Finset.pair_comm x z]
    exact e

/-- A specification inside three slots is one of the two specifications with two slots or the
union. -/
private theorem e3_specs (o : Fin 2) (s s' r : Fin 4) (S : Spec (Fin 2) 3)
    (hst : ∀ a ∈ S.1, a.2.2 = a.1 + 1) (hsub : S.1 ⊆ e3U o s s' r) :
    S ∈ ({e3spA o s r, e3spA o s' r, e3spU o s s' r} : Finset (Spec (Fin 2) 3)) := by
  have hm : ∀ a ∈ S.1, a = (o, s, o + 1) ∨ a = (o, s', o + 1) ∨ a = (o + 1, r, o) := by
    intro a ha
    have := hsub ha
    simpa only [e3U, Finset.mem_insert, Finset.mem_singleton] using this
  have h3 : (o + 1, r, o) ∈ S.1 := by
    obtain ⟨b, hb, hbo⟩ := e3_both S hst (o + 1)
    rcases hm b hb with rfl | rfl | rfl
    · exact absurd hbo (e3_ne' o)
    · exact absurd hbo (e3_ne' o)
    · exact hb
  have h0 : (o, s, o + 1) ∈ S.1 ∨ (o, s', o + 1) ∈ S.1 := by
    obtain ⟨b, hb, hbo⟩ := e3_both S hst o
    rcases hm b hb with rfl | rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
    · exact absurd hbo (e3_ne o)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (o, s, o + 1) ∈ S.1 <;> by_cases h2 : (o, s', o + 1) ∈ S.1
  · right; right
    refine Subtype.ext (Finset.Subset.antisymm hsub ?_)
    intro a ha
    simp only [e3spU, e3U, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · left
    refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
    · rcases hm a ha with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact absurd ha h2
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · simp only [e3spA, e3A, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
  · right; left
    refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
    · rcases hm a ha with rfl | rfl | rfl
      · exact absurd ha h1
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · simp only [e3spA, e3A, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
  · rcases h0 with h | h
    · exact absurd h h1
    · exact absurd h h2

/-- The families with the slots `e3U o s s' r`, `s < s'`. -/
private noncomputable def e3fam (o : Fin 2) (s s' r : Fin 4) : Finset (Finset (Spec (Fin 2) 3)) :=
  if s < s' then
    ({e3spA o s r, e3spA o s' r, e3spU o s s' r} : Finset (Spec (Fin 2) 3)).powerset.filter
      fun F => slots F = e3U o s s' r
  else ∅

private theorem e3_inFam (t : ℝ) (F : Finset (Spec (Fin 2) 3)) (hc : (slots F).card = 3)
    (h : cycleCo ssmSite t e3E F ≠ 0) :
    ∃ k : Fin 2 × Fin 4 × Fin 4 × Fin 4, F ∈ e3fam k.1 k.2.1 k.2.2.1 k.2.2.2 := by
  obtain ⟨-, hmem⟩ := e3_edges e3E t F h
  have hst : ∀ S ∈ F, ∀ a ∈ S.1, a.2.2 = a.1 + 1 := fun S hS a ha =>
    (e3_mem_E _ _).mp (hmem S hS a ha)
  have hE : ∀ a ∈ slots F, a.2.2 = a.1 + 1 := fun a ha => by
    obtain ⟨S, hS, haS⟩ := Finset.mem_biUnion.mp ha
    exact hst S hS a haS
  have hne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [slots] at hc
  obtain ⟨S0, hS0⟩ := hne
  have hcov : ∀ u : Fin 2, ∃ a ∈ slots F, a.1 = u := fun u => by
    obtain ⟨a, ha, hau⟩ := e3_both S0 (hst S0 hS0) u
    exact ⟨a, Finset.mem_biUnion.mpr ⟨S0, hS0, ha⟩, hau⟩
  obtain ⟨o, s, s', r, hss, hT⟩ := e3_slotsU (slots F) hc hE hcov
  refine ⟨(o, s, s', r), ?_⟩
  show F ∈ e3fam o s s' r
  rw [e3fam, ite_eq_left hss, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun S hS => e3_specs o s s' r S (hst S hS) ?_, hT⟩
  rw [← hT]
  exact fun a ha => Finset.mem_biUnion.mpr ⟨S, hS, ha⟩

private theorem e3_fams (t : ℝ) :
    ∑ F ∈ (Finset.univ : Finset (Spec (Fin 2) 3)).powerset.filter (fun F => (slots F).card = 3),
      cycleCo ssmSite t e3E F
      = ∑ k : Fin 2 × Fin 4 × Fin 4 × Fin 4, ∑ F ∈ e3fam k.1 k.2.1 k.2.2.1 k.2.2.2,
          cycleCo ssmSite t e3E F := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Finset (Spec (Fin 2) 3)),
      T = (Finset.univ : Finset (Spec (Fin 2) 3)).powerset.filter (fun F => (slots F).card = 3) :=
    ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨Fam, hFam⟩ : ∃ Fam : Fin 2 × Fin 4 × Fin 4 × Fin 4 → Finset (Finset (Spec (Fin 2) 3)),
      Fam = fun k => e3fam k.1 k.2.1 k.2.2.1 k.2.2.2 := ⟨_, rfl⟩
  have hmem : ∀ k F, F ∈ Fam k →
      k.2.1 < k.2.2.1 ∧ slots F = e3U k.1 k.2.1 k.2.2.1 k.2.2.2 := by
    intro k F hF
    simp only [hFam, e3fam] at hF
    split_ifs at hF with h
    · exact ⟨h, (Finset.mem_filter.mp hF).2⟩
    · simp at hF
  have hdis : ((Finset.univ : Finset (Fin 2 × Fin 4 × Fin 4 × Fin 4)) :
      Set (Fin 2 × Fin 4 × Fin 4 × Fin 4)).PairwiseDisjoint Fam := by
    intro k _ j _ hkj
    change Disjoint (Fam k) (Fam j)
    rw [Finset.disjoint_left]
    intro F h1 h2
    obtain ⟨hk, ek⟩ := hmem k F h1
    obtain ⟨hj, ej⟩ := hmem j F h2
    obtain ⟨e1, e2, e3, e4⟩ := e3_injU hk hj (ek.symm.trans ej)
    exact hkj (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4)))
  have hmain : ∑ F ∈ T, cycleCo ssmSite t e3E F
      = ∑ F ∈ Finset.univ.biUnion Fam, cycleCo ssmSite t e3E F := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro F hF
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hF
      rw [hT, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [(hmem k F hk).2]
      exact e3_cardU (hmem k F hk).1.ne
    · intro F hF hnot
      by_contra hne
      apply hnot
      have hc3 : (slots F).card = 3 := by
        rw [hT] at hF
        exact (Finset.mem_filter.mp hF).2
      obtain ⟨k, hk⟩ := e3_inFam t F hc3 hne
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by rw [hFam]; exact hk⟩
  rw [hmain, Finset.sum_biUnion hdis]
  simp only [hFam]

/-! ### The parity bits -/

/-- `k < r(1)` in terms of the bits at `-1` and `0`. -/
private def e3I (k : Fin 4) (b d : Bool) : Bool :=
  decide ((k.val : ℤ) < 1 + (if b then 1 else 0) - (if d then 1 else 0))

/-- `k < r(2)` in terms of the bits at `-2` and `0`. -/
private def e3J (k : Fin 4) (a d : Bool) : Bool :=
  decide ((k.val : ℤ) < 2 + (if a then 1 else 0) - (if d then 1 else 0))

private theorem e3_rr1 (b : Bits (Fin 2)) (i : Fin 2) (k : Fin 4) :
    (k.val : ℤ) < rr b i 1 ↔ e3I k (b i (-1)) (b i 0) = true := by
  simp [rr, e3I]

private theorem e3_rr2 (b : Bits (Fin 2)) (i : Fin 2) (k : Fin 4) :
    (k.val : ℤ) < rr b i 2 ↔ e3J k (b i (-2)) (b i 0) = true := by
  simp [rr, e3J]

private theorem e3_Ift : ∀ k : Fin 4, e3I k false true = false := by decide

private theorem e3_Itf : ∀ k : Fin 4, e3I k true false = decide (k.val < 2) := by decide

private theorem e3_Jtt : ∀ k : Fin 4, e3J k true true = decide (k.val < 2) := by decide

private theorem e3_Jff : ∀ k : Fin 4, e3J k false false = decide (k.val < 2) := by decide

/-- The probability of an event on the bits `-2`, `-1`, `0` of one site: the bits are `h`,
`not h`, `h` with a tilted coin `h`. -/
private noncomputable def e3site (t : ℝ) (f : Bool → Bool → Bool → Bool) : ℝ :=
  (if f true false true then tilt (1 / 2) t else 0)
    + (if f false true false then 1 - tilt (1 / 2) t else 0)

private theorem e3_ev (t : ℝ) (f : Bool → Bool → Bool → Bool) :
    (ssmSite t (pathEv f)).toReal = e3site t f := by
  have hq := tilt_mem (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) t
  have o2 : decide (Odd (-2 : ℤ)) = false := by decide
  have o1 : decide (Odd (-1 : ℤ)) = true := by decide
  have o0 : decide (Odd (0 : ℤ)) = false := by decide
  have hpre : (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) ⁻¹' pathEv f
      = {h | f h (!h) h = true} := by
    ext h
    simp only [Set.mem_preimage, pathEv, Set.mem_ofPred_eq, o2, o1, o0]
    cases h <;> exact Iff.rfl
  rw [ssmSite, Measure.map_apply Measurable.of_discrete (path_measEv f), hpre]
  cases h1 : f true false true <;> cases h2 : f false true false
  · have e : {h : Bool | f h (!h) h = true} = ∅ := by
      ext h
      cases h <;> simp [h1, h2]
    rw [e, measure_empty]
    simp [e3site, h1, h2]
  · have e : {h : Bool | f h (!h) h = true} = {false} := by
      ext h
      cases h <;> simp [h1, h2]
    rw [e, coin_toReal hq.1 hq.2]
    simp [e3site, h1, h2]
  · have e : {h : Bool | f h (!h) h = true} = {true} := by
      ext h
      cases h <;> simp [h1, h2]
    rw [e, coin_toReal hq.1 hq.2]
    simp [e3site, h1, h2]
  · have e : {h : Bool | f h (!h) h = true} = Set.univ := by
      ext h
      cases h <;> simp [h1, h2]
    rw [e, measure_univ]
    simp [e3site, h1, h2]

private theorem e3_bitP (t : ℝ) (F : Finset (Spec (Fin 2) 3)) (o : Fin 2)
    (f g : Bool → Bool → Bool → Bool)
    (h : ∀ b : Bits (Fin 2),
      (∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)) ↔
        b o ∈ pathEv f ∧ b (o + 1) ∈ pathEv g) :
    bitP ssmSite F t = e3site t f * e3site t g := by
  have hset : {b : Bits (Fin 2) | ∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)}
      = Set.pi ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
          (fun i => pathEv (if i = o then f else g)) := by
    ext b
    rw [Set.mem_ofPred_eq, h b, Set.mem_pi]
    constructor
    · intro hb i _
      rcases e3_cases o i with rfl | rfl
      · rw [ite_eq_left rfl]
        exact hb.1
      · rw [ite_eq_right (e3_ne _)]
        exact hb.2
    · intro hb
      have h1 := hb o (by simp)
      have h2 := hb (o + 1) (by simp)
      rw [ite_eq_left rfl] at h1
      rw [ite_eq_right (e3_ne _)] at h2
      exact ⟨h1, h2⟩
  unfold bitP bitsT
  rw [hset, Measure.infinitePi_pi _ (fun i _ => path_measEv _), ENNReal.toReal_prod,
    Fin.prod_univ_two]
  rcases e3_01 o with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), e3_ev, e3_ev]
  · rw [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_eq_left rfl, e3_ev, e3_ev,
      mul_comm]

private theorem e3_ninA (o : Fin 2) (s r : Fin 4) :
    nin (e3A o s r) o = 1 ∧ nin (e3A o s r) (o + 1) = 1 := by
  have e0 : (e3A o s r).filter (fun a => a.2.2 = o) = {(o + 1, r, o)} := by
    simp [e3A, Finset.filter_insert, Finset.filter_singleton]
  have e1 : (e3A o s r).filter (fun a => a.2.2 = o + 1) = {(o, s, o + 1)} := by
    simp [e3A, Finset.filter_insert, Finset.filter_singleton]
  exact ⟨by rw [nin, e0, Finset.card_singleton], by rw [nin, e1, Finset.card_singleton]⟩

private theorem e3_ninU (o : Fin 2) (s s' r : Fin 4) (h : s ≠ s') :
    nin (e3U o s s' r) o = 1 ∧ nin (e3U o s s' r) (o + 1) = 2 := by
  have e0 : (e3U o s s' r).filter (fun a => a.2.2 = o) = {(o + 1, r, o)} := by
    simp [e3U, Finset.filter_insert, Finset.filter_singleton]
  have e1 : (e3U o s s' r).filter (fun a => a.2.2 = o + 1)
      = {(o, s, o + 1), (o, s', o + 1)} := by
    simp [e3U, Finset.filter_insert, Finset.filter_singleton]
  refine ⟨by rw [nin, e0, Finset.card_singleton], ?_⟩
  rw [nin, e1, Finset.card_pair (fun e => h (congrArg (fun a => a.2.1) e))]

private theorem e3_okA (b : Bits (Fin 2)) (o : Fin 2) (s r : Fin 4) :
    (∀ a ∈ e3A o s r, (a.2.1.val : ℤ) < rr b a.1 (nin (e3A o s r) a.1)) ↔
      e3I s (b o (-1)) (b o 0) = true ∧ e3I r (b (o + 1) (-1)) (b (o + 1) 0) = true := by
  rw [e3_allA]
  dsimp only
  rw [(e3_ninA o s r).1, (e3_ninA o s r).2, e3_rr1, e3_rr1]

private theorem e3_okU (b : Bits (Fin 2)) (o : Fin 2) (s s' r : Fin 4) (h : s ≠ s') :
    (∀ a ∈ e3U o s s' r, (a.2.1.val : ℤ) < rr b a.1 (nin (e3U o s s' r) a.1)) ↔
      e3I s (b o (-1)) (b o 0) = true ∧ e3I s' (b o (-1)) (b o 0) = true
        ∧ e3J r (b (o + 1) (-2)) (b (o + 1) 0) = true := by
  rw [e3_allU]
  dsimp only
  rw [(e3_ninU o s s' r h).1, (e3_ninU o s s' r h).2, e3_rr1, e3_rr1, e3_rr2]

/-- The weights of the families with the slots `e3U o s s' r`. -/
private theorem e3_famSum (t : ℝ) (o : Fin 2) (s s' r : Fin 4) (h : s < s') :
    ∑ F ∈ e3fam o s s' r, cycleCo ssmSite t e3E F
      = if s.val < 2 ∧ s'.val < 2 ∧ r.val < 2 then
          (1 - tilt (1 / 2) t) * (1 - 2 * tilt (1 / 2) t) else 0 := by
  set A := e3spA o s r with hA
  set B := e3spA o s' r with hB
  set C := e3spU o s s' r with hC
  have s1 : ∀ S : Spec (Fin 2) 3, slots {S} = S.1 := fun S => by simp [slots]
  have m1 : ((o, s', o + 1) : Slot (Fin 2) 3) ∉ e3A o s r := by
    simp [e3A, h.ne']
  have m2 : ((o, s, o + 1) : Slot (Fin 2) 3) ∉ e3A o s' r := by
    simp [e3A, h.ne]
  have hAU : e3A o s r ⊆ e3U o s s' r := by
    intro a ha
    simp only [e3A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [e3U]
  have hBU : e3A o s' r ⊆ e3U o s s' r := by
    intro a ha
    simp only [e3A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [e3U]
  have nA : slots {A} ≠ e3U o s s' r := by
    rw [s1]
    intro e
    exact m1 (by change (o, s', o + 1) ∈ A.1; rw [e]; simp [e3U])
  have nB : slots {B} ≠ e3U o s s' r := by
    rw [s1]
    intro e
    exact m2 (by change (o, s, o + 1) ∈ B.1; rw [e]; simp [e3U])
  have n0 : slots (∅ : Finset (Spec (Fin 2) 3)) ≠ e3U o s s' r := by
    intro e
    have : ((o, s, o + 1) : Slot (Fin 2) 3) ∈ slots (∅ : Finset (Spec (Fin 2) 3)) := by
      rw [e]; simp [e3U]
    simp [slots] at this
  have yC : slots {C} = e3U o s s' r := s1 C
  have yAB : slots {A, B} = e3U o s s' r := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    change e3A o s r ∪ e3A o s' r = _
    ext a
    simp only [e3A, e3U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have yAC : slots {A, C} = e3U o s s' r := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_eq_right.mpr hAU
  have yBC : slots {B, C} = e3U o s s' r := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_eq_right.mpr hBU
  have yABC : slots {A, B, C} = e3U o s s' r := by
    simp only [slots, Finset.biUnion_insert, Finset.singleton_biUnion]
    change e3A o s r ∪ (e3A o s' r ∪ e3U o s s' r) = _
    rw [Finset.union_eq_right.mpr hBU, Finset.union_eq_right.mpr hAU]
  have ne_of : ∀ {S T : Spec (Fin 2) 3} (a : Slot (Fin 2) 3), a ∈ T.1 → a ∉ S.1 → S ≠ T :=
    fun a h1 h2 e => h2 (e ▸ h1)
  have dAB : A ≠ B := ne_of (o, s', o + 1) (by simp [hB, e3spA, e3A]) m1
  have dAC : A ≠ C := ne_of (o, s', o + 1) (by simp [hC, e3spU, e3U]) m1
  have dBC : B ≠ C := ne_of (o, s, o + 1) (by simp [hC, e3spU, e3U]) m2
  have hsum : ∑ F ∈ e3fam o s s' r, cycleCo ssmSite t e3E F
      = cycleCo ssmSite t e3E {C} + cycleCo ssmSite t e3E {A, B}
        + cycleCo ssmSite t e3E {A, C} + cycleCo ssmSite t e3E {B, C}
        + cycleCo ssmSite t e3E {A, B, C} := by
    unfold e3fam
    rw [ite_eq_left h, Finset.sum_filter, ← hA, ← hB, ← hC,
      Finset.sum_powerset_insert (s := {B, C}) (a := A)
        (by rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨dAB, dAC⟩)]
    have one : ∀ f : Finset (Spec (Fin 2) 3) → ℝ,
        ∑ u ∈ ({C} : Finset (Spec (Fin 2) 3)).powerset, f u = f ∅ + f {C} := by
      intro f
      rw [← insert_empty_eq C, Finset.sum_powerset_insert (Finset.notMem_empty C),
        Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Finset.sum_powerset_insert (s := {C}) (a := B) (Finset.notMem_singleton.mpr dBC),
      one, insert_empty_eq]
    rw [ite_eq_right n0, ite_eq_left yC, ite_eq_right nB, ite_eq_left yBC,
      ite_eq_right nA, ite_eq_left yAC,
      ite_eq_left yAB,
      ite_eq_left yABC]
    ring
  have hco : ∀ F : Finset (Spec (Fin 2) 3), slots F = e3U o s s' r →
      cycleCo ssmSite t e3E F = (-1 : ℝ) ^ F.card * bitP ssmSite F t := by
    intro F hF
    have hc : Consistent F ∧ usedEdges F ⊆ e3E := by
      refine ⟨fun a ha b hb h1 h2 => ?_, ?_⟩
      · rw [hF] at ha hb
        exact congrArg (fun a => a.2.2) ((e3_isSpecU o s s' r).slot_inj a ha b hb h1 h2)
      · intro e he
        rw [usedEdges, Finset.mem_image] at he
        obtain ⟨a, ha, rfl⟩ := he
        rw [hF] at ha
        exact (e3_mem_E _ _).mpr (e3_edgeU o s s' r a ha)
    rw [cycleCo, edgeWt, ite_eq_left hc]
  -- the conditions on the bits
  set Ok : Bits (Fin 2) → Spec (Fin 2) 3 → Prop := fun b S =>
    ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1) with hOk
  have oA : ∀ b, Ok b A ↔ e3I s (b o (-1)) (b o 0) = true
      ∧ e3I r (b (o + 1) (-1)) (b (o + 1) 0) = true := by
    intro b
    simp only [hOk]
    change (∀ a ∈ e3A o s r, (a.2.1.val : ℤ) < rr b a.1 (nin (e3A o s r) a.1)) ↔ _
    exact e3_okA b o s r
  have oB : ∀ b, Ok b B ↔ e3I s' (b o (-1)) (b o 0) = true
      ∧ e3I r (b (o + 1) (-1)) (b (o + 1) 0) = true := by
    intro b
    simp only [hOk]
    change (∀ a ∈ e3A o s' r, (a.2.1.val : ℤ) < rr b a.1 (nin (e3A o s' r) a.1)) ↔ _
    exact e3_okA b o s' r
  have oC : ∀ b, Ok b C ↔ e3I s (b o (-1)) (b o 0) = true ∧ e3I s' (b o (-1)) (b o 0) = true
      ∧ e3J r (b (o + 1) (-2)) (b (o + 1) 0) = true := by
    intro b
    simp only [hOk]
    change (∀ a ∈ e3U o s s' r, (a.2.1.val : ℤ) < rr b a.1 (nin (e3U o s s' r) a.1)) ↔ _
    exact e3_okU b o s s' r h.ne
  have hbit : ∀ (F : Finset (Spec (Fin 2) 3)) (f g : Bool → Bool → Bool → Bool),
      (∀ b : Bits (Fin 2), (∀ S ∈ F, Ok b S) ↔
        f (b o (-2)) (b o (-1)) (b o 0) = true ∧
          g (b (o + 1) (-2)) (b (o + 1) (-1)) (b (o + 1) 0) = true) →
      bitP ssmSite F t = e3site t f * e3site t g :=
    fun F f g hf => e3_bitP t F o f g hf
  have vC := hbit {C} (fun _ y d => e3I s y d && e3I s' y d) (fun a _ d => e3J r a d)
    (fun b => by
      simp only [Finset.mem_singleton, forall_eq, oC, Bool.and_eq_true, and_assoc])
  have vAB := hbit {A, B} (fun _ y d => e3I s y d && e3I s' y d) (fun _ y d => e3I r y d)
    (fun b => by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, oA, oB,
        Bool.and_eq_true]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ⟨⟨h1, h3⟩, h2⟩,
        fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h2⟩⟩)
  have vAC := hbit {A, C} (fun _ y d => e3I s y d && e3I s' y d)
    (fun a y d => e3I r y d && e3J r a d)
    (fun b => by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, oA, oC,
        Bool.and_eq_true]
      exact ⟨fun ⟨⟨_, h2⟩, h1, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
        fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h1, h3, h4⟩⟩)
  have vBC := hbit {B, C} (fun _ y d => e3I s y d && e3I s' y d)
    (fun a y d => e3I r y d && e3J r a d)
    (fun b => by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, oB, oC,
        Bool.and_eq_true]
      exact ⟨fun ⟨⟨_, h2⟩, h1, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
        fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h3, h2⟩, h1, h3, h4⟩⟩)
  have vABC := hbit {A, B, C} (fun _ y d => e3I s y d && e3I s' y d)
    (fun a y d => e3I r y d && e3J r a d)
    (fun b => by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, oA, oB, oC,
        Bool.and_eq_true]
      exact ⟨fun ⟨⟨_, h2⟩, _, h1, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
        fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩, h1, h3, h4⟩⟩)
  have card2 : ∀ {S T : Spec (Fin 2) 3}, S ≠ T → ({S, T} : Finset _).card = 2 :=
    fun h => Finset.card_pair h
  have card3 : ({A, B, C} : Finset (Spec (Fin 2) 3)).card = 3 :=
    Finset.card_eq_three.mpr ⟨A, B, C, dAB, dAC, dBC, rfl⟩
  rw [hsum, hco _ yC, hco _ yAB, hco _ yAC, hco _ yBC, hco _ yABC, vC, vAB, vAC, vBC, vABC,
    Finset.card_singleton, card2 dAB, card2 dAC, card2 dBC, card3]
  by_cases hs : s.val < 2 <;> by_cases hs' : s'.val < 2 <;> by_cases hr : r.val < 2 <;>
    simp [e3site, e3_Ift, e3_Itf, e3_Jtt, e3_Jff, hs, hs', hr]
  all_goals ring

private theorem e3_count :
    (Finset.univ.filter fun k : Fin 2 × Fin 4 × Fin 4 × Fin 4 =>
      k.2.1 < k.2.2.1 ∧ k.2.1.val < 2 ∧ k.2.2.1.val < 2 ∧ k.2.2.2.val < 2).card = 4 := by
  decide

/-- The sum of the weights of the families with three slots. -/
private theorem e3_three (t : ℝ) :
    ∑ F ∈ (Finset.univ : Finset (Spec (Fin 2) 3)).powerset.filter (fun F => (slots F).card = 3),
      cycleCo ssmSite t e3E F = 4 * ((1 - tilt (1 / 2) t) * (1 - 2 * tilt (1 / 2) t)) := by
  rw [e3_fams]
  have h : ∀ k : Fin 2 × Fin 4 × Fin 4 × Fin 4,
      ∑ F ∈ e3fam k.1 k.2.1 k.2.2.1 k.2.2.2, cycleCo ssmSite t e3E F
        = if k.2.1 < k.2.2.1 ∧ k.2.1.val < 2 ∧ k.2.2.1.val < 2 ∧ k.2.2.2.val < 2 then
            (1 - tilt (1 / 2) t) * (1 - 2 * tilt (1 / 2) t) else 0 := by
    intro k
    by_cases hk : k.2.1 < k.2.2.1
    · rw [e3_famSum t _ _ _ _ hk]
      simp only [hk, true_and]
    · rw [e3fam, ite_eq_right hk, Finset.sum_empty, ite_eq_right (fun h => hk h.1)]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, e3_count, nsmul_eq_mul]
  push_cast
  ring

/-- The edge, degree three: `kappaS 3` of the two opposite edges between two sites is `-1`. -/
theorem EdgeThreeSSM_holds : EdgeThreeSSM := by
  show kappaS 3 e3E = -1
  unfold kappaS
  rw [Finset.sum_eq_single e3E]
  rotate_left
  · intro E' hE' hne
    have h : (fun t => coef (fun y => Real.log (Phic ssmSite 3 (ind E' y) t)) 3)
        = fun _ => (0 : ℝ) :=
      funext fun t => e3_proper E' (Finset.mem_powerset.mp hE') hne t
    rw [h, deriv_const, mul_zero]
  · intro h
    exact absurd (Finset.mem_powerset_self _) h
  rw [Nat.sub_self, pow_zero, one_mul]
  have h : (fun t => coef (fun y => Real.log (Phic ssmSite 3 (ind e3E y) t)) 3)
      = fun t => 4 * ((1 - tilt (1 / 2) t) * (1 - 2 * tilt (1 / 2) t)) := funext fun t => by
    rw [e3_coef ssmSite e3E t (e3_low t), e3_three t]
  have hq := cycle_tilt_hasDerivAt (1 / 2)
  have hd := ((hq.const_sub 1).mul ((hq.const_mul 2).const_sub 1)).const_mul 4
  rw [h]
  refine hd.deriv.trans ?_
  rw [tilt_zero]
  norm_num

end ArwHighDim
