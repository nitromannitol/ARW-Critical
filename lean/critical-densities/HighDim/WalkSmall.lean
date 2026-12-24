import HighDim.Pieces
import HighDim.Shared
import ArwStacks.GreenOrder

/-!
For large `d` the walk at any retention is small (l.283-287). The sum over the events through a
site follows from the counting bound, one number of slots at a time. The bound on the conditional
probabilities is the induction on the number of avoided events.
-/

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-- The induction of l.285-287: if the events through every site have small total probability, then
conditioning on avoiding any family at most doubles the probability of a bounded family. -/
private theorem ws_induction (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ)
    (hind : ∀ F G : Finset (Spec V ℓ), (∀ S ∈ G, Disjoint (fverts F) (sverts S.1)) →
      (mu β x t (inter F ∩ avoid G)).toReal
        = (mu β x t (inter F)).toReal * (mu β x t (avoid G)).toReal)
    (B : ℕ) (hB : 1 ≤ B)
    (hsum : ∀ v : V, ∑ S ∈ Finset.univ.filter (fun S : Spec V ℓ => v ∈ sverts S.1),
      probI β x t {S} ≤ 1 / (8 * (ℓ + 1) * (B + 1))) (G : Finset (Spec V ℓ)) :
    0 < (mu β x t).real (avoid G) ∧
      ∀ F : Finset (Spec V ℓ), F.card ≤ B → condP β x t G F ≤ 2 * probI β x t F := by
  have := isProbability_mu β x t
  have hnn : ∀ F : Finset (Spec V ℓ), 0 ≤ probI β x t F := fun F => ENNReal.toReal_nonneg
  have hsingle : ∀ S : Spec V ℓ, probI β x t {S} ≤ 1 / 8 := by
    intro S
    obtain ⟨a, ha⟩ := S.2.nonempty
    have hv : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    refine le_trans ?_ ((hsum a.1).trans ?_)
    · exact Finset.single_le_sum (f := fun S : Spec V ℓ => probI β x t {S}) (fun S _ => hnn _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ S, hv⟩)
    · refine one_div_le_one_div_of_le (by norm_num) ?_
      have h1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
      have h2 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) B]
      nlinarith [mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)]
  have hinter : ∀ S : Spec V ℓ, inter ({S} : Finset (Spec V ℓ)) = Elem S := fun S => by
    simp [inter]
  have hbound : ∀ (H : Finset (Spec V ℓ)) (F : Finset (Spec V ℓ)), 0 < (mu β x t).real (avoid H) →
      condP β x t H F ≤ 2 * probI β x t F →
      (mu β x t).real (inter F ∩ avoid H) ≤ 2 * probI β x t F * (mu β x t).real (avoid H) :=
    fun H F hpos h => (div_le_iff₀ hpos).1 h
  induction G using Finset.strongInduction with
  | H G ih =>
    have hpos : 0 < (mu β x t).real (avoid G) := by
      rcases G.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
      · simp [avoid]
      obtain ⟨hpos', hc⟩ := ih _ (Finset.erase_ssubset hS)
      have h1 := hbound _ {S} hpos' (hc {S} (by simpa using hB))
      have hcover : (avoid (G.erase S) : Set (Env fun _ : V => Letter V))
          ⊆ (inter {S} ∩ avoid (G.erase S)) ∪ avoid G := by
        intro ω hω
        by_cases h : ω ∈ Elem S
        · exact Or.inl ⟨by rwa [hinter], hω⟩
        refine Or.inr (Set.mem_iInter₂.2 fun T hT => ?_)
        by_cases hTS : T = S
        · subst hTS
          exact h
        · exact Set.mem_iInter₂.1 hω T (Finset.mem_erase.2 ⟨hTS, hT⟩)
      have h2 := (measureReal_mono (μ := mu β x t) hcover).trans (measureReal_union_le _ _)
      have h3 := mul_le_mul_of_nonneg_right (hsingle S) hpos'.le
      linarith
    refine ⟨hpos, fun F hF => ?_⟩
    set G1 := G.filter fun S => ¬ Disjoint (fverts F) (sverts S.1) with hG1
    set G2 := G.filter fun S => Disjoint (fverts F) (sverts S.1) with hG2
    have hFG2 := hind F G2 fun S hS => (Finset.mem_filter.1 hS).2
    rcases G1.eq_empty_or_nonempty with h0 | ⟨S0, hS0⟩
    · have hall : G2 = G := by
        refine Finset.filter_true_of_mem fun S hS => ?_
        by_contra h
        have : S ∈ G1 := Finset.mem_filter.2 ⟨hS, h⟩
        rw [h0] at this
        exact Finset.notMem_empty _ this
      rw [hall] at hFG2
      unfold condP
      rw [hFG2, mul_div_cancel_right₀ _ (show (mu β x t (avoid G)).toReal ≠ 0 from ne_of_gt hpos)]
      change probI β x t F ≤ 2 * probI β x t F
      linarith [hnn F]
    have hss : G2 ⊂ G := by
      obtain ⟨hS0G, hS0d⟩ := Finset.mem_filter.1 hS0
      exact Finset.filter_ssubset.2 ⟨S0, hS0G, hS0d⟩
    obtain ⟨hpos2, hc2⟩ := ih _ hss
    have hcover : (avoid G2 : Set (Env fun _ : V => Letter V))
        ⊆ avoid G ∪ ⋃ S ∈ G1, (inter {S} ∩ avoid G2) := by
      intro ω hω
      by_cases h : ∃ S ∈ G1, ω ∈ Elem S
      · obtain ⟨S, hS, hωS⟩ := h
        exact Or.inr (Set.mem_iUnion₂.2 ⟨S, hS, by rwa [hinter], hω⟩)
      refine Or.inl (Set.mem_iInter₂.2 fun T hT => ?_)
      by_cases hd : Disjoint (fverts F) (sverts T.1)
      · exact Set.mem_iInter₂.1 hω T (Finset.mem_filter.2 ⟨hT, hd⟩)
      · exact fun hωT => h ⟨T, Finset.mem_filter.2 ⟨hT, hd⟩, hωT⟩
    have hP : (mu β x t).real (avoid G2) ≤ (mu β x t).real (avoid G)
        + (∑ S ∈ G1, probI β x t {S}) * (2 * (mu β x t).real (avoid G2)) := by
      refine ((measureReal_mono (μ := mu β x t) hcover).trans (measureReal_union_le _ _)).trans ?_
      refine add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      refine (hbound G2 {S} hpos2 (hc2 {S} (by simpa using hB))).trans (le_of_eq ?_)
      ring
    have hfv : (fverts F).card ≤ 2 * (B * ℓ) := by
      have h1 : (slots F).card ≤ B * ℓ := by
        calc (slots F).card ≤ ∑ S ∈ F, S.1.card := Finset.card_biUnion_le
          _ ≤ ∑ _S ∈ F, ℓ := Finset.sum_le_sum fun S _ => S.2.card_le
          _ = F.card * ℓ := by simp
          _ ≤ B * ℓ := Nat.mul_le_mul_right _ hF
      have h2 : (fverts F).card ≤ (slots F).card + (slots F).card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      omega
    have hS1 : ∑ S ∈ G1, probI β x t {S} ≤ 1 / 4 := by
      have h1 : ∀ S ∈ G1, probI β x t {S}
          ≤ ∑ v ∈ fverts F, if v ∈ sverts S.1 then probI β x t {S} else 0 := by
        intro S hS
        obtain ⟨v, hv, hvS⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hS).2
        refine le_trans (le_of_eq (ite_eq_left hvS).symm) (Finset.single_le_sum
          (f := fun v => if v ∈ sverts S.1 then probI β x t {S} else 0) (fun w _ => ?_) hv)
        split_ifs
        exacts [hnn _, le_rfl]
      have h2 : ∀ v ∈ fverts F, (∑ S ∈ G1, if v ∈ sverts S.1 then probI β x t {S} else 0)
          ≤ 1 / (8 * (ℓ + 1) * (B + 1)) := by
        intro v _
        rw [← Finset.sum_filter]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => hnn _) (hsum v)
        intro S hS
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
      have h3 : ((fverts F).card : ℝ) ≤ 2 * ((B : ℝ) * ℓ) := by exact_mod_cast hfv
      have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      nlinarith
    have hhalf : (mu β x t).real (avoid G2) ≤ 2 * (mu β x t).real (avoid G) := by
      have := mul_le_mul_of_nonneg_right hS1
        (show (0 : ℝ) ≤ 2 * (mu β x t).real (avoid G2) by linarith)
      linarith
    have hnum : (mu β x t).real (inter F ∩ avoid G)
        ≤ probI β x t F * (mu β x t).real (avoid G2) := by
      refine (measureReal_mono (μ := mu β x t) ?_).trans (le_of_eq hFG2)
      exact Set.inter_subset_inter_right _
        (Set.biInter_subset_biInter_left (Finset.filter_subset _ _))
    change (mu β x t).real (inter F ∩ avoid G) / (mu β x t).real (avoid G) ≤ 2 * probI β x t F
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hhalf (hnn F)
    linarith

end

/-- **A7** (l.283-287). -/
theorem WalkSmall_holds : WalkSmall := by
  intro hFac hCount ℓ B
  obtain ⟨C, hC⟩ := hCount ℓ 1
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  set B' := max B 1 with hB'
  refine ⟨max 1 ⌈(ℓ : ℝ) * C' * (8 * (ℓ + 1) * (B' + 1))⌉₊, fun d hd β _ V p t hp0 hp1 => ?_⟩
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hdR : (ℓ : ℝ) * C' * (8 * (ℓ + 1) * (B' + 1)) ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd)
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hw0 : ∀ i j : V, 0 ≤ walkM d V i j := by
    intro i j
    change 0 ≤ if Adj (i : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0
    split_ifs
    exacts [(div_pos one_pos hd0).le, le_rfl]
  have hsub : Sub (p • walkM d V) := by
    refine ⟨fun i j => mul_nonneg hp0 (hw0 i j), fun i => ?_⟩
    have h1 : ∑ j, walkM d V i j ≤ 1 := GreenBound.walk_row_sum_le hd1 V i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_mul hp1 h1 (Finset.sum_nonneg fun j _ => hw0 i j) zero_le_one).trans
      (one_mul _).le
  obtain ⟨hform, hind⟩ := hFac β V (p • walkM d V) hsub t ℓ
  have hsingle : ∀ S : Spec V ℓ, probI β (p • walkM d V) t {S}
      ≤ ∏ a ∈ S.1, walkM d V a.1 a.2.2 := by
    intro S
    have := isProbability_bitsT (V := V) β t
    have hs : slots ({S} : Finset (Spec V ℓ)) = S.1 := by simp [slots]
    rw [hform {S}, hs]
    have hb1 : bitP β ({S} : Finset (Spec V ℓ)) t ≤ 1 := measureReal_le_one
    have hb0 : 0 ≤ bitP β ({S} : Finset (Spec V ℓ)) t := ENNReal.toReal_nonneg
    have hx : ∏ a ∈ S.1, (p • walkM d V) a.1 a.2.2 ≤ ∏ a ∈ S.1, walkM d V a.1 a.2.2 :=
      Finset.prod_le_prod₀ (fun a _ => mul_nonneg hp0 (hw0 _ _))
        fun a _ => mul_le_of_le_one_left (hw0 _ _) hp1
    have hw : 0 ≤ ∏ a ∈ S.1, walkM d V a.1 a.2.2 := Finset.prod_nonneg fun a _ => hw0 _ _
    refine (mul_le_of_le_one_right ?_ hb1).trans ?_
    · split_ifs
      exacts [Finset.prod_nonneg fun a _ => mul_nonneg hp0 (hw0 _ _), le_rfl]
    · split_ifs
      exacts [hx, hw]
  have hsum : ∀ v : V, ∑ S ∈ Finset.univ.filter (fun S : Spec V ℓ => v ∈ sverts S.1),
      probI β (p • walkM d V) t {S} ≤ 1 / (8 * (ℓ + 1) * (B' + 1)) := by
    intro v
    set P := Finset.univ.filter (fun S : Spec V ℓ => v ∈ sverts S.1) with hP
    have hmaps : ∀ S ∈ P, S.1.card ∈ Finset.Icc 1 ℓ := fun S _ =>
      Finset.mem_Icc.2 ⟨Finset.card_pos.2 S.2.nonempty, S.2.card_le⟩
    have hfib : ∀ n ∈ Finset.Icc 1 ℓ,
        ∑ S ∈ P.filter (fun S => S.1.card = n), probI β (p • walkM d V) t {S}
          ≤ C' / (2 * (d : ℝ)) := by
      intro n hn
      set Q := P.filter (fun S => S.1.card = n) with hQ
      have hinj : Set.InjOn (fun S : Spec V ℓ => [({S} : Finset (Spec V ℓ))]) Q := by
        intro a _ b _ h
        simpa using h
      have hs : ∀ S : Spec V ℓ, slots ({S} : Finset (Spec V ℓ)) = S.1 := fun S => by
        simp [slots]
      have hT := hC d hd1 V v n (Q.image fun S => [({S} : Finset (Spec V ℓ))]) (by
        intro τ hτ
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hτ
        obtain ⟨hSP, hSn⟩ := Finset.mem_filter.1 hS
        have hu : tunion [({S} : Finset (Spec V ℓ))] = {S} := by simp [tunion]
        refine ⟨⟨by simp, by simp, ?_⟩, ?_, ?_⟩
        · unfold TConn Conn
          rw [hu, Finset.image_singleton]
          intro T hT hne
          rw [Finset.ssubset_singleton_iff.1 hT] at hne
          exact absurd hne Finset.not_nonempty_empty
        · rw [hu]
          unfold fverts
          rw [hs]
          exact (Finset.mem_filter.1 hSP).2
        · simp [tslots, hs, hSn])
      rw [Finset.sum_image hinj] at hT
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hs] at hT
      refine (Finset.sum_le_sum fun S _ => hsingle S).trans (hT.trans ?_)
      have hn1 : 1 ≤ (n + 1) / 2 := by
        have := (Finset.mem_Icc.1 hn).1
        omega
      have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith
      refine (div_le_div_of_nonneg_right (le_max_left C 0) (pow_nonneg hd0.le _)).trans ?_
      refine div_le_div_of_nonneg_left hC0 hd0 ?_
      simpa using pow_le_pow_right₀ h2d hn1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc',
      div_le_div_iff₀ hd0 (by positivity), one_mul]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  refine ⟨fun G F hF => ?_, fun v => (hsum v).trans ?_⟩
  · have h := ws_induction β (p • walkM d V) t hind B' (le_max_right _ _) hsum G
    exact ⟨h.1, h.2 F (hF.trans (le_max_left _ _))⟩
  · have hBB : (B : ℝ) ≤ (B' : ℝ) := by exact_mod_cast le_max_left B 1
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    linarith

end ArwHighDim
