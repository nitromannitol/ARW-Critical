/-
Finitely many patterns carry all coefficients. A term of a history of directions has few sites,
all near the root; such a set is the image of one of finitely many patterns.
-/
import HighDimSeeded.Lower.Proofs.Shared.PhiReach
import HighDimSeeded.Lower.Proofs.Shell

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-- A set with a coefficient which is not `0` is small and near some point. -/
private lemma cT_near (hist : HistStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (q : ℕ) (A : Finset (Torus d n))
    (h : cT lam r p q A ≠ 0) : A.card ≤ q ∧ ∃ v, ∀ a ∈ A, tdist a v ≤ q * (2 * q + 1) := by
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hk : k ≤ q := (Finset.mem_range.1 hk).le
  rw [Base.aC_eq hist hd hlam hr hp] at hk'
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hk')
  have hrd : Base.rd (· = A) (phiW lam tstep (2 * q) v k σ) ≠ 0 := fun h0 =>
    hσ (by rw [h0]; simp [ev])
  obtain ⟨t, ht, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrd
  dsimp only at h0
  split_ifs at h0 with hc
  case neg => exact absurd rfl h0
  obtain ⟨-, rfl⟩ := hc
  obtain ⟨h1, h2⟩ := Base.phiW_card lam tstep _ v k σ t ht
  refine ⟨(Finset.card_le_card h1).trans (h2.trans hk), v, fun a ha => ?_⟩
  obtain ⟨l, hl, e⟩ := Base.phiW_reach lam tstep _ v k σ t ht a (by simp [ha])
  exact (tdist_word a l v e).trans (hl.trans (Nat.mul_le_mul_right _ hk))

/-! ## Finitely many patterns -/

/-- All patterns with at most `M` axes and entries of absolute value at most `R`. -/
private noncomputable def pats (M R : ℕ) : List Pattern :=
  (List.range (M + 1)).flatMap fun m =>
    ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(R : ℤ)) R).powerset).toList.filterMap
      fun s => if h : 2 ≤ s.card ∧ ∀ k, ∃ v ∈ s, v k ≠ 0 then some ⟨m, s, h.1, h.2⟩ else none

private lemma mem_pats {M R : ℕ} (P : Pattern) (hm : P.m ≤ M)
    (hR : ∀ w ∈ P.pts, ∀ k, (w k).natAbs ≤ R) : P ∈ pats M R := by
  refine List.mem_flatMap.2 ⟨P.m, List.mem_range.2 (Nat.lt_succ_of_le hm),
    List.mem_filterMap.2 ⟨P.pts, Finset.mem_toList.2 (Finset.mem_powerset.2 fun w hw => ?_), ?_⟩⟩
  · refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
    have := hR w hw k
    omega
  · rw [dite_eq_left ⟨P.two, P.full⟩]

private lemma near_img (q R : ℕ) (v : Torus d n) (A : Finset (Torus d n)) (h2 : 2 ≤ A.card)
    (hq : A.card ≤ q) (hR : ∀ a ∈ A, tdist a v ≤ R) :
    ∃ P ∈ pats (q * R) R, ∃ e : Place P d n, P.img e = A := by
  set δ : Torus d n → Fin d → ℤ := fun a i => (a i - v i).valMinAbs with hδ
  have hsum : ∀ a ∈ A, ∑ i, (δ a i).natAbs ≤ R := hR
  set I : Finset (Fin d) := Finset.univ.filter fun i => ∃ a ∈ A, δ a i ≠ 0 with hI
  have hIcard : I.card ≤ q * R := by
    have hsub : I ⊆ A.biUnion fun a => Finset.univ.filter fun i => δ a i ≠ 0 := fun i hi => by
      obtain ⟨a, ha, h⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    have hone : ∀ a ∈ A, (Finset.univ.filter fun i => δ a i ≠ 0).card ≤ R := fun a ha => by
      rw [Finset.card_filter]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hsum a ha)
      split_ifs with h
      · exact Int.natAbs_pos.2 h
      · exact Nat.zero_le _
    exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_card_nsmul A _ R hone).trans (Nat.mul_le_mul_right _ hq)
  set emb : Fin I.card ↪ Fin d := (I.orderEmbOfFin rfl).toEmbedding with hemb
  have hrange : ∀ i, i ∈ I ↔ ∃ k, emb k = i := fun i => by
    change i ∈ (I : Set (Fin d)) ↔ i ∈ Set.range (I.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
  set f : Torus d n → Fin I.card → ℤ := fun a k => δ a (emb k) with hf
  set g : (Fin I.card → ℤ) → Torus d n := fun w i =>
    v i + ∑ k, if emb k = i then ((w k : ℤ) : ZMod (2 * n + 2)) else 0 with hg
  have hgf : ∀ a ∈ A, g (f a) = a := by
    intro a ha
    funext i
    have hs : (∑ k, if emb k = i then ((f a k : ℤ) : ZMod (2 * n + 2)) else 0)
        = ((δ a i : ℤ) : ZMod (2 * n + 2)) := by
      by_cases hi : i ∈ I
      · obtain ⟨k₀, rfl⟩ := (hrange i).1 hi
        rw [Finset.sum_eq_single k₀ (fun k _ hk => ite_eq_right (emb.injective.ne hk))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · have h0 : δ a i = 0 := by
          by_contra h
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, h⟩)
        rw [h0, Int.cast_zero]
        exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => hi ((hrange i).2 ⟨k, e⟩)
    simp only [hg]
    rw [hs, hδ]
    dsimp only
    rw [ZMod.coe_valMinAbs, add_sub_cancel]
  have htwo : 2 ≤ (A.image f).card := by
    rwa [Finset.card_image_of_injOn fun a ha b hb e => by
      rw [← hgf a ha, ← hgf b hb, e]]
  have hfull : ∀ k, ∃ w ∈ A.image f, w k ≠ 0 := fun k => by
    obtain ⟨a, ha, h⟩ := (Finset.mem_filter.1 ((hrange (emb k)).2 ⟨k, rfl⟩)).2
    exact ⟨f a, Finset.mem_image_of_mem _ ha, h⟩
  refine ⟨⟨I.card, A.image f, htwo, hfull⟩, mem_pats _ hIcard fun w hw k => ?_,
    (emb, fun _ => true, v), ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    exact (Finset.single_le_sum (f := fun i => (δ a i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (emb k))).trans (hsum a ha)
  · change (A.image f).image g = A
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) hgf).trans Finset.image_id

theorem PatFinStmt_of (hist : HistStmt) : PatFinStmt := by
  intro lam hlam q _
  refine ⟨pats (q * (q * (2 * q + 1))) (q * (2 * q + 1)), 1, fun d hd => ⟨0, fun n _ => ?_⟩⟩
  intro r p hr hp A h2 h
  obtain ⟨hq, v, hv⟩ := cT_near hist hd hlam hr hp q A h
  exact near_img q _ v A h2 hq hv

#print axioms PatFinStmt_of

end ArwHighDim.Seeded.Lower
