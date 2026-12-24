/-
`StepRowPiece` (lines 213 and 215 of the text): one release step with fixed landing sites. The
gains of rules (2) and (3) vanish if no site of the term is visited and are bounded otherwise, and
there are boundedly many of them in one step.
-/
import LongRange.Release.StepRowOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] {P : V → V → ℝ}

/-- One gain of rules (2) and (3). -/
private lemma gain_bound (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) (hRd : TreeReadsPiece)
    (hN : TreeNoHitPiece) (hc : CubeCoefPiece) {s p r : ℝ} (hs : s ≠ 0)
    (hs01 : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ x y, 0 ≤ P x y) (hR : ∀ x, ∑ y, P x y = 1)
    (hT : ∀ x y z, P (x + z) (y + z) = P x y) {q D : ℕ} {τ : Term V} (hq : τ.1.card < q)
    {E F : Finset V} {j : V} (hE : E ⊆ τ.1) (hj : j ∈ E) (hFE : F ⊆ E.erase j) (τ' : Term V) :
    |gain P s p r D E j F τ'| ≤ 2 * 3 ^ (q + 2 ^ D) * treeW P D τ τ' j := by
  have hjF : j ∉ F := fun h => Finset.notMem_erase j E (hFE h)
  have hFτ : F ⊆ τ.1 := hFE.trans ((Finset.erase_subset _ _).trans hE)
  have hone : bitsProd r (∅ : Finset V) = fun _ => (1 : ℝ) := by
    funext x
    simp [bitsProd]
  set flags : (V → Bool) → ℝ := fun x => ∏ i ∈ F, if x i then (1 : ℝ) else 0 with hflags
  have hfl : ∀ x, |flags x| ≤ 1 := fun x => by
    simp only [hflags]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => by split_ifs <;> simp
  have hphi : phiGain P s p r D E j F = fun x => ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
      (treeVal s p r D (E.erase j) (posY D j Y) j x (endProd r F ∅) - flags x) := by
    funext x
    have h := phi_rep hQ hF s p r D (E.erase j) F ∅ j hs hFE (Finset.notMem_erase j E)
      (Finset.disjoint_empty_right _) hT hR x
    rw [hone] at h
    unfold phiGain
    rw [h]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_total hR, one_mul,
      hflags]
  unfold gain
  rw [hphi, put_linear, treeW, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
  rw [abs_mul, abs_of_nonneg (weight_nonneg h0 D Y), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 D Y)
  set X := posY D j Y with hX
  by_cases hvis : ∃ y ∈ sites τ, Visits D X y
  · have hread := hRd V s p r D (E.erase j) F ∅ X j hs01 hp hr
    set T := F ∪ (Finset.Ico 1 (2 ^ D)).image X with hTdef
    have h := put_cube_bound hc hr (E.erase j) T (sites τ ∪ (Finset.range (2 ^ D)).image X) j
      (fun x => treeVal s p r D (E.erase j) X j x (endProd r F ∅) - flags x) 2 τ'
      (fun x x' h => by
        have h1 := hread.2 x x' fun i hi => h i (by
          rcases hi with hi | ⟨hi, -⟩ | ⟨k, hk, rfl⟩
          · simp [hTdef, hi]
          · simp at hi
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
        have h2 : flags x = flags x' := Finset.prod_congr rfl fun i hi => by
          rw [h i (by simp [hTdef, hi])]
        simp only [h1, h2])
      (fun x => (abs_sub _ _).trans (by linarith [hread.1 x, hfl x]))
      (by
        intro a ha
        simp only [hTdef, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at ha
        rcases ha with ha | ⟨k, hk, rfl⟩
        · exact Finset.mem_union_left _ (by simp [sites, hFτ ha])
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk.2)))
      (by
        rw [Finset.insert_erase hj]
        intro a ha
        exact Finset.mem_union_left _ (by simp [sites, hE ha]))
    have hcard : T.card ≤ q + 2 ^ D := by
      have h1 : ((Finset.Ico 1 (2 ^ D)).image X).card ≤ 2 ^ D :=
        Finset.card_image_le.trans (by simp)
      have h2 := Finset.card_le_card hFτ
      have h3 := Finset.card_union_le F ((Finset.Ico 1 (2 ^ D)).image X)
      rw [← hTdef] at h3
      omega
    refine h.trans ?_
    simp only [hvis, true_and]
    have h3 : (3 : ℝ) ^ T.card ≤ 3 ^ (q + 2 ^ D) := pow_le_pow_right₀ (by norm_num) hcard
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by split_ifs <;> norm_num)
  · have hno : ∀ y ∈ F ∪ (∅ : Finset V), ¬Visits D X y := fun y hy h => by
      rw [Finset.union_empty] at hy
      exact hvis ⟨y, by simp [sites, hFτ hy], h⟩
    have hzero : (fun x => treeVal s p r D (E.erase j) X j x (endProd r F ∅) - flags x) =
        fun _ => 0 := by
      funext x
      rw [hN V s p r D (E.erase j) F ∅ X j hjF hno x]
      simp [hflags]
    have hput : put r (E.erase j) j (fun _ => (0 : ℝ)) τ' = 0 := by
      simp [put, cf]
    rw [hzero, hput, abs_zero]
    exact mul_nonneg (by positivity) (by split_ifs <;> norm_num)

omit [AddCommGroup V] in
/-- An average over deletion orders is at most the number of deletions times one gain. -/
private lemma gamma_bound (s p r : ℝ) (D : ℕ) (E F : Finset V) (hFE : F ⊆ E) (τ' : Term V)
    (M : ℝ)
    (hg : ∀ E' ⊆ E, F ⊆ E' → ∀ j ∈ E' \ F, |gain P s p r D E' j F τ'| ≤ M) :
    |gamma P s p r D E F τ'| ≤ (E \ F).card * M := by
  have key : ∀ (n : ℕ) (E' : Finset V), E' ⊆ E → F ⊆ E' → (E' \ F).card = n →
      |gammaN P s p r D n E' F τ'| ≤ n * M := by
    intro n
    induction n with
    | zero => intro E' _ _ _; simp [gammaN]
    | succ n ih =>
      intro E' hE hF hn
      have hsum : |∑ j ∈ E' \ F, (gain P s p r D E' j F τ' +
          gammaN P s p r D n (E'.erase j) F τ')| ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * M) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ (((n : ℝ) + 1) * M) fun j hj => ?_).trans ?_)
        · have h1 := hg E' hE hF j hj
          have h2 := ih (E'.erase j) ((Finset.erase_subset _ _).trans hE)
            (fun a ha => Finset.mem_erase.2
              ⟨fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ ha), hF ha⟩)
            (by rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hj, hn]; rfl)
          exact (abs_add_le _ _).trans (by linarith)
        · rw [hn, nsmul_eq_mul]
          push_cast
          exact le_rfl
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [gammaN, hn, abs_mul, Nat.cast_succ, abs_of_pos (inv_pos.2 hpos)]
      exact (mul_le_mul_of_nonneg_left hsum (inv_pos.2 hpos).le).trans_eq
        (inv_mul_cancel_left₀ hpos.ne' _)
  exact key _ E subset_rfl hFE rfl

theorem StepRowPiece_holds : StepRowPiece := by
  intro hQ hF hRd hN hc hm lam hlam q D
  set K1 : ℝ := 3 ^ (q + 1 + q * 2 ^ D + 2 ^ D) with hK1
  set G : ℝ := 2 * 3 ^ (q + 2 ^ D) with hG
  have hK1pos : 0 < K1 := by positivity
  have hGpos : 0 ≤ G := by positivity
  have hK2 : (0 : ℝ) ≤ q * (1 + 4 ^ q) * G := by positivity
  refine ⟨K1 + q * (1 + 4 ^ q) * G, by linarith, ?_⟩
  intro V _ _ _ P p r h0 hR hT hp hr τ hτ τ'
  have hs : 0 < sOf lam := div_pos hlam (by linarith)
  have hs01 : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hs.le, (div_le_one (by linarith)).2 (by linarith)⟩
  change |step P (sOf lam) p r D τ τ'| ≤
    (if ∃ j ∈ τ.2.2, τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j)
      then |sOf lam - r| else 0) +
    (K1 + q * (1 + 4 ^ q) * G) * ∑ j ∈ sites τ, treeW P D τ τ' j
  set W := ∑ j ∈ sites τ, treeW P D τ τ' j with hW
  have hWpos : 0 ≤ W := Finset.sum_nonneg fun j _ => treeW_nonneg h0 D τ τ' j
  have hone : ∀ j ∈ sites τ, treeW P D τ τ' j ≤ W := fun j hj =>
    Finset.single_le_sum (fun i _ => treeW_nonneg h0 D τ τ' i) hj
  rw [add_mul]
  unfold step
  split_ifs with hC hex hex
  · obtain ⟨j, hj, -⟩ := hex
    simp [hC] at hj
  · have hg : ∀ E ⊆ τ.1, ∀ F ⊆ E, |gamma P (sOf lam) p r D E F τ'| ≤ q * (G * W) := by
      intro E hE F hFE
      refine (gamma_bound (sOf lam) p r D E F hFE τ' (G * W) fun E' hE' hFE' j hj => ?_).trans
        (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hGpos hWpos))
      · have hj' := Finset.mem_sdiff.1 hj
        refine (gain_bound hQ hF hRd hN hc hs.ne' hs01 hp hr h0 hR hT hτ.2.2.1
          (hE'.trans hE) hj'.1
          (fun a ha => Finset.mem_erase.2 ⟨fun h => hj'.2 (h ▸ ha), hFE' ha⟩) τ').trans
          (mul_le_mul_of_nonneg_left (hone j ?_) hGpos)
        simp [sites, hE (hE' hj'.1)]
      · exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
          ((Finset.card_le_card hE).trans hτ.2.2.1.le)
    set g : ℝ := q * (G * W) with hgdef
    have hgpos : 0 ≤ g := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hGpos hWpos)
    have hFq : τ.2.1.card ≤ q := (Finset.card_le_card hτ.1).trans hτ.2.2.1.le
    have hsum : |∑ E ∈ τ.2.1.powerset, ∑ E' ∈ E.ssubsets.erase ∅,
        (-1 : ℝ) ^ (E.card + E'.card) * gamma P (sOf lam) p r D E E' τ'| ≤ 4 ^ q * g := by
      have hin : ∀ E ∈ τ.2.1.powerset, |∑ E' ∈ E.ssubsets.erase ∅,
          (-1 : ℝ) ^ (E.card + E'.card) * gamma P (sOf lam) p r D E E' τ'| ≤ 2 ^ q * g := by
        intro E hE
        rw [Finset.mem_powerset] at hE
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ g fun E' hE' => ?_).trans ?_)
        · rw [abs_mul, abs_neg_one_pow, one_mul]
          exact hg E (hE.trans hτ.1) E'
            (Finset.mem_ssubsets.1 (Finset.mem_of_mem_erase hE')).subset
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hgpos
          have : (E.ssubsets.erase ∅).card ≤ 2 ^ q := by
            refine (Finset.card_le_card (t := E.powerset) fun a ha => ?_).trans ?_
            · exact Finset.mem_powerset.2
                (Finset.mem_ssubsets.1 (Finset.mem_of_mem_erase ha)).subset
            · rw [Finset.card_powerset]
              exact Nat.pow_le_pow_right two_pos ((Finset.card_le_card hE).trans hFq)
          exact_mod_cast this
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ hin).trans ?_)
      rw [nsmul_eq_mul, Finset.card_powerset, show (4 : ℝ) ^ q = 2 ^ q * 2 ^ q by
        rw [← mul_pow]; norm_num, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hgpos)
      exact_mod_cast Nat.pow_le_pow_right two_pos hFq
    have h1 := hg τ.1 subset_rfl τ.2.1 hτ.1
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, zero_add]
    have h2 : q * (1 + 4 ^ q) * G * W = g + 4 ^ q * g := by
      rw [hgdef]
      ring
    have h3 := mul_nonneg hK1pos.le hWpos
    linarith
  all_goals
    unfold stepOne
    have hCpos : (0 : ℝ) < τ.2.2.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hC)
    have hCsub : τ.2.2 ⊆ sites τ := fun a ha => by simp [sites, ha]
    rw [abs_mul, abs_of_pos (inv_pos.2 hCpos), inv_mul_le_iff₀ hCpos, ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_)
    refine (one_bound hQ hF hRd hN hc hm hs.ne' hs01 hp hr h0 hR hT hτ hj τ').trans
      (add_le_add ?_ ((mul_le_mul_of_nonneg_left (hone j (hCsub hj)) hK1pos.le).trans
        (le_add_of_nonneg_right (mul_nonneg hK2 hWpos))))
    split_ifs with h
    all_goals first
      | exact le_rfl
      | exact abs_nonneg _
      | exact (hex ⟨j, hj, h⟩).elim

end Release
end StageB
end ArwLongrange
