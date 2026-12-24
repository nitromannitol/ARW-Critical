/-
Towards `StepRowPiece` (lines 213 and 215 of the text): the value of the release of one site with
fixed landing sites, for rule (1). If no site of the term is visited, one centred bit moves to the
flags with the factor `s - r`. Otherwise the value is bounded and reads the sites of the term and
the visited sites only, so its coefficients have a bounded sum.
-/
import LongRange.StageBRelease

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma cf_sum {ι : Type*} [Fintype ι] (ρ : V → ℝ) (w : ι → ℝ) (g : ι → (V → Bool) → ℝ)
    (B : Finset V) : cf ρ (fun x => ∑ i, w i * g i x) B = ∑ i, w i * cf ρ (g i) B := by
  unfold cf
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma put_linear {ι : Type*} [Fintype ι] (r : ℝ) (H : Finset V) (j : V) (w : ι → ℝ)
    (g : ι → (V → Bool) → ℝ) (τ' : Term V) :
    put r H j (fun x => ∑ i, w i * g i x) τ' = ∑ i, w i * put r H j (g i) τ' := by
  unfold put
  simp only [cf_sum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> simp

lemma put_cube_bound (hc : CubeCoefPiece) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (H T U : Finset V) (j : V) (f : (V → Bool) → ℝ) (M : ℝ) (τ' : Term V)
    (hread : ∀ x x', (∀ i ∈ T, x i = x' i) → f x = f x') (hM : ∀ x, |f x| ≤ M) (hT : T ⊆ U)
    (hH : insert j H ⊆ U) :
    |put r H j f τ'| ≤ (if sites τ' ⊆ U then 1 else 0) * (3 ^ T.card * M) := by
  have hρ : ∀ i, rho H r i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    unfold rho
    split
    exacts [⟨le_rfl, zero_le_one⟩, hr]
  obtain ⟨h0, hsum⟩ := hc V (rho H r) f T M hρ hread hM
  unfold put
  split_ifs with hU
  · rw [one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun B _ => ?_).trans hsum)
    split_ifs
    exacts [le_rfl, by simp]
  · rw [zero_mul, Finset.sum_eq_zero, abs_zero]
    intro B _
    split_ifs with h
    · refine h0 B fun hB => hU ?_
      subst h
      intro a ha
      simp only [sites, Finset.mem_union, Finset.mem_insert, Finset.mem_inter,
        Finset.mem_sdiff] at ha
      rcases ha with ((h | h) | (h | ⟨h, -⟩)) | ⟨h, -⟩
      exacts [hH (by simp [h]), hH (by simp [h]), hH (by simp [h]), hT (hB h), hT (hB h)]
    · rfl

section Paths

variable [AddCommGroup V] {P : V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma weight_nonneg (h : ∀ x y, 0 ≤ P x y) (D : ℕ) (Y : Fin (2 ^ D) → V) :
    0 ≤ pathW P D Y := Finset.prod_nonneg fun _ _ => h _ _

omit [DecidableEq V] in
lemma weight_total (h : ∀ x, ∑ y, P x y = 1) (D : ℕ) :
    ∑ Y : Fin (2 ^ D) → V, pathW P D Y = 1 := by
  unfold pathW
  rw [← Fintype.prod_sum fun (_ : Fin (2 ^ D)) y => P 0 y]
  simp [h]

open Classical in
/-- The weight of the choices of steps with which the release of `j` visits a site of `τ` and
covers `τ'`. -/
noncomputable def treeW (P : V → V → ℝ) (D : ℕ) (τ τ' : Term V) (j : V) : ℝ :=
  ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
    if (∃ y ∈ sites τ, Visits D (posY D j Y) y) ∧
        sites τ' ⊆ sites τ ∪ (Finset.range (2 ^ D)).image (posY D j Y) then 1 else 0

lemma treeW_nonneg (h : ∀ x y, 0 ≤ P x y) (D : ℕ) (τ τ' : Term V) (j : V) :
    0 ≤ treeW P D τ τ' j :=
  Finset.sum_nonneg fun Y _ => mul_nonneg (weight_nonneg h D Y) (by split_ifs <;> norm_num)

/-- The release as a mean over the landing sites. -/
lemma phi_rep (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) (s p r : ℝ) (D : ℕ)
    (H F C : Finset V) (j : V) (hs : s ≠ 0) (hFH : F ⊆ H) (hj : j ∉ H) (hd : Disjoint H C)
    (hT : ∀ a b z, P (a + z) (b + z) = P a b) (hR : ∀ a, ∑ b, P a b = 1) (x : V → Bool) :
    phiRel P s p r D H F j (bitsProd r C) x =
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
        treeVal s p r D H (posY D j Y) j x (endProd r F C) := by
  rw [hQ V P s p r D H F C j hs hFH hj hd x, hF V P s p r D H j x _ hT hR]

/-- Rule (1) for one released site. -/
lemma one_bound (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) (hRd : TreeReadsPiece)
    (hN : TreeNoHitPiece) (hc : CubeCoefPiece) (hm : CubeMonoPiece) {s p r : ℝ} (hs : s ≠ 0)
    (hs01 : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ x y, 0 ≤ P x y) (hR : ∀ x, ∑ y, P x y = 1)
    (hT : ∀ x y z, P (x + z) (y + z) = P x y) {q D : ℕ} {S F C : Finset V}
    (hτ : Valid q D (S, F, C)) {j : V} (hj : j ∈ C) (τ' : Term V) :
    |put r S j (phiOne P s p r D S F C j) τ'| ≤
      (if τ' = (insert j S, insert j F, C.erase j) then |s - r| else 0) +
        3 ^ (q + 1 + q * 2 ^ D + 2 ^ D) * treeW P D (S, F, C) τ' j := by
  obtain ⟨hFS, hd, hS, hC⟩ := hτ
  change F ⊆ S at hFS
  change Disjoint S C at hd
  change S.card < q at hS
  change C.card ≤ 1 + q * 2 ^ D at hC
  have hjS : j ∉ S := Finset.disjoint_right.1 hd hj
  have hphi : phiOne P s p r D S F C j = fun x => ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
      treeVal s p r D S (posY D j Y) j x (endProd r F C) :=
    funext fun x => phi_rep hQ hF s p r D S F C j hs hFS hjS hd hT hR x
  rw [hphi, put_linear]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set t : Term V := (insert j S, insert j F, C.erase j) with ht
  have hmain : (if τ' = t then |s - r| else 0) =
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y * if τ' = t then |s - r| else 0 := by
    rw [← Finset.sum_mul, weight_total hR, one_mul]
  rw [hmain, treeW, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [abs_mul, abs_of_nonneg (weight_nonneg h0 D Y), mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 D Y)
  set X := posY D j Y with hX
  have hind : (0 : ℝ) ≤ if τ' = t then |s - r| else 0 := by split_ifs <;> simp
  by_cases hvis : ∃ y ∈ sites (S, F, C), Visits D X y
  · have hread := hRd V s p r D S F C X j hs01 hp hr
    set T := F ∪ C.erase j ∪ (Finset.Ico 1 (2 ^ D)).image X with hTdef
    have h := put_cube_bound hc hr S T (sites (S, F, C) ∪ (Finset.range (2 ^ D)).image X) j
      (fun x => treeVal s p r D S X j x (endProd r F C)) 1 τ'
      (fun x x' h => hread.2 x x' fun i hi => h i (by
        rcases hi with hi | ⟨hi, hne⟩ | ⟨k, hk, rfl⟩
        · simp [hTdef, hi]
        · simp [hTdef, hi, hne]
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)))
      hread.1
      (by
        intro a ha
        simp only [hTdef, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
          Finset.mem_Ico] at ha
        rcases ha with (ha | ⟨-, ha⟩) | ⟨k, hk, rfl⟩
        · exact Finset.mem_union_left _ (by simp [sites, ha])
        · exact Finset.mem_union_left _ (by simp [sites, ha])
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk.2)))
      (by
        intro a ha
        refine Finset.mem_union_left _ ?_
        rcases Finset.mem_insert.1 ha with rfl | ha
        exacts [by simp [sites, hj], by simp [sites, ha]])
    have hcard : T.card ≤ q + 1 + q * 2 ^ D + 2 ^ D := by
      have h1 : ((Finset.Ico 1 (2 ^ D)).image X).card ≤ 2 ^ D :=
        Finset.card_image_le.trans (by simp)
      have h2 := Finset.card_le_card hFS
      have h3 := Finset.card_erase_le (s := C) (a := j)
      have h4 := Finset.card_union_le (F ∪ C.erase j) ((Finset.Ico 1 (2 ^ D)).image X)
      have h5 := Finset.card_union_le F (C.erase j)
      rw [← hTdef] at h4
      omega
    refine h.trans (le_add_of_nonneg_of_le hind ?_)
    rw [mul_one, mul_comm]
    simp only [hvis, true_and]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
      (by split_ifs <;> norm_num)
  · have hno : ∀ y ∈ F ∪ C, ¬Visits D X y := fun y hy h => hvis ⟨y, by
      rcases Finset.mem_union.1 hy with hy | hy <;> simp [sites, hy], h⟩
    have hfun : (fun x => treeVal s p r D S X j x (endProd r F C)) = fun x =>
        (s - r) * (∏ i ∈ F, if x i then (1 : ℝ) else 0) *
          ∏ c ∈ C.erase j, ((if x c then (1 : ℝ) else 0) - rho S r c) := by
      funext x
      rw [hN V s p r D S F C X j (fun h => hjS (hFS h)) hno x, ite_eq_left hj]
      have : ∏ c ∈ C.erase j, ((if x c then (1 : ℝ) else 0) - rho S r c) =
          ∏ c ∈ C.erase j, ((if x c then (1 : ℝ) else 0) - r) :=
        Finset.prod_congr rfl fun c hc => by
          rw [rho, ite_eq_right (Finset.disjoint_right.1 hd (Finset.mem_of_mem_erase hc))]
      rw [this]
      ring
    have hCS : ∀ a ∈ C.erase j, a ∉ S := fun a ha =>
      Finset.disjoint_right.1 hd (Finset.mem_of_mem_erase ha)
    have hcf := hm V (rho S r) (s - r) F (C.erase j)
      (Finset.disjoint_left.2 fun a ha h => hCS a h (hFS ha))
      (fun i hi => by rw [rho, ite_eq_left (hFS hi)])
    have hput : put r S j (fun x => treeVal s p r D S X j x (endProd r F C)) τ' =
        if τ' = t then s - r else 0 := by
      have e1 : (F ∪ C.erase j) ∩ S = F := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hS⟩ => h.resolve_right fun h => hCS a h hS,
          fun h => ⟨Or.inl h, hFS h⟩⟩
      have e2 : (F ∪ C.erase j) \ insert j S = C.erase j := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h | h, -, hS⟩
          exacts [absurd (hFS h) hS, h]
        · intro h
          exact ⟨Or.inr h, Finset.ne_of_mem_erase h, hCS a h⟩
      unfold put
      rw [hfun, Finset.sum_eq_single (F ∪ C.erase j)]
      · rw [hcf, e1, e2, ite_eq_left rfl]
      · intro B _ hB
        rw [hcf, ite_eq_right hB, ite_self]
      · simp
    rw [hput]
    refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    split_ifs <;> simp

end Paths

end Release
end StageB
end ArwLongrange
