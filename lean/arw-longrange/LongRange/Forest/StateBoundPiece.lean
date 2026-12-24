/-
The solution of the augmented system is the pair potential up to `O(ε ^ 4)`, and `a = O(ε ^ 4)`.
-/
import LongRange.Forest.VDist

namespace ArwLongrange
namespace Forest

/-- The sum over the sets of two elements of a set of numbers, as a sum over ordered pairs. -/
lemma state_sum_pairs (f : Finset ℕ → ℝ) (S : Finset ℕ) :
    ∑ B ∈ S.powersetCard 2, f B = ∑ i ∈ S, ∑ j ∈ S.filter (· < i), f {j, i} := by
  induction S using Finset.induction_on_max with
  | empty => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert a S hmax ih =>
    have ha : a ∉ S := fun h => lt_irrefl a (hmax a h)
    have h1 : (insert a S).filter (· < a) = S := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem hmax]
    have h2 : ∀ i ∈ S, (insert a S).filter (· < i) = S.filter (· < i) := fun i hi => by
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hmax i hi).le)]
    have h3 : ∑ i ∈ S, ∑ j ∈ (insert a S).filter (· < i), f {j, i}
        = ∑ B ∈ S.powersetCard 2, f B := by
      rw [ih]
      exact Finset.sum_congr rfl fun i hi => by rw [h2 i hi]
    rw [Finset.sum_insert ha, h1, h3, add_comm (∑ j ∈ S, f {j, a}),
      Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image,
      Finset.powersetCard_one, Finset.sum_map]
    · simp only [Function.Embedding.coeFn_mk, Finset.pair_comm a]
    · intro x hx y hy hxy
      have hx' := (Finset.mem_powersetCard.1 hx).1
      have hy' := (Finset.mem_powersetCard.1 hy).1
      rw [← Finset.erase_insert fun h => ha (hx' h), hxy,
        Finset.erase_insert fun h => ha (hy' h)]
    · refine Finset.disjoint_left.2 fun B hB hB' => ?_
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hB'
      exact ha ((Finset.mem_powersetCard.1 hB).1 (Finset.mem_insert_self a C))

/-- The solution is the pair potential up to `O(ε ^ 4)`, from the symmetry of the tree
distance. -/
theorem stateBound_of_vdist (self : ∀ i, vdist i i = 0) (comm : ∀ i j, vdist i j = vdist j i) :
    StateBoundPiece := by
  intro lin child last vpot H L K cs Cw h1 hLH
  set cs' : ℝ := max cs 0 with hcs'
  set Cw' : ℝ := max Cw 0 with hCw'
  set D : ℝ := (2 ^ H * 2 ^ H + 2 ^ (2 ^ H)) * cs' + 2 ^ (2 * H + 4) * Cw' with hD
  have hcs0 : 0 ≤ cs' := le_max_right _ _
  have hCw0 : 0 ≤ Cw' := le_max_right _ _
  have hD0 : 0 ≤ D := by positivity
  refine ⟨max K 0 * D, mul_nonneg (le_max_right _ _) hD0, ?_⟩
  intro G _ _ _ P ε s r p b c V a hS hpr hb hc hK hV
  obtain ⟨-, hchild, hnu0, hnu1⟩ :
      True ∧ (∀ t : TState G H,
        pot (fun x => 2 * b * P x ^ 3) (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ H) t.tree
            ≤ meanOp P s r p (statePot b P L) t ∧
          meanOp P s r p (statePot b P L) t
            ≤ pot (fun x => 2 * b * P x ^ 3) (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ H)
                t.tree + 2 ^ (2 * H + 4) * Cw * ε ^ 4) ∧
        0 ≤ nu (h := H) P s r p (statePot b P L) ∧
          nu (h := H) P s r p (statePot b P L) ≤ 2 ^ (2 * H + 4) * Cw * ε ^ 4 :=
    ⟨trivial, child last vpot G P ε Cw s r p b hS hpr hb H L h1 hLH⟩
  have hS0 : StepOK P ε Cw 0 :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      fun l h1 h2 => absurd h1 (by omega)⟩
  obtain ⟨hmean, hnu, -⟩ := lin G P ε Cw s r p hS0 hpr H h1
  have hε4 : 0 ≤ ε ^ 4 := by positivity
  set δ : ℝ := D * ε ^ 4 with hδ
  have hsmall : 2 ^ (2 * H + 4) * Cw * ε ^ 4 ≤ 2 ^ (2 * H + 4) * Cw' * ε ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hε4
  have hcsle : cs * ε ^ 4 ≤ cs' * ε ^ 4 := mul_le_mul_of_nonneg_right (le_max_left _ _) hε4
  have hrest : 0 ≤ (2 ^ H * 2 ^ H + 2 ^ (2 ^ H)) * cs' * ε ^ 4 := by positivity
  have hnuδ : 2 ^ (2 * H + 4) * Cw * ε ^ 4 ≤ δ := by
    rw [hδ, hD, add_mul]
    linarith
  -- the reward against the pairs of the potential which are not below one child
  have hreward : ∀ t : TState G H,
      |reward c L t - pot (fun x => 2 * b * P x ^ 3)
          (fun i j => vdist i j ≤ L ∧ ¬SameChild 1 i j) (2 ^ H) t.tree|
        ≤ (2 ^ H * 2 ^ H + 2 ^ (2 ^ H)) * (cs' * ε ^ 4) := by
    intro t
    set S := newV (2 ^ H) t.tree with hSdef
    set F : Finset ℕ → ℝ := fun B =>
      if 2 ≤ B.card ∧ (∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L) ∧
        ¬ (∃ a ∈ ({2, 3} : Finset ℕ), ∀ i ∈ B, Under a i) ∧
        (∀ i ∈ B, ∀ j ∈ B, posOf t.tree i = posOf t.tree j → i = j)
      then c (B.image (posOf t.tree)) else 0 with hF
    have hcs1 : 0 ≤ cs' * ε ^ 4 := mul_nonneg hcs0 hε4
    have hSsub : S ⊆ Finset.range (2 ^ H) := Finset.filter_subset _ _
    have hScard : S.card ≤ 2 ^ H := (Finset.card_le_card hSsub).trans_eq (Finset.card_range _)
    have hrw : reward c L t = ∑ B ∈ S.powersetCard 2, F B
        + ∑ B ∈ S.powerset.filter (fun B => ¬B.card = 2), F B := by
      rw [Finset.powersetCard_eq_filter]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hbig : |∑ B ∈ S.powerset.filter (fun B => ¬B.card = 2), F B|
        ≤ 2 ^ (2 ^ H) * (cs' * ε ^ 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ B ∈ S.powerset.filter (fun B => ¬B.card = 2), |F B| ≤ cs' * ε ^ 4 := by
        intro B hB
        have h2 := (Finset.mem_filter.1 hB).2
        rw [hF]
        dsimp only
        split_ifs with h
        · have hinj : Set.InjOn (posOf t.tree) ↑B := fun x hx y hy => h.2.2.2 x hx y hy
          have h3 : 3 ≤ (B.image (posOf t.tree)).card := by
            rw [Finset.card_image_of_injOn hinj]
            have := h.1
            omega
          exact (hc.2.2 _ h3).trans hcsle
        · simpa using hcs1
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hcs1
      have h4 : (S.powerset.filter fun B => ¬B.card = 2).card ≤ 2 ^ (2 ^ H) := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right two_pos hScard
      exact_mod_cast h4
    have hpot : pot (fun x => 2 * b * P x ^ 3) (fun i j => vdist i j ≤ L ∧ ¬SameChild 1 i j)
        (2 ^ H) t.tree = ∑ i ∈ S, ∑ j ∈ S.filter (· < i),
          if vdist i j ≤ L ∧ ¬SameChild 1 i j
          then 2 * b * P (posOf t.tree i - posOf t.tree j) ^ 3 else 0 := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
      have hin : i < 2 ^ H := Finset.mem_range.1 (hSsub hi)
      ext j
      simp only [hSdef, newV, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨⟨h.1.trans hin, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    have hpair : ∀ i ∈ S, ∀ j ∈ S.filter (· < i),
        |F {j, i} - (if vdist i j ≤ L ∧ ¬SameChild 1 i j
          then 2 * b * P (posOf t.tree i - posOf t.tree j) ^ 3 else 0)| ≤ cs' * ε ^ 4 := by
      intro i _ j hj
      have hji : j ≠ i := (Finset.mem_filter.1 hj).2.ne
      by_cases hpos : posOf t.tree j = posOf t.tree i
      · have hF0 : F {j, i} = 0 := by
          rw [hF]
          exact ite_eq_right fun h => hji (h.2.2.2 j (by simp) i (by simp) hpos)
        rw [hF0, hpos, sub_self, hS.2.1]
        simpa using hcs1
      have hcond : (2 ≤ ({j, i} : Finset ℕ).card ∧
            (∀ x ∈ ({j, i} : Finset ℕ), ∀ y ∈ ({j, i} : Finset ℕ), vdist x y ≤ L) ∧
            ¬ (∃ a ∈ ({2, 3} : Finset ℕ), ∀ x ∈ ({j, i} : Finset ℕ), Under a x) ∧
            (∀ x ∈ ({j, i} : Finset ℕ), ∀ y ∈ ({j, i} : Finset ℕ),
              posOf t.tree x = posOf t.tree y → x = y)) ↔
          (vdist i j ≤ L ∧ ¬SameChild 1 i j) := by
        have hchildren : (∃ a ∈ ({2, 3} : Finset ℕ), ∀ x ∈ ({j, i} : Finset ℕ), Under a x)
            ↔ SameChild 1 i j := by
          constructor
          · rintro ⟨a, ha, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact ⟨0, by omega, h i (by simp), h j (by simp)⟩
            · exact ⟨1, by omega, h i (by simp), h j (by simp)⟩
          · rintro ⟨k, hk, hi, hj⟩
            refine ⟨2 * 1 + k, ?_, fun x hx => ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              exacts [hj, hi]
        rw [hchildren, Finset.card_pair hji]
        constructor
        · intro h
          exact ⟨h.2.1 i (by simp) j (by simp), h.2.2.1⟩
        · intro h
          refine ⟨le_rfl, ?_, h.2, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro x (rfl | rfl) y (rfl | rfl)
            · simp [self]
            · rw [comm]; exact h.1
            · exact h.1
            · simp [self]
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro x (rfl | rfl) y (rfl | rfl) hxy
            · rfl
            · exact absurd hxy hpos
            · exact absurd hxy.symm hpos
            · rfl
      rw [hF]
      dsimp only
      simp only [hcond]
      split_ifs
      · have h := (hc.2.1 _ _ hpos).trans hcsle
        rw [Finset.image_insert, Finset.image_singleton]
        have hsym : P (posOf t.tree j - posOf t.tree i) = P (posOf t.tree i - posOf t.tree j) := by
          rw [← neg_sub, hS.2.2.1]
        rwa [hsym] at h
      · simpa using hcs1
    have htwo : |∑ B ∈ S.powersetCard 2, F B - pot (fun x => 2 * b * P x ^ 3)
        (fun i j => vdist i j ≤ L ∧ ¬SameChild 1 i j) (2 ^ H) t.tree|
          ≤ 2 ^ H * 2 ^ H * (cs' * ε ^ 4) := by
      rw [state_sum_pairs, hpot, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hin : ∀ i ∈ S, |∑ j ∈ S.filter (· < i), F {j, i} - ∑ j ∈ S.filter (· < i),
          (if vdist i j ≤ L ∧ ¬SameChild 1 i j
            then 2 * b * P (posOf t.tree i - posOf t.tree j) ^ 3 else 0)|
          ≤ 2 ^ H * (cs' * ε ^ 4) := by
        intro i hi
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ _ (hpair i hi)).trans ?_)
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hcs1
        exact_mod_cast (Finset.card_filter_le _ _).trans hScard
      refine (Finset.sum_le_card_nsmul _ _ _ hin).trans ?_
      rw [nsmul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hcs1)
      exact_mod_cast hScard
    have h5 := abs_le.1 htwo
    have h6 := abs_le.1 hbig
    rw [hrw, abs_le, add_mul]
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  -- the potential splits into the pairs below one child and the others
  have hsplit : ∀ t : TState G H, statePot b P L t
      = pot (fun x => 2 * b * P x ^ 3) (fun i j => vdist i j ≤ L ∧ SameChild 1 i j) (2 ^ H) t.tree
        + pot (fun x => 2 * b * P x ^ 3) (fun i j => vdist i j ≤ L ∧ ¬SameChild 1 i j) (2 ^ H)
          t.tree := by
    intro t
    simp only [statePot, pot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : SameChild 1 i j <;> simp [h]
  set W : TState G H → ℝ := fun τ => V τ + (-1) * statePot b P L τ with hW
  have heq : ∀ t, |W t - meanOp P s r p W t + a * Ffun t| ≤ δ := by
    intro t
    have h1 : meanOp P s r p W t
        = meanOp P s r p V t + (-1) * meanOp P s r p (statePot b P L) t :=
      hmean V (statePot b P L) (-1) t
    have h2 := hV.1 t
    have h3 := hchild t
    have h4 := abs_le.1 (hreward t)
    have h5 := hsplit t
    have h6 : δ = (2 ^ H * 2 ^ H + 2 ^ (2 ^ H)) * (cs' * ε ^ 4)
        + 2 ^ (2 * H + 4) * Cw' * ε ^ 4 := by
      rw [hδ, hD]
      ring
    have h7 : 0 ≤ 2 ^ (2 * H + 4) * Cw' * ε ^ 4 := by positivity
    rw [h1, abs_le]
    simp only [hW]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hnuW : |nu P s r p W| ≤ δ := by
    have h : nu P s r p W = nu (h := H) P s r p V + (-1) * nu (h := H) P s r p (statePot b P L) :=
      hnu V (statePot b P L) (-1)
    rw [h, hV.2, zero_add, neg_one_mul, abs_neg, abs_of_nonneg hnu0]
    exact hnu1.trans hnuδ
  obtain ⟨hW1, hW2⟩ := hK W a δ heq hnuW
  have hfin : K * δ ≤ max K 0 * D * ε ^ 4 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hD0 hε4)
  refine ⟨fun t => ?_, hW2.trans hfin⟩
  have h : V t - statePot b P L t = W t := by
    simp only [hW]
    ring
  rw [h]
  exact (hW1 t).trans hfin

theorem StateBoundPiece_holds : StateBoundPiece := stateBound_of_vdist vdist_self vdist_comm

end Forest
end ArwLongrange
