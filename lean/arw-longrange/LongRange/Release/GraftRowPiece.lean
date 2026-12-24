/-
The labels of one release: the landing sites of all addresses are added to the labels of the base
weight, either all as copies of the released label, or along the release tree with the address which
reaches an old site joined to the label of that site.

Text: line 215.
-/
import LongRange.Release.ForestClassPiece
import LongRange.Release.LawChangePiece

namespace ArwLongrange
namespace StageB
namespace Release

/-- The weight with the base labels first: a product over the new labels. -/
private lemma forestW_append {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (P : V → V → ℝ) {n K : ℕ} (par : Fin (n + K) → Fin (n + K)) (cpy : Fin (n + K) → Bool)
    (m : (Fin n → V) → ℝ) (x : Fin n → V) (z : Fin K → V) :
    forestW P (Fin.castAddEmb K) par cpy m (Fin.append x z) =
      m x * ∏ t : Fin K, (if cpy (Fin.natAdd n t)
        then (if z t = Fin.append x z (par (Fin.natAdd n t)) then 1 else 0)
        else P (Fin.append x z (par (Fin.natAdd n t))) (z t)) := by
  have hset : Finset.univ \ Finset.univ.map (Fin.castAddEmb K) =
      Finset.univ.map (Fin.natAddEmb n) := by
    ext l
    induction l using Fin.addCases with
    | left a => simp [Fin.ext_iff]; omega
    | right t => simp [Fin.ext_iff]; omega
  have hm : Fin.append x z ∘ Fin.castAddEmb K = x := funext fun i => Fin.append_left x z i
  unfold forestW
  rw [hset, Finset.prod_map, hm]
  simp only [Fin.natAddEmb_apply, Fin.append_right]

/-- A label of the base block is one of the base labels. -/
private lemma castAdd_mem {n K : ℕ} (i : Fin n) :
    Fin.castAdd K i ∈ Set.range (Fin.castAddEmb K : Fin n ↪ Fin (n + K)) := ⟨i, rfl⟩

/-- **All new labels as copies of one label.** -/
theorem PadWeight_holds (hF : ForestClass) : PadWeight := by
  intro V _ _ _ P ε c hK hc n D m a b e ha hb he hm i
  let par : Fin (n + 2 ^ D) → Fin (n + 2 ^ D) :=
    Fin.addCases (fun a => Fin.castAdd (2 ^ D) a) (fun _ => Fin.castAdd (2 ^ D) i)
  have hpar : ∀ t, par (Fin.natAdd n t) = Fin.castAdd (2 ^ D) i := fun t => Fin.addCases_right t
  refine ⟨forestW P (Fin.castAddEmb (2 ^ D)) par (fun _ => true) m, ?_, fun x => ?_⟩
  · have h := hF V P ε c hK hc n (n + 2 ^ D) (Fin.castAddEmb (2 ^ D)) par (fun _ => true)
      (fun _ => 0) (by
        intro l hl
        induction l using Fin.addCases with
        | left a => exact absurd (castAdd_mem a) hl
        | right t => exact Or.inl (by rw [hpar]; exact castAdd_mem i)) m a b e ha hb he hm
    rwa [Nat.add_sub_cancel_left] at h
  · have h : ∀ z : Fin (2 ^ D) → V,
        forestW P (Fin.castAddEmb (2 ^ D)) par (fun _ => true) m (Fin.append x z) =
          if z = fun _ => x i then m x else 0 := by
      intro z
      rw [forestW_append]
      simp only [ite_true, hpar, Fin.append_left]
      by_cases hz : z = fun _ => x i
      · rw [ite_eq_left hz, Finset.prod_eq_one fun t _ => ite_eq_left (congrFun hz t), mul_one]
      · obtain ⟨t, ht⟩ := Function.ne_iff.1 hz
        rw [ite_eq_right hz, Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht), mul_zero]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A release which reaches an old site.** -/
theorem VisitWeight_holds (hF : ForestClass) (hL : LawChange) : VisitWeight := by
  intro V _ _ _ P ε c hK hc n D m a b e ha hb he hm i i' k hk
  let par : Fin (n + 2 ^ D) → Fin (n + 2 ^ D) :=
    Fin.addCases (fun a => Fin.castAdd (2 ^ D) a) (fun t =>
      if t.val = 0 then Fin.castAdd (2 ^ D) i
      else if t = k then Fin.castAdd (2 ^ D) i' else Fin.natAdd n (halfAddr t))
  let cpy : Fin (n + 2 ^ D) → Bool :=
    Fin.addCases (fun _ => false) (fun t => decide (t.val = 0 ∨ t = k))
  have hpar : ∀ t, par (Fin.natAdd n t) = if t.val = 0 then Fin.castAdd (2 ^ D) i
      else if t = k then Fin.castAdd (2 ^ D) i' else Fin.natAdd n (halfAddr t) :=
    fun t => Fin.addCases_right t
  have hcpy : ∀ t, cpy (Fin.natAdd n t) = decide (t.val = 0 ∨ t = k) :=
    fun t => Fin.addCases_right t
  have h0k : k ∈ Finset.univ.erase (0 : Fin (2 ^ D)) :=
    Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
  have hk0 : k.val ≠ 0 := Fin.val_ne_zero_iff.2 hk
  -- the weight along the tree
  have hw : ∀ (x : Fin n → V) (z : Fin (2 ^ D) → V),
      forestW P (Fin.castAddEmb (2 ^ D)) par cpy m (Fin.append x z) =
        m x * ((if z 0 = x i then 1 else 0) * (if z k = x i' then 1 else 0) *
          ∏ l ∈ (Finset.univ.erase 0).erase k, P (z (halfAddr l)) (z l)) := by
    intro x z
    rw [forestW_append]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 ^ D))),
      ← Finset.mul_prod_erase _ _ h0k, ← mul_assoc]
    congr 1
    · congr 1
      · simp [hcpy, hpar]
      · simp [hcpy, hpar, hk0, Fin.append_left]
    · refine Finset.prod_congr rfl fun l hl => ?_
      obtain ⟨hlk, hl⟩ := Finset.mem_erase.1 hl
      have hl0 : l.val ≠ 0 := Fin.val_ne_zero_iff.2 (Finset.ne_of_mem_erase hl)
      simp [hcpy, hpar, hl0, hlk, Fin.append_right]
  refine ⟨forestW P (Fin.castAddEmb (2 ^ D)) par cpy m, ?_, fun F hF0 => ?_⟩
  · have h := hF V P ε c hK hc n (n + 2 ^ D) (Fin.castAddEmb (2 ^ D)) par cpy
      (Fin.addCases (fun _ => 0) (fun t => t.val)) (by
        intro l hl
        induction l using Fin.addCases with
        | left a => exact absurd (castAdd_mem a) hl
        | right t =>
          rw [hpar]
          split_ifs with h1 h2
          · exact Or.inl (castAdd_mem i)
          · exact Or.inl (castAdd_mem i')
          · refine Or.inr ?_
            rw [Fin.addCases_right, Fin.addCases_right]
            exact Nat.div_lt_self (Nat.pos_of_ne_zero h1) one_lt_two) m a b e ha hb he hm
    rwa [Nat.add_sub_cancel_left] at h
  · set w := forestW P (Fin.castAddEmb (2 ^ D)) par cpy m with hwdef
    have hsplit : ∑ y, w y * F y =
        ∑ x : Fin n → V, ∑ z : Fin (2 ^ D) → V, w (Fin.append x z) * F (Fin.append x z) := by
      rw [← Fintype.sum_prod_type' (fun x z => w (Fin.append x z) * F (Fin.append x z))]
      exact ((Fin.appendEquiv n (2 ^ D)).sum_comp fun y => w y * F y).symm
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hlaw := hL V P D (x i) hK.shift hK.sum (fun X =>
      if X k = x i' then F (Fin.append x X) else 0)
    rw [hlaw, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hw]
    by_cases h0 : z 0 = x i
    swap
    · simp [h0]
    by_cases h1 : z k = x i'
    swap
    · simp [h1]
    rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left h0, ite_eq_left h1, one_mul, one_mul,
      ← Finset.mul_prod_erase _ (fun l => P (z (halfAddr l)) (z l)) h0k]
    set Q := ∏ l ∈ (Finset.univ.erase 0).erase k, P (z (halfAddr l)) (z l) with hQ
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun _ _ => hK.nonneg _ _
    have hrest : 0 ≤ m x * (Q * F (Fin.append x z)) :=
      mul_nonneg (hm.nonneg x) (mul_nonneg hQ0 (hF0 _))
    calc m x * (P (z (halfAddr k)) (z k) * Q * F (Fin.append x z))
        = P (z (halfAddr k)) (z k) * (m x * (Q * F (Fin.append x z))) := by ring
      _ ≤ ε * (m x * (Q * F (Fin.append x z))) := mul_le_mul_of_nonneg_right (hK.le _ _) hrest
      _ = ε * (m x * Q * F (Fin.append x z)) := by ring

/-- **The grafting row.** -/
theorem GraftRowPiece_holds : GraftRowPiece := fun hG =>
  ⟨ForestClass_holds hG, LawChange_holds, PadWeight_holds (ForestClass_holds hG),
    VisitWeight_holds (ForestClass_holds hG) LawChange_holds⟩

end Release
end StageB
end ArwLongrange
