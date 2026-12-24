/-
The mean overlap of a second path with a fixed one. The factors of the second path are averaged
over its walks, segment by segment from the first: where the counts of the axes agree this is a
power of the operator of the segment, and elsewhere the walk is free.
-/
import Threshold.PathOverlapWalk

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Overlap

variable {b k ℓ : ℕ}

/-- The walks of one segment. -/
abbrev Walk (b ℓ : ℕ) :=
  Σ n : (Finset.Ico ℓ (2 * ℓ) : Finset ℕ), (Fin n.1 → Fin b × Bool)

/-- The probability of the walk of a segment. -/
noncomputable def walkWeight (b ℓ : ℕ) (v : Walk b ℓ) : ℝ :=
  open Classical in
  (if GoodSeg v.2 then 1 else 0) / (2 * b) ^ (v.1.1) / (ℓ * goodMass b ℓ)

lemma walkWeight_nonneg (hZ : 0 ≤ goodMass b ℓ) (v : Walk b ℓ) : 0 ≤ walkWeight b ℓ v := by
  unfold walkWeight
  split_ifs <;> positivity

/-- The average over the walk of the first remaining segment. -/
lemma head_le {c : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (hZ : 0 < goodMass b ℓ)
    (s : Seg b k ℓ) (t : Fin k) (l : List (Seg b k ℓ × Fin k)) (e : Fin k → ℤ) (r : Site b) :
    ∑ v : Walk b ℓ, walkWeight b ℓ v
        * ((open Classical in if e = 0 then
              ((edgesFrom r (List.ofFn v.2)).map (fac c (edgesFrom 0 (List.ofFn s.1.2)))).prod
                * (if (List.ofFn v.2).foldl nbr r = pos s.1.2 s.1.1.1 ∧ t = s.2
                    then 1 + c else 1)
            else 1)
          * overlapValue c (goodMass b ℓ) l (e + Pi.single t 1 - Pi.single s.2 1)
              ((List.ofFn v.2).foldl nbr r - pos s.1.2 s.1.1.1))
      ≤ overlapValue c (goodMass b ℓ) ((s, t) :: l) e r := by
  classical
  have h2b : (0 : ℝ) < 2 * b := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set V := overlapValue c (goodMass b ℓ) l (e + Pi.single t 1 - Pi.single s.2 1) with hV
  have hV0 : ∀ z, 0 ≤ V z := fun z => overlapValue_nonneg hb hc hZ.le _ _ _
  rw [Fintype.sum_sigma, overlapValue]
  simp only [← hV]
  split_ifs with he
  · rw [Finset.sum_div, ← Finset.sum_coe_sort (Finset.Ico ℓ (2 * ℓ))]
    refine Finset.sum_le_sum fun n _ => ?_
    set g : Site b → ℝ := fun z =>
      (1 + c * (if z = pos s.1.2 s.1.1.1 then 1 else 0)) * V (z - pos s.1.2 s.1.1.1) with hg
    have hg0 : ∀ z, 0 ≤ g z := by
      intro z
      refine mul_nonneg ?_ (hV0 _)
      split_ifs <;> linarith
    have h1 := walk_le hb hc s.1.2 g hg0 n.1 r
    have hD : 0 < (2 * b : ℝ) ^ n.1 * (ℓ * goodMass b ℓ) := by
      have : (0 : ℝ) < ℓ := by
        have h3 := Finset.mem_Ico.1 n.2
        exact_mod_cast show 0 < ℓ by omega
      positivity
    have h4 : (segOp (c / (2 * b)) s.1.2)^[n.1] g r / (ℓ * goodMass b ℓ)
        = (2 * b) ^ n.1 * (segOp (c / (2 * b)) s.1.2)^[n.1] g r
          / ((2 * b) ^ n.1 * (ℓ * goodMass b ℓ)) := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ h2b.ne')]
    rw [h4]
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 hD.le)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    set W := ((edgesFrom r (List.ofFn v)).map (fac c (edgesFrom 0 (List.ofFn s.1.2)))).prod
      with hW
    have hW0 : 0 ≤ W := by
      refine List.prod_nonneg fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      unfold fac
      split_ifs <;> linarith
    set z := (List.ofFn v).foldl nbr r with hz
    have h5 : (if z = pos s.1.2 s.1.1.1 ∧ t = s.2 then 1 + c else 1) * V (z - pos s.1.2 s.1.1.1)
        ≤ g z := by
      refine mul_le_mul_of_nonneg_right ?_ (hV0 _)
      split_ifs with h6 h7 h7
      · linarith
      · exact absurd h6.1 h7
      · linarith
      · linarith
    have h8 : walkWeight b ℓ ⟨n, v⟩ ≤ 1 / ((2 * b) ^ n.1 * (ℓ * goodMass b ℓ)) := by
      unfold walkWeight
      rw [div_div]
      refine div_le_div_of_nonneg_right ?_ hD.le
      split_ifs <;> norm_num
    rw [mul_assoc]
    refine (mul_le_mul h8 (mul_le_mul_of_nonneg_left h5 hW0) ?_ ?_).trans_eq ?_
    · refine mul_nonneg hW0 (mul_nonneg ?_ (hV0 _))
      split_ifs <;> linarith
    · exact div_nonneg zero_le_one hD.le
    · rw [one_div_mul_eq_div]
  · rw [Finset.sum_div, ← Finset.sum_coe_sort (Finset.Ico ℓ (2 * ℓ))]
    refine Finset.sum_le_sum fun n _ => le_of_eq ?_
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : (List.ofFn v).foldl nbr r = r + pos v n.1 := by
      rw [pos, List.take_of_length_le (by simp), ← foldl_add, add_zero]
    simp only [walkWeight, one_mul, h1]
    split_ifs <;> ring

/-- The average over the walks of all remaining segments. -/
lemma average_le {c : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) (hZ : 0 < goodMass b ℓ) (M : ℕ) :
    ∀ (x : Fin M → Seg b k ℓ) (τ : Fin M → Fin k) (e : Fin k → ℤ) (r : Site b),
      ∑ u : Fin M → Walk b ℓ, (∏ i, walkWeight b ℓ (u i))
          * product c (List.ofFn fun i => (x i, τ i, List.ofFn (u i).2)) e r
        ≤ overlapValue c (goodMass b ℓ) (List.ofFn fun i => (x i, τ i)) e r := by
  classical
  induction M with
  | zero => intro x τ e r; simp [product, overlapValue]
  | succ M ih =>
    intro x τ e r
    rw [← (Fin.consEquiv fun _ : Fin (M + 1) => Walk b ℓ).sum_comp, Fintype.sum_prod_type,
      List.ofFn_succ (f := fun i => (x i, τ i))]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_)
      (head_le hb hc hZ (x 0) (τ 0) _ e r)
    have h1 := ih (fun i => x i.succ) (fun i => τ i.succ)
      (e + Pi.single (τ 0) 1 - Pi.single (x 0).2 1)
      ((List.ofFn v.2).foldl nbr r - pos (x 0).1.2 (x 0).1.1.1)
    set F : ℝ := if e = 0 then
        ((edgesFrom r (List.ofFn v.2)).map (fac c (edgesFrom 0 (List.ofFn (x 0).1.2)))).prod
          * (if (List.ofFn v.2).foldl nbr r = pos (x 0).1.2 (x 0).1.1.1 ∧ τ 0 = (x 0).2
              then 1 + c else 1)
      else 1 with hF
    have hF0 : 0 ≤ F := by
      rw [hF]
      split_ifs
      all_goals try exact zero_le_one
      all_goals
        refine mul_nonneg (List.prod_nonneg fun y hy => ?_) (by linarith)
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
        unfold fac
        split_ifs <;> linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hF0) (walkWeight_nonneg hZ.le v))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : (Fin.consEquiv fun _ : Fin (M + 1) => Walk b ℓ) (v, u) = Fin.cons v u := rfl
    have e2 : (List.ofFn fun i => (x i, τ i,
          List.ofFn ((Fin.cons v u : Fin (M + 1) → Walk b ℓ) i).2))
        = (x 0, τ 0, List.ofFn v.2)
          :: List.ofFn fun i => (x i.succ, τ i.succ, List.ofFn (u i).2) := by
      rw [List.ofFn_succ]
      rfl
    rw [e1, e2, Fin.prod_univ_succ, product]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hF]
    ring

end Overlap

open Overlap in
theorem PathOverlapPiece_holds : PathOverlapPiece := by
  classical
  intro lam ρ b k ℓ M hlam hρ hb hk hℓ hZ x hx
  set c : ℝ := 2 * (b + k : ℕ) / (1 + ρ - sOf lam) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ 1 + ρ - sOf lam := by linarith
    positivity
  -- the overlap is the product of the factors
  have hover : ∀ (τ : Fin M → Fin k) (u : Fin M → Walk b ℓ),
      overlap lam ρ (pathLetters x) (pathLetters fun i => (u i, τ i))
        = product c (List.ofFn fun i => (x i, τ i, List.ofFn (u i).2)) 0 0 := by
    intro τ u
    set L := List.ofFn fun i => (x i, τ i, List.ofFn (u i).2) with hL
    have h1 : pathLetters x = xletters L := by
      rw [pathLetters, xletters, List.flatMap_def, List.flatMap_def, hL, List.map_ofFn,
        List.map_ofFn]
      rfl
    have h2 : (pathLetters fun i => (u i, τ i)) = yletters L := by
      rw [pathLetters, yletters, List.flatMap_def, List.flatMap_def, hL, List.map_ofFn,
        List.map_ofFn]
      rfl
    have h0 : (Fin.append (0 : Site b) (0 : Fin k → ℤ) : Site (b + k)) = 0 := by
      funext i
      induction i using Fin.addCases <;> simp
    have h3 := prod_eq c L 0 0 0 0 rfl
    rw [h0, sub_zero, sub_zero] at h3
    rw [← h3, h1, h2]
    unfold overlap
    rw [edgesOf_eq, edgesOf_eq]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [fac_eq c (Iff.rfl : e ∈ edgesFrom 0 (xletters L) ↔ _)]
  -- the sum over the second path
  have hsum : ∑ y : Fin M → Seg b k ℓ, pathProb y * overlap lam ρ (pathLetters x) (pathLetters y)
      = ∑ τ : Fin M → Fin k, ∑ u : Fin M → Walk b ℓ,
          (∏ i, walkWeight b ℓ (u i))
            * product c (List.ofFn fun i => (x i, τ i, List.ofFn (u i).2)) 0 0 / (k : ℝ) ^ M := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun (u : Fin M → Walk b ℓ)
      (τ : Fin M → Fin k) => (∏ i, walkWeight b ℓ (u i))
        * product c (List.ofFn fun i => (x i, τ i, List.ofFn (u i).2)) 0 0 / (k : ℝ) ^ M)]
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun y => ?_
    have e1 : pathProb y = (∏ i, walkWeight b ℓ (y i).1) / (k : ℝ) ^ M := by
      have e2 : ∀ i, segWeight b k ℓ (y i) = walkWeight b ℓ (y i).1 / k := fun i => rfl
      simp only [pathProb, e2, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h1 := hover (fun i => (y i).2) (fun i => (y i).1)
    rw [e1, h1, div_mul_eq_mul_div]
    rfl
  rw [hsum, Finset.sum_div]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (average_le hb hc0 hZ M x τ 0 0) (by positivity)

end ArwThreshold
