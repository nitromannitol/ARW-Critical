/-
The lower bound for `b` against an integer solenoidal field on a square, from the planar
observation on the square.
-/
import FinalRotors.CenStrip
import FinalRotors.PlanarObservation

namespace FinalRotors

open LaplacianGrowth hiding Z2
open AlignedRotor AlignedRotor.Circuit CenStrip

theorem cen_lower_holds : cen_lower := by
  obtain ⟨C0, h0⟩ := planarObservation_holds
  refine ⟨16 * max C0 0 + 2, fun u c l hl hac F M hF hdiv => ?_⟩
  set s := sq c l with hs
  set p : Z2 := fun k => c k - (l / 2 : ℕ) with hp
  set q : Z2 := fun k => c k - (l / 2 : ℕ) + l - 1 with hq
  have mems : ∀ x : Z2, x ∈ s ↔ x ∈ Set.Icc p q := by
    intro x
    rw [hs, mem_sq, X1a.mem_box, Fin.forall_fin_two]
    simp only [hp, hq]
    omega
  have hbox : boxAt (toC c) l = Set.Icc p q := by
    rw [← coe_sq]
    exact Set.ext mems
  have hpq : p ≤ q := by
    intro k
    simp only [hp, hq]
    omega
  rw [hbox] at hac
  obtain ⟨η, g, -, hE, hrim⟩ := h0 p q u hpq hac
  have inbox : ∀ x ∈ s, x ∈ boxAt (toC c) ((l : ℝ) + 3) := by
    intro x hx
    rw [← Finset.mem_coe, hs, coe_sq] at hx
    exact Cen.box_mono (by linarith) hx
  have Fb : ∀ i, ∀ x ∈ s, |F i x| ≤ M ∧ ∃ n : ℤ, F i x = n := fun i x hx => hF i x (inbox x hx)
  have M0 : 0 ≤ M := by
    have hne : s.Nonempty := by
      rw [hs, ← Finset.card_pos, card_sq]
      exact Nat.mul_pos hl hl
    obtain ⟨x, hx⟩ := hne
    exact le_trans (abs_nonneg _) (Fb 0 x hx).1
  have wide : ∀ x ∈ s, x ∈ Set.Icc (p - 1) (q + 1) := by
    intro x hx
    rw [mems, X1a.mem_box] at hx
    rw [X1a.mem_box]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  -- pointwise
  have point : ∀ i, ∀ x ∈ s,
      (if x + unitStep i ∈ s then (g (x + unitStep i) - g x) * F i x else 0)
        - (if x + unitStep i ∈ s then 0 else 3 / 4 * M)
        ≤ errField u i x * F i x + F i x ^ 2 / 2 := by
    intro i x hx
    obtain ⟨hFM, n, hn⟩ := Fb i x hx
    by_cases hy : x + unitStep i ∈ s
    · rw [if_pos hy, if_pos hy, sub_zero]
      have hmem : ((i, x) : Fin 2 × Z2) ∈ edges (p - 1) (q + 1) := mem_edges.2 ⟨wide _ hx, wide _ hy⟩
      have herr : errField u i x = errField (ringCounts p q u) i x := by
        have h : ∀ y ∈ Set.Icc p q, ringCounts p q u y = u y := fun y hy => if_pos (Finset.mem_Icc.2 hy)
        unfold errField cur
        rw [h x ((mems x).1 hx), h _ ((mems _).1 hy)]
      obtain ⟨hη, he⟩ := hE (i, x) hmem
      simp only at hη he
      rw [herr, he]
      have hnn : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
        have : |n| ≤ n ^ 2 := by
          by_cases h0 : n = 0
          · rw [h0]
            decide
          · have h1 : 1 ≤ |n| := Int.one_le_abs h0
            nlinarith [sq_abs n]
        exact_mod_cast this
      have hm : |η i x * F i x| = |(n : ℝ)| / 2 := by
        rw [abs_mul, hη, hn]
        ring
      have := (abs_le.1 hm.le).1
      rw [hn] at this ⊢
      nlinarith
    · rw [if_neg hy, if_neg hy, zero_sub]
      have h1 : |errField u i x * F i x| ≤ 3 / 4 * M := by
        rw [abs_mul]
        exact mul_le_mul (abs_errField_le_three_quarters _ _ _) hFM (abs_nonneg _) (by norm_num)
      have := (abs_le.1 h1).1
      nlinarith [sq_nonneg (F i x)]
  -- the two kinds of boundary lines
  have back : ∀ i, (s \ sq (c - unitStep i) l).card = l := by
    intro i
    have h := card_shift (c - unitStep i) l i
    rwa [sub_add_cancel] at h
  have memback : ∀ i x, x + unitStep i ∈ s ↔ x ∈ sq (c - unitStep i) l := by
    intro i x
    rw [hs, ← mem_shift (c := c - unitStep i) (i := i), sub_add_cancel]
  have memfore : ∀ i y, y - unitStep i ∈ s ↔ y ∈ sq (c + unitStep i) l := by
    intro i y
    rw [hs, ← mem_shift (c := c) (i := i), sub_add_cancel]
  -- the edges that leave the square
  have out : ∀ i, ∑ x ∈ s, (if x + unitStep i ∈ s then (0 : ℝ) else 3 / 4 * M) = l * (3 / 4 * M) := by
    intro i
    have e : s.filter (fun x => x + unitStep i ∉ s) = s \ sq (c - unitStep i) l := by
      ext x
      rw [Finset.mem_filter, Finset.mem_sdiff, memback]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, e, Finset.sum_const, back, nsmul_eq_mul]
  -- summation by parts
  set Dv : Z2 → ℝ := fun y => ∑ i, ((if y - unitStep i ∈ s then F i (y - unitStep i) else 0)
    - (if y + unitStep i ∈ s then F i y else 0)) with hDv
  have parts : ∑ x ∈ s, ∑ i, (if x + unitStep i ∈ s then (g (x + unitStep i) - g x) * F i x else 0)
      = ∑ y ∈ s, g y * Dv y := by
    simp only [hDv, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have shift : ∑ x ∈ s, (if x + unitStep i ∈ s then g (x + unitStep i) * F i x else 0)
        = ∑ y ∈ s, (if y - unitStep i ∈ s then g y * F i (y - unitStep i) else 0) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij' (· + unitStep i) (· - unitStep i) (fun x hx => ?_) (fun y hy => ?_)
        (fun x _ => add_sub_cancel_right _ _) (fun y _ => sub_add_cancel _ _) (fun x _ => ?_)
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.2, by rw [add_sub_cancel_right]; exact hx.1⟩
      · rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.2, by rw [sub_add_cancel]; exact hy.1⟩
      · rw [add_sub_cancel_right]
    have l1 : ∀ x, (if x + unitStep i ∈ s then (g (x + unitStep i) - g x) * F i x else 0)
        = (if x + unitStep i ∈ s then g (x + unitStep i) * F i x else 0)
          - (if x + unitStep i ∈ s then g x * F i x else 0) := fun x => by
      split <;> ring
    have r1 : ∀ y, g y * ((if y - unitStep i ∈ s then F i (y - unitStep i) else 0)
          - (if y + unitStep i ∈ s then F i y else 0))
        = (if y - unitStep i ∈ s then g y * F i (y - unitStep i) else 0)
          - (if y + unitStep i ∈ s then g y * F i y else 0) := fun y => by
      rw [mul_sub, mul_ite, mul_ite, mul_zero]
    simp only [l1, r1, Finset.sum_sub_distrib, shift]
  -- only the rim survives
  set rim : Finset Z2 := Finset.univ.biUnion fun i : Fin 2 => (s \ sq (c - unitStep i) l) ∪ (s \ sq (c + unitStep i) l)
    with hrimdef
  have rim_card : rim.card ≤ 4 * l := by
    refine Finset.card_biUnion_le.trans ?_
    have h : ∀ i : Fin 2, ((s \ sq (c - unitStep i) l) ∪ (s \ sq (c + unitStep i) l)).card ≤ 2 * l := fun i => by
      refine (Finset.card_union_le _ _).trans ?_
      rw [back, hs, card_shift']
      omega
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have rim_sub : rim ⊆ s := by
    intro y hy
    obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 hy
    rcases Finset.mem_union.1 h with h | h <;> exact (Finset.mem_sdiff.1 h).1
  have vanish : ∀ y ∈ s, y ∉ rim → g y * Dv y = 0 := by
    intro y hy hr
    have h : ∀ i : Fin 2, y - unitStep i ∈ s ∧ y + unitStep i ∈ s := by
      intro i
      refine ⟨(memfore i y).2 ?_, (memback i y).2 ?_⟩
      · by_contra hn
        exact hr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
          Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hy, hn⟩)⟩)
      · by_contra hn
        exact hr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hy, hn⟩)⟩)
    have hd := hdiv y (by rw [← coe_sq]; exact hy)
    have e : Dv y = -divg F y := by
      simp only [hDv, divg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [if_pos (h i).1, if_pos (h i).2, neg_sub]
    rw [e, hd, neg_zero, mul_zero]
  have bound : ∀ y ∈ rim, |g y * Dv y| ≤ max C0 0 * (4 * M) := by
    intro y hy
    have hys := rim_sub hy
    have hg : |g y| ≤ max C0 0 := by
      refine le_trans (hrim y ⟨wide y hys, fun hin => ?_⟩) (le_max_left _ _)
      obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 hy
      have hin' : ∀ k, p k < y k ∧ y k < q k := hin
      rcases Finset.mem_union.1 h with h | h
      · refine (Finset.mem_sdiff.1 h).2 ((memback i y).1 ((mems _).2 ?_))
        have a := hin' 0
        have b := hin' 1
        rw [X1a.mem_box]
        fin_cases i <;> simp [unitStep] <;> omega
      · refine (Finset.mem_sdiff.1 h).2 ((memfore i y).1 ((mems _).2 ?_))
        have a := hin' 0
        have b := hin' 1
        rw [X1a.mem_box]
        fin_cases i <;> simp [unitStep] <;> omega
    have hD : |Dv y| ≤ 4 * M := by
      have one : ∀ (x : Z2) (i : Fin 2) (P : Prop) [Decidable P], (P → x ∈ s) → |if P then F i x else 0| ≤ M := by
        intro x i P _ h
        split
        · exact (Fb i x (h ‹_›)).1
        · simpa using M0
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * M) fun i _ => ?_).trans_eq ?_
      · refine (abs_sub _ _).trans ?_
        have a := one (y - unitStep i) i (y - unitStep i ∈ s) id
        have b := one y i (y + unitStep i ∈ s) (fun _ => hys)
        linarith
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    rw [abs_mul]
    exact mul_le_mul hg hD (abs_nonneg _) (le_max_right _ _)
  have rimsum : -(16 * max C0 0 * M * l) ≤ ∑ y ∈ s, g y * Dv y := by
    rw [← Finset.sum_subset rim_sub vanish]
    have h : |∑ y ∈ rim, g y * Dv y| ≤ 16 * max C0 0 * M * l := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ bound).trans ?_
      rw [nsmul_eq_mul]
      have hc : (rim.card : ℝ) ≤ 4 * l := by exact_mod_cast rim_card
      refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (le_max_right _ _) (by linarith))).trans_eq ?_
      ring
    exact (abs_le.1 h).1
  -- the sum
  rw [sum_box, ← hs]
  have total := Finset.sum_le_sum fun x hx => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
    fun i _ => point i x hx
  simp only [Finset.sum_sub_distrib] at total
  rw [parts] at total
  have outs : ∑ x ∈ s, ∑ i : Fin 2, (if x + unitStep i ∈ s then (0 : ℝ) else 3 / 4 * M) = 2 * (l * (3 / 4 * M)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => out i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [outs] at total
  refine le_trans ?_ total
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have a : 0 ≤ (16 * max C0 0 + 2) * M ^ 2 * l := by
    have := le_max_right C0 0
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) l0
  have b : 0 ≤ M * l := mul_nonneg M0 l0
  nlinarith

end FinalRotors

#print axioms FinalRotors.cen_lower_holds
