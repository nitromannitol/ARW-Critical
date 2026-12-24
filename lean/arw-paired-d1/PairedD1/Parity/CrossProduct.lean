/-
The law of the sums of the crossing numbers of several walks, lines 1819-1823 of `paired.tex`.

First the law of one walk is read off from `CrossStep`, by induction on the number of sites and,
for a fixed number of sites, on the number of jumps to the left from the first one. Then the sum
over the walks is computed by induction on their number. Both use that the path weights of the
branching process add up: the paths from `a` and from `b`, added, have the weight of the paths
from `a + b`.
-/
import PairedD1.Parity.IterateConv
import PairedD1.Parity.BranchingCut
import Mathlib.Data.Pi.Interval

open MeasureTheory
open scoped ENNReal NNReal

namespace ArwPaired.Parity

/-! ### The convolution of the transition numbers -/

private lemma sum_multichoose (a b n : ℕ) :
    ∑ c ∈ Finset.range (n + 1), Nat.multichoose a c * Nat.multichoose b (n - c)
      = Nat.multichoose (a + b) n := by
  induction a generalizing n with
  | zero =>
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 n.succ_pos)]
    · simp
    · intro c _ hc
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
      simp [Nat.multichoose_zero_succ]
  | succ a iha =>
    induction n with
    | zero => simp
    | succ n ihn =>
      have h := iha (n + 1)
      rw [Finset.sum_range_succ'] at h
      rw [Finset.sum_range_succ']
      simp only [Nat.multichoose_succ_succ a, Nat.succ_sub_succ, add_mul, Finset.sum_add_distrib,
        Nat.multichoose_zero_right] at h ⊢
      rw [add_right_comm, h, ihn, Nat.add_right_comm a 1 b, Nat.multichoose_succ_succ (a + b)]

private lemma sum_offspring (a b n : ℕ) :
    ∑ c ∈ Finset.range (n + 1), offspring a c * offspring b (n - c) = offspring (a + b) n := by
  have h : ∀ c ∈ Finset.range (n + 1), offspring a c * offspring b (n - c)
      = ((Nat.multichoose a c * Nat.multichoose b (n - c) : ℕ) : ℝ≥0) / 2 ^ (a + b + n) := by
    intro c hc
    have hc' := Finset.mem_range.1 hc
    rw [IterateConv.offspring_eq, IterateConv.offspring_eq, div_mul_div_comm, ← pow_add,
      Nat.cast_mul, show a + c + (b + (n - c)) = a + b + n by omega]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, sum_multichoose,
    ← IterateConv.offspring_eq]

private lemma offspring_one (y : ℕ) : offspring 1 (y + 1) = 2⁻¹ * offspring 1 y := by
  rw [IterateConv.offspring_eq, IterateConv.offspring_eq, Nat.multichoose_one,
    Nat.multichoose_one, ← add_assoc, pow_succ]
  simp [mul_comm]

/-! ### Path weights -/

private lemma pathWeight_cons (r a : ℕ) (y : Fin (r + 1) → ℕ) :
    pathWeight (r + 1) (Fin.cons a y) = offspring a (y 0) * pathWeight r y := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  congr 1

private lemma pathWeight_start_zero (r : ℕ) (z : Fin (r + 1) → ℕ) (hz : z 0 = 0) :
    pathWeight r z = if z = 0 then 1 else 0 := by
  induction r with
  | zero =>
    have h : z = 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hz
    simp [h, pathWeight]
  | succ r ih =>
    obtain ⟨a, z', rfl⟩ : ∃ a z', z = Fin.cons a z' := ⟨_, _, (Fin.cons_self_tail z).symm⟩
    rw [Fin.cons_zero] at hz
    subst hz
    rw [pathWeight_cons, offspring_zero]
    by_cases h : z' 0 = 0
    · rw [ite_eq_left h, one_mul, ih z' h]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro rfl
        exact funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
      · intro hc
        exact funext fun i => by simpa using congrFun hc i.succ
    · rw [ite_eq_right h, zero_mul, ite_eq_right]
      intro hc
      exact h (by simpa using congrFun hc (Fin.succ 0))

/-- The paths from `a + b` are the sums of a path from `a` and a path from `b`. -/
private lemma sum_pathWeight (r a b : ℕ) (z : Fin (r + 1) → ℕ) (hz : z 0 = a + b) :
    ∑ y ∈ Finset.Iic z with y 0 = a, pathWeight r y * pathWeight r (z - y) = pathWeight r z := by
  induction r generalizing a b with
  | zero =>
    have h : (Finset.Iic z).filter (fun y => y 0 = a) = {fun _ => a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hy⟩
        exact funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hy
      · rintro rfl
        refine ⟨fun i => ?_, rfl⟩
        rw [Fin.fin_one_eq_zero i, hz]
        exact Nat.le_add_right a b
    rw [h]
    simp [pathWeight]
  | succ r ih =>
    obtain ⟨c, z', rfl⟩ : ∃ c z', z = Fin.cons c z' := ⟨_, _, (Fin.cons_self_tail z).symm⟩
    rw [Fin.cons_zero] at hz
    subst hz
    have hsub : ∀ y' : Fin (r + 1) → ℕ,
        (Fin.cons (a + b) z' : Fin (r + 2) → ℕ) - Fin.cons a y' = Fin.cons b (z' - y') := by
      intro y'
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    have h1 : ∑ y ∈ Finset.Iic (Fin.cons (a + b) z' : Fin (r + 2) → ℕ) with y 0 = a,
          pathWeight (r + 1) y * pathWeight (r + 1) (Fin.cons (a + b) z' - y)
        = ∑ y' ∈ Finset.Iic z', offspring a (y' 0) * offspring b (z' 0 - y' 0)
            * (pathWeight r y' * pathWeight r (z' - y')) := by
      symm
      refine Finset.sum_bij' (fun y' _ => Fin.cons a y') (fun y _ => Fin.tail y) ?_ ?_ ?_ ?_ ?_
      · intro y' hy'
        rw [Finset.mem_Iic] at hy'
        rw [Finset.mem_filter, Finset.mem_Iic]
        refine ⟨fun i => ?_, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hy' j
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_Iic] at hy
        rw [Finset.mem_Iic]
        exact fun j => by simpa [Fin.tail] using hy.1 j.succ
      · intro y' _
        exact Fin.tail_cons (α := fun _ => ℕ) a y'
      · intro y hy
        rw [Finset.mem_filter] at hy
        rw [← hy.2]
        exact Fin.cons_self_tail y
      · intro y' _
        rw [hsub, pathWeight_cons, pathWeight_cons, Pi.sub_apply, mul_mul_mul_comm]
    rw [h1, pathWeight_cons, ← sum_offspring, Finset.sum_mul,
      ← Finset.sum_fiberwise_of_maps_to (g := fun y' : Fin (r + 1) → ℕ => y' 0)
        (t := Finset.range (z' 0 + 1))
        (fun y' hy' => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Iic.1 hy' 0)))]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    rw [← ih c (z' 0 - c) z' (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    rw [(Finset.mem_filter.1 hy').2]

/-! ### One walk -/

private lemma crossLaw_zero_sites (x : Fin 1 → ℕ) : crossLaw 0 x = 0 := by
  have h : CrossEvent 0 x = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨T, hT, _⟩ => ?_
    rcases Nat.eq_zero_or_pos T with rfl | hpos
    · simpa [walkPos] using hT.1
    · have := hT.2 0 hpos
      simp [walkPos] at this
  rw [crossLaw, h, measure_empty]

private lemma crossLaw_eq (hs : CrossStep) (r : ℕ) (x : Fin (r + 1) → ℕ) :
    crossLaw r x = if x 0 = 1 ∧ x (Fin.last r) = 0 then (pathWeight r x : ℝ≥0∞) else 0 := by
  induction r with
  | zero =>
    rw [crossLaw_zero_sites, ite_eq_right]
    rintro ⟨h1, h0⟩
    rw [Fin.last_zero, h1] at h0
    exact one_ne_zero h0
  | succ r ih =>
    have key : ∀ (m : ℕ) (z : Fin (r + 1) → ℕ), z 0 = m → crossLaw (r + 1) (Fin.cons 1 z)
        = if z (Fin.last r) = 0 then ((offspring 1 (z 0) * pathWeight r z : ℝ≥0) : ℝ≥0∞)
          else 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro z hz
        have hsum : (∑' y : Fin (r + 1) → ℕ,
              if y ≤ z then crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (z - y)) else 0)
            = ∑ y ∈ Finset.Iic z, crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (z - y)) := by
          rw [tsum_eq_sum (s := Finset.Iic z)]
          · exact Finset.sum_congr rfl fun y hy => ite_eq_left (Finset.mem_Iic.1 hy)
          · exact fun y hy => ite_eq_right fun h => hy (Finset.mem_Iic.2 h)
        rw [hs r (Fin.cons 1 z), ite_eq_left (Fin.cons_zero (α := fun _ => ℕ) 1 z), Fin.tail_cons,
          hsum]
        rcases m with _ | n
        · have h0 : ∑ y ∈ Finset.Iic z, crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (z - y))
              = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            have hy0 : y 0 = 0 := by
              have : y 0 ≤ z 0 := Finset.mem_Iic.1 hy 0
              omega
            rw [ih y, ite_eq_right (by omega), zero_mul]
          rw [h0, mul_zero, add_zero, pathWeight_start_zero r z hz, hz]
          by_cases h : z = 0
          · subst h
            simp [IterateConv.offspring_eq]
          · simp [h]
        · have hne : z ≠ 0 := by
            rintro rfl
            simp at hz
          have h1 : ∑ y ∈ Finset.Iic z, crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (z - y))
              = if z (Fin.last r) = 0
                then ((offspring 1 n * pathWeight r z : ℝ≥0) : ℝ≥0∞) else 0 := by
            have hterm : ∀ y ∈ Finset.Iic z,
                crossLaw r y * crossLaw (r + 1) (Fin.cons 1 (z - y))
                  = if z (Fin.last r) = 0 then (if y 0 = 1 then
                      ((offspring 1 n * (pathWeight r y * pathWeight r (z - y)) : ℝ≥0) : ℝ≥0∞)
                      else 0) else 0 := by
              intro y hy
              have hle := Finset.mem_Iic.1 hy
              have hl : y (Fin.last r) ≤ z (Fin.last r) := hle (Fin.last r)
              rw [ih y]
              by_cases hy1 : y 0 = 1 ∧ y (Fin.last r) = 0
              · have hzy : (z - y) 0 = n := by
                  rw [Pi.sub_apply]
                  omega
                rw [ite_eq_left hy1, ihm n (Nat.lt_succ_self n) (z - y) hzy, hzy]
                have hlast : (z - y) (Fin.last r) = z (Fin.last r) := by
                  rw [Pi.sub_apply, hy1.2, Nat.sub_zero]
                rw [hlast]
                by_cases hzl : z (Fin.last r) = 0
                · rw [ite_eq_left hzl, ite_eq_left hzl, ite_eq_left hy1.1, ← ENNReal.coe_mul,
                    mul_left_comm]
                · rw [ite_eq_right hzl, ite_eq_right hzl, mul_zero]
              · rw [ite_eq_right hy1, zero_mul]
                split_ifs with hzl hy0
                · exact absurd ⟨hy0, by omega⟩ hy1
                · rfl
                · rfl
            rw [Finset.sum_congr rfl hterm]
            split_ifs with hzl
            · rw [← Finset.sum_filter, ← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum,
                sum_pathWeight r 1 n z (by omega)]
            · exact Finset.sum_const_zero
          rw [h1, ite_eq_right hne, mul_zero, zero_add, hz, offspring_one]
          split_ifs
          · rw [mul_assoc, ENNReal.coe_mul 2⁻¹, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
          · exact mul_zero _
    obtain ⟨c, z, rfl⟩ : ∃ c z, x = Fin.cons c z := ⟨_, _, (Fin.cons_self_tail x).symm⟩
    rw [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    by_cases hc : c = 1
    · subst hc
      rw [key (z 0) z rfl, pathWeight_cons]
      simp
    · rw [hs r (Fin.cons c z), ite_eq_right (by simpa using hc), ite_eq_right fun h => hc h.1]

/-! ### Several walks -/

private lemma crossSum_succ (r t : ℕ) (X : Fin (r + 1) → ℕ) :
    crossSum r (t + 1) X = ∑ y ∈ Finset.Iic X, crossLaw r y * crossSum r t (X - y) := by
  have h1 : crossSum r (t + 1) X = ∑' y : Fin (r + 1) → ℕ, ∑' x : Fin t → Fin (r + 1) → ℕ,
      if y + ∑ w, x w = X then crossLaw r y * ∏ w, crossLaw r (x w) else 0 := by
    rw [crossSum, ← (Fin.consEquiv fun _ : Fin (t + 1) => Fin (r + 1) → ℕ).tsum_eq,
      ENNReal.tsum_prod']
    refine tsum_congr fun y => tsum_congr fun x => ?_
    simp [Fin.consEquiv, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h2 : ∀ y : Fin (r + 1) → ℕ, (∑' x : Fin t → Fin (r + 1) → ℕ,
        if y + ∑ w, x w = X then crossLaw r y * ∏ w, crossLaw r (x w) else 0)
      = if y ≤ X then crossLaw r y * crossSum r t (X - y) else 0 := by
    intro y
    by_cases hy : y ≤ X
    · rw [ite_eq_left hy, crossSum, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [mul_ite, mul_zero]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        refine funext fun i => ?_
        have hi := congrFun h i
        rw [Pi.add_apply] at hi
        rw [Pi.sub_apply]
        omega
      · intro h
        refine funext fun i => ?_
        have hi := congrFun h i
        have hle : y i ≤ X i := hy i
        rw [Pi.sub_apply] at hi
        rw [Pi.add_apply]
        omega
    · rw [ite_eq_right hy]
      refine ENNReal.tsum_eq_zero.2 fun x => ite_eq_right fun h => hy ?_
      rw [← h]
      exact fun i => Nat.le_add_right _ _
  rw [h1, tsum_congr h2, tsum_eq_sum (s := Finset.Iic X)]
  · exact Finset.sum_congr rfl fun y hy => ite_eq_left (Finset.mem_Iic.1 hy)
  · exact fun y hy => ite_eq_right fun h => hy (Finset.mem_Iic.2 h)

/-- The sums of the crossing numbers of `t` walks have the law of a path of the branching process
from `t` which ends at `0`, given the law of one walk by its first step and its first return. -/
theorem CrossProduct_holds : CrossProduct := by
  intro hs r t X
  induction t generalizing X with
  | zero =>
    have h : crossSum r 0 X = if X = 0 then 1 else 0 := by
      rw [crossSum, tsum_eq_single (fun i : Fin 0 => i.elim0)]
      · simp [eq_comm]
      · exact fun x hx => absurd (Subsingleton.elim x _) hx
    rw [h]
    by_cases hX : X = 0
    · subst hX
      simp [pathWeight_start_zero]
    · rw [ite_eq_right hX]
      split_ifs with h0
      · rw [pathWeight_start_zero r X h0.1, ite_eq_right hX, ENNReal.coe_zero]
      · rfl
  | succ t ih =>
    rw [crossSum_succ]
    have hterm : ∀ y ∈ Finset.Iic X, crossLaw r y * crossSum r t (X - y)
        = if X 0 = t + 1 ∧ X (Fin.last r) = 0 then (if y 0 = 1 then
            ((pathWeight r y * pathWeight r (X - y) : ℝ≥0) : ℝ≥0∞) else 0) else 0 := by
      intro y hy
      have hle := Finset.mem_Iic.1 hy
      have h0 : y 0 ≤ X 0 := hle 0
      have hl : y (Fin.last r) ≤ X (Fin.last r) := hle (Fin.last r)
      rw [crossLaw_eq hs r y, ih (X - y)]
      simp only [Pi.sub_apply]
      by_cases hX : X 0 = t + 1 ∧ X (Fin.last r) = 0
      · rw [ite_eq_left hX]
        by_cases hy1 : y 0 = 1
        · rw [ite_eq_left (show y 0 = 1 ∧ y (Fin.last r) = 0 by omega),
            ite_eq_left (show X 0 - y 0 = t ∧ X (Fin.last r) - y (Fin.last r) = 0 by omega),
            ite_eq_left hy1, ENNReal.coe_mul]
        · rw [ite_eq_right (fun h => hy1 h.1), zero_mul, ite_eq_right hy1]
      · rw [ite_eq_right hX]
        split_ifs with h1 h2
        · exact absurd (show X 0 = t + 1 ∧ X (Fin.last r) = 0 by omega) hX
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hX
    · rw [← Finset.sum_filter, ← ENNReal.ofNNReal_finsetSum,
        sum_pathWeight r 1 t X (by omega)]
    · exact Finset.sum_const_zero

end ArwPaired.Parity
