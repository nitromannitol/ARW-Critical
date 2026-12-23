/-
Symmetry in final rotors: a periodic integer circulation is a sum of simple cycles of the
torus that go with its signs.

Proof. The torus `ℤ²/qℤ²` is finite. As long as some arc is positive, every head of a positive arc has a positive
arc leaving it, so following positive arcs closes up into a simple cycle; taking its unit flow away lowers
`Σ |A|` over one period.
-/
import FinalRotors.C

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace X4a

/-! ### The torus -/

/-- `z ↦ qz`. -/
def mulHom (q : Z2) : Z2 →+ Z2 where
  toFun := mulG q
  map_zero' := by
    ext i
    fin_cases i <;> simp [mulG]
  map_add' a b := by
    ext i
    fin_cases i <;> simp [mulG] <;> ring

abbrev V (q : Z2) := Z2 ⧸ (mulHom q).range

lemma mk_eq_iff {q x y : Z2} : (x : V q) = (y : V q) ↔ ∃ z, x = y + mulG q z := by
  rw [eq_comm, QuotientAddGroup.eq]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : mulG q z = -y + x := hz
    exact ⟨z, by rw [hz', add_neg_cancel_left]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, show mulG q z = -y + x by rw [hz, neg_add_cancel_left]⟩

lemma finite_V {q : Z2} (hq : q ≠ 0) : Finite (V q) := by
  set N : ℤ := q 0 * q 0 + q 1 * q 1 with hN
  have hN0 : 0 < N := by
    have h : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hq
      ext i
      fin_cases i
      · exact hc.1
      · exact hc.2
    rcases h with h | h
    · have := mul_self_pos.2 h
      have := mul_self_nonneg (q 1)
      omega
    · have := mul_self_pos.2 h
      have := mul_self_nonneg (q 0)
      omega
  have : Finite (Set.Ico (0 : ℤ) N) := (Set.finite_Ico _ _).to_subtype
  refine Finite.of_surjective (fun p : Set.Ico (0 : ℤ) N × Set.Ico (0 : ℤ) N => ((![p.1.1, p.2.1] : Z2) : V q)) ?_
  intro v
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  refine ⟨(⟨x 0 % N, Int.emod_nonneg _ hN0.ne', Int.emod_lt_of_pos _ hN0⟩,
    ⟨x 1 % N, Int.emod_nonneg _ hN0.ne', Int.emod_lt_of_pos _ hN0⟩), ?_⟩
  refine (mk_eq_iff.2 ⟨![q 0 * (x 0 / N) + q 1 * (x 1 / N), q 0 * (x 1 / N) - q 1 * (x 0 / N)], ?_⟩).symm
  have h0 := Int.emod_add_mul_ediv (x 0) N
  have h1 := Int.emod_add_mul_ediv (x 1) N
  ext i
  fin_cases i
  · simp [mulG]
    linear_combination -h0 + (x 0 / N) * hN
  · simp [mulG]
    linear_combination -h1 + (x 1 / N) * hN

lemma per_eq {q : Z2} {A : Fin 2 → Z2 → ℝ} (hA : Periodic q A) (i : Fin 2) {x y : Z2} (h : (x : V q) = y) :
    A i x = A i y := by
  obtain ⟨z, rfl⟩ := mk_eq_iff.1 h
  exact hA i y z

lemma mk_add_congr {q x y : Z2} (s : Z2) (h : (x : V q) = y) : ((x + s : Z2) : V q) = ((y + s : Z2) : V q) := by
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, h]

lemma mk_add_iff {q x y : Z2} (s : Z2) : ((x + s : Z2) : V q) = ((y + s : Z2) : V q) ↔ (x : V q) = y := by
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
  exact add_left_inj _

lemma mk_sub_congr {q x y : Z2} (s : Z2) (h : (x : V q) = y) : ((x - s : Z2) : V q) = ((y - s : Z2) : V q) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact mk_add_congr _ h

lemma stepVal_per {q : Z2} {A : Fin 2 → Z2 → ℝ} (hA : Periodic q A) {x y : Z2} (h : (x : V q) = y) (e : Fin 4) :
    stepVal A x e = stepVal A y e := by
  unfold stepVal
  split_ifs
  · exact per_eq hA 0 h
  · exact per_eq hA 1 h
  · rw [per_eq hA 0 (mk_sub_congr _ h)]
  · rw [per_eq hA 1 (mk_sub_congr _ h)]

/-! ### Steps -/

lemma step_zero : step (0 : Fin 4) = unitStep 0 := by decide
lemma step_one : step (1 : Fin 4) = unitStep 1 := by decide
lemma step_two : step (2 : Fin 4) = -unitStep 0 := by decide
lemma step_three : step (3 : Fin 4) = -unitStep 1 := by decide

lemma fin4_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  revert e
  decide

lemma sv0 (F : Fin 2 → Z2 → ℝ) (x : Z2) : stepVal F x 0 = F 0 x := rfl
lemma sv1 (F : Fin 2 → Z2 → ℝ) (x : Z2) : stepVal F x 1 = F 1 x := rfl
lemma sv2 (F : Fin 2 → Z2 → ℝ) (x : Z2) : stepVal F x 2 = -F 0 (x - unitStep 0) := rfl
lemma sv3 (F : Fin 2 → Z2 → ℝ) (x : Z2) : stepVal F x 3 = -F 1 (x - unitStep 1) := rfl

lemma stepVal_rev (F : Fin 2 → Z2 → ℝ) (x : Z2) (e : Fin 4) : stepVal F (x + step e) (e + 2) = -stepVal F x e := by
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 4) + 2 = 2 by decide, sv2, sv0, step_zero, add_sub_cancel_right]
  · rw [show (1 : Fin 4) + 2 = 3 by decide, sv3, sv1, step_one, add_sub_cancel_right]
  · rw [show (2 : Fin 4) + 2 = 0 by decide, sv0, sv2, step_two, neg_neg, ← sub_eq_add_neg]
  · rw [show (3 : Fin 4) + 2 = 1 by decide, sv1, sv3, step_three, neg_neg, ← sub_eq_add_neg]

lemma sum_stepVal (F : Fin 2 → Z2 → ℝ) (x : Z2) : ∑ e : Fin 4, stepVal F x e = divg F x := by
  rw [Fin.sum_univ_four, sv0, sv1, sv2, sv3, divg, Fin.sum_univ_two]
  ring

/-! ### The unit flow of a cycle -/

variable {q h : Z2}

open Classical in
lemma flow_eq (c : TorusCycle q h) (i : Fin 2) (y : Z2) :
    c.flow i y = ∑ n ∈ Finset.range c.len,
      ((if (c.x n : V q) = y ∧ c.d n = ![(0 : Fin 4), 1] i then (1 : ℝ) else 0)
        - (if (c.x (n + 1) : V q) = y ∧ c.d n = ![(2 : Fin 4), 3] i then 1 else 0)) := by
  unfold TorusCycle.flow
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  congr 1
  · exact if_congr (and_congr_left' mk_eq_iff.symm) rfl rfl
  · exact if_congr (and_congr_left' mk_eq_iff.symm) rfl rfl

lemma flow_periodic (c : TorusCycle q h) : Periodic q c.flow := by
  intro i x z
  have e : ((x + mulG q z : Z2) : V q) = x := mk_eq_iff.2 ⟨z, rfl⟩
  rw [flow_eq, flow_eq, e]

/-- The class of the end of the walk is that of its start, so a sum over the heads is a sum over the tails. -/
lemma sum_shift (c : TorusCycle q h) (g : V q → ℝ) :
    ∑ n ∈ Finset.range c.len, g (c.x (n + 1)) = ∑ n ∈ Finset.range c.len, g (c.x n) := by
  have e : (c.x c.len : V q) = c.x 0 := by
    refine mk_eq_iff.2 ⟨h, ?_⟩
    have := c.winding 0
    rwa [Nat.zero_add] at this
  have h1 := Finset.sum_range_succ (fun n => g (c.x n)) c.len
  have h2 := Finset.sum_range_succ' (fun n => g (c.x n)) c.len
  rw [e] at h1
  linarith

open Classical in
/-- The flow along the step `e` from `y`: the passages that leave `y` that way, less those that arrive by it. -/
lemma stepVal_flow (c : TorusCycle q h) (y : Z2) (e : Fin 4) :
    stepVal c.flow y e = ∑ n ∈ Finset.range c.len,
      ((if (c.x n : V q) = y ∧ c.d n = e then (1 : ℝ) else 0)
        - (if (c.x (n + 1) : V q) = y ∧ c.d n = e + 2 then 1 else 0)) := by
  -- the two steps back, as the steps forward seen from the other end
  have back : ∀ (i : Fin 2) (f b : Fin 4), step f = unitStep i → step b = -unitStep i →
      ![(0 : Fin 4), 1] i = f → ![(2 : Fin 4), 3] i = b →
      -c.flow i (y - unitStep i) = ∑ n ∈ Finset.range c.len,
        ((if (c.x n : V q) = y ∧ c.d n = b then (1 : ℝ) else 0)
          - (if (c.x (n + 1) : V q) = y ∧ c.d n = f then 1 else 0)) := by
    intro i f b hf hb e0 e2
    rw [flow_eq, ← Finset.sum_neg_distrib, e0, e2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [neg_sub]
    congr 1
    · refine if_congr (and_congr_left fun hd => ?_) rfl rfl
      rw [c.next n, hd, hb, ← sub_eq_add_neg]
      constructor
      · intro a
        have := mk_add_congr (q := q) (unitStep i) a
        rwa [sub_add_cancel, sub_add_cancel] at this
      · exact mk_sub_congr _
    · refine if_congr (and_congr_left fun hd => ?_) rfl rfl
      rw [c.next n, hd, hf]
      constructor
      · intro a
        have := mk_add_congr (q := q) (unitStep i) a
        rwa [sub_add_cancel] at this
      · intro a
        have := mk_sub_congr (q := q) (unitStep i) a
        rwa [add_sub_cancel_right] at this
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · rw [sv0, flow_eq, show (0 : Fin 4) + 2 = 2 by decide]
    rfl
  · rw [sv1, flow_eq, show (1 : Fin 4) + 2 = 3 by decide]
    rfl
  · rw [sv2, show (2 : Fin 4) + 2 = 0 by decide]
    exact back 0 0 2 step_zero step_two rfl rfl
  · rw [sv3, show (3 : Fin 4) + 2 = 1 by decide]
    exact back 1 1 3 step_one step_three rfl rfl

open Classical in
lemma flow_divg (c : TorusCycle q h) (y : Z2) : divg c.flow y = 0 := by
  rw [← sum_stepVal]
  simp only [stepVal_flow]
  rw [Finset.sum_comm]
  have key : ∀ n, ∑ e : Fin 4, ((if (c.x n : V q) = y ∧ c.d n = e then (1 : ℝ) else 0)
        - (if (c.x (n + 1) : V q) = y ∧ c.d n = e + 2 then 1 else 0))
      = (if (c.x n : V q) = y then 1 else 0) - (if (c.x (n + 1) : V q) = y then 1 else 0) := by
    intro n
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
    · have : ∀ e : Fin 4, c.d n = e + 2 ↔ c.d n - 2 = e := fun e => sub_eq_iff_eq_add.symm
      simp only [this, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const_zero]
  simp only [key]
  rw [Finset.sum_sub_distrib, sum_shift c (fun v => if v = (y : V q) then (1 : ℝ) else 0), sub_self]

/-! ### A cycle that goes with the signs of `A` -/

variable {A : Fin 2 → Z2 → ℝ}

lemma exists_cycle (hq : q ≠ 0) (hA : Periodic q A) (hdiv : ∀ x, divg A x = 0)
    (hpos : ∃ x e, 0 < stepVal A x e) :
    ∃ (h : Z2) (c : TorusCycle q h), ∀ t, 0 < stepVal A (c.x t) (c.d t) := by
  classical
  have := finite_V hq
  have rep : ∀ x : Z2, (((x : V q).out : Z2) : V q) = x := fun x => QuotientAddGroup.out_eq' _
  set P : V q → Prop := fun v => ∃ e, 0 < stepVal A v.out e with hP
  set o : V q → Fin 4 := fun v => if hv : P v then hv.choose else 0 with ho
  set f : V q → V q := fun v => v + (step (o v) : V q) with hf
  have ospec : ∀ v, P v → 0 < stepVal A v.out (o v) := fun v hv => by
    simp only [ho, dif_pos hv]
    exact hv.choose_spec
  have outk : ∀ v : V q, ((v.out : Z2) : V q) = v := fun v => QuotientAddGroup.out_eq' v
  have closed : ∀ v, P v → P (f v) := by
    intro v hv
    have hpv := ospec v hv
    set y := v.out + step (o v) with hy
    have hfy : ((y : Z2) : V q) = f v := by rw [hy, QuotientAddGroup.mk_add, outk]
    have hneg : stepVal A y (o v + 2) < 0 := by
      rw [hy, stepVal_rev]
      linarith
    have : ∃ e, 0 < stepVal A y e := by
      by_contra hc
      rw [not_exists] at hc
      have h0 : ∑ e : Fin 4, stepVal A y e < ∑ _e : Fin 4, (0 : ℝ) :=
        Finset.sum_lt_sum (fun e _ => not_lt.1 (hc e)) ⟨o v + 2, Finset.mem_univ _, hneg⟩
      rw [sum_stepVal, hdiv, Finset.sum_const_zero] at h0
      exact lt_irrefl _ h0
    obtain ⟨e, he⟩ := this
    refine ⟨e, ?_⟩
    rwa [stepVal_per hA (show (((f v).out : Z2) : V q) = (y : V q) by rw [outk, hfy])]
  obtain ⟨x0, e0, h0⟩ := hpos
  have P0 : P (x0 : V q) := ⟨e0, by rwa [stepVal_per hA (rep x0)]⟩
  have Pit : ∀ (v : V q), P v → ∀ n, P (f^[n] v) := by
    intro v hv n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact closed _ ih
  -- a periodic point
  obtain ⟨w, hw, T, hT, hper⟩ : ∃ w, P w ∧ ∃ T, 0 < T ∧ Function.IsPeriodicPt f T w := by
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] (x0 : V q))
    have key : ∀ i j : ℕ, i < j → f^[i] (x0 : V q) = f^[j] (x0 : V q) →
        ∃ w, P w ∧ ∃ T, 0 < T ∧ Function.IsPeriodicPt f T w := by
      intro i j hij he
      refine ⟨f^[i] (x0 : V q), Pit _ P0 i, j - i, by omega, ?_⟩
      show f^[j - i] (f^[i] (x0 : V q)) = f^[i] (x0 : V q)
      rw [← Function.iterate_add_apply, show j - i + i = j by omega, ← he]
    rcases lt_or_gt_of_ne hij with a | a
    · exact key i j a he
    · exact key j i a he.symm
  set len := Function.minimalPeriod f w with hlen
  have len0 : 0 < len := hper.minimalPeriod_pos hT
  set x : ℕ → Z2 := fun n => Nat.rec w.out (fun m y => y + step (o (f^[m] w))) n with hx
  have xs : ∀ n, x (n + 1) = x n + step (o (f^[n] w)) := fun n => rfl
  have xc : ∀ n, ((x n : Z2) : V q) = f^[n] w := by
    intro n
    induction n with
    | zero => exact outk w
    | succ n ih =>
      rw [xs, QuotientAddGroup.mk_add, ih, Function.iterate_succ_apply']
  have fper : ∀ n, f^[n + len] w = f^[n] w := by
    intro n
    rw [Function.iterate_add_apply, hlen, Function.iterate_minimalPeriod]
  obtain ⟨h, hh⟩ : ∃ h, x len = x 0 + mulG q h := by
    refine mk_eq_iff.1 ?_
    rw [xc, xc]
    simpa using fper 0
  have wind : ∀ n, x (n + len) = x n + mulG q h := by
    intro n
    induction n with
    | zero => rw [Nat.zero_add, hh]
    | succ n ih =>
      rw [show n + 1 + len = n + len + 1 by omega, xs, xs, ih, fper, add_right_comm]
  refine ⟨h, ⟨len, len0, x, fun n => o (f^[n] w), xs, fun n => congrArg o (fper n), wind, ?_⟩, ?_⟩
  · intro n k hn hk hz
    have e : f^[n] w = f^[k] w := by rw [← xc, ← xc]; exact mk_eq_iff.2 hz
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hn) (Set.mem_Iio.2 hk) e
  · intro t
    show 0 < stepVal A (x t) (o (f^[t] w))
    have hP := Pit w hw t
    have h1 := ospec _ hP
    rwa [stepVal_per hA (show (((f^[t] w).out : Z2) : V q) = (x t : V q) by rw [outk, xc])] at h1

open Classical in
/-- A cycle that goes with the signs of `A` uses each edge at most once, and in the direction of `A`. -/
lemma flow_signs (c : TorusCycle q h) (hA : Periodic q A) (hc : ∀ t, 0 < stepVal A (c.x t) (c.d t))
    (i : Fin 2) (y : Z2) :
    c.flow i y = 0 ∨ (c.flow i y = 1 ∧ 0 < A i y) ∨ (c.flow i y = -1 ∧ A i y < 0) := by
  have hf : ∀ (i : Fin 2), stepVal A y (![(0 : Fin 4), 1] i) = A i y := by
    intro i
    fin_cases i <;> rfl
  have hb : ∀ (i : Fin 2), stepVal A (y + unitStep i) (![(2 : Fin 4), 3] i) = -A i y := by
    intro i
    fin_cases i
    · show -A 0 (y + unitStep 0 - unitStep 0) = _
      rw [add_sub_cancel_right]; rfl
    · show -A 1 (y + unitStep 1 - unitStep 1) = _
      rw [add_sub_cancel_right]; rfl
  have sb : ∀ i : Fin 2, step (![(2 : Fin 4), 3] i) = -unitStep i := by decide
  set F := (Finset.range c.len).filter fun n => (c.x n : V q) = y ∧ c.d n = ![(0 : Fin 4), 1] i with hF
  set B := (Finset.range c.len).filter fun n => (c.x (n + 1) : V q) = y ∧ c.d n = ![(2 : Fin 4), 3] i with hB
  have e : c.flow i y = (F.card : ℝ) - B.card := by
    rw [flow_eq, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have one : ∀ n < c.len, ∀ k < c.len, (c.x n : V q) = c.x k → n = k :=
    fun n hn k hk a => c.simple n k hn hk (mk_eq_iff.1 a)
  have F1 : F.card ≤ 1 := by
    refine Finset.card_le_one.2 fun n hn k hk => ?_
    rw [hF, Finset.mem_filter, Finset.mem_range] at hn hk
    exact one n hn.1 k hk.1 (hn.2.1.trans hk.2.1.symm)
  have B1 : B.card ≤ 1 := by
    refine Finset.card_le_one.2 fun n hn k hk => ?_
    rw [hB, Finset.mem_filter, Finset.mem_range] at hn hk
    refine one n hn.1 k hk.1 ?_
    have a := hn.2.1.trans hk.2.1.symm
    rw [c.next n, c.next k, hn.2.2, hk.2.2] at a
    exact (mk_add_iff _).1 a
  have Fpos : F.Nonempty → 0 < A i y := by
    rintro ⟨n, hn⟩
    rw [hF, Finset.mem_filter] at hn
    have := hc n
    rwa [stepVal_per hA hn.2.1, hn.2.2, hf] at this
  have Bneg : B.Nonempty → A i y < 0 := by
    rintro ⟨n, hn⟩
    rw [hB, Finset.mem_filter] at hn
    have h1 := hc n
    have h2 : (c.x n : V q) = ((y + unitStep i : Z2) : V q) := by
      have a := hn.2.1
      rw [c.next n, hn.2.2, sb, ← sub_eq_add_neg] at a
      have := mk_add_congr (q := q) (unitStep i) a
      rwa [sub_add_cancel] at this
    rw [stepVal_per hA h2, hn.2.2, hb] at h1
    linarith
  rcases F.eq_empty_or_nonempty with a | a <;> rcases B.eq_empty_or_nonempty with b | b
  · left
    rw [e, a, b]
    simp
  · right; right
    have : B.card = 1 := le_antisymm B1 (Finset.card_pos.2 b)
    refine ⟨?_, Bneg b⟩
    rw [e, a, this]
    simp
  · right; left
    have : F.card = 1 := le_antisymm F1 (Finset.card_pos.2 a)
    refine ⟨?_, Fpos a⟩
    rw [e, b, this]
    simp
  · exact absurd (Fpos a) (not_lt.2 (Bneg b).le)

open Classical in
/-- The first step of the walk is seen by the flow. -/
lemma flow_ne_zero (c : TorusCycle q h) (hA : Periodic q A) (hc : ∀ t, 0 < stepVal A (c.x t) (c.d t)) :
    ∃ i y, c.flow i y ≠ 0 := by
  by_contra hcon
  have z : ∀ i y, c.flow i y = 0 := fun i y => by
    by_contra a
    exact hcon ⟨i, y, a⟩
  have h0 : stepVal c.flow (c.x 0) (c.d 0) = 0 := by
    unfold stepVal
    split_ifs <;> simp [z]
  rw [stepVal_flow] at h0
  -- no passage arrives by the step that leaves first
  have nob : ∀ n, ¬ ((c.x (n + 1) : V q) = c.x 0 ∧ c.d n = c.d 0 + 2) := by
    rintro n ⟨a, b⟩
    have h1 := hc n
    have h2 : (c.x n : V q) = ((c.x 0 + step (c.d 0) : Z2) : V q) := by
      have s : ∀ e : Fin 4, step (e + 2) = -step e := by decide
      rw [c.next n, b, s, ← sub_eq_add_neg] at a
      have := mk_add_congr (q := q) (step (c.d 0)) a
      rwa [sub_add_cancel] at this
    rw [stepVal_per hA h2, b, stepVal_rev] at h1
    linarith [hc 0]
  simp only [nob, if_false, sub_zero] at h0
  rw [Finset.sum_boole] at h0
  have : 0 ∈ (Finset.range c.len).filter fun n => (c.x n : V q) = c.x 0 ∧ c.d n = c.d 0 := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨c.pos, rfl, rfl⟩
  have := Finset.card_pos.2 ⟨0, this⟩
  rw [Nat.cast_eq_zero] at h0
  omega

/-! ### Taking the cycles away one by one -/

lemma sum_get {α : Type*} (L : List α) (f : α → ℝ) : ∑ s : Fin L.length, f (L.get s) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ fun s : Fin (L.length + 1) => f ((a :: L).get s)

lemma decomp (hq : q ≠ 0) : ∀ (M : ℕ) (A : Fin 2 → Z2 → ℝ), Periodic q A → (∀ i x, ∃ n : ℤ, A i x = n) →
    (∀ x, divg A x = 0) →
    (∀ [Fintype (V q)], ∑ v : V q, ∑ i : Fin 2, (round (A i v.out)).natAbs = M) →
    ∃ L : List (Σ h : Z2, TorusCycle q h), (∀ i y, A i y = (L.map fun c => c.2.flow i y).sum) ∧
      ∀ c ∈ L, ∀ t, 0 < stepVal A (c.2.x t) (c.2.d t) := by
  have := finite_V hq
  have hfin : Fintype (V q) := Fintype.ofFinite _
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro A hA hint hdiv hM
    by_cases hpos : ∃ x e, 0 < stepVal A x e
    swap
    · refine ⟨[], fun i y => ?_, by simp⟩
      have np : ∀ x e, stepVal A x e ≤ 0 := fun x e => not_lt.1 fun a => hpos ⟨x, e, a⟩
      rw [List.map_nil, List.sum_nil]
      fin_cases i
      · have a : A 0 y ≤ 0 := np y 0
        have b := np (y + unitStep 0) 2
        rw [sv2, add_sub_cancel_right] at b
        show A 0 y = 0
        linarith
      · have a : A 1 y ≤ 0 := np y 1
        have b := np (y + unitStep 1) 3
        rw [sv3, add_sub_cancel_right] at b
        show A 1 y = 0
        linarith
    obtain ⟨h, c, hc⟩ := exists_cycle hq hA hdiv hpos
    set A' : Fin 2 → Z2 → ℝ := fun i x => A i x - c.flow i x with hA'
    have signs := flow_signs c hA hc
    have int1 : ∀ i x, ∃ n : ℤ, A' i x = n ∧ ∃ m : ℤ, A i x = m ∧ n.natAbs ≤ m.natAbs ∧
        (c.flow i x ≠ 0 → n.natAbs < m.natAbs) ∧ (0 < n → 0 < m) ∧ (n < 0 → m < 0) := by
      intro i x
      obtain ⟨m, hm⟩ := hint i x
      rcases signs i x with a | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨m, by simp only [hA', a, sub_zero, hm], m, hm, le_rfl, fun z => absurd a z, id, id⟩
      · rw [hm] at b
        have b' : 0 < m := by exact_mod_cast b
        refine ⟨m - 1, by simp only [hA', a, hm]; push_cast; ring, m, hm, by omega, fun _ => by omega,
          fun _ => b', fun _ => by omega⟩
      · rw [hm] at b
        have b' : m < 0 := by exact_mod_cast b
        refine ⟨m + 1, by simp only [hA', a, hm]; push_cast; ring, m, hm, by omega, fun _ => by omega,
          fun _ => by omega, fun _ => b'⟩
    have per' : Periodic q A' := fun i x z => by
      simp only [hA', hA i x z, flow_periodic c i x z]
    have hint' : ∀ i x, ∃ n : ℤ, A' i x = n := fun i x => (int1 i x).imp fun _ a => a.1
    have hdiv' : ∀ x, divg A' x = 0 := fun x => by
      have a := hdiv x
      have b := flow_divg c x
      unfold divg at a b ⊢
      simp only [hA', Fin.sum_univ_two] at a b ⊢
      linarith
    have le' : ∀ i x, (round (A' i x)).natAbs ≤ (round (A i x)).natAbs := by
      intro i x
      obtain ⟨n, e1, m, e2, le, -⟩ := int1 i x
      rw [e1, e2, round_intCast, round_intCast]
      exact le
    have lt' : ∑ v : V q, ∑ i : Fin 2, (round (A' i v.out)).natAbs < M := by
      obtain ⟨i0, y0, hne⟩ := flow_ne_zero c hA hc
      have e : (((y0 : V q).out : Z2) : V q) = y0 := QuotientAddGroup.out_eq' _
      have hne' : c.flow i0 (y0 : V q).out ≠ 0 := by
        rwa [per_eq (flow_periodic c) i0 e]
      rw [← hM]
      refine Finset.sum_lt_sum (fun v _ => Finset.sum_le_sum fun i _ => le' i _)
        ⟨(y0 : V q), Finset.mem_univ _, Finset.sum_lt_sum (fun i _ => le' i _) ⟨i0, Finset.mem_univ _, ?_⟩⟩
      obtain ⟨n, e1, m, e2, -, lt, -⟩ := int1 i0 (y0 : V q).out
      rw [e1, e2, round_intCast, round_intCast]
      exact lt hne'
    obtain ⟨L, hsum, hL⟩ := ih _ lt' A' per' hint' hdiv' (fun {inst} => by
      congr 1
      exact Finset.ext fun v => by simp)
    refine ⟨⟨h, c⟩ :: L, fun i y => ?_, fun c' hc' t => ?_⟩
    · rw [List.map_cons, List.sum_cons, ← hsum i y]
      simp only [hA']
      ring
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hc t
      · have pos := hL c' hc' t
        have up : ∀ i x, (0 < A' i x → 0 < A i x) ∧ (A' i x < 0 → A i x < 0) := by
          intro i x
          obtain ⟨n, e1, m, e2, -, -, p1, p2⟩ := int1 i x
          rw [e1, e2]
          exact ⟨fun a => by exact_mod_cast p1 (by exact_mod_cast a),
            fun a => by exact_mod_cast p2 (by exact_mod_cast a)⟩
        have upStep : ∀ x e, 0 < stepVal A' x e → 0 < stepVal A x e := by
          intro x e a
          rcases fin4_cases e with rfl | rfl | rfl | rfl
          · exact (up 0 x).1 a
          · exact (up 1 x).1 a
          · rw [sv2] at a ⊢
            exact neg_pos.2 ((up 0 _).2 (neg_pos.1 a))
          · rw [sv3] at a ⊢
            exact neg_pos.2 ((up 1 _).2 (neg_pos.1 a))
        exact upStep _ _ pos

end X4a

/-- An integer circulation is a sum of simple cycles (`cycleDecomp`). -/
theorem cycleDecomp_holds : cycleDecomp := by
  intro q hq A hA hint hdiv
  have := X4a.finite_V hq
  have hfin : Fintype (X4a.V q) := Fintype.ofFinite _
  obtain ⟨L, hsum, hpos⟩ := X4a.decomp hq (∑ v : X4a.V q, ∑ i : Fin 2, (round (A i v.out)).natAbs) A hA hint hdiv
    (fun {inst} => by
      congr 1
      exact Finset.ext fun v => by simp)
  refine ⟨L.length, fun s => (L.get s).1, fun s => (L.get s).2, fun i y => ?_, fun s t => ?_⟩
  · rw [hsum i y]
    exact (X4a.sum_get L fun c => c.2.flow i y).symm
  · exact hpos _ (List.get_mem _ _) t

#print axioms cycleDecomp_holds

end FinalRotors
