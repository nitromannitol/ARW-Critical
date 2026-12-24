/-
The first steps of the proof of `prop:cardinal`: every site with all four neighbours in the aggregate has fired
(`rowK1`), and the three facts on such sites and on `F` that follow (`rowK3`). The other steps enter as hypotheses.
-/
import FinalRotorPaths.RowsCardinal
import FinalRotors.S1
import FinalRotors.S2
import FinalRotors.S3
import FinalRotors.S4
import AlignedRotor.Field
import AlignedRotor.Outer

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-- A departure count contributes nothing negative. -/
private theorem fired_dep_nonneg (d : Fin 4) (m : ℕ) : 0 ≤ dep d (m : ℤ) := by
  unfold dep
  fin_cases d <;> simp <;> omega

private theorem fired_dep_zero (d : Fin 4) : dep d 0 = 0 := by
  unfold dep
  fin_cases d <;> simp

/-- A site with positive inflow plus count has a neighbour which has fired. -/
private theorem fired_neighbor {u : Z2 → ℕ} {y : Z2} (h : 0 < inflow (fun z => (u z : ℤ)) y + (u y : ℤ)) :
    ∃ d : Fin 4, 0 < u (y - step d) := by
  by_contra hc
  have h0 : ∀ d : Fin 4, u (y - step d) = 0 := fun d => by
    by_contra h1
    exact hc ⟨d, Nat.pos_of_ne_zero h1⟩
  have hs : ∑ d : Fin 4, dep d (u (y - step d) : ℤ) = 0 :=
    Finset.sum_eq_zero fun d _ => by rw [h0 d]; exact fired_dep_zero d
  unfold inflow at h
  dsimp only at h
  rw [hs] at h
  omega

/-- The source has fired, once some site of the aggregate other than the source needs a particle. -/
private theorem fired_origin {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (H : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) {y : Z2} (hy : y ∈ A) (hy0 : y ≠ 0) :
    0 < u 0 := by
  by_contra hc
  have h0 : u 0 = 0 := by omega
  have hin := AggregateInflow_holds n A u H 0
  rw [if_pos rfl] at hin
  have hnn : 0 ≤ inflow (fun z => (u z : ℤ)) 0 := by
    unfold inflow
    dsimp only
    rw [h0, Nat.cast_zero, sub_zero]
    exact Finset.sum_nonneg fun d _ => fired_dep_nonneg d _
  have hn : n ≤ 1 := by
    have hle : A.indicator (fun _ => (1 : ℤ)) 0 ≤ 1 := by
      by_cases h : (0 : Z2) ∈ A
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; norm_num
    omega
  have hzero : ∀ z, u z ≤ 0 := by
    refine leastAction_counts_holds n A u H (fun _ => 0) fun z => ?_
    have hz : inflow (fun _ : Z2 => ((0 : ℕ) : ℤ)) z = 0 := by
      unfold inflow
      simp [fired_dep_zero]
    rw [hz]
    split <;> omega
  have hiny := AggregateInflow_holds n A u H y
  rw [if_neg hy0, Set.indicator_of_mem hy, sub_zero] at hiny
  have hu : ∀ z, u z = 0 := fun z => Nat.le_zero.1 (hzero z)
  have : inflow (fun z => (u z : ℤ)) y = 0 := by
    unfold inflow
    simp [hu, fired_dep_zero]
  omega

/-- A point of the lattice which is a convex combination of three sites of a lattice convex set is in it. -/
private theorem fired_mem_of_comb {S : Set Z2} (hS : LatticeConvex S) {x p q r : Z2}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (h0 : a * (p 0 : ℝ) + b * (q 0 : ℝ) + c * (r 0 : ℝ) = (x 0 : ℝ))
    (h1 : a * (p 1 : ℝ) + b * (q 1 : ℝ) + c * (r 1 : ℝ) = (x 1 : ℝ)) : x ∈ S := by
  refine hS x ?_
  have key := (convex_convexHull ℝ (toC '' S)).sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![a, b, c]) (z := ![toC p, toC q, toC r])
    (fun i _ => by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using hsum)
    (fun i _ => by
      fin_cases i
      · exact subset_convexHull ℝ _ ⟨p, hp, rfl⟩
      · exact subset_convexHull ℝ _ ⟨q, hq, rfl⟩
      · exact subset_convexHull ℝ _ ⟨r, hr, rfl⟩)
  have e : ∑ i : Fin 3, (![a, b, c]) i • (![toC p, toC q, toC r]) i = toC x := by
    rw [Fin.sum_univ_three]
    apply Complex.ext
    · simpa [toC] using h0
    · simpa [toC] using h1
  rwa [e] at key

/-- A nearest neighbour path inside `U` which starts below the ordinate `b` and meets no site of ordinate `b` ends
below `b`. -/
private theorem fired_below {U : Set Z2} {b : ℤ} (hb : ∀ z ∈ U, z 1 ≠ b) {p q : Z2}
    (hpath : Relation.ReflTransGen (fun a c => c ∈ U ∧ (zd 2).Adj a c) p q) (hp : p 1 < b) : q 1 < b := by
  induction hpath with
  | refl => exact hp
  | @tail a c _ hac ih =>
    obtain ⟨d, hd⟩ := Outer.exists_step_of_adj hac.2
    have h1 : c 1 ≤ a 1 + 1 := by
      rw [hd, Pi.add_apply]
      have : ∀ d : Fin 4, step d 1 ≤ 1 := by decide
      have := this d
      omega
    have h2 := hb c hac.1
    omega

/-- **K1.** Every site of `I_n` has fired. -/
theorem rowK1_of (hC1 : rowC1) (hF3 : rowF3) (hF4 : rowF4) (hG2 : rowG2) : rowK1 := by
  intro n A u H x hx
  by_contra hux
  have hux0 : u x = 0 := by omega
  have hU : LatticeConvex {y | 0 < u y} := hF4 n A u H
  have he0 : ∀ z : Z2, z ∈ A → z ≠ 0 → 0 < u 0 := fun z hz hz0 => fired_origin H hz hz0
  have hor : 0 < u 0 := by
    by_cases h : x = 0
    · refine he0 (x + step 0) (hx.2 0) ?_
      rw [h, zero_add]
      exact step_ne_zero 0
    · exact he0 x hx.1 h
  -- the fired sites of the row of `x` are strictly to its east
  have hwest : ∀ k : ℕ, 1 ≤ k → u (x - k • step 0) = 0 := by
    by_contra hc
    push Not at hc
    classical
    obtain ⟨hk1, hk2⟩ := Nat.find_spec hc
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hc = m + 1 := ⟨Nat.find hc - 1, by omega⟩
    rw [hm] at hk2
    set z := x - (m + 1) • step 0 with hz
    have hzu : 0 < u z := Nat.pos_of_ne_zero hk2
    have hnext : u (z + step 0) = 0 := by
      have e : z + step 0 = x - m • step 0 := by rw [hz, succ_nsmul]; abel
      rw [e]
      rcases Nat.eq_zero_or_pos m with h | h
      · simpa [h] using hux0
      · have := Nat.find_min hc (show m < Nat.find hc by omega)
        by_contra hne
        exact this ⟨h, hne⟩
    have hbad := (hF3 n A u H).2 z hzu hnext
    apply hbad
    have hend : z + (m + 1 + 1) • step 0 ∈ A := by
      have e : z + (m + 1 + 1) • step 0 = x + step 0 := by
        rw [hz, succ_nsmul _ (m + 1)]; abel
      rw [e]
      exact hx.2 0
    have h2 := (hC1 n A u H).1 z (used_mem H z hzu) (m + 1 + 1) hend 2 (by omega)
    rwa [two_nsmul, ← add_assoc] at h2
  have hxm : ∀ i j : ℤ, (x + ![i, j]) 0 = x 0 + i ∧ (x + ![i, j]) 1 = x 1 + j := fun i j => by simp
  -- the site `x - 1` is occupied, has not fired, and its particle came from the north or from the south
  have hw1 : x - step 0 = x + ![-1, 0] := by
    funext i; fin_cases i <;> simp [step, sub_eq_add_neg]
  have hwu : u (x + ![-1, 0]) = 0 := by
    have := hwest 1 le_rfl
    rwa [one_nsmul, hw1] at this
  have hwA : x + ![-1, 0] ∈ A := by
    have e : x + step 2 = x + ![-1, 0] := congrArg (x + ·) (by decide)
    exact e ▸ hx.2 2
  have hw0 : x + ![-1, 0] ≠ 0 := by
    intro h
    rw [h] at hwu
    omega
  obtain ⟨s, hs, hP⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 < u (x + ![-1, s]) := by
    have hin := AggregateInflow_holds n A u H (x + ![-1, 0])
    rw [if_neg hw0, Set.indicator_of_mem hwA, sub_zero] at hin
    obtain ⟨d, hd⟩ := fired_neighbor (u := u) (y := x + ![-1, 0]) (by rw [hin]; omega)
    fin_cases d
    · have e : x + ![-1, 0] - step 0 = x - 2 • step 0 := by rw [two_nsmul, ← hw1, sub_sub]
      change 0 < u (x + ![-1, 0] - step 0) at hd
      rw [e, hwest 2 (by omega)] at hd
      omega
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have e : x + ![-1, 0] - step 1 = x + ![-1, -1] := by
        rw [add_sub_assoc]; exact congrArg (x + ·) (by decide)
      change 0 < u (x + ![-1, 0] - step 1) at hd
      rwa [e] at hd
    · have e : x + ![-1, 0] - step 2 = x := by
        rw [add_sub_assoc, show (![-1, 0] : Z2) - step 2 = 0 by decide, add_zero]
      change 0 < u (x + ![-1, 0] - step 2) at hd
      rw [e, hux0] at hd
      omega
    · refine ⟨1, Or.inl rfl, ?_⟩
      have e : x + ![-1, 0] - step 3 = x + ![-1, 1] := by
        rw [add_sub_assoc]; exact congrArg (x + ·) (by decide)
      change 0 < u (x + ![-1, 0] - step 3) at hd
      rwa [e] at hd
  have hsR : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases hs with h | h <;> simp [h]
  -- the fired set is connected
  have hconn : NNConnected {y | 0 < u y} := by
    obtain ⟨F, hF⟩ : ∃ F : Finset Z2, ∀ y, 0 < u y → y ∈ F := by
      obtain ⟨l, _, _, _, rfl⟩ := H
      exact ⟨l.toFinset, fun y hy => List.mem_toFinset.2 (List.count_pos_iff.1 hy)⟩
    set M : ℤ := ∑ y ∈ F, |y 0| with hM
    have hbd : ∀ y ∈ F, |y 0| ≤ M := fun y hy =>
      Finset.single_le_sum (f := fun y : Z2 => |y 0|) (fun _ _ => abs_nonneg _) hy
    have hfar : ∀ y, 0 < u y → u (y + ![2 * M + 1, 0]) = 0 := by
      intro y hy
      by_contra hne
      have h1 := abs_le.1 (hbd y (hF y hy))
      have h2 := abs_le.1 (hbd _ (hF _ (Nat.pos_of_ne_zero hne)))
      have e : (y + ![2 * M + 1, 0]) 0 = y 0 + (2 * M + 1) := by simp
      rw [e] at h2
      omega
    have e : {y | u (y + ![2 * M + 1, 0]) < u y} = {y | 0 < u y} := by
      ext y
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h; omega
      · intro h; rw [hfar y h]; exact h
    exact e ▸ (hG2 n A u H).1 ![2 * M + 1, 0]
  -- two fired sites on the two sides of the row of `x` give a fired site of the row, east of `x`
  have hrow : ∀ p q : Z2, 0 < u p → 0 < u q → p 1 < x 1 → x 1 < q 1 →
      ∃ k : ℤ, 1 ≤ k ∧ 0 < u (x + ![k, 0]) := by
    intro p q hp hq hpx hqx
    have : ∃ z ∈ {y | 0 < u y}, z 1 = x 1 := by
      by_contra hc
      have hb : ∀ z ∈ {y | 0 < u y}, z 1 ≠ x 1 := fun z hz h => hc ⟨z, hz, h⟩
      have := fired_below hb (hconn p hp q hq) hpx
      omega
    obtain ⟨z, hz, hz1⟩ := this
    have ez : z = x + ![z 0 - x 0, 0] := by
      funext i; fin_cases i <;> simp [hz1]
    refine ⟨z 0 - x 0, ?_, ez ▸ hz⟩
    by_contra hk
    rcases eq_or_lt_of_le (show z 0 - x 0 ≤ 0 by omega) with h | h
    · have : z = x := by
        rw [ez, h]; funext i; fin_cases i <;> simp
      rw [this] at hz
      exact hux hz
    · have e : z = x - (x 0 - z 0).toNat • step 0 := by
        have hc : (((x 0 - z 0).toNat : ℕ) : ℤ) = x 0 - z 0 := Int.toNat_of_nonneg (by omega)
        funext i; fin_cases i
        · simp [step, hc]
        · simp [step, hz1]
      have := hwest (x 0 - z 0).toNat (by omega)
      rw [← e] at this
      exact absurd hz (by simp [this])
  -- the site `x - h`
  have hqA : x + ![0, -s] ∈ A := by
    rcases hs with rfl | rfl
    · have e : x + step 3 = x + ![0, -1] := congrArg (x + ·) (by decide)
      exact e ▸ hx.2 3
    · have e : x + step 1 = x + ![0, - -1] := congrArg (x + ·) (by decide)
      exact e ▸ hx.2 1
  -- two sites on opposite sides of the row
  have hrow' : ∀ t : ℤ, (t = 1 ∨ t = 2) → 0 < u (x + ![0, -(t * s)]) →
      ∃ k : ℤ, 1 ≤ k ∧ 0 < u (x + ![k, 0]) := by
    intro t ht hq
    rcases hs with rfl | rfl
    · refine hrow (x + ![0, -(t * 1)]) (x + ![-1, 1]) hq hP ?_ ?_
      · rw [(hxm _ _).2]; omega
      · rw [(hxm _ _).2]; omega
    · refine hrow (x + ![-1, -1]) (x + ![0, -(t * -1)]) hP hq ?_ ?_
      · rw [(hxm _ _).2]; omega
      · rw [(hxm _ _).2]; omega
  have hnot : x ∉ {y | 0 < u y} := hux
  by_cases hq0 : x + ![0, -s] = 0
  · -- `x - h` is the source
    have hQ : 0 < u (x + ![0, -s]) := by rw [hq0]; exact hor
    obtain ⟨k, hk, hZ⟩ := hrow' 1 (Or.inl rfl) (by rwa [one_mul])
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : (0 : ℝ) < 2 * k + 1 := by linarith
    refine hnot (fired_mem_of_comb hU (p := x + ![k, 0]) (q := x + ![0, -s]) (r := x + ![-1, s]) hZ hQ hP
      (1 / (2 * k + 1)) (k / (2 * k + 1)) (k / (2 * k + 1)) (by positivity)
      (div_nonneg (by linarith) hden.le) (div_nonneg (by linarith) hden.le) ?_ ?_ ?_)
    · field_simp; ring
    · simp only [(hxm _ _).1]; push_cast; field_simp; ring
    · simp only [(hxm _ _).2]; push_cast; field_simp; ring
  · -- `x - h` got no particle
    have hin := AggregateInflow_holds n A u H (x + ![0, -s])
    rw [if_neg hq0, Set.indicator_of_mem hqA, sub_zero] at hin
    obtain ⟨d, hd⟩ := fired_neighbor (u := u) (y := x + ![0, -s]) (by rw [hin]; omega)
    have hmid : ∀ i : ℤ, (i = 1 ∨ i = -1) → 0 < u (x + ![i, -s]) →
        ∀ m : Z2, 2 * m 0 = (x 0 + i) + (x 0 - 1) → m 1 = x 1 → u m ≠ 0 := by
      intro i _ hi m hm0 hm1 hm
      have hm' : m ∈ {y | 0 < u y} := by
        refine fired_mem_of_comb hU (p := x + ![i, -s]) (q := x + ![-1, s]) (r := x + ![i, -s]) hi hP hi
          (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num) ?_ ?_
        · have : (2 : ℝ) * m 0 = (x 0 + i) + (x 0 - 1) := by exact_mod_cast hm0
          simp only [(hxm _ _).1]; push_cast; linarith
        · simp only [(hxm _ _).2, hm1]; push_cast; ring
      exact absurd hm' (by simp [hm])
    have h2 : u (x + ![0, -(2 * s)]) = 0 := by
      by_contra hne
      have hQ : 0 < u (x + ![0, -(2 * s)]) := Nat.pos_of_ne_zero hne
      obtain ⟨k, hk, hZ⟩ := hrow' 2 (Or.inr rfl) hQ
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hden : (0 : ℝ) < 3 * k + 2 := by linarith
      refine hnot (fired_mem_of_comb hU (p := x + ![k, 0]) (q := x + ![0, -(2 * s)]) (r := x + ![-1, s]) hZ hQ hP
        (2 / (3 * k + 2)) (k / (3 * k + 2)) (2 * k / (3 * k + 2)) (by positivity)
        (div_nonneg (by linarith) hden.le) (div_nonneg (by linarith) hden.le) ?_ ?_ ?_)
      · field_simp; ring
      · simp only [(hxm _ _).1]; push_cast; field_simp; ring
      · simp only [(hxm _ _).2]; push_cast; field_simp; ring
    have hfin : ∀ z : Z2, z = x + ![0, -s] - step d → u z = 0 := by
      intro z hz
      have hdir : ∀ e : Fin 4, (![0, -s] : Z2) - step e = ![1, -s] ∨ (![0, -s] : Z2) - step e = ![-1, -s] ∨
          (![0, -s] : Z2) - step e = 0 ∨ (![0, -s] : Z2) - step e = ![0, -(2 * s)] := by
        rcases hs with rfl | rfl <;> decide
      have hv := hdir d
      have hcases : z = x + ![1, -s] ∨ z = x + ![-1, -s] ∨ z = x ∨ z = x + ![0, -(2 * s)] := by
        rw [hz, add_sub_assoc]
        rcases hv with h | h | h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (add_zero x)))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hcases with h | h | h | h
      · rw [h]
        by_contra hne
        refine hmid 1 (Or.inl rfl) (Nat.pos_of_ne_zero hne) x ?_ rfl hux0
        ring
      · rw [h]
        by_contra hne
        refine hmid (-1) (Or.inr rfl) (Nat.pos_of_ne_zero hne) (x + ![-1, 0]) ?_ ?_ hwu
        · rw [(hxm _ _).1]; ring
        · rw [(hxm _ _).2, add_zero]
      · rw [h]; exact hux0
      · rw [h]; exact h2
    rw [hfin _ rfl] at hd
    omega

/-- **K3.** The rotated site has fired at the interior exceptions, the divergence of `F` vanishes on `I_n`, and `F`
is carried by exceptions. -/
theorem rowK3_of (hK1 : rowK1) (hE1 : rowE1) (hH1 : rowH1) (hL1 : rowL1) : rowK3 := by
  intro n A u H
  have hfired : ∀ x ∈ inner4 A, 0 < u x := hK1 n A u H
  have hrot : ∀ x, rotCount A u x = u (mulI x) + A.indicator 1 (mulI x) := fun _ => rfl
  have hb := (rotCount_bounds_holds n A u H).1
  refine ⟨fun x hx => ⟨hfired x hx, ?_⟩, fun x hx hX => ?_, fun x hxA d hd => ?_⟩
  · have hwA : x - step 0 ∈ A := by
      have e : x + step 2 = x - step 0 := by
        funext i; fin_cases i <;> simp [step, sub_eq_add_neg]
      exact e ▸ hx.2 2
    have hJ : mulI (x - step 0) ∈ A :=
      (hE1 n A u H).2 (x - step 0) hwA (by rw [sub_add_cancel]; exact hx.1)
    have h := (hL1 A u).2.2 x
    have hsplit : divg (fun i y => (cur (fun z => (rotCount A u z : ℤ)) i y : ℝ) - cur (fun z => (u z : ℤ)) i y) x
        = divg (fun i y => (cur (fun z => (rotCount A u z : ℤ)) i y : ℝ)) x
          - divg (fun i y => (cur (fun z => (u z : ℤ)) i y : ℝ)) x := by
      unfold divg
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, divg_cur, divg_cur, inflow_rotCount_holds n A u H x, AggregateInflow_holds n A u H x] at h
    have e : x - ![1, 0] = x - step 0 := rfl
    rw [e, Set.indicator_of_mem hJ, Set.indicator_of_mem hx.1] at h
    have h0 : ((∑ d, diffF A u x d : ℤ) : ℝ) = 0 := by rw [h]; ring
    exact_mod_cast h0
  · have hJ : mulI x ∈ A := (hE1 n A u H).2 x hx.1 (hx.2 0)
    by_contra h0
    have h0' : u (mulI x) = 0 := by omega
    have h1 : rotCount A u x = 1 := by
      rw [hrot, h0', Set.indicator_of_mem hJ]; rfl
    have h2 := hfired x hx
    have h3 := (hb x).1
    have h4 : u x = 1 := by omega
    rcases (mem_exceptional_iff_holds n A u H x hx.1).1 hX with h | h
    · exact h hJ
    · apply h
      rw [h1, h4]
      norm_num
  · by_contra hX
    have h := (mem_exceptional_iff_holds n A u H x hxA).not.1 hX
    push Not at h
    have h1 := hb x
    have h2 : rotCount A u x = u x + 4 ∨ (rotCount A u x = u x ∧ x ∈ A) := by
      have := h.2
      rcases (show rotCount A u x = u x + 4 ∨ rotCount A u x = u x by omega) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h3, hxA⟩
    exact hd ((hH1 n A u H).1 x h2 d)

end FinalRotors

#print axioms FinalRotors.rowK1_of
#print axioms FinalRotors.rowK3_of
