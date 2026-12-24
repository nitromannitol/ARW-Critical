import FinalRotorPaths.RowsCardinal
import AlignedRotor.Comparison
import AlignedRotor.Deviation
import AlignedRotor.Outer

/-!
# Comparison sets are connected (`rowG0`, `rowG1`, `rowG2`)

`rowG0` is the comparison of two signed counts with an inequality of the inflows; its proof is that of
`AlignedRotor.Comparison_holds`, where the equality is used in one direction only.
`rowG1`: a component of `{u > u(· + w)}` which misses the source contradicts `rowG0`.
`rowG2`: the sets are connected through the source; for the visits, a site with visits one against none lies next to a
strict excess of departures.
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### The comparison with an inequality -/

theorem rowG0_holds : rowG0 := by
  intro R u v hL hac k S hne hsub hgt hbd
  -- the difference of the departure counts in direction `d` at `y`
  set Δ : Fin 4 → Z2 → ℤ := fun d y => dep d (u y) - dep d (v y + 4 * k) with hΔ
  have hΔin : ∀ d, ∀ y ∈ S, 0 ≤ Δ d y := fun d y hy =>
    sub_nonneg.2 (dep_mono d (hgt y hy).le)
  have hΔout : ∀ d, ∀ x ∈ S, x - step d ∉ S → Δ d (x - step d) ≤ 0 := by
    intro d x hx hn
    have e : x + step (d + 2) = x - step d := by rw [step_add_two, sub_eq_add_neg]
    have h := hbd x hx (d + 2) (by rwa [e])
    rw [e] at h
    exact sub_nonpos.2 (dep_mono d h)
  -- the inflows, summed over `S`
  have hin : ∑ x ∈ S, ∑ d, Δ d x ≤ ∑ x ∈ S, ∑ d, Δ d (x - step d) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h := hL x (hsub hx)
    unfold inflow at h
    simp only [hΔ, Finset.sum_sub_distrib, sum_dep, dep_add_four, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    omega
  -- in each direction, only the steps that stay in `S` can bring a positive difference
  have hdir : ∀ d, ∑ x ∈ S, Δ d (x - step d) ≤ ∑ y ∈ S with y + step d ∈ S, Δ d y := by
    intro d
    have h1 : ∑ x ∈ S, Δ d (x - step d) ≤ ∑ x ∈ S with x - step d ∈ S, Δ d (x - step d) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x - step d ∈ S)]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      exact hΔout d x hx.1 hx.2
    refine h1.trans_eq (Finset.sum_nbij' (fun x => x - step d) (fun y => y + step d) ?_ ?_ ?_ ?_ ?_)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, by simpa using hx.1⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by simpa using hy.1⟩
    · intro x _
      simp
    · intro y _
      simp
    · intro x _
      rfl
  -- hence no extra departure leaves `S`
  have hzero : ∀ d, ∀ y ∈ S, y + step d ∉ S → Δ d y = 0 := by
    have hsplit : ∀ d, ∑ y ∈ S, Δ d y
        = ∑ y ∈ S with y + step d ∈ S, Δ d y + ∑ y ∈ S with y + step d ∉ S, Δ d y := fun d =>
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have hnn : ∀ d, 0 ≤ ∑ y ∈ S with y + step d ∉ S, Δ d y := fun d =>
      Finset.sum_nonneg fun y hy => hΔin d y (Finset.mem_filter.1 hy).1
    have htot : ∑ d, ∑ y ∈ S with y + step d ∉ S, Δ d y ≤ 0 := by
      have h1 : ∑ d, ∑ y ∈ S, Δ d y ≤ ∑ d, ∑ x ∈ S, Δ d (x - step d) := by
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := S)]
        exact hin
      have h2 := h1.trans (Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hdir d)
      rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib] at h2
      omega
    intro d y hy hn
    have h0 : ∑ d, ∑ y ∈ S with y + step d ∉ S, Δ d y = 0 :=
      le_antisymm htot (Finset.sum_nonneg fun d _ => hnn d)
    have hd := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hnn d).1 h0 d (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hΔin d y (Finset.mem_filter.1 hy).1).1 hd y
      (Finset.mem_filter.2 ⟨hy, hn⟩)
  -- so the top arrows stay in `S`, and there is a cycle
  have htop : ∀ y ∈ S, topSite u y ∈ S := by
    intro y hy
    by_contra hn
    have h1 := hzero (topDir (u y)) y hy hn
    have h2 := dep_topDir_lt (hgt y hy)
    simp only [hΔ] at h1
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hit : ∀ n, (topSite u)^[n] x₀ ∈ S := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact htop _ ih
  have hpath : ∀ z ∈ S, ∀ n, Relation.TransGen (fun a b => a ∈ R ∧ b ∈ R ∧ b = topSite u a) z
      ((topSite u)^[n + 1] z) := by
    intro z hz
    have hz' : ∀ n, (topSite u)^[n] z ∈ S := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact htop _ ih
    have hstep : ∀ n, (topSite u)^[n] z ∈ R ∧ (topSite u)^[n + 1] z ∈ R ∧
        (topSite u)^[n + 1] z = topSite u ((topSite u)^[n] z) := fun n =>
      ⟨hsub (hz' n), hsub (hz' (n + 1)), Function.iterate_succ_apply' _ _ _⟩
    intro n
    induction n with
    | zero => exact Relation.TransGen.single (hstep 0)
    | succ n ih => exact ih.tail (hstep (n + 1))
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ (topSite u)^[i] x₀ = (topSite u)^[j] x₀ := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨_, hit n⟩ : S)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i, j, h', congrArg Subtype.val h⟩
    · exact ⟨j, i, h', (congrArg Subtype.val h).symm⟩
  have h := hpath _ (hit i) (j - i - 1)
  rw [← Function.iterate_add_apply, show j - i - 1 + 1 + i = j by omega, ← heq] at h
  exact hac _ h

/-! ### The aggregate -/

private theorem cmp_adj_step (x : Z2) (d : Fin 4) : (zd 2).Adj x (x + step d) := by
  rw [zd_adj_iff, Fin.sum_univ_two]
  fin_cases d <;> simp [step]

private theorem cmp_adj_symm {x y : Z2} (h : (zd 2).Adj x y) : (zd 2).Adj y x := by
  rw [zd_adj_iff] at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

/-- A site that fired is occupied. -/
private theorem cmp_mem_of_pos {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) {x : Z2} (hx : 0 < u x) : x ∈ A := by
  obtain ⟨l, hl, hc, hA, hv⟩ := hagg
  rw [hv] at hx
  have h := Deviation.one_le_moveList alignedStack l _ (init_single_nonneg n) hl x (Or.inl (List.count_pos_iff.1 hx))
  rw [hA]
  exact le_antisymm (hc x) h

private theorem cmp_finite_fired {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : {x | 0 < u x}.Finite := by
  obtain ⟨l, -, -, -, hv⟩ := hagg
  refine l.toFinset.finite_toSet.subset fun x hx => ?_
  rw [Set.mem_setOf_eq, hv] at hx
  exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.count_pos_iff.1 hx))

private theorem cmp_inflow_shift (u : Z2 → ℤ) (w x : Z2) : inflow (fun y => u (y + w)) x = inflow u (x + w) := by
  unfold inflow
  beta_reduce
  simp only [sub_add_eq_add_sub]

theorem rowG1_of (hG0 : rowG0) : rowG1 := by
  intro n A u hagg w x hx
  by_contra h0
  -- the sites which are joined to `x` inside the comparison set
  set C : Set Z2 := {y | Relation.ReflTransGen (fun a b => u (b + w) < u b ∧ (zd 2).Adj a b) x y} with hC
  have hCgt : ∀ y ∈ C, u (y + w) < u y := by
    intro y hy
    rcases Relation.ReflTransGen.cases_tail hy with h | ⟨z, -, h⟩
    · rw [h]
      exact hx
    · exact h.1
  have hCpos : C ⊆ {y | 0 < u y} := fun y hy => (Nat.zero_le _).trans_lt (hCgt y hy)
  have hfin : C.Finite := (cmp_finite_fired hagg).subset hCpos
  have hmem : ∀ y, y ∈ hfin.toFinset ↔ y ∈ C := fun y => hfin.mem_toFinset
  refine hG0 hfin.toFinset (fun y => (u y : ℤ)) (fun y => (u (y + w) : ℤ)) ?_ ?_ 0 hfin.toFinset
    ⟨x, (hmem x).2 Relation.ReflTransGen.refl⟩ (Finset.Subset.refl _) ?_ ?_
  · intro y hy
    have hyC := (hmem y).1 hy
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyC)
    have h1 := AggregateInflow_holds n A u hagg y
    have h2 := AggregateInflow_holds n A u hagg (y + w)
    have h3 := cmp_inflow_shift (fun z => (u z : ℤ)) w y
    beta_reduce at h3
    rw [h3, h1, h2, Set.indicator_of_mem (cmp_mem_of_pos hagg (hCpos hyC)), if_neg hy0]
    have h4 : A.indicator (fun _ => (1 : ℤ)) (y + w) ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
    split_ifs <;> omega
  · intro z hz
    refine AggregateAcyclic_holds n A u hagg z (Relation.TransGen.mono ?_ z z hz)
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨hCpos ((hmem a).1 ha), hCpos ((hmem b).1 hb), hab⟩
  · intro y hy
    have := hCgt y ((hmem y).1 hy)
    omega
  · intro y hy d hn
    by_contra hlt
    refine hn ((hmem _).2 (Relation.ReflTransGen.tail ((hmem y).1 hy) ⟨?_, cmp_adj_step y d⟩))
    beta_reduce at hlt
    omega

/-! ### Connected through the source -/

/-- A path inside `S` which starts in `S` can be run backwards. -/
private theorem cmp_reverse {S : Set Z2} {x y : Z2} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun a b => b ∈ S ∧ (zd 2).Adj a b) x y) :
    y ∈ S ∧ Relation.ReflTransGen (fun a b => b ∈ S ∧ (zd 2).Adj a b) y x := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail _ h ih => exact ⟨h.1, Relation.ReflTransGen.head ⟨ih.1, cmp_adj_symm h.2⟩ ih.2⟩

private theorem cmp_connected {S : Set Z2}
    (h : ∀ x ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ (zd 2).Adj a b) x 0) : NNConnected S :=
  fun x hx y hy => (h x hx).trans (cmp_reverse hy (h y hy)).2

theorem rowG2_of (hG1 : rowG1) : rowG2 := by
  intro n A u hagg
  refine ⟨fun w => cmp_connected fun x hx => hG1 n A u hagg w x hx, fun w => cmp_connected ?_⟩
  have hvis1 : ∀ y ∈ A, visits A u y = u y + 1 := fun y hy => by
    unfold visits
    rw [Set.indicator_of_mem hy, Pi.one_apply]
  have hvis0 : ∀ y ∉ A, visits A u y = u y := fun y hy => by
    unfold visits
    rw [Set.indicator_of_notMem hy, add_zero]
  have hvisle : ∀ y, visits A u y ≤ u y + 1 := fun y => by
    by_cases hy : y ∈ A
    · exact (hvis1 y hy).le
    · exact (hvis0 y hy).le.trans (Nat.le_succ _)
  -- a strict excess of departures is one of visits
  have hsub : ∀ y, u (y + w) < u y → visits A u (y + w) < visits A u y := by
    intro y hy
    rw [hvis1 y (cmp_mem_of_pos hagg ((Nat.zero_le _).trans_lt hy))]
    exact (hvisle _).trans_lt (Nat.add_lt_add_right hy 1)
  have hjoin : ∀ y, u (y + w) < u y →
      Relation.ReflTransGen (fun a b => b ∈ {x | visits A u (x + w) < visits A u x} ∧ (zd 2).Adj a b) y 0 := by
    intro y hy
    refine Relation.ReflTransGen.mono ?_ y 0 (hG1 n A u hagg w y hy)
    rintro a b ⟨hb, hab⟩
    exact ⟨hsub b hb, hab⟩
  intro x hx
  rw [Set.mem_setOf_eq] at hx
  by_cases hlt : u (x + w) < u x
  · exact hjoin x hlt
  by_cases hx0 : x = 0
  · rw [hx0]
  -- otherwise the visits are one at `x` and none at `x + w`
  have hxA : x ∈ A := by
    by_contra h
    rw [hvis0 x h] at hx
    have : u (x + w) ≤ visits A u (x + w) := Nat.le_add_right _ _
    omega
  have hwA : x + w ∉ A := by
    intro h
    rw [hvis1 x hxA, hvis1 _ h] at hx
    omega
  have hw0 : u (x + w) = 0 := by
    by_contra h
    exact hwA (cmp_mem_of_pos hagg (Nat.pos_of_ne_zero h))
  -- so some incoming count is larger at `x`, and the neighbour is a strict excess of departures
  have h1 := AggregateInflow_holds n A u hagg x
  have h2 := AggregateInflow_holds n A u hagg (x + w)
  rw [Set.indicator_of_mem hxA, if_neg hx0] at h1
  rw [Set.indicator_of_notMem hwA] at h2
  unfold inflow at h1 h2
  beta_reduce at h1 h2
  have h3 : ∑ d : Fin 4, dep d (u (x + w - step d) : ℤ) < ∑ d : Fin 4, dep d (u (x - step d) : ℤ) := by
    split_ifs at h2 <;> omega
  obtain ⟨d, -, hd⟩ := Finset.exists_lt_of_sum_lt h3
  have hy : u (x - step d + w) < u (x - step d) := by
    by_contra hle
    refine absurd (dep_mono d (show (u (x - step d) : ℤ) ≤ (u (x + w - step d) : ℤ) from ?_)) (not_le.2 hd)
    rw [sub_add_eq_add_sub] at hle
    omega
  refine Relation.ReflTransGen.head ⟨hsub _ hy, ?_⟩ (hjoin _ hy)
  have h := cmp_adj_symm (cmp_adj_step (x - step d) d)
  rwa [sub_add_cancel] at h

end FinalRotors

#print axioms FinalRotors.rowG0_holds
#print axioms FinalRotors.rowG1_of
#print axioms FinalRotors.rowG2_of
