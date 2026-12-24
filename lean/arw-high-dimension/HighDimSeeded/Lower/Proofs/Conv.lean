/-
Free deletions and conversions (`ConvStmt`). The path coefficients telescope to the difference of
`L(E, E, ∅)` and `L(S, E, ∅)`. The conversion coefficients give `L(F, F, ∅) - Q(F)` by
inclusion-exclusion, because almost surely some site of `F` is visited with `F` held if and only if
some site of `F` is visited with nothing held.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.TruncErr
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.StabExists

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

/-- The path coefficients telescope. -/
private lemma sum_pathC (L : Finset (Torus d n) → Finset (Torus d n) → ℝ)
    (S E : Finset (Torus d n)) (h : E ⊆ S) :
    ∑ x : Rel d n, pathC S E x * (L (x.1.erase x.2.2) x.2.1 - L x.1 x.2.1) = L E E - L S E := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hx : ∀ x, pathC S E x = (∑ j ∈ S \ E,
        ((if x = (S, E, j) then (1 : ℝ) else 0) + pathC (S.erase j) E x)) / (S \ E).card := by
      intro x
      rw [pathC, ← Finset.sum_attach (S \ E)]
    rcases (S \ E).eq_empty_or_nonempty with h0 | h0
    · have hSE : S = E := (Finset.sdiff_eq_empty_iff_subset.1 h0).antisymm h
      rw [Finset.sum_eq_zero fun x _ => by rw [hx x, h0]; simp, hSE, sub_self]
    have hs : ∀ j ∈ S \ E, ∑ x : Rel d n,
        ((if x = (S, E, j) then (1 : ℝ) else 0) + pathC (S.erase j) E x) *
          (L (x.1.erase x.2.2) x.2.1 - L x.1 x.2.1) = L E E - L S E := by
      intro j hj
      obtain ⟨hjS, hjE⟩ := Finset.mem_sdiff.1 hj
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [ih _ (Finset.erase_ssubset hjS)
        fun i hi => Finset.mem_erase.2 ⟨fun e => hjE (e ▸ hi), h hi⟩]
      ring
    rw [Finset.sum_congr rfl fun x _ => by rw [hx x, div_mul_eq_mul_div, Finset.sum_mul],
      ← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 h0))

/-- The conversion coefficients, given the alternating sum of `L(F, ·, ∅) - Q`. -/
private lemma sum_convC (L : Finset (Torus d n) → Finset (Torus d n) → ℝ)
    (Q : Finset (Torus d n) → ℝ) (h0 : ∀ F, L F ∅ = Q ∅)
    (halt : ∀ F : Finset (Torus d n), F.Nonempty →
      ∑ E ∈ F.powerset, (-1 : ℝ) ^ (F.card - E.card) * (L F E - Q E) = 0)
    (F : Finset (Torus d n)) (hF : F.Nonempty) :
    ∑ x : Rel d n, convC F x * (L (x.1.erase x.2.2) x.2.1 - L x.1 x.2.1) = L F F - Q F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have hx : ∀ x, convC F x = -∑ E ∈ F.ssubsets.filter fun E => E.Nonempty,
        (-1 : ℝ) ^ (F.card - E.card) * (convC E x - pathC F E x) := by
      intro x
      rw [convC, ← Finset.sum_attach (F.ssubsets.filter fun E => E.Nonempty)]
    have hs : ∀ E ∈ F.ssubsets.filter fun E => E.Nonempty, ∑ x : Rel d n,
        (-1 : ℝ) ^ (F.card - E.card) * (convC E x - pathC F E x) *
          (L (x.1.erase x.2.2) x.2.1 - L x.1 x.2.1) =
        (-1 : ℝ) ^ (F.card - E.card) * (L F E - Q E) := by
      intro E hE
      obtain ⟨hE, hne⟩ := Finset.mem_filter.1 hE
      have hEF := Finset.mem_ssubsets.1 hE
      simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [ih E hEF hne, sum_pathC L F E hEF.subset]
      ring
    rw [Finset.sum_congr rfl fun x _ => by rw [hx x, neg_mul, Finset.sum_mul],
      Finset.sum_neg_distrib, Finset.sum_comm, Finset.sum_congr rfl hs,
      Finset.sum_filter_of_ne]
    · have := Finset.sum_erase_add F.powerset
        (fun E => (-1 : ℝ) ^ (F.card - E.card) * (L F E - Q E)) (Finset.mem_powerset_self F)
      rw [halt F hF, Nat.sub_self, pow_zero, one_mul] at this
      rw [Finset.ssubsets]
      linarith
    · intro E _ hne
      refine Finset.nonempty_iff_ne_empty.2 fun e => hne ?_
      rw [e, h0, sub_self, mul_zero]

/-- A site of `F` is visited with `F` held if and only if one is visited with nothing held. -/
private lemma hit_iff (α : Torus d n →₀ ℕ) (F : Finset (Torus d n)) (κ : KEnvV (Torus d n) d)
    (hst : ∃ l, LegalW tstep Set.univ ↑F α κ l ∧ StableW tstep Set.univ ↑F α κ l) :
    (∃ i ∈ F, κ ∈ visT α F i) ↔ ∃ i ∈ F, κ ∈ visT α ∅ i := by
  have hmono : ∀ l, LegalW tstep Set.univ ↑F α κ l →
      LegalW tstep Set.univ ↑(∅ : Finset (Torus d n)) α κ l := fun l h k hk =>
    ⟨(h k hk).1, lt_of_le_of_lt (by simp [keepsW]) (h k hk).2⟩
  constructor
  · rintro ⟨i, hi, hD, l, hl, ha⟩
    exact ⟨i, hi, hD, l, hmono l hl, ha⟩
  · rintro ⟨i, hi, hv⟩
    by_contra hc
    obtain ⟨l, hl, hs⟩ := hst
    have hs0 : StableW tstep Set.univ ↑(∅ : Finset (Torus d n)) α κ l := by
      intro x hx
      by_cases hxF : x ∈ F
      · have : ¬0 < actives ((runListK tstep α κ l).1 x) := fun h =>
          hc ⟨x, hxF, hx, l, hl, h⟩
        omega
      · have := hs x hx
        simpa [keepsW, hxF] using this
    obtain ⟨-, k, -, ha⟩ :=
      ((LeastWStmt_holds _ d tstep _ _ α κ l (hmono l hl) hs0).2.2 i).1 hv
    refine hc ⟨i, hi, Set.mem_univ i, l.take k, fun j hj => ?_, ha⟩
    have hjk : j < k ∧ j < l.length := by simpa using hj
    simpa [List.take_take, Nat.min_eq_left hjk.1.le] using hl j hjk.2

/-- The alternating sum of `L(S, ·, ∅)` is the expectation of `∏ (I^S - 1)`. -/
private lemma alt_sum (lam r p : ℝ) (α : Torus d n →₀ ℕ) (S F : Finset (Torus d n))
    [IsProbabilityMeasure (lawT d n lam r p)] :
    ∑ E ∈ F.powerset, (-1 : ℝ) ^ (F.card - E.card) * Lf lam r p α S E ∅ =
      ∫ κ, ∏ i ∈ F, (ind (visT α S i) κ - 1) ∂lawT d n lam r p := by
  have hm : ∀ i, MeasurableSet (visT (d := d) (n := n) α S i) := fun i =>
    ((MeasWStmt_holds (Torus d n) d tstep Set.univ ↑S α).2 i).1
  have hi : ∀ E : Finset (Torus d n),
      Integrable (fun κ => ∏ i ∈ E, ind (visT α S i) κ) (lawT d n lam r p) := fun E =>
    TruncErr.integrable_of_abs_le_one _ (TruncErr.measurable_prod_ind E _ fun i _ => hm i)
      fun κ => by
        have h := TruncErr.prod_ind_mem_Icc E (visT α S) κ
        rw [abs_of_nonneg h.1]
        exact h.2
  have h : ∀ κ : KEnvV (Torus d n) d, ∏ i ∈ F, (ind (visT α S i) κ - 1) =
      ∑ E ∈ F.powerset, (-1 : ℝ) ^ (F.card - E.card) * ∏ i ∈ E, ind (visT α S i) κ := by
    intro κ
    simp only [sub_eq_add_neg (ind _ κ)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hE), mul_comm]
  simp_rw [h]
  rw [integral_finsetSum _ fun E _ => (hi E).const_mul _]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [integral_const_mul]
  simp [Lf]

theorem ConvStmt_holds : ConvStmt := by
  intro d n lam r p hd hlam hr hp α S F hF hFS
  have := TruncErr.isProbabilityMeasure_lawT (n := n) (p := p) hd hlam hr
  have h0 : ∀ G : Finset (Torus d n), Lf lam r p α G ∅ ∅ = Qf lam r p α ∅ := by
    simp [Qf, Lf]
  have halt : ∀ G : Finset (Torus d n), G.Nonempty → ∑ E ∈ G.powerset,
      (-1 : ℝ) ^ (G.card - E.card) * (Lf lam r p α G E ∅ - Qf lam r p α E) = 0 := by
    intro G _
    simp only [mul_sub, Finset.sum_sub_distrib, Qf]
    rw [alt_sum, alt_sum, sub_eq_zero]
    refine integral_congr_ae ?_
    filter_upwards [StabExistsStmt_holds (Torus d n) d tstep lam r p hd hlam hr hp
      Set.univ ↑G α] with κ hκ
    have h := hit_iff α G κ hκ
    by_cases hv : ∃ i ∈ G, κ ∈ visT α G i
    · obtain ⟨i, hi, hvi⟩ := hv
      obtain ⟨j, hj, hvj⟩ := h.1 ⟨i, hi, hvi⟩
      rw [Finset.prod_eq_zero hi (by simp [ind, hvi]),
        Finset.prod_eq_zero hj (by simp [ind, hvj])]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [TruncErr.ind_congr (iff_of_false (fun hm => hv ⟨i, hi, hm⟩)
        fun hm => hv (h.2 ⟨i, hi, hm⟩))]
  have hP := sum_pathC (fun A B => Lf lam r p α A B ∅) S F hFS
  have hC := sum_convC (fun A B => Lf lam r p α A B ∅) (Qf lam r p α) h0 halt F hF
  simp only [freeC, sub_mul, Finset.sum_sub_distrib]
  linarith

end ArwHighDim.Seeded.Lower
