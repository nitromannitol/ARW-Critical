/-
`DomPairStmt` (`rel:lem:tree`, two slots).

For one labelled tree and two of its vertices, summing over the root fixes the root, and what is
left says that the steps on the two tree paths differ by `w - v`. The common edges cancel, the
steps of one path are reversed, and there remain as many independent uniform steps as the two
paths have edges not in common: a walk from `v` to `w`.
-/
import HighDimSeeded.Lower.Cuts.Kern
import HighDimSeeded.Lower.Proofs.Shared.Dom
import HighDimSeeded.Lower.Proofs.Shared.WalkPow

set_option autoImplicit false

open ArwMonotonicity

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace DomPair

variable {d n k : ℕ}

private lemma foldl_tstep (l : List (Fin d × Bool)) :
    ∀ v : Torus d n, l.foldl tstep v = v + (l.map tvec).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    intro v
    rw [List.foldl_cons, ih, tstep_eq_add, List.map_cons, List.sum_cons, add_assoc]

/-- The words whose steps at the edges in `D` carry `v` to `w` make up the fraction
`(walkT d n ^ D.card) v w` of all words. -/
private lemma count_on (hd : 0 < d) (D : Finset (Fin k)) (v w : Torus d n) :
    (∑ e : Fin k → Fin d × Bool,
        if v + ∑ i ∈ D, (tvec (e i) : Torus d n) = w then (1 : ℝ) else 0) / (2 * d : ℝ) ^ k
      = (walkT d n ^ D.card) v w := by
  classical
  have h2d : (2 * d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  set G : (Fin D.card → Fin d × Bool) → ℝ :=
    fun g => if v + ∑ j, (tvec (g j) : Torus d n) = w then 1 else 0 with hG
  have hcompl : Fintype.card {i : Fin k // i ∉ D} + D.card = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have := D.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  have hsum : (∑ e : Fin k → Fin d × Bool,
      if v + ∑ i ∈ D, (tvec (e i) : Torus d n) = w then (1 : ℝ) else 0)
        = (∑ g, G g) * (2 * d : ℝ) ^ Fintype.card {i : Fin k // i ∉ D} := by
    set E := Equiv.piEquivPiSubtypeProd (fun i : Fin k => i ∈ D) (fun _ => Fin d × Bool) with hE
    set E' := Equiv.arrowCongr D.equivFin (Equiv.refl (Fin d × Bool)) with hE'
    have h1 : ∀ e : Fin k → Fin d × Bool,
        (if v + ∑ i ∈ D, (tvec (e i) : Torus d n) = w then (1 : ℝ) else 0) = G (E' (E e).1) := by
      intro e
      have : ∑ j, (tvec (E' (E e).1 j) : Torus d n) = ∑ i ∈ D, (tvec (e i) : Torus d n) := by
        rw [← Finset.sum_coe_sort D]
        exact (Fintype.sum_equiv D.equivFin _ _ fun x => by
          simp [hE', hE, Equiv.arrowCongr]).symm
      simp only [hG, this]
    rw [Finset.sum_congr rfl fun e _ => h1 e, E.sum_comp (fun q => G (E' q.1)),
      Fintype.sum_prod_type, ← E'.sum_comp G, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_comm d 2]
    push_cast
    ring
  have hwalk : (walkT d n ^ D.card) v w = (∑ g, G g) * (1 / (2 * d : ℝ)) ^ D.card := by
    rw [walk_pow]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [hG, foldl_tstep, List.map_ofFn, List.sum_ofFn, Function.comp]
  have hk : (2 * d : ℝ) ^ k
      = (2 * d : ℝ) ^ Fintype.card {i : Fin k // i ∉ D} * (2 * d : ℝ) ^ D.card := by
    rw [← pow_add, hcompl]
  rw [hsum, hwalk, div_pow, one_pow, hk]
  field_simp

/-- Reversing the steps of `P` turns the difference of two path sums into one sum. -/
private lemma count_paths (P Q : Finset (Fin k)) (z : Torus d n) :
    (∑ e : Fin k → Fin d × Bool,
        if ∑ i ∈ Q, (tvec (e i) : Torus d n) - ∑ i ∈ P, (tvec (e i) : Torus d n) = z
        then (1 : ℝ) else 0)
      = ∑ e : Fin k → Fin d × Bool,
          if ∑ i ∈ (Q \ P) ∪ (P \ Q), (tvec (e i) : Torus d n) = z then (1 : ℝ) else 0 := by
  classical
  set f : (Fin k → Fin d × Bool) → (Fin k → Fin d × Bool) :=
    fun e i => if i ∈ P then ((e i).1, !(e i).2) else e i with hf
  have hinv : Function.Involutive f := by
    intro e
    funext i
    simp only [hf]
    split <;> simp
  refine Fintype.sum_equiv hinv.toPerm _ _ fun e => ?_
  have h1 : ∑ i ∈ (Q \ P) ∪ (P \ Q), (tvec (f e i) : Torus d n)
      = ∑ i ∈ Q, (tvec (e i) : Torus d n) - ∑ i ∈ P, (tvec (e i) : Torus d n) := by
    have hQ : ∑ i ∈ Q \ P, (tvec (f e i) : Torus d n) = ∑ i ∈ Q \ P, (tvec (e i) : Torus d n) :=
      Finset.sum_congr rfl fun i hi => by
        simp only [hf, ite_eq_right (Finset.mem_sdiff.1 hi).2]
    have hP : ∑ i ∈ P \ Q, (tvec (f e i) : Torus d n)
        = -∑ i ∈ P \ Q, (tvec (e i) : Torus d n) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [hf, ite_eq_left (Finset.mem_sdiff.1 hi).1, tvec_flip]
    rw [Finset.sum_union disjoint_sdiff_sdiff, hQ, hP, ← sub_eq_add_neg,
      Finset.sum_sdiff_sub_sum_sdiff]
  change _ = if ∑ i ∈ (Q \ P) ∪ (P \ Q), (tvec (f e i) : Torus d n) = z then (1 : ℝ) else 0
  rw [h1]

/-- Two vertices of a labelled tree sit at `v` and `w` with the probability of one walk. -/
private lemma two_vertices (hd : 0 < d) (T : Shape) (a b : ℕ) (v w : Torus d n) (hvw : v ≠ w)
    (L : ℕ) (hL : T.k ≤ L) :
    (∑ u : Torus d n, ∑ e : Fin T.k → Fin d × Bool,
        if T.pos u e a = v ∧ T.pos u e b = w then (1 : ℝ) else 0) / (2 * d : ℝ) ^ T.k
      ≤ ∑ ℓ ∈ Finset.Icc 1 L, (walkT d n ^ ℓ) v w := by
  classical
  set P := pathE T a with hP
  set Q := pathE T b with hQ
  set D := (Q \ P) ∪ (P \ Q) with hD
  have h1 : ∀ e : Fin T.k → Fin d × Bool,
      (∑ u : Torus d n, if T.pos u e a = v ∧ T.pos u e b = w then (1 : ℝ) else 0)
        = if ∑ i ∈ Q, (tvec (e i) : Torus d n) - ∑ i ∈ P, (tvec (e i) : Torus d n) = w - v
          then 1 else 0 := by
    intro e
    simp only [pos_eq, ← hP, ← hQ]
    set x := ∑ i ∈ P, (tvec (e i) : Torus d n)
    set y := ∑ i ∈ Q, (tvec (e i) : Torus d n)
    have h2 : ∀ u : Torus d n, (u + x = v ∧ u + y = w) ↔ (u = v - x ∧ y - x = w - v) := by
      intro u
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨by abel, by abel⟩
      · rintro ⟨rfl, h⟩
        refine ⟨by abel, ?_⟩
        rw [sub_add_eq_add_sub, add_sub_assoc, h]
        abel
    simp only [h2, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : (∑ u : Torus d n, ∑ e : Fin T.k → Fin d × Bool,
      if T.pos u e a = v ∧ T.pos u e b = w then (1 : ℝ) else 0)
        = ∑ e : Fin T.k → Fin d × Bool,
            if v + ∑ i ∈ D, (tvec (e i) : Torus d n) = w then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => h1 e, count_paths P Q (w - v)]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact if_congr (by rw [eq_sub_iff_add_eq', ← hD]) rfl rfl
  rw [h3, count_on hd D v w]
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · rw [h0, pow_zero, Matrix.one_apply_ne hvw]
    exact Finset.sum_nonneg fun ℓ _ => walk_nonneg v w ℓ
  have hDk : D.card ≤ L := by
    have := D.card_le_univ
    rw [Fintype.card_fin] at this
    exact this.trans hL
  exact Finset.single_le_sum (f := fun ℓ => (walkT d n ^ ℓ) v w)
    (fun ℓ _ => walk_nonneg v w ℓ) (Finset.mem_Icc.2 ⟨h0, hDk⟩)

end DomPair

open DomPair in
theorem DomPairStmt_holds : DomPairStmt := by
  intro Ts
  set L := (Ts.map Shape.k).sum with hLdef
  refine ⟨(Ts.map fun T => (T.F.card : ℝ) ^ 2).sum, L, ?_, fun d n hd C Φ hC hΦ v w hvw => ?_⟩
  · refine List.sum_nonneg fun x hx => ?_
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    positivity
  set W : Term d n → ℝ := fun t => if v ∈ t.2.1 ∧ w ∈ t.2.1 then 1 else 0 with hWdef
  set S := ∑ ℓ ∈ Finset.Icc 1 L, (walkT d n ^ ℓ) v w with hS
  have hW : ∀ t, 0 ≤ W t := fun t => by
    simp only [hWdef]
    split <;> norm_num
  have h1 : (∑ u : Torus d n, ∑ t : Term d n, if v ∈ t.2.1 ∧ w ∈ t.2.1 then |Φ u t| else 0)
      = ∑ u : Torus d n, ∑ t : Term d n, |Φ u t| * W t := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [hWdef, mul_ite, mul_one, mul_zero]
  rw [h1]
  refine (dom_total hC hΦ W hW (fun T => (T.F.card : ℝ) ^ 2) S fun T hT => ?_).trans
    (le_of_eq (by ring))
  have hTL : T.k ≤ L := List.le_sum_of_mem (List.mem_map_of_mem hT)
  have h2 : ∀ (u : Torus d n) (e : Fin T.k → Fin d × Bool), W (T.term u e)
      ≤ ∑ a ∈ T.F, ∑ b ∈ T.F,
          if T.pos u e a.val = v ∧ T.pos u e b.val = w then (1 : ℝ) else 0 := by
    intro u e
    have h0 : ∀ a b : Fin (T.k + 1),
        (0 : ℝ) ≤ if T.pos u e a.val = v ∧ T.pos u e b.val = w then 1 else 0 := fun a b => by
      split <;> norm_num
    simp only [hWdef, Shape.term]
    split
    · rename_i h
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 h.1
      obtain ⟨b, hb, hbw⟩ := Finset.mem_image.1 h.2
      refine le_trans ?_ (Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg fun b _ => h0 a b) ha)
      refine le_trans ?_ (Finset.single_le_sum (fun b _ => h0 a b) hb)
      rw [ite_eq_left ⟨hav, hbw⟩]
    · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h0 a b
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun e _ => h2 u e) (by positivity)).trans ?_
  have h3 : (∑ u : Torus d n, ∑ e : Fin T.k → Fin d × Bool, ∑ a ∈ T.F, ∑ b ∈ T.F,
      if T.pos u e a.val = v ∧ T.pos u e b.val = w then (1 : ℝ) else 0)
        = ∑ a ∈ T.F, ∑ b ∈ T.F, ∑ u : Torus d n, ∑ e : Fin T.k → Fin d × Bool,
            if T.pos u e a.val = v ∧ T.pos u e b.val = w then (1 : ℝ) else 0 := by
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  rw [h3, Finset.sum_div, sq, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_div, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => two_vertices hd T a.val b.val v w hvw L hTL

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.DomPairStmt_holds
