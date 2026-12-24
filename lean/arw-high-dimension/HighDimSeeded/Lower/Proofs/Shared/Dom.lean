/-
Tree domination: a bound by the laws of labelled trees turns a weighted sum over terms into an
average over the labellings, and the position of a vertex is the root plus the steps on its path.
-/
import HighDimSeeded.Lower.Defs2
import HighDimSeeded.Lower.Proofs.Shared.TStep

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The edges on the path from the root to the vertex `m`; edge `i` ends at the vertex `i + 1`. -/
def pathE (T : Shape) : ℕ → Finset (Fin T.k)
  | 0 => ∅
  | m + 1 =>
    if h : m < T.k then insert ⟨m, h⟩ (pathE T (min (T.par ⟨m, h⟩).val m)) else ∅
  termination_by m => m
  decreasing_by omega

lemma lt_of_mem_pathE (T : Shape) (m : ℕ) : ∀ i ∈ pathE T m, i.val < m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    cases m with
    | zero => simp [pathE] at hi
    | succ m =>
      rw [pathE] at hi
      split at hi
      · rename_i h
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Nat.lt_succ_self m
        · have := ih (min (T.par ⟨m, h⟩).val m) (by omega) i hi
          omega
      · simp at hi

/-- A vertex is at the root plus the steps on its path. -/
lemma pos_eq (T : Shape) (v : Torus d n) (e : Fin T.k → Fin d × Bool) (m : ℕ) :
    T.pos v e m = v + ∑ i ∈ pathE T m, (tvec (e i) : Torus d n) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [Shape.pos, pathE]; simp
    | succ m =>
      rw [Shape.pos, pathE]
      by_cases h : m < T.k
      · rw [dite_eq_left h, dite_eq_left h]
        have hm : (⟨m, h⟩ : Fin T.k) ∉ pathE T (min (T.par ⟨m, h⟩).val m) := by
          intro hc
          have := lt_of_mem_pathE T _ _ hc
          simp only at this
          omega
        rw [Finset.sum_insert hm, ih _ (by omega), tstep_eq_add]
        abel
      · rw [dite_eq_right h, dite_eq_right h]
        simp

/-- Summed over the root, a vertex of a labelled tree runs over the torus. -/
lemma sum_pos (T : Shape) (e : Fin T.k → Fin d × Bool) (a : ℕ) (f : Torus d n → ℝ) :
    ∑ v : Torus d n, f (T.pos v e a) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight (∑ i ∈ pathE T a, (tvec (e i) : Torus d n))) _ _
    fun v => by rw [pos_eq, Equiv.coe_addRight]

/-- A sum over sites of a labelled tree is at most the sum over its vertices. -/
lemma sum_le_sum_pos (T : Shape) (v : Torus d n) (e : Fin T.k → Fin d × Bool)
    {s : Finset (Torus d n)}
    (hs : s ⊆ Finset.univ.image fun a : Fin (T.k + 1) => T.pos v e a.val)
    (g : Torus d n → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s, g x ≤ ∑ a : Fin (T.k + 1), g (T.pos v e a.val) :=
  (Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hg x).trans
    (Finset.sum_image_le_of_nonneg fun x _ => hg x)

private lemma sum_list_swap {ι κ : Type} (s : Finset ι) (L : List κ) (f : κ → ι → ℝ)
    (W : ι → ℝ) :
    ∑ t ∈ s, (L.map fun T => f T t).sum * W t = (L.map fun T => ∑ t ∈ s, f T t * W t).sum := by
  induction L with
  | nil => simp
  | cons T L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]

/-- The weighted sum of `|Φ|` is at most the average of the weight over the labelled trees. -/
lemma dom_sum_le {C : ℝ} {Ts : List Shape} {v : Torus d n} {Φ : Term d n → ℝ}
    (h : Dom C Ts v Φ) (W : Term d n → ℝ) (hW : ∀ t, 0 ≤ W t) :
    ∑ t : Term d n, |Φ t| * W t
      ≤ C * (Ts.map fun T =>
          (∑ e : Fin T.k → Fin d × Bool, W (T.term v e)) / (2 * d : ℝ) ^ T.k).sum := by
  refine (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (h t) (hW t)).trans
    (le_of_eq ?_)
  simp only [mul_assoc]
  rw [← Finset.mul_sum, sum_list_swap Finset.univ Ts]
  congr 2
  refine List.map_congr_left fun T _ => ?_
  rw [← Finset.sum_fiberwise' Finset.univ (fun e : Fin T.k → Fin d × Bool => T.term v e) W,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Summed over the root: a bound for the average over each labelled tree gives the total. -/
lemma dom_total {C : ℝ} (hC : 0 ≤ C) {Ts : List Shape} {Φ : Torus d n → Term d n → ℝ}
    (h : ∀ v, Dom C Ts v (Φ v)) (W : Term d n → ℝ) (hW : ∀ t, 0 ≤ W t) (c : Shape → ℝ) (S : ℝ)
    (hT : ∀ T ∈ Ts, (∑ v : Torus d n, ∑ e : Fin T.k → Fin d × Bool, W (T.term v e))
        / (2 * d : ℝ) ^ T.k ≤ c T * S) :
    ∑ v : Torus d n, ∑ t : Term d n, |Φ v t| * W t ≤ C * ((Ts.map c).sum * S) := by
  have hfin : ∀ L : List Shape, (∀ T ∈ L, T ∈ Ts) →
      (∑ v : Torus d n, (L.map fun T =>
          (∑ e : Fin T.k → Fin d × Bool, W (T.term v e)) / (2 * d : ℝ) ^ T.k).sum)
        ≤ (L.map c).sum * S := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons T L ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_mul]
      refine add_le_add ?_ (ih fun T hT => hL T (List.mem_cons_of_mem _ hT))
      rw [← Finset.sum_div]
      exact hT T (hL T List.mem_cons_self)
  refine (Finset.sum_le_sum fun v _ => dom_sum_le (h v) W hW).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hfin Ts fun _ h => h) hC

end ArwHighDim.Seeded.Lower.LowerCut
