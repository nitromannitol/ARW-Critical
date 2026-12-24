/-
o.335-337, "subtracting the post-test expression with zero further deliveries ... leaves a remainder
that vanishes unless a positive-depth proposal hits some old site".  A coefficient is the average
over the trees of directions of the coefficient of one tree.  Without a hit the tree gives the main
term; with a hit it gives something only at labels on proposed and old sites, and then a bound
which depends on the depth only.
-/
import HighDimSeeded.Lower.Cuts.TreeStep
import HighDimSeeded.Lower.Cuts.Interp
import HighDimSeeded.Lower.Proofs.Shared.TruncErr
import HighDimSeeded.Lower.Proofs.Shared.Centred
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ### Independent bits on a finite set -/

private def wt (r : ℝ) (c : Bool) : ℝ := if c then r else 1 - r

private def cb (r : ℝ) (c : Bool) : ℝ := (if c then 1 else 0) - r

section Bits
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℝ}

private noncomputable def Ex (r : ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ a : V → Bool, (∏ x, wt r (a x)) * f a

private lemma Ex_prod (g : V → Bool → ℝ) :
    Ex r (fun a => ∏ x, g x (a x)) = ∏ x, ∑ c, wt r c * g x c := by
  unfold Ex
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.prod_mul_distrib]

private lemma Ex_mul_left (c : ℝ) (f : (V → Bool) → ℝ) :
    Ex r (fun a => c * f a) = c * Ex r f := by
  unfold Ex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Orthogonality of the centred products. -/
private lemma Ex_two (A B : Finset V) :
    Ex r (fun a => (∏ x ∈ A, cb r (a x)) * ∏ x ∈ B, cb r (a x))
      = if A = B then (r * (1 - r)) ^ B.card else 0 := by
  have h : (fun a : V → Bool => (∏ x ∈ A, cb r (a x)) * ∏ x ∈ B, cb r (a x))
      = fun a => ∏ x, (if x ∈ A then cb r (a x) else 1) * (if x ∈ B then cb r (a x) else 1) := by
    funext a
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem]
  rw [h, Ex_prod (fun x c => (if x ∈ A then cb r c else 1) * (if x ∈ B then cb r c else 1))]
  have site : ∀ x, (∑ c, wt r c * ((if x ∈ A then cb r c else 1) * (if x ∈ B then cb r c else 1)))
      = if x ∈ A then (if x ∈ B then r * (1 - r) else 0) else (if x ∈ B then 0 else 1) := by
    intro x
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, wt, cb] <;> ring
  simp only [site]
  split
  · rename_i hAB
    subst hAB
    rw [← Finset.prod_const, ← Fintype.prod_ite_mem A fun _ => r * (1 - r)]
    exact Finset.prod_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]
  · rename_i hAB
    obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ A ↔ x ∈ B) := by
      by_contra hc
      exact hAB (Finset.ext fun x => by_contra fun h => hc ⟨x, h⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
    · exact absurd (iff_of_true hA hB) hx
    · rw [ite_eq_left hA, ite_eq_right hB]
    · rw [ite_eq_right hA, ite_eq_left hB]
    · exact absurd (iff_of_false hA hB) hx

/-- The moment bound: a site of `B` costs `r (1 - r)`, up to a factor `2` on `N`. -/
private lemma Ex_abs_le (hr : r ∈ Set.Ioo (0 : ℝ) 1) (A B N : Finset V) (hB : B ⊆ A ∪ N)
    (f : (V → Bool) → ℝ)
    (hf : ∀ a, |f a| ≤ |(∏ x ∈ A, cb r (a x)) * ∏ x ∈ B, cb r (a x)|) :
    |Ex r f| ≤ (r * (1 - r)) ^ B.card * 2 ^ N.card := by
  obtain ⟨h0, h1⟩ := hr
  have hw : ∀ a : V → Bool, 0 ≤ ∏ x, wt r (a x) := fun a =>
    Finset.prod_nonneg fun x _ => by
      unfold wt
      split <;> linarith
  set g : V → Bool → ℝ := fun x c =>
    (if x ∈ A then |cb r c| else 1) * (if x ∈ B then |cb r c| else 1) with hg
  have hfg : ∀ a, |f a| ≤ ∏ x, g x (a x) := by
    intro a
    refine (hf a).trans (le_of_eq ?_)
    rw [hg, Finset.prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem, abs_mul,
      Finset.abs_prod, Finset.abs_prod]
  have step : |Ex r f| ≤ Ex r (fun a => ∏ x, g x (a x)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (hfg a) (hw a)
  have h1r : |cb r true| = 1 - r := by
    rw [show cb r true = 1 - r by simp [cb], abs_of_pos (by linarith)]
  have h0r : |cb r false| = r := by
    rw [show cb r false = -r by simp [cb], abs_neg, abs_of_pos h0]
  have hq : 0 ≤ r * (1 - r) := mul_nonneg h0.le (by linarith)
  refine step.trans ?_
  rw [Ex_prod]
  have hfin : (r * (1 - r)) ^ B.card * 2 ^ N.card
      = ∏ x, (if x ∈ B then r * (1 - r) else 1) * (if x ∈ N then (2 : ℝ) else 1) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem, Finset.prod_const,
      Finset.prod_const]
  rw [hfin]
  refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun c _ => mul_nonneg ?_ ?_)
    fun x _ => ?_
  · unfold wt
    split <;> linarith
  · simp only [hg]
    refine mul_nonneg ?_ ?_ <;> split <;> first | exact abs_nonneg _ | exact zero_le_one
  have hN : (1 : ℝ) ≤ if x ∈ N then (2 : ℝ) else 1 := by split <;> norm_num
  have hhalf : 2 * (r * (1 - r)) ≤ 1 := by nlinarith [sq_nonneg (2 * r - 1)]
  simp only [Fintype.sum_bool, hg, h1r, h0r, wt, ite_true, Bool.false_eq_true, ite_false]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · simp only [ite_eq_left hxA, ite_eq_left hxB]
    calc r * ((1 - r) * (1 - r)) + (1 - r) * (r * r) = r * (1 - r) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN hq
  · simp only [ite_eq_left hxA, ite_eq_right hxB]
    refine le_trans (le_of_eq ?_) ((hhalf.trans hN).trans_eq (one_mul _).symm)
    ring
  · have hxN : x ∈ N := (Finset.mem_union.1 (hB hxB)).resolve_left hxA
    simp only [ite_eq_right hxA, ite_eq_left hxB, ite_eq_left hxN]
    exact le_of_eq (by ring)
  · simp only [ite_eq_right hxA, ite_eq_right hxB]
    refine le_trans (le_of_eq ?_) (hN.trans_eq (one_mul _).symm)
    ring

end Bits

/-! ### Alternating sums over subsets -/

section Alt
variable {α : Type} [DecidableEq α]

private lemma alt_zero (s : Finset α) (y : α) (hy : y ∈ s) (g : Finset α → ℝ)
    (h : ∀ E ⊆ s.erase y, g (insert y E) = g E) :
    ∑ E ∈ s.powerset, (-1 : ℝ) ^ (s.card - E.card) * g E = 0 := by
  have hys : y ∉ s.erase y := Finset.notMem_erase y s
  have hs : s.powerset = (insert y (s.erase y)).powerset := by rw [Finset.insert_erase hy]
  rw [hs, Finset.sum_powerset_insert hys, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun E hE => ?_
  have hE' := Finset.mem_powerset.1 hE
  have hyE : y ∉ E := fun h => hys (hE' h)
  have h1 : s.card = (s.erase y).card + 1 := (Finset.card_erase_add_one hy).symm
  have h2 := Finset.card_le_card hE'
  rw [Finset.card_insert_of_notMem hyE, h E hE',
    show s.card - E.card = (s.card - (E.card + 1)) + 1 by omega, pow_succ]
  ring

private lemma alt_ind (s M : Finset α) :
    ∑ E ∈ s.powerset, (-1 : ℝ) ^ (s.card - E.card) * (if M ⊆ E then 1 else 0)
      = if s = M then 1 else 0 := by
  by_cases h : s ⊆ M
  · rw [Finset.sum_eq_single s]
    · have : M ⊆ s ↔ s = M := ⟨fun h' => Finset.Subset.antisymm h h', fun h' => by rw [h']⟩
      simp only [Nat.sub_self, pow_zero, one_mul, this]
    · intro E hE hne
      rw [ite_eq_right, mul_zero]
      intro hME
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hE) (h.trans hME))
    · exact fun h' => absurd (Finset.mem_powerset_self s) h'
  · obtain ⟨y, hy, hyM⟩ := Finset.not_subset.1 h
    rw [ite_eq_right fun h' => h (by rw [h'])]
    refine alt_zero s y hy _ fun E _ => ?_
    simp only [Finset.subset_insert_iff_of_notMem hyM]

end Alt

/-! ### The two laws of the bits -/

private lemma integral_bitLaw {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (f : (Torus d n → Bool) → ℝ) : ∫ a, f a ∂bitLaw d n r = Ex r f := by
  have : IsProbabilityMeasure (bitLaw d n r) := by
    unfold bitLaw
    infer_instance
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul]
  congr 1
  unfold bitLaw
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← TreeLaw.coin_eq_coin01 hr]
  cases a x <;> simp [coin, wt, hr.1, sub_nonneg.2 hr.2]

private lemma integral_bits {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (f : (Torus d n → Bool) → ℝ) :
    ∫ κ, f κ.1.1 ∂lawT d n lam r p = Ex r f := by
  have h : (fun _ : Torus d n => coin r) = fun _ => coin01 r := by rw [← TreeLaw.coin_eq_coin01 hr]
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold lawT lawKV
  rw [h, integral_fun_fst (fun z : (Torus d n → Bool) × (Torus d n → ℕ → Instr d) => f z.1),
    integral_fun_fst f]
  simp only [probReal_univ, one_smul]
  rw [Measure.infinitePi_eq_pi]
  exact integral_bitLaw hr f

/-! ### One coefficient -/

private lemma stepAvg_sum {b : ℕ} {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → Steps d b → ℝ) :
    ∑ i ∈ s, c i * stepAvg (f i) = stepAvg fun σ => ∑ i ∈ s, c i * f i σ := by
  unfold stepAvg
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma stepAvg_split {b : ℕ} (hd : 0 < d) (f : Steps d b → ℝ) (c : ℝ) :
    stepAvg f = c + stepAvg fun σ => f σ - c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h : (Fintype.card (Steps d b) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold stepAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

private lemma card_sites {b : ℕ} (j : Torus d n) (σ : Steps d b) :
    (nodeSites j σ).card ≤ Fintype.card (Node b) :=
  Finset.card_image_le.trans (by rw [Finset.card_univ])

private lemma root_mem {b : ℕ} (j : Torus d n) (σ : Steps d b) : j ∈ nodeSites j σ :=
  Finset.mem_image.2 ⟨⟨[], Nat.zero_le _⟩, Finset.mem_univ _, by simp [nodeSite]⟩

private lemma hit_of_mem {b : ℕ} {F C : Finset (Torus d n)} {j x : Torus d n} {σ : Steps d b}
    (hx : x ∈ nodeSites j σ) (hxj : x ≠ j) (hFC : x ∈ F ∪ C) : Hit F C j σ := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨v, fun h => hxj ?_, hFC⟩
  simp [nodeSite, h]

/-- The coefficient of `G1` is the main term plus at most `K` times the chance of a hit with the
right labels. -/
private lemma coef_le (b₀ : ℕ) (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (S F C : Finset (Torus d n)) (j : Torus d n)
    (hFS : F ⊆ S) (hjS : j ∉ S)
    (h : Steps d b₀ → Finset (Torus d n) → (Torus d n → Bool) → ℝ)
    (hbd : ∀ σ E a, |h σ E a| ≤ 1)
    (hloc : ∀ σ E E' a a', (∀ x ∈ nodeSites j σ, (x ∈ E ↔ x ∈ E') ∧ a x = a' x) →
      h σ E a = h σ E' a')
    (hno : ∀ σ E a, ¬Hit F C j σ → h σ E a = if j ∈ C then sOf lam - r else 1)
    (hint : ∀ E : Finset (Torus d n), E ⊆ insert j S → ∀ C' : Finset (Torus d n),
      ∫ κ, G1 r b₀ S F C j E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r) ∂lawT d n lam r p
        = stepAvg fun σ => ∫ a, (if j ∈ E then (1 : ℝ) else 0) *
            (∏ i ∈ F \ nodeSites j σ, if i ∈ E then (1 : ℝ) else 0) *
            (∏ x ∈ C \ nodeSites j σ, ((if a x then 1 else 0) - r)) * h σ E a *
            ∏ x ∈ C', ((if a x then 1 else 0) - r) ∂bitLaw d n r)
    (F' C' : Finset (Torus d n)) (hF' : F' ⊆ insert j S) :
    |coefM lam r p (G1 r b₀ S F C j) F' C' -
        (if F' = insert j F ∧ C' = C.erase j then
          (if j ∈ C then sOf lam - r else 1) else 0)|
      ≤ ((4 : ℝ) ^ Fintype.card (Node b₀) + 1) *
          stepAvg (d := d) (b := b₀) fun σ => hitInd S F C j σ (insert j S, F', C') := by
  classical
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  set H₀ : ℝ := if j ∈ C then sOf lam - r else 1 with hH₀
  set K : ℝ := (4 : ℝ) ^ Fintype.card (Node b₀) + 1 with hK
  set Q : ℝ := (r * (1 - r)) ^ C'.card with hQ
  have hQ0 : 0 < Q := pow_pos (mul_pos hr.1 (by linarith [hr.2])) _
  have hH1 : |H₀| ≤ 1 := by
    rw [hH₀]
    split
    · have h1 : 0 ≤ sOf lam ∧ sOf lam ≤ 1 := by
        unfold sOf
        exact ⟨div_nonneg hlam.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, hr.1, hr.2]
    · simp
  set f : Steps d b₀ → Finset (Torus d n) → (Torus d n → Bool) → ℝ := fun σ E a =>
    (if j ∈ E then (1 : ℝ) else 0) *
      (∏ i ∈ F \ nodeSites j σ, if i ∈ E then (1 : ℝ) else 0) *
      (∏ x ∈ C \ nodeSites j σ, cb r (a x)) * h σ E a * ∏ x ∈ C', cb r (a x) with hf
  set g : Finset (Torus d n) → (Torus d n → Bool) → ℝ := fun E a =>
    (if insert j F ⊆ E then (1 : ℝ) else 0) * H₀ *
      ((∏ x ∈ C.erase j, cb r (a x)) * ∏ x ∈ C', cb r (a x)) with hg
  have hEg : ∀ E, Ex r (g E) = (if insert j F ⊆ E then (1 : ℝ) else 0) *
      (H₀ * if C.erase j = C' then Q else 0) := by
    intro E
    simp only [hg]
    rw [Ex_mul_left, Ex_two, mul_assoc]
  set D : Steps d b₀ → ℝ := fun σ =>
    ∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * (Ex r (f σ E) - Ex r (g E)) with hD
  have hmain : ∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * Ex r (g E)
      = (if F' = insert j F ∧ C' = C.erase j then H₀ else 0) * Q := by
    have : ∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * Ex r (g E)
        = (∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) *
            (if insert j F ⊆ E then 1 else 0)) * (H₀ * if C.erase j = C' then Q else 0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun E _ => by rw [hEg, mul_assoc]
    rw [this, alt_ind]
    by_cases h1 : F' = insert j F <;> by_cases h2 : C.erase j = C'
    · rw [ite_eq_left h1, ite_eq_left h2,
        ite_eq_left (show F' = insert j F ∧ C' = C.erase j from ⟨h1, h2.symm⟩), one_mul]
    · rw [ite_eq_right h2,
        ite_eq_right (show ¬(F' = insert j F ∧ C' = C.erase j) from fun h => h2 h.2.symm)]
      ring
    · rw [ite_eq_right h1,
        ite_eq_right (show ¬(F' = insert j F ∧ C' = C.erase j) from fun h => h1 h.1)]
      ring
    · rw [ite_eq_right h1,
        ite_eq_right (show ¬(F' = insert j F ∧ C' = C.erase j) from fun h => h1 h.1)]
      ring
  have hco : coefM lam r p (G1 r b₀ S F C j) F' C'
      = (if F' = insert j F ∧ C' = C.erase j then H₀ else 0) + stepAvg D / Q := by
    have h1 : ∀ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) *
        (∫ κ, G1 r b₀ S F C j E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r)
          ∂lawT d n lam r p)
        = (-1 : ℝ) ^ (F'.card - E.card) * Ex r (g E)
          + (-1 : ℝ) ^ (F'.card - E.card) * stepAvg (fun σ => Ex r (f σ E) - Ex r (g E)) := by
      intro E hE
      rw [hint E ((Finset.mem_powerset.1 hE).trans hF') C', ← mul_add,
        ← stepAvg_split hd (fun σ => Ex r (f σ E))]
      congr 2
      funext σ
      exact integral_bitLaw hrI (f σ E)
    unfold coefM
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hmain, stepAvg_sum, ← hQ, add_div,
      mul_div_assoc, div_self hQ0.ne', mul_one]
  have hD_le : ∀ σ, |D σ| ≤ K * Q * hitInd S F C j σ (insert j S, F', C') := by
    intro σ
    set N := nodeSites j σ with hN
    have hjN : j ∈ N := root_mem j σ
    have hKQ : 0 ≤ K * Q * hitInd S F C j σ (insert j S, F', C') := by
      refine mul_nonneg (mul_nonneg (by positivity) hQ0.le) ?_
      unfold hitInd
      split <;> norm_num
    by_cases hhit : Hit F C j σ
    swap
    · have hFN : F \ N = F := by
        refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun x hxF hxN => ?_)
        exact hhit (hit_of_mem hxN (fun h => hjS (h ▸ hFS hxF)) (Finset.mem_union_left _ hxF))
      have hCN : C \ N = C.erase j := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · exact fun hx => ⟨fun h => hx.2 (h ▸ hjN), hx.1⟩
        · exact fun hx => ⟨hx.2, fun hxN =>
            hhit (hit_of_mem hxN hx.1 (Finset.mem_union_right _ hx.2))⟩
      have hfg : ∀ E, f σ E = g E := by
        intro E
        funext a
        simp only [hf, hg, ← hN, hFN, hCN, hno σ E a hhit, Finset.prod_boole]
        have : (if j ∈ E then (1 : ℝ) else 0) * (if ∀ i ∈ F, i ∈ E then (1 : ℝ) else 0)
            = if insert j F ⊆ E then 1 else 0 := by
          rw [ite_zero_mul_ite_zero, one_mul]
          exact ite_congr (propext (by rw [Finset.insert_subset_iff]; rfl)) (fun _ => rfl)
            fun _ => rfl
        rw [this]
        ring
      have : D σ = 0 := by
        simp only [hD, hfg, sub_self, mul_zero, Finset.sum_const_zero]
      rw [this, abs_zero]
      exact hKQ
    by_cases hF'N : F' ⊆ insert j (F ∪ N)
    swap
    · obtain ⟨y, hy, hyn⟩ := Finset.not_subset.1 hF'N
      rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hyn
      obtain ⟨hyj, hyF, hyN⟩ := hyn
      have : D σ = 0 := by
        refine alt_zero F' y hy _ fun E _ => ?_
        have h1 : f σ (insert y E) = f σ E := by
          funext a
          have e1 : (j ∈ insert y E) = (j ∈ E) :=
            propext (Finset.mem_insert.trans (or_iff_right (Ne.symm hyj)))
          have e2 : (∏ i ∈ F \ N, if i ∈ insert y E then (1 : ℝ) else 0)
              = ∏ i ∈ F \ N, if i ∈ E then (1 : ℝ) else 0 := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hiy : i ≠ y := fun h => hyF (h ▸ (Finset.mem_sdiff.1 hi).1)
            exact ite_congr (propext (Finset.mem_insert.trans (or_iff_right hiy)))
              (fun _ => rfl) fun _ => rfl
          have e3 : h σ (insert y E) a = h σ E a := by
            refine hloc σ _ _ a a fun x hx => ⟨Finset.mem_insert.trans (or_iff_right ?_), rfl⟩
            exact fun h => hyN (h ▸ hx)
          simp only [hf, ← hN, e1, e2, e3]
        have h2 : g (insert y E) = g E := by
          have : y ∉ insert j F := by
            rw [Finset.mem_insert, not_or]
            exact ⟨hyj, hyF⟩
          simp only [hg, Finset.subset_insert_iff_of_notMem this]
        rw [h1, h2]
      rw [this, abs_zero]
      exact hKQ
    by_cases hC'N : C' ⊆ C ∪ N
    swap
    · obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hC'N
      rw [Finset.mem_union, not_or] at hxn
      obtain ⟨hxC, hxN⟩ := hxn
      have h2 : ∀ E, Ex r (g E) = 0 := by
        intro E
        rw [hEg, ite_eq_right (show C.erase j ≠ C' from fun h =>
          hxC (Finset.mem_of_mem_erase (h ▸ hx))), mul_zero, mul_zero]
      have h1 : ∀ E, Ex r (f σ E) = 0 := by
        intro E
        have : f σ E = fun a => cb r (a x) *
            ((if j ∈ E then (1 : ℝ) else 0) * (∏ i ∈ F \ N, if i ∈ E then (1 : ℝ) else 0) *
              (∏ y ∈ C \ N, cb r (a y)) * h σ E a * ∏ y ∈ C'.erase x, cb r (a y)) := by
          funext a
          simp only [hf, ← hN]
          rw [← Finset.mul_prod_erase C' (fun y => cb r (a y)) hx]
          ring
        rw [this]
        rw [← integral_bitLaw hrI]
        refine Centred.integral_centred_bitLaw hrI x _ fun a' t => ?_
        obtain ⟨a, haa, e⟩ : ∃ a, (∀ y, y ≠ x → a y = a' y) ∧ Function.update a' x t = a :=
          ⟨_, fun y hy => Function.update_of_ne hy _ _, rfl⟩
        rw [e]
        have e1 : (∏ y ∈ C \ N, cb r (a y)) = ∏ y ∈ C \ N, cb r (a' y) :=
          Finset.prod_congr rfl fun y hy => by
            rw [haa y fun h => hxC (h ▸ (Finset.mem_sdiff.1 hy).1)]
        have e2 : (∏ y ∈ C'.erase x, cb r (a y)) = ∏ y ∈ C'.erase x, cb r (a' y) :=
          Finset.prod_congr rfl fun y hy => by rw [haa y (Finset.ne_of_mem_erase hy)]
        have e3 : h σ E a = h σ E a' :=
          hloc σ E E a a' fun y hy => ⟨Iff.rfl, haa y fun h => hxN (h ▸ hy)⟩
        rw [e1, e2, e3]
      have : D σ = 0 := by
        simp only [hD, h1, h2, sub_self, mul_zero, Finset.sum_const_zero]
      rw [this, abs_zero]
      exact hKQ
    have hind : hitInd S F C j σ (insert j S, F', C') = 1 := by
      unfold hitInd
      exact ite_eq_left ⟨hhit, rfl, hF'N, hC'N⟩
    rw [hind, mul_one]
    set 𝒜 := F'.powerset.filter fun E => F \ N ⊆ E with h𝒜
    have hcard : 𝒜.card ≤ 2 ^ N.card := by
      rw [← Finset.card_powerset]
      refine Finset.card_le_card_of_injOn (fun E => E ∩ N)
        (fun E _ => Finset.mem_coe.2 (Finset.mem_powerset.2 Finset.inter_subset_right)) ?_
      have back : ∀ E ∈ 𝒜, E = (E ∩ N) ∪ (F' \ N) := by
        intro E hE
        obtain ⟨hE1, hE2⟩ := Finset.mem_filter.1 hE
        have hE1' := Finset.mem_powerset.1 hE1
        ext x
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hx
          by_cases hxN : x ∈ N
          · exact Or.inl ⟨hx, hxN⟩
          · exact Or.inr ⟨hE1' hx, hxN⟩
        · rintro (hx | ⟨hx, hxN⟩)
          · exact hx.1
          rcases Finset.mem_insert.1 (hF'N hx) with h | h
          · exact absurd (h ▸ hjN) hxN
          · exact hE2 (Finset.mem_sdiff.2 ⟨(Finset.mem_union.1 h).resolve_right hxN, hxN⟩)
      intro E hE E' hE' heq
      dsimp only at heq
      rw [back E (Finset.mem_coe.1 hE), back E' (Finset.mem_coe.1 hE'), heq]
    have hfb : ∀ E ∈ 𝒜, |Ex r (f σ E)| ≤ Q * 2 ^ N.card := by
      intro E _
      refine Ex_abs_le hr (C \ N) C' N (fun x hx => ?_) _ fun a => ?_
      · rw [Finset.mem_union, Finset.mem_sdiff]
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl ⟨(Finset.mem_union.1 (hC'N hx)).resolve_right hxN, hxN⟩
      have b1 : |if j ∈ E then (1 : ℝ) else 0| ≤ 1 := by split <;> simp
      have b2 : |∏ i ∈ F \ N, if i ∈ E then (1 : ℝ) else 0| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => by split <;> simp
      simp only [hf, ← hN, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul b1 b2 (abs_nonneg _) zero_le_one)
        (abs_nonneg (∏ x ∈ C \ N, cb r (a x)))) (hbd σ E a) (abs_nonneg _)
        (by positivity)
      simpa only [one_mul, mul_one] using this
    have hsum : |∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * Ex r (f σ E)|
        ≤ (4 : ℝ) ^ Fintype.card (Node b₀) * Q := by
      have h0 : ∀ E ∈ F'.powerset, E ∉ 𝒜 →
          (-1 : ℝ) ^ (F'.card - E.card) * Ex r (f σ E) = 0 := by
        intro E hE hEA
        have hsub : ¬F \ N ⊆ E := fun h => hEA (Finset.mem_filter.2 ⟨hE, h⟩)
        obtain ⟨i, hi, hiE⟩ := Finset.not_subset.1 hsub
        have : f σ E = fun _ => 0 := by
          funext a
          have : (∏ i ∈ F \ N, if i ∈ E then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero hi (ite_eq_right hiE)
          simp only [hf, ← hN, this, mul_zero, zero_mul]
        rw [this]
        simp [Ex]
      rw [← Finset.sum_subset (Finset.filter_subset _ _ : 𝒜 ⊆ F'.powerset) h0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (Q * 2 ^ N.card) fun E hE => ?_).trans ?_
      · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hfb E hE
      rw [nsmul_eq_mul]
      have h2 : (𝒜.card : ℝ) ≤ 2 ^ N.card := by exact_mod_cast hcard
      have h4 : (2 : ℝ) ^ N.card * 2 ^ N.card ≤ 4 ^ Fintype.card (Node b₀) := by
        rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (card_sites j σ)
      calc (𝒜.card : ℝ) * (Q * 2 ^ N.card) ≤ 2 ^ N.card * (Q * 2 ^ N.card) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hQ0.le (by positivity))
        _ = (2 ^ N.card * 2 ^ N.card) * Q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hQ0.le
    have hm : |∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * Ex r (g E)| ≤ Q := by
      rw [hmain, abs_mul, abs_of_pos hQ0]
      refine mul_le_of_le_one_left hQ0.le ?_
      split
      · exact hH1
      · simp
    have hsplit : D σ = (∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * Ex r (f σ E))
        - ∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) * Ex r (g E) := by
      rw [hD, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun E _ => mul_sub _ _ _
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add hsum hm).trans_eq ?_)
    rw [hK]
    ring
  rw [hco, add_sub_cancel_left, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
  unfold stepAvg
  rw [abs_div, Nat.abs_cast]
  have h1 : |∑ σ, D σ| ≤ K * Q * ∑ σ : Steps d b₀, hitInd S F C j σ (insert j S, F', C') := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hD_le σ)
  refine (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq ?_
  beta_reduce
  ring

/-! ### The piece -/

theorem KBoundStmt_holds : KBoundStmt := by
  classical
  intro couple b₀
  refine ⟨(4 : ℝ) ^ Fintype.card (Node b₀) + 1, by positivity, ?_⟩
  intro d n lam r p hd hlam hr hp S F C j t' hFS hCS hjS
  set K : ℝ := (4 : ℝ) ^ Fintype.card (Node b₀) + 1 with hK
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hav : ∀ (C₀ : Finset (Torus d n)),
      0 ≤ K * stepAvg (d := d) (b := b₀) fun σ => hitInd S F C₀ j σ t' := by
    intro C₀
    refine mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun σ _ => ?_)
      (Nat.cast_nonneg _))
    unfold hitInd
    split <;> norm_num
  have eta : t'.1 = insert j S → (insert j S, t'.2.1, t'.2.2) = t' := fun h => by rw [← h]
  constructor
  · intro hjC
    obtain ⟨-, h, hbd, hloc, hno, hint⟩ :=
      couple b₀ d n lam r p hd hlam hrI hp S F C j hFS hCS hjS
    unfold K1
    dsimp only
    by_cases hc : t'.1 = insert j S ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1
    · rw [ite_eq_left hc]
      have key := coef_le b₀ hd (p := p) hlam hr S F C j hFS hjS h hbd hloc hno hint
        t'.2.1 t'.2.2 (hc.1 ▸ hc.2.1)
      rw [eta hc.1, ← hK, ite_eq_left hjC] at key
      have : (t' = (insert j S, insert j F, C.erase j))
          = (t'.2.1 = insert j F ∧ t'.2.2 = C.erase j) := by
        refine propext ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ?_⟩
        rw [← eta hc.1, h.1, h.2]
      simp only [this]
      exact key
    · rw [ite_eq_right hc, ite_eq_right, sub_zero, abs_zero]
      · exact hav C
      intro h
      refine hc ?_
      rw [h]
      refine ⟨rfl, Finset.insert_subset_insert j hFS, Finset.disjoint_left.2 fun x hx hx' => ?_⟩
      obtain ⟨hxj, hxC⟩ := Finset.mem_erase.1 hx
      exact Finset.disjoint_left.1 hCS hxC ((Finset.mem_insert.1 hx').resolve_left hxj)
  · obtain ⟨hmeas, h, hbd, hloc, hno, hint⟩ :=
      couple b₀ d n lam r p hd hlam hrI hp S F ∅ j hFS (Finset.disjoint_empty_left _) hjS
    unfold K2
    dsimp only
    by_cases hc : t'.1 = insert j S ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1
    swap
    · rw [ite_eq_right hc, abs_zero]
      exact hav ∅
    rw [ite_eq_left hc, Finset.erase_insert hjS]
    have key := coef_le b₀ hd (p := p) hlam hr S F ∅ j hFS hjS h hbd hloc hno hint
      t'.2.1 t'.2.2 (hc.1 ▸ hc.2.1)
    rw [eta hc.1, ← hK, ite_eq_right (Finset.notMem_empty j), Finset.erase_empty] at key
    refine le_trans (le_of_eq (congrArg abs ?_)) key
    have := TruncErr.isProbabilityMeasure_lawT (n := n) (p := p) hd hlam hrI
    set F' := t'.2.1 with hF'
    set C' := t'.2.2 with hC'
    have hPm : Measurable fun κ : KEnvV (Torus d n) d =>
        ∏ x ∈ C', ((if κ.1.1 x then (1 : ℝ) else 0) - r) := by
      refine Finset.measurable_prod _ fun x _ => ?_
      exact (measurable_from_top (f := fun c : Bool => (if c then (1 : ℝ) else 0) - r)).comp
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))
    have hPb : ∀ κ : KEnvV (Torus d n) d,
        |∏ x ∈ C', ((if κ.1.1 x then (1 : ℝ) else 0) - r)| ≤ 1 := by
      intro κ
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
      rw [abs_le]
      split <;> constructor <;> linarith [hr.1, hr.2]
    have hind : ∀ E : Finset (Torus d n),
        ∫ κ, G2 b₀ S F j E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r) ∂lawT d n lam r p
          = (∫ κ, G1 r b₀ S F ∅ j E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r)
              ∂lawT d n lam r p)
            - (if insert j F ⊆ E then 1 else 0) * (if (∅ : Finset (Torus d n)) = C' then 1 else 0)
          := by
      intro E
      set c : ℝ := if insert j F ⊆ E then 1 else 0 with hc0
      have hG : ∀ κ : KEnvV (Torus d n) d, G2 b₀ S F j E κ = G1 r b₀ S F ∅ j E κ - c := by
        intro κ
        unfold G1 G2
        rw [hc0]
        by_cases hj : j ∈ E
        · simp only [ite_eq_left hj, Finset.prod_empty, mul_one, Finset.prod_boole]
          congr 1
          exact ite_congr (propext (by
            rw [Finset.insert_subset_iff, and_iff_right hj]; rfl)) (fun _ => rfl) fun _ => rfl
        · rw [ite_eq_right hj, ite_eq_right hj,
            ite_eq_right fun h => hj (h (Finset.mem_insert_self _ _)), sub_zero]
      have i1 : Integrable (fun κ => G1 r b₀ S F ∅ j E κ *
          ∏ x ∈ C', ((if κ.1.1 x then (1 : ℝ) else 0) - r)) (lawT d n lam r p) := by
        refine Integrable.of_bound ((hmeas E).mul hPm).aestronglyMeasurable 1
          (ae_of_all _ fun κ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (G1_bound r hr b₀ S F ∅ j E κ) (hPb κ) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
      have i2 : Integrable (fun κ : KEnvV (Torus d n) d => c *
          ∏ x ∈ C', ((if κ.1.1 x then (1 : ℝ) else 0) - r)) (lawT d n lam r p) := by
        refine (Integrable.of_bound hPm.aestronglyMeasurable 1
          (ae_of_all _ fun κ => ?_)).const_mul c
        rw [Real.norm_eq_abs]
        exact hPb κ
      have hE : ∫ κ, (∏ x ∈ C', ((if κ.1.1 x then (1 : ℝ) else 0) - r)) ∂lawT d n lam r p
          = if (∅ : Finset (Torus d n)) = C' then 1 else 0 := by
        have e : Ex r (fun a : Torus d n → Bool => ∏ x ∈ C', cb r (a x))
            = if (∅ : Finset (Torus d n)) = C' then 1 else 0 := by
          have := Ex_two (r := r) (∅ : Finset (Torus d n)) C'
          simp only [Finset.prod_empty, one_mul] at this
          rw [this]
          split
          · rename_i h
            rw [← h, Finset.card_empty, pow_zero]
          · rfl
        exact (integral_bits hd hlam hrI fun a => ∏ x ∈ C', cb r (a x)).trans e
      simp only [hG, sub_mul]
      rw [integral_sub i1 i2, integral_const_mul, hE]
    have hQ : (r * (1 - r)) ^ C'.card ≠ 0 :=
      pow_ne_zero _ (mul_pos hr.1 (by linarith [hr.2])).ne'
    have hsum : ∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) *
        ((if insert j F ⊆ E then 1 else 0) * (if (∅ : Finset (Torus d n)) = C' then 1 else 0))
          = (if F' = insert j F ∧ C' = ∅ then 1 else 0) := by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, alt_ind]
      by_cases h1 : F' = insert j F <;> by_cases h2 : C' = ∅
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1]
      · simp [h1]
    unfold coefM
    simp only [hind, mul_sub]
    rw [Finset.sum_sub_distrib, hsum, sub_div]
    congr 1
    split
    · rename_i h
      rw [h.2, Finset.card_empty, pow_zero, div_one]
    · rw [zero_div]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.KBoundStmt_holds
