/-
`MomentPiece`: each moment at retention `1` is a finite sum of polynomials in `r` times sums over
connected graphs.
-/
import LongRange.StageBTaylor
import LongRange.Taylor.MomentSum
import LongRange.Tree.TreeStatePiece
import LongRange.Tree.TreeNewPiece
import LongRange.WalkMassPiece

namespace ArwLongrange.StageB

open ArwLongrange ArwMonotonicity TreeVisits

/-! ## Finite combinations of graph sums -/

/-- A finite combination of sums over connected graphs, with polynomial coefficients. -/
def GComb (F : ℕ → ℝ → ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (E : ∀ j, List (Fin (n j + 1) × Fin (n j + 1)))
    (c : ι → Polynomial ℂ), (∀ j, Conn (E j)) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ α ∈ Set.Ioc (0:ℝ) (1/4), ∀ r : ℂ,
        F d α r = ∑ j, (c j).eval r * (graphSum d α (E j) : ℂ)

lemma GComb.congr {F F' : ℕ → ℝ → ℂ → ℂ} (hF : GComb F)
    (h : ∀ d : ℕ, 1 ≤ d → ∀ α ∈ Set.Ioc (0:ℝ) (1/4), ∀ r : ℂ, F' d α r = F d α r) :
    GComb F' := by
  obtain ⟨ι, _, n, E, c, hc, he⟩ := hF
  exact ⟨ι, inferInstance, n, E, c, hc, fun d hd α hα r => (h d hd α hα r).trans (he d hd α hα r)⟩

lemma GComb.single {n : ℕ} {E : List (Fin (n + 1) × Fin (n + 1))} (hE : Conn E) :
    GComb fun d α _ => (graphSum d α E : ℂ) :=
  ⟨Unit, inferInstance, fun _ => n, fun _ => E, fun _ => 1, fun _ => hE,
    fun d _ α _ r => by simp⟩

lemma GComb.poly_mul {F : ℕ → ℝ → ℂ → ℂ} (hF : GComb F) (Q : Polynomial ℂ) :
    GComb fun d α r => Q.eval r * F d α r := by
  obtain ⟨ι, _, n, E, c, hc, he⟩ := hF
  refine ⟨ι, inferInstance, n, E, fun j => Q * c j, hc, fun d hd α hα r => ?_⟩
  simp only [he d hd α hα r, Finset.mul_sum, Polynomial.eval_mul, mul_assoc]

lemma GComb.sum {κ : Type} (S : Finset κ) {F : κ → ℕ → ℝ → ℂ → ℂ} (hF : ∀ i ∈ S, GComb (F i)) :
    GComb fun d α r => ∑ i ∈ S, F i d α r := by
  have H : ∀ i : S, GComb (F i) := fun i => hF i i.2
  choose ι hι n E c hc he using H
  refine ⟨Σ i : S, ι i, inferInstance, fun j => n j.1 j.2, fun j => E j.1 j.2,
    fun j => c j.1 j.2, fun j => hc _ _, fun d hd α hα r => ?_⟩
  dsimp only
  rw [← Finset.sum_coe_sort S fun i => F i d α r, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => he i d hd α hα r

/-! ## The sum over the steps with a given set of equalities -/

variable {n : ℕ}

/-- The vertex above the non-root vertex `i + 2`. -/
def par (i : Fin n) : Fin (n + 2) := ⟨((i : ℕ) + 2) / 2, by omega⟩

/-- The non-root vertex `i + 2`. -/
def kid (i : Fin n) : Fin (n + 2) := ⟨(i : ℕ) + 2, by omega⟩

/-- Vertices are identified by the pairs of `S`, and the two roots `0` and `1`. -/
def vset (S : Finset (Fin (n + 2) × Fin (n + 2))) : Setoid (Fin (n + 2)) :=
  Relation.EqvGen.setoid fun a b => (a, b) ∈ S ∨ (a = 0 ∧ b = 1)

/-- The classes of the identified vertices form a connected graph along the tree, and the sum over
the steps which respect the identifications is its graph sum. -/
lemma exists_graph (S : Finset (Fin (n + 2) × Fin (n + 2))) :
    ∃ (k : ℕ) (E : List (Fin (k + 1) × Fin (k + 1))), Conn E ∧
      ∀ d : ℕ, 1 ≤ d → ∀ α ∈ Set.Ioc (0:ℝ) (1/4),
        ∑' x : Fin n → Site d, (if S ⊆ patX x then stepWt (fun y => stepP α y) x else 0)
          = (graphSum d α E : ℂ) := by
  classical
  let Q := Quotient (vset S)
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨Quotient.mk _ 0⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card Q = k + 1 := ⟨Fintype.card Q - 1, by omega⟩
  let e₀ : Q ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  let e : Q ≃ Fin (k + 1) := e₀.trans (Equiv.swap (e₀ (Quotient.mk _ 0)) 0)
  let cl : Fin (n + 2) → Fin (k + 1) := fun v => e (Quotient.mk _ v)
  have hcl0 : cl 0 = 0 := Equiv.swap_apply_left _ _
  have hrel : ∀ a b, ((a, b) ∈ S ∨ (a = 0 ∧ b = 1)) → cl a = cl b := fun a b hab =>
    congrArg e (Quotient.sound (Relation.EqvGen.rel a b hab))
  have hcl1 : cl 1 = 0 := (hrel 0 1 (Or.inr ⟨rfl, rfl⟩)).symm.trans hcl0
  have hsurj : ∀ c, ∃ v, cl v = c := fun c => by
    obtain ⟨v, hv⟩ := Quotient.exists_rep (e.symm c)
    exact ⟨v, by simp [cl, hv]⟩
  have huniv : ∀ {β : Type} (f : Fin (n + 2) → β), (∀ a b, (a, b) ∈ S → f a = f b) →
      f 0 = f 1 → ∀ a b, cl a = cl b → f a = f b := by
    intro β f hS h01 a b hab
    have h := Quotient.exact (e.injective hab)
    clear hab
    change Relation.EqvGen _ a b at h
    induction h with
    | rel a b h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact hS _ _ h
      · exact h01
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let E : List (Fin (k + 1) × Fin (k + 1)) := List.ofFn fun i : Fin n => (cl (par i), cl (kid i))
  have hconn : Conn E := by
    have H : ∀ v (hv : v < n + 2),
        Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) 0 (cl ⟨v, hv⟩) := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro hv
        match v, hv, ih with
        | 0, _, _ => exact hcl0 ▸ .refl
        | 1, _, _ => exact hcl1 ▸ .refl
        | m + 2, hv, ih =>
          refine (ih ((m + 2) / 2) (by omega) (by omega)).tail (Or.inl ?_)
          exact List.mem_ofFn.2 ⟨⟨m, by omega⟩, rfl⟩
    intro c
    obtain ⟨v, rfl⟩ := hsurj c
    exact H v v.2
  refine ⟨k, E, hconn, fun d hd α hα => ?_⟩
  let Y : (Fin k → Site d) → Fin (k + 1) → Site d := fun y => Fin.cons 0 y
  let X : (Fin k → Site d) → Fin n → Site d := fun y i => Y y (cl (kid i)) - Y y (cl (par i))
  have hstep : ∀ (x : Fin n → Site d) (i : Fin n),
      posX x (i + 2) = posX x (((i : ℕ) + 2) / 2) + x i := by
    intro x i
    have h2 := Nat.div_add_mod ((i : ℕ) + 2) 2
    have := posX_child x (v := ((i : ℕ) + 2) / 2) (c := ((i : ℕ) + 2) % 2) (by omega) (by omega)
    rw [h2] at this
    rw [this, stepAt, dite_eq_left (⟨by omega, by omega⟩ : 2 ≤ (i : ℕ) + 2 ∧ (i : ℕ) + 2 - 2 < n)]
    exact congrArg _ (congrArg x (Fin.ext (by simp)))
  have hposX : ∀ (y : Fin k → Site d) (v : ℕ) (hv : v < n + 2),
      posX (X y) v = Y y (cl ⟨v, hv⟩) := by
    intro y v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      match v, hv, ih with
      | 0, _, _ =>
        rw [posX_zero]
        exact ((congrArg (Y y) hcl0).trans (Fin.cons_zero _ _)).symm
      | 1, _, _ =>
        rw [posX_one]
        exact ((congrArg (Y y) hcl1).trans (Fin.cons_zero _ _)).symm
      | m + 2, hv, ih =>
        have h1 := hstep (X y) ⟨m, by omega⟩
        dsimp only at h1
        rw [h1, ih ((m + 2) / 2) (by omega) (by omega)]
        exact add_sub_cancel _ _
  have hinj : Function.Injective X := by
    intro y y' hyy
    funext c
    obtain ⟨v, hv⟩ := hsurj c.succ
    have h1 := hposX y v v.2
    rw [hyy, hposX y' v v.2] at h1
    simpa [Y, hv] using h1.symm
  have hsupp : Function.support (fun x : Fin n → Site d =>
      if S ⊆ patX x then stepWt (fun z => stepP α z) x else 0) ⊆ Set.range X := by
    intro x hx
    have hS : S ⊆ patX x := by
      by_contra h
      exact hx (ite_eq_right h)
    have hf : ∀ a b : Fin (n + 2), cl a = cl b → posX x a = posX x b :=
      huniv (fun v => posX x v)
        (fun a b hab => by simpa [patX] using hS hab)
        (show posX x 0 = posX x 1 by rw [posX_zero, posX_one])
    choose rep hrep using hsurj
    let y : Fin k → Site d := fun c => posX x (rep c.succ)
    have hY : ∀ v : Fin (n + 2), Y y (cl v) = posX x v := by
      intro v
      rcases Fin.eq_zero_or_eq_succ (cl v) with h | ⟨c, hc⟩
      · rw [h, ← hf 0 v (hcl0.trans h.symm)]
        exact (posX_zero x).symm
      · rw [hc]
        exact hf _ _ ((hrep _).trans hc.symm)
    refine ⟨y, funext fun i => ?_⟩
    change Y y (cl (kid i)) - Y y (cl (par i)) = x i
    rw [hY, hY]
    exact sub_eq_of_eq_add' (hstep x i)
  have hXS : ∀ y, S ⊆ patX (X y) := by
    rintro y ⟨a, b⟩ hab
    simp only [patX, Finset.mem_filter_univ]
    rw [hposX y a a.2, hposX y b b.2]
    exact congrArg (Y y) (hrel a b (Or.inl hab))
  have hwt : ∀ y, stepWt (fun z => stepP α z) (X y)
      = ((eps d α ^ E.length *
          (E.map fun f => weight α (Y y f.2 - Y y f.1)).prod : ℝ) : ℂ) := by
    intro y
    have h1 : (E.map fun f => weight α (Y y f.2 - Y y f.1)).prod = ∏ i, weight α (X y i) := by
      simp only [E, List.map_ofFn, List.prod_ofFn, Function.comp_def, X]
    have h2 : E.length = n := List.length_ofFn
    rw [h1, h2]
    simp only [stepWt, stepP, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hinj.tsum_eq hsupp]
  simp only [hXS, ite_true, hwt]
  rw [← Complex.ofReal_tsum, tsum_mul_left]
  rfl

/-! ## The tree as a combination of graph sums -/

lemma stepLaw {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/4)) :
    IsStepLaw (fun x : Site d => stepP α x) (eps d α) := by
  obtain ⟨_, c, C, _, _, H⟩ := WalkMassPiece_holds d hd
  obtain ⟨_, _, h3, h4⟩ := H α hα
  exact ⟨fun x => (h3 x).1, h4, fun x => (h3 x).2.1⟩

/-- The sum over patterns, split by inclusion and exclusion. -/
lemma sum_pattern_eq {α' : Type*} [Fintype α'] [DecidableEq α'] (p : Finset α')
    (f : Finset α' → ℂ) :
    f p = ∑ K : Finset α', f K * ∑ S : Finset α',
      (if K ⊆ S then (-1 : ℂ) ^ (S \ K).card * (if S ⊆ p then 1 else 0) else 0) := by
  have key : ∀ K : Finset α', (∑ S : Finset α',
      (if K ⊆ S then (-1 : ℂ) ^ (S \ K).card * (if S ⊆ p then 1 else 0) else 0))
        = if K = p then 1 else 0 := by
    intro K
    by_cases hK : K ⊆ p
    swap
    · rw [ite_eq_right fun h : K = p => hK h.subset]
      refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hK
      · rw [mul_zero]
      · rfl
    have h1 : (∑ S : Finset α',
        (if K ⊆ S then (-1 : ℂ) ^ (S \ K).card * (if S ⊆ p then 1 else 0) else 0))
          = ∑ T ∈ (p \ K).powerset, (-1 : ℂ) ^ T.card := by
      simp only [mul_ite, mul_one, mul_zero, ← ite_and]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun S _ => S \ K) (fun T _ => T ∪ K) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS
        exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hS.2.2 subset_rfl)
      · intro T hT
        rw [Finset.mem_powerset] at hT
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.subset_union_right,
          Finset.union_subset (hT.trans Finset.sdiff_subset) hK⟩
      · intro S hS
        rw [Finset.mem_filter] at hS
        exact Finset.sdiff_union_of_subset hS.2.1
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine Finset.union_sdiff_cancel_right ?_
        exact (Finset.sdiff_disjoint).mono_left hT
      · exact fun S _ => rfl
    rw [h1]
    have h2 : (∑ T ∈ (p \ K).powerset, (-1 : ℂ) ^ T.card)
        = if p \ K = ∅ then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℂ))
        (Finset.sum_powerset_neg_one_pow_card (x := p \ K))
      simpa [apply_ite (fun z : ℤ => (z : ℂ))] using this
    rw [h2]
    refine if_congr ?_ rfl rfl
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => hK.antisymm h, fun h => h ▸ subset_rfl⟩
  simp only [key]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem gcomb_tree (h : ℕ) (s : ℝ) (g : (ℕ → TCell PUnit) → ℂ) (hg : IsBdd g) (b : Bool)
    (k : Fin 3) (n : ℕ) :
    GComb fun d α r => visitsBack (fun x : Site d => stepP α x) s r 1 h (List.range' 2 n)
      (fun T : ℕ → TCell (Site d) => g fun i => erase (T i))
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩) := by
  classical
  have hQ := fun K : Finset (Fin (n + 2) × Fin (n + 2)) =>
    visitsK_poly h s (relOf K) g (List.range' 2 n)
      (Function.update (fun _ => blank) 1 ⟨PUnit.unit, b, true, k⟩)
  choose Q hQ using hQ
  choose m E hE hsum using fun S : Finset (Fin (n + 2) × Fin (n + 2)) => exists_graph S
  have H : GComb fun d α r => ∑ K : Finset (Fin (n + 2) × Fin (n + 2)), (Q K).eval r *
      ∑ S : Finset (Fin (n + 2) × Fin (n + 2)),
        (if K ⊆ S then (-1 : ℂ) ^ (S \ K).card * (graphSum d α (E S) : ℂ) else 0) := by
    refine GComb.sum _ fun K _ => GComb.poly_mul (GComb.sum _ fun S _ => ?_) _
    by_cases hKS : K ⊆ S
    · refine ((GComb.single (hE S)).poly_mul (.C ((-1) ^ (S \ K).card))).congr
        fun d _ α _ r => ?_
      simp [hKS]
    · refine ((GComb.single (hE S)).poly_mul 0).congr fun d _ α _ r => ?_
      simp [hKS]
  refine H.congr fun d hd α hα r => ?_
  have hlaw := stepLaw hd hα
  have hP0 := hlaw.1
  have hP := hlaw.2.1
  rw [visitsBack_eq_tsum_pattern hP0 hP hg]
  set w : (Fin n → Site d) → ℂ := stepWt (fun x => stepP α x) with hw
  have hnorm : Summable fun x => ‖w x‖ := summable_norm_stepWt hP0 hP n
  have hws : Summable w := hnorm.of_norm
  have hind : ∀ S : Finset (Fin (n + 2) × Fin (n + 2)),
      Summable fun x => if S ⊆ patX x then w x else 0 := fun S =>
    Summable.of_norm_bounded hnorm fun x => by
      split_ifs
      · exact le_rfl
      · simp
  set F : Finset (Fin (n + 2) × Fin (n + 2)) → Finset (Fin (n + 2) × Fin (n + 2))
      → (Fin n → Site d) → ℂ := fun K S x =>
    if K ⊆ S then (-1 : ℂ) ^ (S \ K).card * (if S ⊆ patX x then w x else 0) else 0 with hF
  have hFs : ∀ K S, Summable (F K S) := by
    intro K S
    by_cases hKS : K ⊆ S
    · simpa only [hF, hKS, ite_true] using (hind S).mul_left ((-1 : ℂ) ^ (S \ K).card)
    · simpa only [hF, hKS, ite_false] using summable_zero
  have hFt : ∀ K S, (if K ⊆ S then (-1 : ℂ) ^ (S \ K).card * (graphSum d α (E S) : ℂ) else 0)
      = ∑' x, F K S x := by
    intro K S
    by_cases hKS : K ⊆ S
    · simp only [hF, hKS, ite_true]
      rw [tsum_mul_left, hsum S d hd α hα]
    · simp only [hF, hKS, ite_false, tsum_zero]
  have hpt : ∀ x, w x * visitsK h s r (relOf (patX x)) (List.range' 2 n) g
      (Function.update (fun _ => blank) 1 ⟨PUnit.unit, b, true, k⟩)
        = ∑ K, (Q K).eval r * ∑ S, F K S x := by
    intro x
    rw [← hQ (patX x) r, sum_pattern_eq (patX x) fun K => (Q K).eval r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    simp only [hF]
    split_ifs <;> ring
  rw [tsum_congr hpt, Summable.tsum_finsetSum fun K _ =>
    (summable_sum fun S _ => hFs K S).mul_left _]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum fun S _ => hFs K S]
  exact congrArg _ (Finset.sum_congr rfl fun S _ => (hFt K S).symm)

/-! ## The moments -/

lemma gcomb_emit (s : ℝ) (a : Bool) {F : Bool → Fin 3 → ℕ → ℝ → ℂ → ℂ}
    (hF : ∀ b k, GComb (F b k)) :
    GComb fun d α r => emitSum s (1 : ℂ) a fun b k => F b k d α r := by
  refine GComb.sum _ fun b _ => GComb.sum _ fun k _ => ?_
  refine ((hF b k).poly_mul
    (.C (bern (RCLike.ofReal s : ℂ) b * binw (1 : ℂ) (1 + a.toNat - b.toNat) k))).congr
    fun d _ α _ r => ?_
  rw [Polynomial.eval_C]

lemma gcomb_oldSum {F : Bool → Bool → ℕ → ℝ → ℂ → ℂ} (hF : ∀ a n, GComb (F a n)) :
    GComb fun d α r => oldSum r none fun a n => F a n d α r := by
  have h1 := (hF true true).poly_mul .X
  have h2 := (hF false true).poly_mul (1 - .X)
  have H : GComb fun d α r => ∑ i : Bool,
      (if i then (Polynomial.X.eval r) * F true true d α r
        else ((1 - Polynomial.X : Polynomial ℂ).eval r) * F false true d α r) :=
    GComb.sum _ fun i _ => by
      cases i
      · exact h2
      · exact h1
  refine H.congr fun d _ α _ r => ?_
  simp [oldSum]

lemma isBdd_card (A : Finset ℕ) (p : (ℕ → TCell PUnit) → ℕ → Prop) [∀ u, DecidablePred (p u)] :
    IsBdd fun u : ℕ → TCell PUnit => ((A.filter (p u)).card : ℂ) :=
  ⟨A.card, fun u => by
    rw [Complex.norm_natCast]
    exact_mod_cast Finset.card_filter_le _ _⟩

/-- **`MomentPiece`** holds. -/
theorem MomentPiece_holds : MomentPiece := by
  intro h hh lam _ i g
  have H : GComb fun d α r => nu (h := h) (fun x : Site d => stepP α x) (sOf lam) r 1
      ((meanOp (fun x : Site d => stepP α x) (sOf lam) r 1)^[i] (if g then Wfun else Ffun)) := by
    cases g
    · refine (gcomb_oldSum fun a _ => gcomb_emit (sOf lam) a fun b k =>
        gcomb_tree h (sOf lam) (fun u => (((Finset.Ico (2 ^ i) (2 ^ (i + 1))).filter
          fun j => Present u j ∧ (u j).new = true).card : ℂ)) (isBdd_card _ _) b k
          (2 ^ (i + 1) - 2)).congr fun d hd α hα r => ?_
      exact TreeNewPiece_holds (Site d) _ _ (stepLaw hd hα) ℂ (sOf lam) r 1 h hh i
    · refine (gcomb_oldSum fun a _ => gcomb_emit (sOf lam) a fun b k =>
        gcomb_tree h (sOf lam) (fun u => (((Finset.Ico (2 ^ (h + i)) (2 ^ (h + i + 1))).filter
          fun j => Present u j).card : ℂ)) (isBdd_card _ _) b k
          (2 ^ (h + i + 1) - 2)).congr fun d hd α hα r => ?_
      exact (TreeStatePiece_holds (Site d) _ _ (stepLaw hd hα) ℂ (sOf lam) r 1 h hh).2 i
  obtain ⟨ι, _, n, E, c, hc, he⟩ := H
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => n (e j), fun j => E (e j), fun j => c (e j), fun j => hc _,
    fun d hd α hα r => ?_⟩
  refine (he d hd α hα r).trans ?_
  exact (e.sum_comp fun j => (c j).eval r * (graphSum d α (E j) : ℂ)).symm

end ArwLongrange.StageB
