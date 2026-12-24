/-
Interval property and lattice convexity of the aggregate and of the fired set (Propositions `prop:convex` and
`prop:fired`), and the rotated sites outside the aggregate. The steps of `RowsCardinal.lean` used here are hypotheses:
the inductions on the number of particles for `rowC1` and `rowF3`, the chords of the column tops for `rowC5` and
`rowF4`, and `rowE1`.
-/
import FinalRotorPaths.RowsCardinal
import FinalRotors.S2
import FinalRotors.S3
import AlignedRotor.Process

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### Basic facts on the aggregate -/

private lemma cvx_exists (n : ℕ) : ∃ A u, IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u :=
  IsRotorStack.exists_isStackAggregate alignedStack_isRotorStack_holds (fun x => init_single_nonneg n x)
    ((Set.finite_singleton 0).subset Pi.support_single_subset)

private lemma cvx_fired_finite {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : {x | 0 < u x}.Finite := by
  obtain ⟨l, -, -, -, rfl⟩ := h
  exact l.toFinset.finite_toSet.subset fun x hx => List.mem_toFinset.2 (List.count_pos_iff.1 hx)

private lemma cvx_finite {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : A.Finite := by
  have hU := cvx_fired_finite h
  refine ((Set.finite_singleton (0 : Z2)).union
    (Set.finite_iUnion fun d : Fin 4 => hU.image fun y => y + step d)).subset fun x hx => ?_
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  have hin := AggregateInflow_holds n A u h x
  rw [Set.indicator_of_mem hx, if_neg h0, sub_zero] at hin
  have hex : ∃ d, 0 < u (x - step d) := by
    by_contra hc
    push Not at hc
    have hz : ∀ d : Fin 4, dep d (u (x - step d) : ℤ) = 0 := by
      intro d
      rw [Nat.le_zero.1 (hc d), Nat.cast_zero]
      revert d
      decide
    have hs : ∑ d : Fin 4, dep d (u (x - step d) : ℤ) = 0 := Finset.sum_eq_zero fun d _ => hz d
    have hin' : ∑ d : Fin 4, dep d (u (x - step d) : ℤ) - (u x : ℤ) = 1 := hin
    rw [hs] at hin'
    omega
  obtain ⟨d, hd⟩ := hex
  exact Set.mem_iUnion.2 ⟨d, x - step d, hd, sub_add_cancel _ _⟩

private lemma cvx_zero {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 ((0 : ℕ) : ℤ)) A u) : A = ∅ ∧ ∀ x, u x = 0 := by
  obtain ⟨l, hl, -, hA, rfl⟩ := h
  have hσ : ∀ x : Z2, (StackState.init (Pi.single 0 ((0 : ℕ) : ℤ)) : StackState Z2).σ x = 0 := by
    intro x
    show (Pi.single 0 ((0 : ℕ) : ℤ) : Z2 → ℤ) x = 0
    rw [Nat.cast_zero, Pi.single_zero]
    rfl
  cases l with
  | nil =>
    refine ⟨?_, fun x => rfl⟩
    rw [hA]
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : (StackState.init (Pi.single 0 ((0 : ℕ) : ℤ)) : StackState Z2).σ x = 1 := hx
    rw [hσ x] at h1
    exact zero_ne_one h1
  | cons y l =>
    have h1 : 2 ≤ (StackState.init (Pi.single 0 ((0 : ℕ) : ℤ)) : StackState Z2).σ y := hl.1
    rw [hσ y] at h1
    omega

private lemma cvx_origin {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (hn : 0 < n) : (0 : Z2) ∈ A := by
  obtain ⟨l, hl, hc, hA, -⟩ := h
  rw [hA]
  have h1 := LaplacianGrowth.RotorAggregate.one_le_moveList_σ_of_mem alignedStack (0 : Z2) _ l hl (Or.inr (by
    show 1 ≤ (Pi.single 0 (n : ℤ) : Z2 → ℤ) 0
    rw [Pi.single_eq_same]
    omega))
  have h2 := hc 0
  exact le_antisymm h2 h1

private lemma cvx_support {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : {x | 0 < visits A u x} = A := by
  ext x
  show 0 < u x + A.indicator 1 x ↔ x ∈ A
  by_cases hx : x ∈ A
  · simp [hx]
  · rw [Set.indicator_of_notMem hx, add_zero]
    exact ⟨fun h0 => used_mem h x h0, fun h0 => absurd h0 hx⟩

/-! ### Rows and columns under one more particle -/

private lemma cvx_single (y : Z2) : RowsIv {y} ∧ ColsIv {y} := by
  have key : ∀ (i : Fin 2) (e : Z2), e i = 1 → ∀ x ∈ ({y} : Set Z2), ∀ k : ℕ,
      x + k • e ∈ ({y} : Set Z2) → ∀ j ≤ k, x + j • e ∈ ({y} : Set Z2) := by
    intro i e he x hx k hk j hj
    rw [Set.mem_singleton_iff] at hx hk
    rw [hx] at hk ⊢
    have h1 := congrFun hk i
    simp only [Pi.add_apply, Pi.smul_apply, he] at h1
    have h2 : k = 0 := by
      rw [nsmul_eq_mul, mul_one] at h1
      omega
    obtain rfl : j = 0 := by omega
    simp
  exact ⟨key 0 (step 0) (by decide), key 1 (step 1) (by decide)⟩

/-- **C1**, by induction on the number of particles. -/
theorem rowC1_of (h1 : rowC1a) (h2 : rowS0) (h3 : rowG2) : rowC1 := by
  intro n
  induction n with
  | zero =>
    intro A u h
    obtain ⟨rfl, -⟩ := cvx_zero h
    exact ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩
  | succ n ih =>
    intro A' u' h'
    obtain ⟨A, u, h⟩ := cvx_exists n
    obtain ⟨k, p, hp0, hpA, hpk, hA', hstep, -⟩ := h2 n A u A' u' h h'
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨rfl, -⟩ := cvx_zero h
      rw [hA', insert_empty_eq]
      exact cvx_single _
    · have h0 := cvx_origin h hn
      have hk : k ≠ 0 := by
        rintro rfl
        rw [hp0] at hpk
        exact hpk h0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hnb : ∃ d, p (m + 1) + step d ∈ A := by
        have hs := hstep m (Nat.lt_succ_self m)
        generalize departureDir _ = d at hs
        refine ⟨d + 2, ?_⟩
        have hz : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
        rw [hs, add_assoc, hz, add_zero]
        exact hpA m (Nat.lt_succ_self m)
      rw [hA']
      refine h1 A (p (m + 1)) (visits A' u') (cvx_finite h) (ih A u h).1 (ih A u h).2 hpk hnb ?_
        (h3 _ A' u' h').2
      rw [cvx_support h', hA']

/-- **F3**, by induction on the number of particles. -/
theorem rowF3_of (hF1 : rowF1) (hF2 : rowF2) (hC1 : rowC1) : rowF3 := by
  intro n
  induction n with
  | zero =>
    intro A u h
    obtain ⟨-, hu⟩ := cvx_zero h
    have hpos : ∀ x, ¬ 0 < u x := fun x => by
      rw [hu x]
      exact lt_irrefl 0
    exact ⟨fun x hx => absurd hx (hpos x), fun x hx => absurd hx (hpos x)⟩
  | succ n ih =>
    intro A' u' h'
    obtain ⟨A, u, h⟩ := cvx_exists n
    have hg := ih A u h
    rcases hF1 n A u A' u' h h' hg (hC1 _ A' u' h').1 with hgood | ⟨x, hx1, hx2, hx3, hx4⟩
    · exact hgood
    · exact absurd hx4 (hF2 n A u A' u' h h' hg x hx1 hx2 hx3)

/-! ### From the column tops to lattice convexity -/

/-- A set connected by nearest neighbour steps meets every column between two columns which it meets. -/
private lemma cvx_colrange {S : Set Z2} (hS : NNConnected S) : ColumnRange S := by
  rintro l j ⟨a, ha⟩ ⟨b, hb⟩ m hlm hmj
  have hpath := hS _ ha _ hb
  have key : ∀ y : Z2, Relation.ReflTransGen (fun a b => b ∈ S ∧ (zd 2).Adj a b) ![l, a] y →
      ∀ m : ℤ, l ≤ m → m ≤ y 0 → ∃ z ∈ S, z 0 = m := by
    intro y hy
    induction hy with
    | refl =>
      intro m h1 h2
      have h3 : (![l, a] : Z2) 0 = l := rfl
      exact ⟨_, ha, by omega⟩
    | @tail c d _ hcd ih =>
      intro m h1 h2
      by_cases h3 : m ≤ c 0
      · exact ih m h1 h3
      · have h4 := (zd_adj_iff 2 _ _).1 hcd.2
        rw [Fin.sum_univ_two] at h4
        have h5 := abs_nonneg (c 1 - d 1)
        have h6 := neg_le_abs (c 0 - d 0)
        exact ⟨d, hcd.1, by omega⟩
  obtain ⟨z, hz, hzm⟩ := key _ hpath m hlm hmj
  refine ⟨z 1, ?_⟩
  have : (![m, z 1] : Z2) = z := by
    funext i
    fin_cases i
    · exact hzm.symm
    · rfl
  rwa [this]

/-- A set of comparison sets with finite support has a connected support. -/
private lemma cvx_nn {f : Z2 → ℕ} (hfin : {x | 0 < f x}.Finite) (hcc : CompConnected f) :
    NNConnected {x | 0 < f x} := by
  set M : ℕ := hfin.toFinset.sup fun x => (x 0).natAbs with hM
  have hbd : ∀ x : Z2, 0 < f x → (x 0).natAbs ≤ M := fun x hx =>
    Finset.le_sup (f := fun x : Z2 => (x 0).natAbs) (hfin.mem_toFinset.2 hx)
  have key : {x | f (x + ![2 * (M : ℤ) + 1, 0]) < f x} = {x | 0 < f x} := by
    ext x
    refine ⟨fun hx => (Nat.zero_le _).trans_lt hx, fun hx => ?_⟩
    have h1 : f (x + ![2 * (M : ℤ) + 1, 0]) = 0 := by
      by_contra hc
      have h2 := hbd _ (Nat.pos_of_ne_zero hc)
      have h3 := hbd x hx
      have h4 : (x + ![2 * (M : ℤ) + 1, 0]) 0 = x 0 + (2 * (M : ℤ) + 1) := rfl
      omega
    show f (x + ![2 * (M : ℤ) + 1, 0]) < f x
    rw [h1]
    exact hx
  have h := hcc ![2 * (M : ℤ) + 1, 0]
  rwa [key] at h

private lemma cvx_top {S : Set Z2} (hS : S.Finite) {c : ℤ} (hc : ∃ h, ![c, h] ∈ S) :
    ∃ h, IsColTop S c h := by
  obtain ⟨h0, hh0⟩ := hc
  have hT : {h : ℤ | ![c, h] ∈ S}.Finite := by
    refine (hS.image fun z => z 1).subset fun h hh => ?_
    exact ⟨_, hh, rfl⟩
  obtain ⟨h, hh, hmax⟩ := Set.exists_max_image {h : ℤ | ![c, h] ∈ S} id hT ⟨h0, hh0⟩
  exact ⟨h, hh, hmax⟩

private lemma cvx_chords (hC2 : rowC2) (hC3 : rowC3) {f : Z2 → ℕ} (hfin : {x | 0 < f x}.Finite)
    (hcc : CompConnected f) : TopChords {x | 0 < f x} := by
  intro l m j h1 h h2 hlm hmj tl tm tj
  have hrange := cvx_colrange (cvx_nn hfin hcc)
  have htop : ∀ c : ℤ, ∃ t : ℤ, l ≤ c → c ≤ j → IsColTop {x | 0 < f x} c t := by
    intro c
    by_cases hc : l ≤ c ∧ c ≤ j
    · obtain ⟨t, ht⟩ := cvx_top hfin (hrange l j ⟨h1, tl.1⟩ ⟨h2, tj.1⟩ c hc.1 hc.2)
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hc⟩
  choose H hH using htop
  have huniq : ∀ (c t : ℤ), l ≤ c → c ≤ j → IsColTop {x | 0 < f x} c t → H c = t := by
    intro c t a b ht
    have := hH c a b
    exact le_antisymm (ht.2 _ this.1) (this.2 _ ht.1)
  have key := hC3 l j H (fun i i' p hp hli hii hpj =>
    hC2 f hfin hcc i i' p _ _ _ _ hp hii (hH i (by omega) (by omega)) (hH (i + p) (by omega) (by omega))
      (hH i' (by omega) (by omega)) (hH (i' + p) (by omega) (by omega))) l m j le_rfl hlm hmj le_rfl
  rwa [huniq l h1 le_rfl (by omega) tl, huniq m h (by omega) (by omega) tm,
    huniq j h2 (by omega) le_rfl tj] at key

/-- The reflection in the horizontal axis. -/
private def cvx_refl : Z2 ≃+ Z2 where
  toFun z := ![z 0, -(z 1)]
  invFun z := ![z 0, -(z 1)]
  left_inv z := by
    funext i
    fin_cases i <;> simp
  right_inv z := by
    funext i
    fin_cases i <;> simp
  map_add' a b := by
    funext i
    fin_cases i
    · simp
    · simp [add_comm]

/-- The reflection in the diagonal. -/
private def cvx_swap : Z2 ≃+ Z2 where
  toFun z := ![z 1, z 0]
  invFun z := ![z 1, z 0]
  left_inv z := by
    funext i
    fin_cases i <;> simp
  right_inv z := by
    funext i
    fin_cases i <;> simp
  map_add' a b := by
    funext i
    fin_cases i <;> simp

private lemma cvx_refl_refl (z : Z2) : cvx_refl (cvx_refl z) = z := cvx_refl.left_inv z

private lemma cvx_swap_swap (z : Z2) : cvx_swap (cvx_swap z) = z := cvx_swap.left_inv z

private lemma cvx_refl_adj (a b : Z2) : (zd 2).Adj (cvx_refl a) (cvx_refl b) ↔ (zd 2).Adj a b := by
  have h : |-(a 1) - -(b 1)| = |a 1 - b 1| := by rw [neg_sub_neg, abs_sub_comm]
  rw [zd_adj_iff, zd_adj_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  show |a 0 - b 0| + |-(a 1) - -(b 1)| = 1 ↔ _
  rw [h]

private lemma cvx_swap_adj (a b : Z2) : (zd 2).Adj (cvx_swap a) (cvx_swap b) ↔ (zd 2).Adj a b := by
  rw [zd_adj_iff, zd_adj_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  show |a 1 - b 1| + |a 0 - b 0| = 1 ↔ _
  rw [add_comm]

private lemma cvx_convex (hC0 : rowC0) (hC2 : rowC2) (hC3 : rowC3) (hC4 : rowC4) {f : Z2 → ℕ}
    (hfin : {x | 0 < f x}.Finite) (hcc : CompConnected f) (hcol : ColsIv {x | 0 < f x}) :
    LatticeConvex {x | 0 < f x} := by
  refine hC4 _ hfin hcol (cvx_colrange (cvx_nn hfin hcc)) (cvx_chords hC2 hC3 hfin hcc) ?_
  have hm : mirror {x | 0 < f x} = {x | 0 < (f ∘ cvx_refl) x} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      show 0 < f (cvx_refl (cvx_refl z))
      rwa [cvx_refl_refl]
    · intro hx
      exact ⟨cvx_refl x, hx, cvx_refl_refl x⟩
  rw [hm]
  have hr : {x | 0 < (f ∘ cvx_refl) x}.Finite :=
    Set.Finite.preimage (f := cvx_refl) (s := {x | 0 < f x}) cvx_refl.injective.injOn hfin
  exact cvx_chords hC2 hC3 hr (hC0 cvx_refl cvx_refl_adj f hcc)

/-- **C5.** The aggregate is lattice convex. -/
theorem rowC5_of (hC1 : rowC1) (hG2 : rowG2) (hC0 : rowC0) (hC2 : rowC2) (hC3 : rowC3) (hC4 : rowC4) :
    rowC5 := by
  intro n A u h
  have hs := cvx_support h
  have := cvx_convex hC0 hC2 hC3 hC4 (f := visits A u) (by rw [hs]; exact cvx_finite h) (hG2 n A u h).2
    (by rw [hs]; exact (hC1 n A u h).2)
  rwa [hs] at this

/-- **F4.** The fired set is lattice convex: the same argument with rows and columns exchanged. -/
theorem rowF4_of (hG2 : rowG2) (hF3 : rowF3) (hC0 : rowC0) (hC2 : rowC2) (hC3 : rowC3) (hC4 : rowC4) :
    rowF4 := by
  intro n A u h z hz
  have hfin : {x | 0 < (u ∘ cvx_swap) x}.Finite :=
    Set.Finite.preimage (f := cvx_swap) (s := {x | 0 < u x}) cvx_swap.injective.injOn (cvx_fired_finite h)
  have hrow := (hF3 n A u h).1
  have hstep : cvx_swap (step 1) = step 0 := by
    funext i
    fin_cases i <;> rfl
  have hcol : ColsIv {x | 0 < (u ∘ cvx_swap) x} := by
    intro x hx k hk j hj
    have e : ∀ i : ℕ, cvx_swap (x + i • step 1) = cvx_swap x + i • step 0 := fun i => by
      rw [map_add, map_nsmul, hstep]
    show 0 < u (cvx_swap (x + j • step 1))
    rw [e]
    have hk' : 0 < u (cvx_swap (x + k • step 1)) := hk
    rw [e] at hk'
    exact hrow (cvx_swap x) hx k hk' j hj
  have hlc := cvx_convex hC0 hC2 hC3 hC4 hfin (hC0 cvx_swap cvx_swap_adj u (hG2 n A u h).1) hcol
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w => ⟨w.im, w.re⟩
      map_add' := fun a b => by apply Complex.ext <;> simp
      map_smul' := fun c a => by apply Complex.ext <;> simp }
  have hL : ∀ x, L (toC x) = toC (cvx_swap x) := fun x => by
    apply Complex.ext <;> rfl
  have h1 : L (toC z) ∈ L '' convexHull ℝ (toC '' {x | 0 < u x}) := Set.mem_image_of_mem L hz
  rw [L.image_convexHull, hL] at h1
  have h2 : toC (cvx_swap z) ∈ convexHull ℝ (toC '' {x | 0 < (u ∘ cvx_swap) x}) := by
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨cvx_swap x, ?_, (hL x).symm⟩
    show 0 < u (cvx_swap (cvx_swap x))
    rwa [cvx_swap_swap]
  have h3 : 0 < u (cvx_swap (cvx_swap z)) := hlc _ h2
  rwa [cvx_swap_swap] at h3

/-! ### The rotated sites outside the aggregate -/

/-- **E1.** -/
theorem rowE1_of (hC1 : rowC1) : rowE1 := by
  intro n A u h
  have first : ∀ x ∈ A, mulI x ∉ A → u x = 0 ∧ mulI (x - step 0) ∈ A := by
    intro x hx hix
    have hv : rotCount A u x = 0 := by
      have hu : u (mulI x) = 0 := by
        by_contra hc
        exact hix (used_mem h _ (Nat.pos_of_ne_zero hc))
      unfold rotCount
      rw [hu, Set.indicator_of_notMem hix]
      rfl
    have hux : u x = 0 := Nat.le_zero.1 (hv ▸ ((rotCount_bounds_holds n A u h).1 x).1)
    refine ⟨hux, ?_⟩
    have hmono : ∀ (d : Fin 4) (a b : ℤ), a ≤ b → dep d a ≤ dep d b := fun d a b hab =>
      Int.ediv_le_ediv (by norm_num) (by omega)
    have hle : inflow (fun y => (u y : ℤ)) x ≤ inflow (fun y => (rotCount A u y : ℤ)) x := by
      unfold inflow
      simp only [hv, hux]
      refine sub_le_sub_right (Finset.sum_le_sum fun d _ => hmono d _ _ ?_) _
      exact_mod_cast ((rotCount_bounds_holds n A u h).1 _).1
    rw [inflow_rotCount_holds n A u h x, AggregateInflow_holds n A u h x, Set.indicator_of_mem hx] at hle
    have e : (![1, 0] : Z2) = step 0 := by decide
    rw [e] at hle
    by_contra hc
    rw [Set.indicator_of_notMem hc] at hle
    omega
  refine ⟨first, fun x hx hx1 => ?_⟩
  by_contra hix
  have hp : mulI (x + step 0) = mulI x + step 1 := by
    funext i
    fin_cases i <;> simp [mulI, step]
  have hm : mulI (x - step 0) = mulI x - step 1 := by
    funext i
    fin_cases i <;> simp [mulI, step, sub_eq_add_neg]
  have h1 := (first x hx hix).2
  have h2 : mulI (x + step 0) ∈ A := by
    by_contra hc
    have := (first _ hx1 hc).2
    rw [add_sub_cancel_right] at this
    exact hix this
  rw [hm] at h1
  rw [hp] at h2
  have e2 : mulI x - step 1 + (2 : ℕ) • step 1 = mulI x + step 1 := by
    rw [two_nsmul]
    abel
  have e1 : mulI x - step 1 + (1 : ℕ) • step 1 = mulI x := by
    rw [one_nsmul, sub_add_cancel]
  have h3 := (hC1 n A u h).2 _ h1 2 (by rw [e2]; exact h2) 1 (by norm_num)
  rw [e1] at h3
  exact hix h3

end FinalRotors

#print axioms FinalRotors.rowC1_of
#print axioms FinalRotors.rowF3_of
#print axioms FinalRotors.rowC5_of
#print axioms FinalRotors.rowF4_of
#print axioms FinalRotors.rowE1_of
