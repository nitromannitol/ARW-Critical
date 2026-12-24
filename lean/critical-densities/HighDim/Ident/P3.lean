/-
The parity vector of the visit counts (l.124, l.132). The declarations under the heading “Copies” are
copied from `ArwPoint/WalkMgf.lean` of arw-point-source, where they are private; see NOTICE.

Piece P3: the parity vector of the visit counts of the walks. For signs `s` let `v`
solve `v = s (P v + e)`, `e` the chance of leaving. Then the mean of `∏ s_j ^ Z_j` is `∏ v_i ^ h_i`,
and `1 - v ^ 2 = G a` with `a ≥ 0`. So the product is small unless `∑ a` is small, which happens
for two sign vectors at most: for `d ≥ 2` only the vector of ones can fail to have this, and for `d = 1`
only the two constant vectors. Fourier inversion on the parities gives the bound.
-/
import HighDim.Ident.Pieces
import ArwPoint.WalkMgf
import ArwStacks.InvExplore
import ArwStacks.InvTail
import ArwStacks.InvGreen
import ArwStacks.GreenBasic

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology ENNReal Classical Matrix

namespace ArwHighDim

variable {d : ℕ}

/-! ### Copies from `ArwPoint/WalkMgf.lean` -/

private lemma adj_comm (x y : Site d) : Adj x y ↔ Adj y x := by
  unfold Adj
  rw [Finset.sum_congr rfl fun k _ =>
    show (x k - y k).natAbs = (y k - x k).natAbs by omega]

private lemma transient [NeZero d] (V : Finset (Site d)) : (gridNet d V).Transient := by
  unfold Net.Transient
  rw [GridNetWalk_holds d V]
  exact (gridAdmissible d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) 1 one_pos V).transient

private lemma green_eq [NeZero d] (V : Finset (Site d)) : (gridNet d V).green = greenMat d V := by
  unfold Net.green greenMat
  rw [GridNetWalk_holds d V]

private lemma P_symm [NeZero d] (V : Finset (Site d)) (i j : V) :
    (gridNet d V).P i j = (gridNet d V).P j i := by
  rw [GridNetWalk_holds d V]
  simp only [walk, Matrix.of_apply, adj_comm (i : Site d)]

private lemma green_mul [NeZero d] (V : Finset (Site d)) :
    (1 - (gridNet d V).P) * (gridNet d V).green = 1 := by
  refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
  exact InvG.det_ne _ (transient V)

private lemma G_nonneg [NeZero d] (V : Finset (Site d)) (x j : V) : 0 ≤ greenMat d V x j := by
  rw [← green_eq]
  exact InvG.col_nonneg _ (transient V) (green_mul V) j x

private lemma G_le_diag [NeZero d] (V : Finset (Site d)) (x j : V) :
    greenMat d V x j ≤ greenMat d V j j := by
  rw [← green_eq]
  exact InvG.col_le _ (transient V) (green_mul V) j x

private lemma G_symm [NeZero d] (V : Finset (Site d)) (x j : V) :
    greenMat d V x j = greenMat d V j x := by
  rw [← green_eq]
  exact InvG.green_symm _ (P_symm V) x j
private lemma run_le [NeZero d] (V : Finset (Site d)) (w : V → ℤ) (M : ℕ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (n : ℕ) (i : V) :
    Inv.run (Inv.rule (gridNet d V) w M) f n i ≤ M :=
  ((InvExplore_holds V (fun _ => Fin d × Bool) (gridNet d V) w M).2 f).1 n i

/-- A capped run and its arrivals read only `M` letters of every site. -/
private lemma stop_fill [NeZero d] (V : Finset (Site d)) (w : V → ℤ) (M : ℕ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) :
    let g := InvT.fill M (InvT.proj M f)
    Inv.stop (gridNet d V) w M g = Inv.stop (gridNet d V) w M f ∧
      Inv.arrF (gridNet d V) g (Inv.stop (gridNet d V) w M f)
        = Inv.arrF (gridNet d V) f (Inv.stop (gridNet d V) w M f) := by
  intro g
  have hg : ∀ (i : V) (k : ℕ), k < M → f i k = g i k := by
    intro i k hk
    change f i k = if h : k < M then InvT.proj M f (i, ⟨k, h⟩) else _
    rw [dite_eq_left hk]
    rfl
  refine ⟨?_, funext fun y => ?_⟩
  · exact InvT.run_congr (InvE.adapted_rule (gridNet d V) w M) fun i k hk =>
      hg i k (hk.trans_le (run_le V w M f _ i))
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
    rw [← hg i k ((Finset.mem_range.1 hk).trans_le (run_le V w M f _ i))]

private lemma measurable_of_proj [NeZero d] (V : Finset (Site d)) (M : ℕ) {β : Type*}
    [MeasurableSpace β] (F : Inv.Fut (fun _ : V => Fin d × Bool) → β)
    (hF : ∀ f, F (InvT.fill M (InvT.proj M f)) = F f) : Measurable F := by
  have hp : Measurable (InvT.proj (L := fun _ : V => Fin d × Bool) M) :=
    Measurable.of_eval fun c => (measurable_pi_apply (c.2 : ℕ)).comp (measurable_pi_apply c.1)
  have e : F = (fun a => F (InvT.fill M a)) ∘ InvT.proj M := funext fun f => (hF f).symm
  rw [e]
  exact (measurable_of_finite _).comp hp

/-- The run which stops at the cap `M` has no particle left to move. -/
private def Solved [NeZero d] (V : Finset (Site d)) (w : V → ℤ) (M : ℕ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) : Prop :=
  ∀ i, w i + Inv.arrF (gridNet d V) f (Inv.stop (gridNet d V) w M f) i
    ≤ Inv.stop (gridNet d V) w M f i


private lemma run_isSome (ω : Stacks d) (hω : ∀ x k, ω.2 x k ≠ none) (l : List (Site d))
    (x : Site d) : ∃ n, (runList d ω l).1 x = some n := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact ⟨_, rfl⟩
  | append_singleton l a ih =>
    rw [runList_snoc]
    change ∃ n, useInstr d a (ω.2 a ((runList d ω l).2 a)) (runList d ω l).1 x = some n
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hω a ((runList d ω l).2 a))
    rw [hp]
    have harr : ∀ o : Option ℕ, ∃ n, arrive o = some n := fun o => by cases o <;> exact ⟨_, rfl⟩
    simp only [useInstr]
    rw [Function.update_apply]
    split_ifs with h1
    · exact harr _
    · rw [Function.update_apply]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ih x

private lemma jumpsOut_all (ω : Stacks d) (hω : ∀ x k, ω.2 x k ≠ none) (x : Site d) (k : ℕ) :
    jumpsOut d ω x k = k := by
  unfold jumpsOut
  rw [Finset.filter_true_of_mem fun j _ => hω x j, Finset.card_range]

private lemma arrF_eq [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (l : List (Site d)) (hl : ∀ y ∈ l, y ∈ V) (j : V) :
    Inv.arrF (gridNet d V) (fun (i : V) k => a i k) (fun i : V => l.count (i : Site d)) j
      = ∑ y ∈ Finset.univ.image (nbr (j : Site d)),
          (jumpsTo d (h, fun y k => some (a y k)) y j (l.count y) : ℤ) := by
  set ω : Stacks d := (h, fun y k => some (a y k)) with hω
  set J : Site d → ℤ := fun y => (jumpsTo d ω y j (l.count y) : ℤ) with hJ
  have hhead : ∀ (i : V) (p : Fin d × Bool),
      (gridNet d V).head i p = some j ↔ nbr (i : Site d) p = j := by
    intro i p
    simp only [gridNet]
    constructor
    · intro H
      split at H
      · exact congrArg Subtype.val (Option.some.inj H)
      · simp at H
    · intro H
      rw [dite_eq_left (H ▸ j.2 : nbr (i : Site d) p ∈ V)]
      exact congrArg some (Subtype.ext H)
  have h1 : ∀ i : V, (∑ k ∈ Finset.range (l.count (i : Site d)),
      if (gridNet d V).head i (a i k) = some j then (1 : ℤ) else 0) = J i := by
    intro i
    simp only [hJ, jumpsTo, hω, Option.some.injEq, exists_eq_left', Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hhead]
  have h2 : Inv.arrF (gridNet d V) (fun (i : V) k => a i k) (fun i : V => l.count (i : Site d)) j
      = ∑ y ∈ V, J y := by
    rw [← Finset.sum_coe_sort V J]
    exact Finset.sum_congr rfl fun i _ => h1 i
  rw [h2]
  have hV : ∀ y ∉ V, J y = 0 := by
    intro y hy
    have : l.count y = 0 := List.count_eq_zero.2 fun H => hy (hl y H)
    simp [hJ, this, jumpsTo]
  have hN : ∀ y ∉ Finset.univ.image (nbr (j : Site d)), J y = 0 := by
    intro y hy
    have : ∀ k, ¬ ∃ p, ω.2 y k = some p ∧ nbr y p = j := by
      rintro k ⟨p, -, hp⟩
      refine hy (Finset.mem_image.2 ⟨(p.1, !p.2), Finset.mem_univ _, ?_⟩)
      rw [← hp, nbr_back]
    simp only [hJ, jumpsTo]
    rw [Finset.filter_false_of_mem fun k _ => this k]
    simp
  rw [Finset.sum_subset (Finset.subset_union_left (s₁ := V)
      (s₂ := Finset.univ.image (nbr (j : Site d)))) fun y _ hy => hV y hy,
    Finset.sum_subset (Finset.subset_union_right (s₁ := V)
      (s₂ := Finset.univ.image (nbr (j : Site d)))) fun y _ hy => hN y hy]

private lemma state_count [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (l : List (Site d))
    (hl : Legal d V (h, fun y k => some (a y k)) l) (i : V) :
    ∃ n : ℕ, (runList d (h, fun y k => some (a y k)) l).1 i = some n ∧
      (n : ℤ) + l.count (i : Site d) = h i + Inv.arrF (gridNet d V) (fun (i : V) k => a i k)
        (fun i : V => l.count (i : Site d)) i := by
  have hω : ∀ (x : Site d) (k : ℕ),
      ((h, fun y k => some (a y k)) : Stacks d).2 x k ≠ none := fun _ _ => by simp
  obtain ⟨n, hn⟩ := run_isSome _ hω l i
  refine ⟨n, hn, ?_⟩
  have h1 := count_add_jumpsOut V _ l hl (i : Site d)
  rw [hn, jumpsOut_all _ hω] at h1
  rw [arrF_eq V h a l (legal_mem hl), ← Nat.cast_sum]
  exact_mod_cast h1

private lemma stop_list [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (M n : ℕ) :
    ∃ l, Legal d V (h, fun y k => some (a y k)) l ∧ ∀ i : V, l.count (i : Site d)
      = Inv.run (Inv.rule (gridNet d V) (fun i : V => (h i : ℤ)) M)
        (fun (i : V) k => a i k) n i := by
  induction n with
  | zero => exact ⟨[], fun k hk => by simp at hk, fun i => rfl⟩
  | succ n ih =>
    obtain ⟨l, hl, hc⟩ := ih
    set s := Inv.rule (gridNet d V) (fun i : V => (h i : ℤ)) M with hs
    set f : Inv.Fut (fun _ : V => Fin d × Bool) := fun i k => a i k with hf
    cases hr : s f (Inv.run s f n) with
    | none =>
      refine ⟨l, hl, fun i => ?_⟩
      rw [hc i]
      simp only [Inv.run, hr, Option.elim]
    | some i =>
      have hlt := (InvE.of_rule_some hr).2
      have e : (fun i : V => l.count (i : Site d)) = Inv.run s f n := funext hc
      obtain ⟨m, hm, hcount⟩ := state_count V h a l hl i
      rw [e, ← hf, hc i] at hcount
      have hm0 : 0 < m := by omega
      refine ⟨l ++ [(i : Site d)], (legal_snoc V _ l i).2 ⟨hl, i.2, ?_⟩, fun y => ?_⟩
      · rw [hm]
        exact hm0
      · rw [InvE.run_some hr, List.count_append, List.count_singleton, hc y,
          Function.update_apply]
        by_cases hy : y = i
        · subst hy
          simp
        · have : (i : Site d) ≠ y := fun H => hy (Subtype.ext H.symm)
          simp [hy, this]

private lemma walkOdo_solved [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (M : ℕ)
    (hs : Solved V (fun i : V => (h i : ℤ)) M fun (i : V) k => a i k) (j : V) :
    let r := Inv.stop (gridNet d V) (fun i : V => (h i : ℤ)) M fun (i : V) k => a i k
    walkOdo d V h a j = (r j : ℕ∞) ∧ ∀ i : V,
      (h i : ℤ) + Inv.arrF (gridNet d V) (fun (i : V) k => a i k) r i = r i := by
  intro r
  obtain ⟨l, hl, hc⟩ := stop_list V h a M (Fintype.card V * M)
  have e : (fun i : V => l.count (i : Site d)) = r := funext hc
  have key : ∀ i : V, actives ((runList d (h, fun y k => some (a y k)) l).1 i) = 0 ∧
      (h i : ℤ) + Inv.arrF (gridNet d V) (fun (i : V) k => a i k) r i = r i := by
    intro i
    obtain ⟨m, hm, hcount⟩ := state_count V h a l hl i
    rw [e] at hcount
    have hi : (l.count (i : Site d) : ℤ) = r i := by exact_mod_cast hc i
    have := hs i
    change (h i : ℤ) + Inv.arrF (gridNet d V) (fun (i : V) k => a i k) r i ≤ r i at this
    rw [hm]
    change m = 0 ∧ _
    omega
  refine ⟨?_, fun i => (key i).2⟩
  have hst : ∀ x ∈ V, actives ((runList d (h, fun y k => some (a y k)) l).1 x) = 0 :=
    fun x hx => (key ⟨x, hx⟩).1
  rw [walkOdo, odoV_eq_count V _ l hl hst]
  exact congrArg _ (congrFun e j)

private lemma arrow_fut [NeZero d] (V : Finset (Site d)) :
    (arrowMeasure d).map (fun a (i : V) (k : ℕ) => a i k) = Inv.futLaw (gridNet d V) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsing : ∀ p : Fin d × Bool, arrowLaw d {p} = ENNReal.ofReal (1 / (2 * d)) := by
    intro p
    unfold arrowLaw
    rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  have hlaw : ∀ i : V, ((gridNet d V).p i).toMeasure = arrowLaw d := by
    intro i
    refine Measure.ext_of_singleton fun p => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), hsing]
    change (PMF.uniformOfFintype (Fin d × Bool)) p = _
    rw [PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_comm,
      ENNReal.ofReal_ofNat]
  have hprob : IsProbabilityMeasure (arrowLaw d) := by
    obtain ⟨i⟩ : Nonempty (Fin d) := ⟨0⟩
    have : ((PMF.uniformOfFintype (Fin d × Bool)).toMeasure) = arrowLaw d := by
      refine Measure.ext_of_singleton fun p => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), hsing,
        PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_comm,
        ENNReal.ofReal_ofNat]
    rw [← this]
    infer_instance
  unfold Inv.futLaw arrowMeasure
  simp only [hlaw]
  refine Eq.trans ?_ (Measure.infinitePi_eq_pi _).symm
  exact Measure.infinitePi_map_restrict (fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => arrowLaw d) (I := V)

/-! ### The signed weights -/

private lemma exists_v [NeZero d] (V : Finset (Site d)) (s : V → ℝ) (hs : ∀ i, |s i| = 1) :
    ∃ v : V → ℝ, (∀ i, v i = s i * (((gridNet d V).P *ᵥ v) i
      + (1 - ∑ j, (gridNet d V).P i j))) ∧ ∀ i, |v i| ≤ 1 := by
  set net := gridNet d V with hnet
  have htr : net.Transient := transient V
  set e : V → ℝ := fun i => 1 - ∑ j, net.P i j with he
  set A : Matrix V V ℝ := 1 - Matrix.diagonal s * net.P with hA
  have hDP : ∀ (x : V → ℝ) (i : V), ((Matrix.diagonal s * net.P) *ᵥ x) i = s i * (net.P *ᵥ x) i :=
    fun x i => by rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have habs : ∀ (x : V → ℝ) (i : V), |(net.P *ᵥ x) i| ≤ (net.P *ᵥ fun j => |x j|) i := by
    intro x i
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (InvG.P_nonneg net i j)]
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hfix : ∀ i, x i = s i * (net.P *ᵥ x) i := by
      intro i
      have := congrFun hx i
      rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hDP, Pi.zero_apply] at this
      linarith
    have h1 := InvG.maxP net htr (fun i => |x i|) fun i _ => by
      calc |x i| = |(net.P *ᵥ x) i| := by
            conv_lhs => rw [hfix i]
            rw [abs_mul, hs, one_mul]
        _ ≤ _ := habs x i
    exact hx0 (funext fun i => abs_nonpos_iff.1 (h1 i))
  set v : V → ℝ := A⁻¹ *ᵥ fun i => s i * e i with hv
  have hAv : A *ᵥ v = fun i => s i * e i := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hfix : ∀ i, v i = s i * ((net.P *ᵥ v) i + e i) := by
    intro i
    have := congrFun hAv i
    rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hDP] at this
    linear_combination this
  refine ⟨v, hfix, ?_⟩
  have he0 : ∀ i, 0 ≤ e i := fun i => sub_nonneg.2 (InvG.row_le net i)
  have h1 := InvG.maxP net htr (fun i => |v i| - 1) fun i _ => by
    have h2 : |v i| ≤ (net.P *ᵥ fun j => |v j|) i + e i := by
      conv_lhs => rw [hfix i]
      rw [abs_mul, hs, one_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (he0 i)]
      exact add_le_add (habs v i) le_rfl
    have h3 : (net.P *ᵥ fun j => |v j| - 1) i
        = (net.P *ᵥ fun j => |v j|) i - ∑ j, net.P i j := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h3]
    simp only [he] at h2
    linarith
  intro i
  have := h1 i
  linarith

/-- The value of the weight after a step; `1` outside `V`. -/
private noncomputable def out {V : Type*} (v : V → ℝ) (o : Option V) : ℝ := o.elim 1 v

private lemma mean_out [NeZero d] (V : Finset (Site d)) (f : V → ℝ) (i : V) :
    ∑ a, ((gridNet d V).p i a).toReal * out f ((gridNet d V).head i a)
      = ((gridNet d V).P *ᵥ f) i + (1 - ∑ j, (gridNet d V).P i j) := by
  set net := gridNet d V with hnet
  have h1 := InvG.mean_head net (fun _ => 1) i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h1
  have h2 := InvG.mean_head net f i
  have h3 : ∀ a, (net.p i a).toReal * out f (net.head i a)
      = (net.p i a).toReal * (net.head i a).elim 0 f
        + ((net.p i a).toReal - (net.p i a).toReal * (net.head i a).elim 0 fun _ => 1) := by
    intro a
    unfold out
    cases net.head i a <;> simp
  rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    InvG.sum_p net i, h1, h2]

/-- `1 - v² = G a` with `a ≥ 0`, and the bound of the product. -/
private lemma energy [NeZero d] (V : Finset (Site d)) (s v : V → ℝ) (hs : ∀ i, |s i| = 1)
    (hv : ∀ i, v i = s i * (((gridNet d V).P *ᵥ v) i + (1 - ∑ j, (gridNet d V).P i j))) :
    ∃ a : V → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ i, 1 - v i ^ 2 = ∑ j, greenMat d V i j * a j := by
  set net := gridNet d V with hnet
  set e : V → ℝ := fun i => 1 - ∑ j, net.P i j with he
  set a : V → ℝ := fun i => (net.P *ᵥ fun j => v j ^ 2) i + e i - v i ^ 2 with ha
  have hm : ∀ i, (net.P *ᵥ v) i + e i = s i * v i := by
    intro i
    have h1 : s i * s i = 1 := by
      rw [← abs_mul_abs_self, hs, one_mul]
    conv_rhs => rw [hv i]
    rw [← mul_assoc, h1, one_mul]
  refine ⟨a, fun i => ?_, fun i => ?_⟩
  · have h1 : ∑ b, (net.p i b).toReal * (out v (net.head i b) - s i * v i) ^ 2 = a i := by
      have h2 : ∀ b, (net.p i b).toReal * (out v (net.head i b) - s i * v i) ^ 2
          = (net.p i b).toReal * out (fun j => v j ^ 2) (net.head i b)
            - 2 * (s i * v i) * ((net.p i b).toReal * out v (net.head i b))
            + (s i * v i) ^ 2 * (net.p i b).toReal := by
        intro b
        have : out (fun j => v j ^ 2) (net.head i b) = out v (net.head i b) ^ 2 := by
          unfold out
          cases net.head i b <;> simp
        rw [this]
        ring
      rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, InvG.sum_p net i, hnet, mean_out, mean_out, ← hnet]
      have h3 : (s i * v i) ^ 2 = v i ^ 2 := by
        rw [mul_pow, ← sq_abs (s i), hs, one_pow, one_mul]
      change (net.P *ᵥ fun j => v j ^ 2) i + e i - 2 * (s i * v i) * ((net.P *ᵥ v) i + e i)
        + (s i * v i) ^ 2 * 1 = a i
      rw [hm, ha]
      linear_combination -h3
    rw [← h1]
    exact Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  · have htr : net.Transient := transient V
    have h1 : (1 - net.P) *ᵥ (fun j => 1 - v j ^ 2) = a := by
      funext k
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have : (net.P *ᵥ fun j => 1 - v j ^ 2) k
          = ∑ j, net.P k j - (net.P *ᵥ fun j => v j ^ 2) k := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [this]
      simp only [ha, he]
      ring
    have h2 : greenMat d V *ᵥ a = fun j => 1 - v j ^ 2 := by
      rw [← h1, ← green_eq, ← hnet]
      unfold Net.green
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2
        (InvG.det_ne net htr)), Matrix.one_mulVec]
    exact (congrFun h2 i).symm

private lemma prod_small [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ) (v a : V → ℝ) (b : ℝ)
    (hb : ∀ j : V, b ≤ meanVisits d V h j) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ i, 1 - v i ^ 2 = ∑ j, greenMat d V i j * a j) :
    ∏ i : V, |v i| ^ h i ≤ Real.exp (-(b * ∑ i, a i) / 2) := by
  have h1 : ∀ i : V, |v i| ≤ Real.exp (-(∑ j, greenMat d V i j * a j) / 2) := by
    intro i
    rw [← hv i]
    have h2 := Real.add_one_le_exp (-(1 - v i ^ 2) / 2)
    have h3 : v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
    nlinarith [sq_nonneg (|v i| - 1)]
  calc ∏ i : V, |v i| ^ h i
      ≤ ∏ i : V, Real.exp (-(∑ j, greenMat d V i j * a j) / 2) ^ h i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
          fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h1 i) _
    _ = Real.exp (∑ i : V, (h i : ℝ) * (-(∑ j, greenMat d V i j * a j) / 2)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ => (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h2 : ∑ i : V, (h i : ℝ) * (∑ j, greenMat d V i j * a j)
            = ∑ j : V, a j * meanVisits d V h j := by
          unfold meanVisits pot Matrix.mulVec dotProduct
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [G_symm V i j]
          ring
        have h3 : b * ∑ i, a i ≤ ∑ j : V, a j * meanVisits d V h j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hb j) (ha j)
        have h4 : ∑ i : V, (h i : ℝ) * (-(∑ j, greenMat d V i j * a j) / 2)
            = -(∑ i : V, (h i : ℝ) * (∑ j, greenMat d V i j * a j)) / 2 := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h4, h2]
        linarith

/-! ### The mean of the signed product -/

/-- The signs of the jumps made, times the weights of the positions of the particles. -/
private noncomputable def psi [NeZero d] (V : Finset (Site d)) (h : V → ℕ) (s v : V → ℝ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (r : V → ℕ) : ℝ :=
  (∏ i, s i ^ r i) * ∏ y, v y ^ ((h y : ℤ) + Inv.arrF (gridNet d V) f r y - r y).toNat

private lemma arrF_step [NeZero d] (V : Finset (Site d))
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (r : V → ℕ) (i y : V) :
    Inv.arrF (gridNet d V) f (Function.update r i (r i + 1)) y
      = Inv.arrF (gridNet d V) f r y
        + if (gridNet d V).head i (f i (r i)) = some y then 1 else 0 := by
  unfold Inv.arrF
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun j => ∑ k ∈ Finset.range (r j),
      if (gridNet d V).head j (f j k) = some y then (1 : ℤ) else 0) (Finset.mem_univ i),
    Function.update_self, Finset.sum_range_succ, ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma count_nonneg [NeZero d] (V : Finset (Site d)) (h : V → ℕ) (M : ℕ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (n : ℕ) (y : V) :
    let r := Inv.run (Inv.rule (gridNet d V) (fun i => (h i : ℤ)) M) f n
    (r y : ℤ) ≤ h y + Inv.arrF (gridNet d V) f r y := by
  intro r
  have h1 := ((InvExplore_holds V (fun _ => Fin d × Bool) (gridNet d V)
    (fun i => (h i : ℤ)) M).2 f).1
  have h2 := (InvE.invariant (gridNet d V) (fun i => (h i : ℤ)) M f n).2.1 y
  rcases Nat.eq_zero_or_pos (r y) with h0 | h0
  · have h3 : 0 ≤ Inv.arrF (gridNet d V) f r y :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by split <;> omega
    omega
  · exact h2 h0

/-- The value `psi` with one particle at `i` taken away. -/
private noncomputable def rest [NeZero d] (V : Finset (Site d)) (h : V → ℕ) (s v : V → ℝ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (r : V → ℕ) (i : V) : ℝ :=
  (∏ j, s j ^ r j) * ∏ y, v y ^ (((h y : ℤ) + Inv.arrF (gridNet d V) f r y - r y).toNat
    - if y = i then 1 else 0)

private lemma psi_step [NeZero d] (V : Finset (Site d)) (h : V → ℕ) (s v : V → ℝ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (r : V → ℕ) (i : V)
    (hr : ∀ y, (r y : ℤ) ≤ h y + Inv.arrF (gridNet d V) f r y)
    (hi : (r i : ℤ) < h i + Inv.arrF (gridNet d V) f r i) :
    psi V h s v f r = rest V h s v f r i * v i ∧
      psi V h s v f (Function.update r i (r i + 1))
        = rest V h s v f r i * (s i * out v ((gridNet d V).head i (f i (r i)))) := by
  set o := (gridNet d V).head i (f i (r i)) with ho
  set c : V → ℕ := fun y => ((h y : ℤ) + Inv.arrF (gridNet d V) f r y - r y).toNat with hc
  set e : V → ℕ := fun y => c y - if y = i then 1 else 0 with he
  have hci : 0 < c i := by
    simp only [hc]
    omega
  have h1 : ∀ y, c y = e y + if y = i then 1 else 0 := by
    intro y
    simp only [he]
    split_ifs with hy
    · subst hy
      omega
    · omega
  have h2 : ∀ y, ((h y : ℤ) + Inv.arrF (gridNet d V) f (Function.update r i (r i + 1)) y
      - (Function.update r i (r i + 1) y : ℕ)).toNat = e y + if o = some y then 1 else 0 := by
    intro y
    have h3 := hr y
    rw [arrF_step, ← ho, Function.update_apply]
    simp only [he, hc]
    by_cases hy : y = i
    · subst hy
      simp only [ite_true]
      split_ifs <;> omega
    · simp only [ite_eq_right hy]
      split_ifs <;> omega
  have h4 : ∏ y, v y ^ (if y = i then 1 else 0) = v i := by
    simp [pow_ite, Finset.prod_ite_eq']
  have h5 : ∏ y, v y ^ (if o = some y then 1 else 0) = out v o := by
    unfold out
    cases o with
    | none => simp
    | some z => simp [pow_ite, Finset.prod_ite_eq]
  have h6 : ∏ j, s j ^ (Function.update r i (r i + 1) j) = (∏ j, s j ^ r j) * s i := by
    have h7 : ∀ j, s j ^ (Function.update r i (r i + 1) j)
        = s j ^ r j * s j ^ (if j = i then 1 else 0) := by
      intro j
      rw [← pow_add, Function.update_apply]
      split_ifs with hj
      · rw [hj]
      · rw [add_zero]
    rw [Finset.prod_congr rfl fun j _ => h7 j, Finset.prod_mul_distrib]
    congr 1
    simp [pow_ite, Finset.prod_ite_eq']
  constructor
  · change (∏ j, s j ^ r j) * ∏ y, v y ^ c y = ((∏ j, s j ^ r j) * ∏ y, v y ^ e y) * v i
    rw [Finset.prod_congr rfl fun y _ => show v y ^ c y
      = v y ^ e y * v y ^ (if y = i then 1 else 0) by rw [← pow_add, ← h1],
      Finset.prod_mul_distrib, h4, mul_assoc]
  · change (∏ j, s j ^ (Function.update r i (r i + 1) j)) * _
      = ((∏ j, s j ^ r j) * ∏ y, v y ^ e y) * (s i * out v o)
    rw [h6, Finset.prod_congr rfl fun y _ => show v y
        ^ ((h y : ℤ) + Inv.arrF (gridNet d V) f (Function.update r i (r i + 1)) y
          - (Function.update r i (r i + 1) y : ℕ)).toNat
      = v y ^ e y * v y ^ (if o = some y then 1 else 0) by rw [← pow_add, h2],
      Finset.prod_mul_distrib, h5]
    ring

private lemma mean_psi [NeZero d] (V : Finset (Site d)) (h : V → ℕ) (s v : V → ℝ)
    (hv : ∀ i, v i = s i * (((gridNet d V).P *ᵥ v) i + (1 - ∑ j, (gridNet d V).P i j)))
    (M n : ℕ) :
    let w : V → ℤ := fun i => (h i : ℤ)
    ∑ a : InvT.Cfg (fun _ : V => Fin d × Bool) M, InvT.wt (gridNet d V) a
      * psi V h s v (InvT.fill M a) (Inv.run (Inv.rule (gridNet d V) w M) (InvT.fill M a) n)
      = ∏ y, v y ^ h y := by
  intro w
  set net := gridNet d V with hnet
  set sr := Inv.rule net w M with hsr
  have had : Inv.Adapted sr := InvE.adapted_rule net w M
  have hrun : ∀ f n i, Inv.run sr f n i ≤ M := fun f n i => run_le V w M f n i
  induction n with
  | zero =>
    have h0 : ∀ a : InvT.Cfg (fun _ : V => Fin d × Bool) M,
        psi V h s v (InvT.fill M a) (Inv.run sr (InvT.fill M a) 0) = ∏ y, v y ^ h y := by
      intro a
      simp [psi, Inv.run, Inv.arrF]
    simp only [h0]
    rw [← Finset.sum_mul, InvT.sum_wt net M, one_mul]
  | succ n ih =>
    rw [← ih]
    let R : InvT.Cfg (fun _ : V => Fin d × Bool) M → V → ℕ :=
      fun a => Inv.run sr (InvT.fill M a) n
    let Z : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ :=
      fun a => psi V h s v (InvT.fill M a) (R a)
    let Z' : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ :=
      fun a => psi V h s v (InvT.fill M a) (Inv.run sr (InvT.fill M a) (n + 1))
    let sel : InvT.Cfg (fun _ : V => Fin d × Bool) M → Option (V × Fin M) := fun a =>
      (sr (InvT.fill M a) (R a)).bind fun i =>
        if h : R a i < M then some (i, ⟨R a i, h⟩) else none
    change ∑ a, InvT.wt net a * Z' a = ∑ a, InvT.wt net a * Z a
    rw [← Finset.sum_fiberwise Finset.univ sel fun a => InvT.wt net a * Z' a,
      ← Finset.sum_fiberwise Finset.univ sel fun a => InvT.wt net a * Z a]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hsome : ∀ a i, sr (InvT.fill M a) (R a) = some i →
        R a i < M ∧ (R a i : ℤ) < w i + Inv.arrF net (InvT.fill M a) (R a) i :=
      fun a i hi => InvE.of_rule_some hi
    cases o with
    | none =>
      refine Finset.sum_congr rfl fun a ha => ?_
      have hsa := (Finset.mem_filter.1 ha).2
      have h1 : sr (InvT.fill M a) (R a) = none := by
        cases hq : sr (InvT.fill M a) (R a) with
        | none => rfl
        | some i =>
          have h2 := (hsome a i hq).1
          simp [sel, hq, h2] at hsa
      have e : Inv.run sr (InvT.fill M a) (n + 1) = R a := by
        change (sr (InvT.fill M a) (R a)).elim (R a) _ = R a
        rw [h1]
        rfl
      simp only [Z', Z, e]
    | some c =>
      let B : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ :=
        fun a => rest V h s v (InvT.fill M a) (R a) c.1
      let G : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ :=
        fun a => if sel a = some c then B a else 0
      have hdata : ∀ a, sel a = some c → sr (InvT.fill M a) (R a) = some c.1 ∧ R a c.1 < M
          ∧ (c.2 : ℕ) = R a c.1 := by
        intro a ha
        obtain ⟨i, hi, h2⟩ := Option.bind_eq_some_iff.1 ha
        have hlt := (hsome a i hi).1
        rw [dite_eq_left hlt] at h2
        have h3 := Option.some.inj h2
        subst h3
        exact ⟨hi, hlt, rfl⟩
      have hstep : ∀ a, sel a = some c →
          Z a = B a * v c.1 ∧ Z' a = B a * (s c.1 * out v (net.head c.1 (a c))) := by
        intro a ha
        obtain ⟨hi, hlt, hc2⟩ := hdata a ha
        have h1 := psi_step V h s v (InvT.fill M a) (R a) c.1
          (fun y => count_nonneg V h M (InvT.fill M a) n y) (hsome a c.1 hi).2
        have e : Inv.run sr (InvT.fill M a) (n + 1)
            = Function.update (R a) c.1 (R a c.1 + 1) := InvE.run_some hi
        have hl : InvT.fill M a c.1 (R a c.1) = a c := by
          have h2 : (⟨R a c.1, hlt⟩ : Fin M) = c.2 := Fin.ext hc2.symm
          unfold InvT.fill
          rw [dite_eq_left hlt, h2]
        refine ⟨h1.1, ?_⟩
        simp only [Z', e, ← hl]
        exact h1.2
      have hinv : ∀ a b, sel a = some c →
          sel (Function.update a c b) = some c ∧ B (Function.update a c b) = B a := by
        intro a b ha
        obtain ⟨hi, hlt, hc2⟩ := hdata a ha
        have hagree : ∀ j k, k < R a j →
            InvT.fill M a j k = InvT.fill (L := fun _ : V => Fin d × Bool) M (Function.update a c b) j k := by
          intro j k hk
          unfold InvT.fill
          split
          · rename_i hkM
            rw [Function.update_of_ne]
            intro he
            have h1 : j = c.1 := congrArg Prod.fst he
            have h2 : k = (c.2 : ℕ) := congrArg (fun q : V × Fin M => (q.2 : ℕ)) he
            subst h1
            omega
          · rfl
        have hR : R (Function.update a c b) = R a := InvT.run_congr had hagree
        have hsr' : sr (InvT.fill (L := fun _ : V => Fin d × Bool) M (Function.update a c b)) (R a) = some c.1 := by
          rw [← hi]
          exact (had _ _ _ hagree).symm
        have harr : Inv.arrF net (InvT.fill (L := fun _ : V => Fin d × Bool) M (Function.update a c b)) (R a)
            = Inv.arrF net (InvT.fill M a) (R a) := funext fun y =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => by
            rw [hagree j k (Finset.mem_range.1 hk)]
        constructor
        · change (sr (InvT.fill (L := fun _ : V => Fin d × Bool) M (Function.update a c b)) (R (Function.update a c b))).bind _
            = some c
          rw [hR, hsr']
          change (if h : R a c.1 < M then some (c.1, (⟨R a c.1, h⟩ : Fin M)) else none) = some c
          rw [dite_eq_left hlt]
          exact congrArg some (Prod.ext rfl (Fin.ext hc2.symm))
        · simp only [B, rest, hR]
          rw [← hnet, harr]
      have hG : ∀ a b, G (Function.update a c b) = G a := by
        intro a b
        by_cases hc : sel a = some c
        · obtain ⟨h1, h2⟩ := hinv a b hc
          simp only [G, ite_eq_left h1, ite_eq_left hc, h2]
        · have hc' : sel (Function.update a c b) ≠ some c := by
            intro h1
            have := (hinv _ (a c) h1).1
            rw [Function.update_idem, Function.update_eq_self] at this
            exact hc this
          simp only [G, ite_eq_right hc, ite_eq_right hc']
      have hGs : ∀ F : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ,
          ∑ a ∈ Finset.univ.filter (fun a => sel a = some c), InvT.wt net a * (B a * F a)
            = ∑ a, InvT.wt net a * G a * F a := by
        intro F
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hc : sel a = some c
        · simp only [G, ite_eq_left hc, mul_assoc]
        · simp only [G, ite_eq_right hc, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl fun a ha => show InvT.wt net a * Z' a
          = InvT.wt net a * (B a * (s c.1 * out v (net.head c.1 (a c)))) by
            rw [(hstep a (Finset.mem_filter.1 ha).2).2],
        Finset.sum_congr rfl fun a ha => show InvT.wt net a * Z a
          = InvT.wt net a * (B a * v c.1) by rw [(hstep a (Finset.mem_filter.1 ha).2).1],
        hGs fun a => s c.1 * out v (net.head c.1 (a c)), hGs fun _ => v c.1,
        InvT.average net c G hG fun b => s c.1 * out v (net.head c.1 b), ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_congr rfl fun b _ => mul_left_comm _ (s c.1) _, ← Finset.mul_sum, hnet,
        mean_out, ← hv]

/-- `E ∏ s_j ^ Z_j = ∏ v_i ^ h_i`. -/
private lemma mean_sign [NeZero d] (hd : 1 ≤ d) (V : Finset (Site d)) (h : Site d → ℕ)
    (s v : V → ℝ)
    (hv : ∀ i, v i = s i * (((gridNet d V).P *ᵥ v) i + (1 - ∑ j, (gridNet d V).P i j)))
    (hs : ∀ i, |s i| = 1) (hv1 : ∀ i, |v i| ≤ 1) :
    (∀ᵐ a ∂arrowMeasure d, ∀ j : V, walkOdo d V h a j ≠ ⊤) ∧
      AEStronglyMeasurable (fun a => ∏ j : V, s j ^ (walkOdo d V h a j).toNat)
        (arrowMeasure d) ∧
      ∫ a, ∏ j : V, s j ^ (walkOdo d V h a j).toNat ∂arrowMeasure d = ∏ i : V, v i ^ h i := by
  set net := gridNet d V with hnet
  set hV : V → ℕ := fun i => h i with hhV
  set w : V → ℤ := fun i => (h i : ℤ) with hw
  set res : (Site d → ℕ → Fin d × Bool) → V → ℕ → Fin d × Bool := fun a i k => a i k with hres
  have hresm : Measurable res :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Site d)
  have hmap : (arrowMeasure d).map res = Inv.futLaw net := arrow_fut V
  have hprob : IsProbabilityMeasure (arrowMeasure d) := by
    constructor
    have h1 : Inv.futLaw net Set.univ = 1 := by
      have h2 := InvT.futLaw_cfg net 0 Finset.univ
      rw [Finset.coe_univ, Set.preimage_univ, InvT.sum_wt net 0, ENNReal.ofReal_one] at h2
      exact h2
    rw [← hmap, Measure.map_apply hresm MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1
  have hfin : ∀ᵐ a ∂arrowMeasure d, ∀ j : V, walkOdo d V h a j ≠ ⊤ := by
    rw [ae_all_iff]
    intro j
    exact (WalkMgf_holds d hd V h j 0 (by simp)).1
  set F : ℕ → Inv.Fut (fun _ : V => Fin d × Bool) → ℝ :=
    fun M f => psi V hV s v f (Inv.stop net w M f) with hF
  have hfill : ∀ M f, F M (InvT.fill M (InvT.proj M f)) = F M f := by
    intro M f
    have h1 := stop_fill V w M f
    simp only [hF, psi]
    rw [← hnet] at h1 ⊢
    rw [h1.1, h1.2]
  have hFm : ∀ M, Measurable (F M) := fun M => measurable_of_proj V M _ (hfill M)
  have hFb : ∀ M f, ‖F M f‖ ≤ 1 := by
    intro M f
    simp only [hF, psi, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow]
    refine (mul_le_mul (le_of_eq ?_) ?_ (Finset.prod_nonneg fun _ _ => by positivity)
      zero_le_one).trans_eq (one_mul 1)
    · exact Finset.prod_eq_one fun i _ => by rw [hs, one_pow]
    · exact Finset.prod_le_one₀ (fun _ _ => by positivity)
        fun i _ => pow_le_one₀ (abs_nonneg _) (hv1 i)
  have hint : ∀ M, ∫ a, F M (res a) ∂arrowMeasure d = ∏ i : V, v i ^ h i := by
    intro M
    have hp : Measurable (InvT.proj (L := fun _ : V => Fin d × Bool) M) :=
      Measurable.of_eval fun c => (measurable_pi_apply (c.2 : ℕ)).comp (measurable_pi_apply c.1)
    set g : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ := fun c => F M (InvT.fill M c) with hg
    have hpt : ∀ c, ((Inv.futLaw net).map (InvT.proj M)).real {c} = InvT.wt net c := by
      intro c
      rw [measureReal_def, Measure.map_apply hp (measurableSet_singleton c), InvT.futLaw_point,
        ENNReal.toReal_ofReal (InvT.wt_nonneg net c)]
    have : IsFiniteMeasure ((Inv.futLaw net).map (InvT.proj M)) := by
      rw [← hmap]
      infer_instance
    calc ∫ a, F M (res a) ∂arrowMeasure d
        = ∫ f, F M f ∂Inv.futLaw net := by
          rw [← hmap, integral_map hresm.aemeasurable (hFm M).aestronglyMeasurable]
      _ = ∫ f, g (InvT.proj M f) ∂Inv.futLaw net := by
          simp only [hg, hfill]
      _ = ∫ c, g c ∂(Inv.futLaw net).map (InvT.proj M) :=
          (integral_map hp.aemeasurable (measurable_of_finite g).aestronglyMeasurable).symm
      _ = ∑ c, InvT.wt net c * g c := by
          rw [integral_fintype .of_finite]
          exact Finset.sum_congr rfl fun c _ => by rw [hpt, smul_eq_mul]
      _ = _ := mean_psi V hV s v hv M (Fintype.card V * M)
  have hlim : ∀ᵐ a ∂arrowMeasure d, Tendsto (fun M => F M (res a)) atTop
      (𝓝 (∏ j : V, s j ^ (walkOdo d V h a j).toNat)) := by
    filter_upwards [hfin] with a ha
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (∑ j : V, (walkOdo d V h a j).toNat)] with M hM
    have hlt : ∀ j : V, Inv.stop net w M (res a) j < M := by
      intro j
      obtain ⟨l, hl, hc⟩ := stop_list V h a M (Fintype.card V * M)
      have h1 : (l.count (j : Site d) : ℕ∞) ≤ walkOdo d V h a j :=
        le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d V (h, fun y k => some (a y k)) l) =>
          (l.count (j : Site d) : ℕ∞)) l hl
      have h2 : l.count (j : Site d) ≤ (walkOdo d V h a j).toNat := by
        have := ENat.toNat_le_toNat h1 (ha j)
        simpa using this
      have h3 : (walkOdo d V h a j).toNat ≤ ∑ j : V, (walkOdo d V h a j).toNat :=
        Finset.single_le_sum (f := fun j : V => (walkOdo d V h a j).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h4 : l.count (j : Site d) = Inv.stop net w M (res a) j := hc j
      omega
    have hsol : Solved V w M (res a) := by
      have h1 := (((InvExplore_holds V (fun _ => Fin d × Bool) net w M).2 (res a)).2).2.1
      rcases h1 with h1 | ⟨i, hi⟩
      · exact h1
      · exact absurd hi (hlt i).ne
    have h2 := walkOdo_solved V h a M hsol
    have h3 : ∀ j : V, (walkOdo d V h a j).toNat = Inv.stop net w M (res a) j := by
      intro j
      rw [(h2 j).1]
      rfl
    have h4 : ∀ y : V, (h y : ℤ) + Inv.arrF (gridNet d V) (res a) (Inv.stop net w M (res a)) y
        = Inv.stop net w M (res a) y := fun y => (h2 y).2 y
    simp only [hF, psi, hhV, h4, sub_self, Int.toNat_zero, pow_zero, Finset.prod_const_one,
      mul_one, h3]
  refine ⟨hfin, aestronglyMeasurable_of_tendsto_ae atTop
    (fun M => ((hFm M).comp hresm).aestronglyMeasurable) hlim, ?_⟩
  have h1 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun M => ((hFm M).comp hresm).aestronglyMeasurable) (integrable_const 1)
    (fun M => Eventually.of_forall fun a => hFb M (res a)) hlim
  simp only [Function.comp, hint] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ### The signs with a small energy -/

private lemma mem_cube {m : ℕ} (z x : Site d) :
    x ∈ ArwDensity.shift d z (cube d m) ↔ ∀ k, z k ≤ x k ∧ x k < z k + m := by
  unfold ArwDensity.shift cube
  simp only [Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight,
    Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun k => by omega

/-- Positivity spreads from the outside of the cube to all of it. -/
private lemma all_pos (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) (z : Site d) (g : Site d → ℝ)
    (hout : ∀ x ∉ ArwDensity.shift d z (cube d m), 0 < g x)
    (hstep : ∀ y ∈ ArwDensity.shift d z (cube d m), ∀ p q, 0 < g (nbr y p) → 0 < g (nbr y q)) :
    ∀ x ∈ ArwDensity.shift d z (cube d m), 0 < g x := by
  set V := ArwDensity.shift d z (cube d m) with hVdef
  set k0 : Fin d := ⟨0, by omega⟩ with hk0
  set k1 : Fin d := ⟨1, by omega⟩ with hk1
  have h01 : k0 ≠ k1 := by simp [hk0, hk1]
  have hnbr : ∀ (x : Site d) (k k' : Fin d) (b : Bool),
      nbr x (k, b) k' = if k' = k then x k + (if b then 1 else -1) else x k' := by
    intro x k k' b
    simp only [nbr, Function.update_apply]
  have odd : ∀ n : ℕ, ∀ x ∈ V, x k0 - z k0 = 2 * n + 1 → 0 < g x := by
    intro n
    induction n with
    | zero =>
      intro x hx h1
      have hx' := (mem_cube z x).1 hx
      set y := nbr x (k0, false) with hy
      have hyV : y ∈ V := by
        refine (mem_cube z y).2 fun k => ?_
        rw [hy, hnbr]
        have h2 := hx' k
        have h3 := hx' k0
        simp only [Bool.false_eq_true, ite_false]
        split_ifs with hk
        · subst hk
          omega
        · omega
      have hout' : nbr y (k0, false) ∉ V := by
        intro H
        have h2 := ((mem_cube z _).1 H k0).1
        rw [hnbr, ite_eq_left rfl, hy, hnbr, ite_eq_left rfl] at h2
        simp at h2
        omega
      have h4 := hstep y hyV (k0, false) (k0, true) (hout _ hout')
      rwa [hy, show nbr (nbr x (k0, false)) (k0, true) = x from nbr_back x (k0, false)] at h4
    | succ n ih =>
      intro x hx h1
      have hx' := (mem_cube z x).1 hx
      set y := nbr x (k0, false) with hy
      have hyV : y ∈ V := by
        refine (mem_cube z y).2 fun k => ?_
        rw [hy, hnbr]
        have h2 := hx' k
        have h3 := hx' k0
        simp only [Bool.false_eq_true, ite_false]
        split_ifs with hk
        · subst hk
          omega
        · omega
      set x2 := nbr y (k0, false) with hx2
      have h5 : x2 k0 - z k0 = 2 * n + 1 := by
        rw [hx2, hnbr, ite_eq_left rfl, hy, hnbr, ite_eq_left rfl]
        simp
        omega
      have hx2V : x2 ∈ V := by
        refine (mem_cube z x2).2 fun k => ?_
        by_cases hk : k = k0
        · subst hk
          have h6 := hx' k0
          omega
        · rw [hx2, hnbr, ite_eq_right hk, hy, hnbr, ite_eq_right hk]
          exact hx' k
      have h4 := hstep y hyV (k0, false) (k0, true) (ih x2 hx2V h5)
      rwa [hy, show nbr (nbr x (k0, false)) (k0, true) = x from nbr_back x (k0, false)] at h4
  have hodd : ∀ x ∈ V, (x k0 - z k0) % 2 = 1 → 0 < g x := by
    intro x hx h1
    have h2 := ((mem_cube z x).1 hx k0).1
    exact odd ((x k0 - z k0) / 2).toNat x hx (by omega)
  intro x hx
  have hx' := (mem_cube z x).1 hx
  rcases Int.emod_two_eq_zero_or_one (x k0 - z k0) with h0 | h0
  swap
  · exact hodd x hx h0
  have hside : ∀ k, ∃ b : Bool, z k ≤ x k + (if b then 1 else -1) ∧
      x k + (if b then 1 else -1) < z k + m := by
    intro k
    have h2 := hx' k
    by_cases h3 : x k + 1 < z k + m
    · exact ⟨true, by simp; omega⟩
    · exact ⟨false, by simp; omega⟩
  obtain ⟨b0, hb0⟩ := hside k0
  obtain ⟨b1, hb1⟩ := hside k1
  set y := nbr x (k0, b0) with hy
  set x' := nbr y (k1, b1) with hx'def
  have hyV : y ∈ V := by
    refine (mem_cube z y).2 fun k => ?_
    rw [hy, hnbr]
    split_ifs with hk hb
    · subst hk
      simpa [hb] using hb0
    · subst hk
      simpa [hb] using hb0
    · exact hx' k
  have hx'V : x' ∈ V := by
    refine (mem_cube z x').2 fun k => ?_
    by_cases hk : k = k1
    · subst hk
      rw [hx'def, hnbr, ite_eq_left rfl, hy, hnbr, ite_eq_right h01.symm]
      exact hb1
    · rw [hx'def, hnbr, ite_eq_right hk]
      exact (mem_cube z y).1 hyV k
  have h3 : (x' k0 - z k0) % 2 = 1 := by
    rw [hx'def, hnbr, ite_eq_right h01, hy, hnbr, ite_eq_left rfl]
    cases b0 <;> simp <;> omega
  have h4 := hstep y hyV (k1, b1) (k0, !b0) (hodd x' hx'V h3)
  rwa [hy, show nbr (nbr x (k0, b0)) (k0, !b0) = x from nbr_back x (k0, b0)] at h4

/-- If the mean of `2 d` numbers in `[-1, 1]` is larger than `1 - 1 / (2 d)` then all are
positive. -/
private lemma pos_of_mean [NeZero d] (w : Fin d × Bool → ℝ) (hw : ∀ p, w p ≤ 1)
    (hm : 1 - 1 / (2 * d) < ∑ p, 1 / (2 * d) * w p) (p : Fin d × Bool) : 0 < w p := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  by_contra hp
  have h1 : ∑ q, w q ≤ 2 * d - 1 := by
    have h2 : ∑ q ∈ Finset.univ.erase p, w q ≤ ∑ _q ∈ Finset.univ.erase p, (1 : ℝ) :=
      Finset.sum_le_sum fun q _ => hw q
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by have := NeZero.ne d; omega)] at h2
    push_cast at h2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    push Not at hp
    linarith
  rw [← Finset.mul_sum] at hm
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (2 * d) by positivity)
  have h4 : 1 / (2 * (d : ℝ)) * (2 * d - 1) = 1 - 1 / (2 * d) := by
    field_simp
  linarith

private lemma sign_one [NeZero d] (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) (z : Site d)
    (V : Finset (Site d)) (hVq : V = ArwDensity.shift d z (cube d m))
    (s v : V → ℝ) (hs : ∀ i, |s i| = 1)
    (hv : ∀ i, v i = s i * (((gridNet d V).P *ᵥ v) i + (1 - ∑ j, (gridNet d V).P i j)))
    (hv1 : ∀ i, |v i| ≤ 1) (hbig : ∀ i, 1 - 1 / (2 * (d : ℝ)) < |v i|) : ∀ i, s i = 1 := by
  set net := gridNet d V with hnet
  set g : Site d → ℝ := fun x => if h : x ∈ V then v ⟨x, h⟩ else 1 with hg
  have hhead : ∀ (i : V) (p : Fin d × Bool), out v (net.head i p) = g (nbr i p) := by
    intro i p
    simp only [hnet, gridNet, out, hg]
    split_ifs <;> rfl
  have hp : ∀ (i : V) (p : Fin d × Bool), (net.p i p).toReal = 1 / (2 * d) := by
    intro i p
    change ((PMF.uniformOfFintype (Fin d × Bool)) p).toReal = _
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have hsum : ∀ i : V, ∑ p, 1 / (2 * (d : ℝ)) * g (nbr i p) = s i * v i := by
    intro i
    have h1 := mean_out V v i
    rw [← hnet] at h1
    simp only [hp, hhead] at h1
    have h2 : s i * s i = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    rw [h1]
    conv_rhs => rw [hv i]
    rw [← mul_assoc, h2, one_mul]
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x
    simp only [hg]
    split_ifs
    · exact hv1 _
    · simp
  have habs : ∀ i : V, 1 - 1 / (2 * (d : ℝ)) < |s i * v i| := by
    intro i
    rw [abs_mul, hs, one_mul]
    exact hbig i
  have hstep : ∀ y ∈ V, ∀ p q, 0 < g (nbr y p) → 0 < g (nbr y q) := by
    intro y hy p q hpos
    have h1 := habs ⟨y, hy⟩
    rw [← hsum ⟨y, hy⟩] at h1
    rcases lt_abs.1 h1 with h2 | h2
    · exact pos_of_mean (fun p => g (nbr y p)) (fun p => (abs_le.1 (hg1 _)).2) h2 q
    · have h3 := pos_of_mean (fun p => -g (nbr y p))
        (fun p => by have := (abs_le.1 (hg1 (nbr y p))).1; linarith)
        (by simpa [Finset.sum_neg_distrib] using h2) p
      linarith
  have hpos : ∀ x ∈ V, 0 < g x := by
    have h1 := all_pos hd hm z g (fun x hx => by
      have : x ∉ V := hVq ▸ hx
      simp only [hg, dite_eq_right this]
      exact one_pos) (by rw [← hVq]; exact hstep)
    rwa [← hVq] at h1
  have hgpos : ∀ x, 0 < g x := by
    intro x
    by_cases hx : x ∈ V
    · exact hpos x hx
    · simp only [hg, dite_eq_right hx]
      exact one_pos
  intro i
  have h1 : 0 < s i * v i := by
    rw [← hsum i]
    have : Nonempty (Fin d × Bool) := ⟨(⟨0, by omega⟩, true)⟩
    refine Finset.sum_pos (fun p _ => mul_pos ?_ (hgpos _)) Finset.univ_nonempty
    have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    positivity
  have h2 : 0 < v i := by
    have h3 := hpos i i.2
    simpa [hg, i.2] using h3
  have h4 : 0 < s i := pos_of_mul_pos_left h1 h2.le
  rw [← abs_of_pos h4]
  exact hs i

/-- On the line a sign vector whose solution is large everywhere is constant. -/
private lemma sign_line [NeZero d] (hd : d = 1) {m : ℕ} (z : Site d)
    (V : Finset (Site d)) (hVq : V = ArwDensity.shift d z (cube d m))
    (s v : V → ℝ) (hs : ∀ i, |s i| = 1)
    (hv : ∀ i, v i = s i * (((gridNet d V).P *ᵥ v) i + (1 - ∑ j, (gridNet d V).P i j)))
    (hv1 : ∀ i, |v i| ≤ 1) (hbig : ∀ i, 1 - 1 / (2 * (d : ℝ)) < |v i|) : ∀ i j, s i = s j := by
  subst hd
  set net := gridNet 1 V with hnet
  set g : Site 1 → ℝ := fun x => if h : x ∈ V then v ⟨x, h⟩ else 1 with hg
  have hhead : ∀ (i : V) (p : Fin 1 × Bool), out v (net.head i p) = g (nbr i p) := by
    intro i p
    simp only [hnet, gridNet, out, hg]
    split_ifs <;> rfl
  have hp : ∀ (i : V) (p : Fin 1 × Bool), (net.p i p).toReal = 1 / 2 := by
    intro i p
    change ((PMF.uniformOfFintype (Fin 1 × Bool)) p).toReal = _
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hsum : ∀ i : V, 1 / 2 * g (nbr i (0, true)) + 1 / 2 * g (nbr i (0, false))
      = s i * v i := by
    intro i
    have h1 := mean_out V v i
    rw [← hnet] at h1
    simp only [hp, hhead] at h1
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool] at h1
    have h2 : s i * s i = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    rw [h1]
    conv_rhs => rw [hv i]
    rw [← mul_assoc, h2, one_mul]
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x
    simp only [hg]
    split_ifs
    · exact hv1 _
    · simp
  have key : ∀ (y : V) (b : Bool), 0 < s y * g y * g (nbr y (0, b)) := by
    intro y b
    have hgy : g y = v y := by simp [hg, y.2]
    have h1 : 1 / 2 < |s y * v y| := by
      rw [abs_mul, hs, one_mul]
      refine lt_of_le_of_lt ?_ (hbig y)
      norm_num
    rw [hgy]
    rw [← hsum y] at h1
    have a := abs_le.1 (hg1 (nbr y (0, true)))
    have c := abs_le.1 (hg1 (nbr y (0, false)))
    have e : s y * v y * g (nbr y (0, b))
        = (1 / 2 * g (nbr y (0, true)) + 1 / 2 * g (nbr y (0, false))) * g (nbr y (0, b)) := by
      rw [hsum y]
    rw [e]
    rcases lt_abs.1 h1 with h2 | h2
    · have hb : 0 < g (nbr y (0, b)) := by cases b <;> linarith [a.2, c.2]
      exact mul_pos (by linarith) hb
    · have hb : g (nbr y (0, b)) < 0 := by cases b <;> linarith [a.1, c.1]
      exact mul_pos_of_neg_of_neg (by linarith) hb
  have hmemV : ∀ x ∈ V, x ∈ ArwDensity.shift 1 z (cube 1 m) := fun x hx => by
    rw [← hVq]
    exact hx
  intro i0 j0
  have hm0 : 0 < m := by
    have := (mem_cube z i0.1).1 (hmemV _ i0.2) 0
    omega
  have hpt : ∀ n : ℕ, n < m → (fun _ => z 0 + n : Site 1) ∈ V := by
    intro n hn
    rw [hVq]
    refine (mem_cube z _).2 fun k => ?_
    rw [Subsingleton.elim k 0]
    constructor <;> omega
  have hchain : ∀ (n : ℕ) (hn : n < m), s ⟨_, hpt n hn⟩ = s ⟨_, hpt 0 hm0⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [← ih (by omega)]
      have e1 : nbr (fun _ => z 0 + n : Site 1) (0, true) = fun _ => z 0 + ((n + 1 : ℕ) : ℤ) := by
        funext k
        rw [Subsingleton.elim k 0]
        change Function.update (fun _ : Fin 1 => z 0 + (n : ℤ)) 0 (z 0 + n + 1) 0 = _
        rw [Function.update_self]
        omega
      have e2 : nbr (fun _ => z 0 + ((n + 1 : ℕ) : ℤ) : Site 1) (0, false)
          = fun _ => z 0 + (n : ℤ) := by
        funext k
        rw [Subsingleton.elim k 0]
        change Function.update (fun _ : Fin 1 => z 0 + ((n + 1 : ℕ) : ℤ)) 0
          (z 0 + ((n + 1 : ℕ) : ℤ) + -1) 0 = _
        rw [Function.update_self]
        omega
      have h1 := key ⟨_, hpt n (by omega)⟩ true
      have h2 := key ⟨_, hpt (n + 1) hn⟩ false
      dsimp only at h1 h2
      rw [e1] at h1
      rw [e2] at h2
      rcases (abs_eq zero_le_one).1 (hs ⟨_, hpt n (by omega)⟩) with a | a <;>
        rcases (abs_eq zero_le_one).1 (hs ⟨_, hpt (n + 1) hn⟩) with c | c <;>
        rw [a] at h1 ⊢ <;> rw [c] at h2 ⊢ <;> linarith
  have hall : ∀ i : V, s i = s ⟨_, hpt 0 hm0⟩ := by
    intro i
    have hi := (mem_cube z i.1).1 (hmemV _ i.2) 0
    have hn : (i.1 0 - z 0).toNat < m := by omega
    have e : i = ⟨_, hpt _ hn⟩ := by
      refine Subtype.ext (funext fun k => ?_)
      rw [Subsingleton.elim k 0]
      change (i : Site 1) 0 = z 0 + (((i.1 0 - z 0).toNat : ℕ) : ℤ)
      omega
    rw [← hchain _ hn]
    exact congrArg s e
  rw [hall i0, hall j0]

/-! ### The piece -/

theorem ParityPiece_holds : ParityPiece := by
  intro _ _ d _ hd
  obtain ⟨C, hC, hG⟩ := GreenBasicAll_holds d hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  refine ⟨1 / (4 * d * C), by positivity, fun m hm z h b hb => ?_⟩
  intro Q hmean β
  set g : ℝ := C * gBound d m with hg
  have hlog : 0 < gBound d m := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases eq_or_lt_of_le hd with h2 | h2
    · rw [← h2, gBound_one]
      linarith
    · rw [gBound_of_two_le h2]
      exact Real.log_pos (by linarith)
  have hg0 : 0 < g := mul_pos hC hlog
  set θ : ℝ := 1 / (2 * d * g) with hθ
  set sg : Finset Q → Q → ℝ := fun S j => if j ∈ S then -1 else 1 with hsg
  have hsg1 : ∀ S j, |sg S j| = 1 := by
    intro S j
    simp only [hsg]
    split_ifs <;> simp
  choose v hv hv1 using fun S => exists_v Q (sg S) (hsg1 S)
  choose a ha haG using fun S => energy Q (sg S) (v S) (hsg1 S) (hv S)
  have hmeans := fun S => mean_sign hd Q h (sg S) (v S) (hv S) (hsg1 S) (hv1 S)
  set X : Finset Q → (Site d → ℕ → Fin d × Bool) → ℝ :=
    fun S x => ∏ j : Q, sg S j ^ (walkOdo d Q h x j).toNat with hX
  set τ : Finset Q → ℝ := fun S => ∏ j ∈ S, (-1 : ℝ) ^ (β j).toNat with hτ
  set A := {x : Site d → ℕ → Fin d × Bool |
    ∀ j : Q, (walkOdo d Q h x j).toNat % 2 = (β j).toNat} with hA
  have hind : ∀ x, ((1 / 2) ^ Q.card * ∑ S : Finset Q, τ S * X S x)
      = if x ∈ A then 1 else 0 := by
    intro x
    have h1 : ∑ S : Finset Q, τ S * X S x
        = ∏ j : Q, (1 + (-1 : ℝ) ^ ((β j).toNat + (walkOdo d Q h x j).toNat)) := by
      rw [Finset.prod_one_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h2 : X S x = ∏ j ∈ S, (-1 : ℝ) ^ (walkOdo d Q h x j).toNat := by
        simp only [hX, hsg, ite_pow, one_pow]
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [h2, hτ, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm
    have h3 : ∀ j : Q, 1 + (-1 : ℝ) ^ ((β j).toNat + (walkOdo d Q h x j).toNat)
        = if (walkOdo d Q h x j).toNat % 2 = (β j).toNat then 2 else 0 := by
      intro j
      have h4 : (β j).toNat < 2 := Bool.toNat_lt _
      split_ifs with h5
      · rw [Even.neg_one_pow (Nat.even_iff.2 (by omega))]
        norm_num
      · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
        norm_num
    rw [h1, Finset.prod_congr rfl fun j _ => h3 j]
    split_ifs with h6
    · rw [Finset.prod_congr rfl fun j _ => ite_eq_left (h6 j), Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, ← mul_pow]
      norm_num
    · obtain ⟨j, hj⟩ := not_forall.1 h6
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
  have hXint : ∀ S, Integrable (X S) (arrowMeasure d) := by
    intro S
    have : IsFiniteMeasure (arrowMeasure d) := by
      have h1 : IsProbabilityMeasure (arrowLaw d) := by
        constructor
        unfold arrowLaw
        rw [Measure.coe_finsetSum, Finset.sum_apply]
        simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        push_cast
        rw [show (d : ℝ) * 2 * (1 / (2 * d)) = 1 by field_simp, ENNReal.ofReal_one]
      unfold arrowMeasure
      infer_instance
    refine Integrable.of_bound (hmeans S).2.1 1 (Eventually.of_forall fun x => ?_)
    simp only [hX, Real.norm_eq_abs, Finset.abs_prod, abs_pow, hsg1, one_pow,
      Finset.prod_const_one, le_refl]
  have hXv : ∀ S, ∫ x, X S x ∂arrowMeasure d = ∏ i : Q, v S i ^ h i := fun S => (hmeans S).2.2
  have hint : Integrable (fun x => (1 / 2) ^ Q.card * ∑ S : Finset Q, τ S * X S x)
      (arrowMeasure d) :=
    (integrable_finsetSum _ fun S _ => (hXint S).const_mul _).const_mul _
  have hbound : ∀ S, τ S * ∏ i : Q, v S i ^ h i ≤ Real.exp (-(b * ∑ i, a S i) / 2) := by
    intro S
    refine (le_abs_self _).trans ?_
    have h1 : |τ S| = 1 := by
      simp only [hτ, Finset.abs_prod, abs_pow, abs_neg, abs_one, one_pow, Finset.prod_const_one]
    rw [abs_mul, h1, one_mul, Finset.abs_prod]
    simp only [abs_pow]
    exact prod_small Q h (v S) (a S) b hmean (ha S) (haG S)
  set bad := Finset.univ.filter fun S : Finset Q => ∑ i, a S i < θ with hbad
  have hbad2 : bad.card ≤ 2 := by
    have hbig : ∀ S ∈ bad, ∀ i : Q, 1 - 1 / (2 * (d : ℝ)) < |v S i| := by
      intro S hS i
      have hS' := (Finset.mem_filter.1 hS).2
      have h2 : 1 - v S i ^ 2 ≤ g * ∑ j, a S j := by
        rw [haG S i, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (ha S j)
        have h3 := (hG m hm z Q (Finset.Subset.refl _)).2 i j
        have h4 := (hG m hm z Q (Finset.Subset.refl _)).2 j j
        rw [G_symm Q i j]
        have h5 := (hG m hm z Q (Finset.Subset.refl _)).2 j i
        have h6 := (hG m hm z Q (Finset.Subset.refl _)).2 i i
        exact h5.2.1.trans h6.2.2
      have h3 : g * ∑ j, a S j < 1 / (2 * d) := by
        refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hS' hg0) (le_of_eq ?_)
        rw [hθ]
        field_simp
      have h4 : v S i ^ 2 ≤ |v S i| := by
        rw [← sq_abs]
        exact pow_le_of_le_one (abs_nonneg _) (hv1 S i) two_ne_zero
      linarith
    rcases eq_or_lt_of_le hd with h0 | h0
    · refine le_trans (Finset.card_le_card (t := {∅, Finset.univ}) fun S hS => ?_)
        Finset.card_le_two
      have h2 := sign_line h0.symm z Q rfl (sg S) (v S) (hsg1 S) (hv S) (hv1 S) (hbig S hS)
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases S.eq_empty_or_nonempty with h3 | ⟨i, hi⟩
      · exact Or.inl h3
      refine Or.inr (Finset.eq_univ_of_forall fun j => ?_)
      by_contra hj
      have h4 := h2 i j
      simp only [hsg, ite_eq_left hi, ite_eq_right hj] at h4
      norm_num at h4
    rcases hm.eq_or_lt with h1 | h1
    · have h2 : Q.card = 1 := by
        change (ArwDensity.shift d z (cube d m)).card = 1
        rw [← h1]
        unfold ArwDensity.shift cube
        simp
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_finset, Fintype.card_coe, h2]
      norm_num
    · refine le_trans (Finset.card_le_card (t := {∅}) fun S hS => ?_) (by simp)
      rw [Finset.mem_singleton]
      have h2 := sign_one h0 h1 z Q rfl (sg S) (v S) (hsg1 S) (hv S) (hv1 S) (hbig S hS)
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      have h3 := h2 i
      simp only [hsg, ite_eq_left hi] at h3
      norm_num at h3
  have hsum : ∑ S : Finset Q, τ S * ∏ i : Q, v S i ^ h i
      ≤ 2 + 2 ^ Q.card * Real.exp (-(1 / (4 * d * C)) * b / gBound d m) := by
    have h1 : ∀ S : Finset Q, τ S * ∏ i : Q, v S i ^ h i
        ≤ (if S ∈ bad then 1 else 0)
          + Real.exp (-(1 / (4 * d * C)) * b / gBound d m) := by
      intro S
      refine (hbound S).trans ?_
      split_ifs with h2
      · have h3 : Real.exp (-(b * ∑ i, a S i) / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := mul_nonneg hb.le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ha S i)
          linarith
        exact h3.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · rw [zero_add, Real.exp_le_exp]
        have h3 : θ ≤ ∑ i, a S i := by
          by_contra h4
          exact h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h4⟩)
        have h4 : -(1 / (4 * d * C)) * b / gBound d m = -(b * θ) / 2 := by
          rw [hθ, hg]
          field_simp
          ring
        rw [h4]
        have := mul_le_mul_of_nonneg_left h3 hb.le
        linarith
    refine (Finset.sum_le_sum fun S _ => h1 S).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact add_le_add (by exact_mod_cast hbad2) le_rfl
  have hAm : arrowMeasure d A = ENNReal.ofReal
      (∫ x, (1 / 2) ^ Q.card * ∑ S : Finset Q, τ S * X S x ∂arrowMeasure d) := by
    have h1 : NullMeasurableSet A (arrowMeasure d) := by
      have h2 : A = (fun x => (1 / 2 : ℝ) ^ Q.card * ∑ S : Finset Q, τ S * X S x) ⁻¹' {1} := by
        ext x
        rw [Set.mem_preimage, hind, Set.mem_singleton_iff]
        split_ifs with h3 <;> simp [h3]
      rw [h2]
      exact hint.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage
        (measurableSet_singleton 1)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by
        change (0 : ℝ) ≤ (1 / 2) ^ Q.card * ∑ S : Finset Q, τ S * X S x
        rw [hind]; split_ifs <;> norm_num),
      ← lintegral_indicator_one₀ h1]
    refine lintegral_congr fun x => ?_
    rw [hind]
    by_cases h2 : x ∈ A <;> simp [h2]
  rw [hAm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_finsetSum _ fun S _ => (hXint S).const_mul _]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_)) hsum
  rw [integral_const_mul, hXv]

end ArwHighDim
