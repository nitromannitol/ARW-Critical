/-
Exponential moments of the visit counts. With `G` the killed Green function and
`v = 1 + c G(., j)`, the weights `v(next) / v(site) * exp (θ 1(site = j))` of the steps have mean
one. Moving the particles one at a time, at most `M` times from each site, gives a bound uniform
in `M`; almost surely every cap which is large enough is not reached.
-/
import PairedD1.Density.Statements
import ArwPoint.Toppling
import ArwStacks.InvExplore
import ArwStacks.InvTail
import ArwStacks.InvGreen
import ArwStacks.BNet

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical Matrix

namespace ArwPoint

variable {d : ℕ}

/-! ### The network of the walk -/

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

private lemma G_col [NeZero d] (V : Finset (Site d)) (i j : V) :
    ((gridNet d V).P *ᵥ fun k => greenMat d V k j) i
      = greenMat d V i j - if i = j then 1 else 0 := by
  rw [← green_eq]
  exact InvG.col _ (green_mul V) j i

private lemma one_le_G [NeZero d] (V : Finset (Site d)) (j : V) : 1 ≤ greenMat d V j j := by
  have h0 : 0 ≤ ((gridNet d V).P *ᵥ fun k => greenMat d V k j) j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (InvG.P_nonneg _ j k) (G_nonneg V k j)
  rw [G_col, ite_eq_left rfl] at h0
  linarith

/-! ### The tilt -/

/-- The increment of one step for the weight `v`, with the extra weight `θ` for leaving `j`. -/
private noncomputable def tiltX [NeZero d] (V : Finset (Site d)) (v : V → ℝ) (θ : ℝ) (j i : V)
    (a : Fin d × Bool) : ℝ :=
  Real.log (((gridNet d V).head i a).elim 1 v) - Real.log (v i) + θ * if i = j then 1 else 0

private lemma tilt_exists [NeZero d] (V : Finset (Site d)) (j : V) (θ : ℝ)
    (hθ : (greenMat d V j j - 1) * (Real.exp θ - 1) < 1) :
    ∃ c : ℝ, c = (Real.exp θ - 1) / (1 - (greenMat d V j j - 1) * (Real.exp θ - 1)) ∧
      (∀ x, 0 < 1 + c * greenMat d V x j) ∧
      ∀ i, ∑ a, ((gridNet d V).p i a).toReal
        * Real.exp (tiltX V (fun x => 1 + c * greenMat d V x j) θ j i a) = 1 := by
  set g := greenMat d V j j with hg
  set s := Real.exp θ - 1 with hs
  have hD : 0 < 1 - (g - 1) * s := by linarith
  set c := s / (1 - (g - 1) * s) with hc
  have hg1 : 1 ≤ g := one_le_G V j
  have hse : -1 < s := by
    have := Real.exp_pos θ
    linarith
  have hpos : ∀ x, 0 < 1 + c * greenMat d V x j := by
    intro x
    have h0 := G_nonneg V x j
    have h1 : greenMat d V x j ≤ g := G_le_diag V x j
    have : 0 < (1 - (g - 1) * s) + s * greenMat d V x j := by
      rcases le_or_gt 0 s with h | h
      · have := mul_nonneg h h0
        linarith
      · have := mul_le_mul_of_nonpos_left h1 h.le
        nlinarith
    have e : 1 + c * greenMat d V x j
        = ((1 - (g - 1) * s) + s * greenMat d V x j) / (1 - (g - 1) * s) := by
      rw [hc, eq_div_iff hD.ne', add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hD.ne']
    rw [e]
    exact div_pos this hD
  refine ⟨c, rfl, hpos, fun i => ?_⟩
  set v : V → ℝ := fun x => 1 + c * greenMat d V x j with hv
  have hstep : ∀ a, Real.exp (tiltX V v θ j i a)
      = (((gridNet d V).head i a).elim 1 v) * (Real.exp (θ * if i = j then 1 else 0) / v i) := by
    intro a
    have h1 : 0 < ((gridNet d V).head i a).elim 1 v := by
      cases (gridNet d V).head i a with
      | none => exact one_pos
      | some y => exact hpos y
    have h2 : 0 < v i := hpos i
    rw [tiltX, Real.exp_add, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
    ring
  have helim : ∀ a, ((gridNet d V).head i a).elim 1 v
      = 1 + c * ((gridNet d V).head i a).elim 0 fun x => greenMat d V x j := by
    intro a
    cases (gridNet d V).head i a with
    | none => simp
    | some y => rfl
  have hmean : ∑ a, ((gridNet d V).p i a).toReal * ((gridNet d V).head i a).elim 1 v
      = 1 + c * (greenMat d V i j - if i = j then 1 else 0) := by
    have h1 : ∑ a, ((gridNet d V).p i a).toReal = 1 := InvG.sum_p (gridNet d V) i
    simp only [helim, mul_add, mul_one, Finset.sum_add_distrib, mul_left_comm _ c]
    have h2 := InvG.mean_head (gridNet d V) (fun x : V => greenMat d V x j) i
    rw [h1, ← Finset.mul_sum]
    erw [h2]
    rw [G_col]
  simp only [hstep, ← mul_assoc]
  rw [← Finset.sum_mul, hmean, mul_div_assoc', div_eq_one_iff_eq (hpos i).ne']
  by_cases h : i = j
  · subst h
    have e : Real.exp θ = s + 1 := by rw [hs]; ring
    simp only [↓reduceIte, mul_one]
    have hc1 : c * (1 - (g - 1) * s) = s := by rw [hc, div_mul_cancel₀ _ hD.ne']
    rw [e, ← hg]
    linear_combination (-1 : ℝ) * hc1
  · simp only [h, ↓reduceIte, sub_zero, mul_zero, Real.exp_zero, mul_one]

private lemma tot_tilt [NeZero d] (V : Finset (Site d)) (v : V → ℝ) (θ : ℝ) (j : V)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (r : V → ℕ) :
    Inv.tot (tiltX V v θ j) f r
      = (∑ i, ((Inv.arrF (gridNet d V) f r i : ℝ) - r i) * Real.log (v i)) + θ * r j := by
  have harr : ∑ i, ∑ k ∈ Finset.range (r i),
        Real.log (((gridNet d V).head i (f i k)).elim 1 v)
      = ∑ y, (Inv.arrF (gridNet d V) f r y : ℝ) * Real.log (v y) := by
    have h1 : ∀ o : Option V, Real.log (o.elim 1 v)
        = ∑ y, (if o = some y then (1 : ℝ) else 0) * Real.log (v y) := by
      intro o
      cases o with
      | none => simp
      | some z => simp [ite_mul]
    simp only [Inv.arrF, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
    exact Finset.sum_congr rfl fun k _ => h1 _
  have hθ : ∑ i, ∑ _k ∈ Finset.range (r i), θ * (if i = j then 1 else 0) = θ * r j := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hi
      simp [hi]
    · simp
  unfold Inv.tot tiltX
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [harr, hθ]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_mul, Finset.sum_sub_distrib]

/-! ### The capped runs -/

private lemma run_le [NeZero d] (V : Finset (Site d)) (w : V → ℤ) (M : ℕ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) (n : ℕ) (i : V) :
    Inv.run (Inv.rule (gridNet d V) w M) f n i ≤ M :=
  ((InvExplore_holds V (fun _ => Fin d × Bool) (gridNet d V) w M).2 f).1 n i

/-- A capped run and its arrivals only read the first `M` letters of every site. -/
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

private lemma tilt_le_one [NeZero d] (V : Finset (Site d)) (X : V → Fin d × Bool → ℝ)
    (hX : ∀ i, ∑ a, ((gridNet d V).p i a).toReal * Real.exp (X i a) = 1) (w : V → ℤ) (M : ℕ) :
    ∫⁻ f, ENNReal.ofReal (Real.exp (Inv.tot X f (Inv.stop (gridNet d V) w M f)))
      ∂Inv.futLaw (gridNet d V) ≤ 1 := by
  set net := gridNet d V with hnet
  set Φ : InvT.Cfg (fun _ : V => Fin d × Bool) M → ℝ := fun a =>
    Real.exp (Inv.tot X (InvT.fill M a) (Inv.stop net w M (InvT.fill M a))) with hΦ
  have hfac : ∀ f : Inv.Fut (fun _ : V => Fin d × Bool),
      Real.exp (Inv.tot X f (Inv.stop net w M f)) = Φ (InvT.proj M f) := by
    intro f
    have h := (stop_fill V w M f).1
    have ht : Inv.tot X (InvT.fill M (InvT.proj M f)) (Inv.stop net w M f)
        = Inv.tot X f (Inv.stop net w M f) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < M := (Finset.mem_range.1 hk).trans_le (run_le V w M f _ i)
      change X i (if h : k < M then InvT.proj M f (i, ⟨k, h⟩) else _) = _
      rw [dite_eq_left hk']
      rfl
    simp only [hΦ, hnet, h]
    rw [← hnet, ht]
  have hp : Measurable (InvT.proj (L := fun _ : V => Fin d × Bool) M) :=
    Measurable.of_eval fun c => (measurable_pi_apply (c.2 : ℕ)).comp (measurable_pi_apply c.1)
  have hmap : ∀ a, (Inv.futLaw net).map (InvT.proj M) {a} = ENNReal.ofReal (InvT.wt net a) := by
    intro a
    rw [Measure.map_apply hp (measurableSet_singleton a), InvT.futLaw_point]
  simp only [hfac]
  rw [← lintegral_map (f := fun a => ENNReal.ofReal (Φ a)) (measurable_of_finite _) hp,
    lintegral_fintype]
  simp only [hmap, ← ENNReal.ofReal_mul (Real.exp_nonneg _), Φ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg (Real.exp_nonneg _) (InvT.wt_nonneg net a), ENNReal.ofReal_le_one]
  have h := InvT.mean_le_one net (InvE.adapted_rule net w M) (run_le V w M) X (fun _ => 0) 1
    (fun i => by simpa using (hX i).le) (Fintype.card V * M)
  simpa [Inv.stop, mul_comm] using h

/-- The run which stops at the cap `M` has no particle left to move. -/
private def Solved [NeZero d] (V : Finset (Site d)) (w : V → ℤ) (M : ℕ)
    (f : Inv.Fut (fun _ : V => Fin d × Bool)) : Prop :=
  ∀ i, w i + Inv.arrF (gridNet d V) f (Inv.stop (gridNet d V) w M f) i
    ≤ Inv.stop (gridNet d V) w M f i

private lemma ae_solved [NeZero d] (V : Finset (Site d)) (w : V → ℤ) (hw : ∀ i, 0 ≤ w i) :
    ∀ᵐ f ∂Inv.futLaw (gridNet d V), ∀ᶠ M in atTop, Solved V w M f := by
  set net := gridNet d V with hnet
  set T : ℝ := ∑ x : V, greenMat d V x x with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => G_nonneg V x x
  set s : ℝ := 1 / (2 * (T + 1)) with hs
  have hs0 : 0 < s := by positivity
  set θ := Real.log (1 + s) with hθdef
  have hθ0 : 0 < θ := Real.log_pos (by linarith)
  have hexp : Real.exp θ - 1 = s := by
    rw [hθdef, Real.exp_log (by linarith)]
    ring
  have hcap : ∀ x : V, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ M : ℕ,
      Inv.futLaw net {f | Inv.stop net w M f x = M} ≤ C * ENNReal.ofReal (Real.exp (-θ)) ^ M := by
    intro x
    have hxT : greenMat d V x x ≤ T :=
      Finset.single_le_sum (f := fun y => greenMat d V y y) (fun y _ => G_nonneg V y y)
        (Finset.mem_univ x)
    have h1x := one_le_G V x
    have hsmall : (greenMat d V x x - 1) * (Real.exp θ - 1) < 1 := by
      rw [hexp, hs, mul_one_div, div_lt_one (by positivity)]
      linarith
    obtain ⟨c, hc, hpos, hmean⟩ := tilt_exists V x θ hsmall
    have hc0 : 0 ≤ c := by
      rw [hc, hexp]
      refine div_nonneg hs0.le ?_
      rw [hexp] at hsmall
      linarith
    set v : V → ℝ := fun y => 1 + c * greenMat d V y x with hv
    have hlog : ∀ y, 0 ≤ Real.log (v y) := fun y =>
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hc0 (G_nonneg V y x)))
    set K := ∑ y, (w y : ℝ) * Real.log (v y) with hK
    refine ⟨ENNReal.ofReal (Real.exp K), ENNReal.ofReal_ne_top, fun M => ?_⟩
    set A := {f : Inv.Fut (fun _ : V => Fin d × Bool) | Inv.stop net w M f x = M} with hA
    have hAm : MeasurableSet A := by
      have : Measurable fun f => Inv.stop net w M f x :=
        measurable_of_proj V M _ fun f => by rw [(stop_fill V w M f).1]
      exact this (measurableSet_singleton M)
    have hpt : ∀ f ∈ A, ENNReal.ofReal (Real.exp (θ * M - K))
        ≤ ENNReal.ofReal (Real.exp (Inv.tot (tiltX V v θ x) f (Inv.stop net w M f))) := by
      intro f hf
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hinv := (((InvExplore_holds V (fun _ => Fin d × Bool) net w M).2 f).2).1
      have hge : -K ≤ ∑ i, ((Inv.arrF net f (Inv.stop net w M f) i : ℝ)
          - Inv.stop net w M f i) * Real.log (v i) := by
        rw [hK, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hz : -(w i) ≤ Inv.arrF net f (Inv.stop net w M f) i - Inv.stop net w M f i := by
          rcases Nat.eq_zero_or_pos (Inv.stop net w M f i) with h | h
          · have h0 : 0 ≤ Inv.arrF net f (Inv.stop net w M f) i :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
            have := hw i
            rw [h]
            omega
          · have := hinv i h
            omega
        have hz' : -(w i : ℝ) ≤ (Inv.arrF net f (Inv.stop net w M f) i : ℝ)
            - Inv.stop net w M f i := by exact_mod_cast hz
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right hz' (hlog i)
      have hfx : Inv.stop net w M f x = M := hf
      rw [hnet] at hge hfx ⊢
      rw [tot_tilt, hfx]
      linarith
    have hint : ENNReal.ofReal (Real.exp (θ * M - K)) * Inv.futLaw net A ≤ 1 := by
      rw [← setLIntegral_const]
      refine le_trans (setLIntegral_mono' hAm hpt) (le_trans (setLIntegral_le_lintegral _ _) ?_)
      exact tilt_le_one V (tiltX V v θ x) hmean w M
    have hsplit : ENNReal.ofReal (Real.exp (θ * M - K))
        * (ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (-θ)) ^ M) = 1 := by
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add, ← ENNReal.ofReal_one, ← Real.exp_zero]
      congr 2
      ring
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp (θ * M - K)))
      (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 ?_
    rw [hsplit]
    exact hint
  choose C hC hbound using hcap
  have hsum : ∑' M, Inv.futLaw net {f | ¬ Solved V w M f} ≠ ⊤ := by
    have hsub : ∀ M, Inv.futLaw net {f | ¬ Solved V w M f}
        ≤ ∑ x : V, C x * ENNReal.ofReal (Real.exp (-θ)) ^ M := by
      intro M
      have h1 : {f | ¬ Solved V w M f} ⊆ ⋃ x ∈ (Finset.univ : Finset V),
          {f | Inv.stop net w M f x = M} := by
        intro f hf
        have h := (((InvExplore_holds V (fun _ => Fin d × Bool) net w M).2 f).2).2.1
        rcases h with h | ⟨i, hi⟩
        · exact absurd h hf
        · exact Set.mem_biUnion (Finset.mem_univ i) hi
      exact (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun x _ => hbound x M))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsub)
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.sum_ne_top.2 fun x _ => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (hC x) (ENNReal.inv_ne_top.2 ?_)
    refine (tsub_pos_of_lt ?_).ne'
    rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
    linarith
  filter_upwards [ae_eventually_notMem hsum] with f hf
  exact hf.mono fun M hM => not_not.1 hM

/-! ### The capped runs are the odometer -/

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

/-! ### The statement -/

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

theorem walkMgf_anyDim [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ) (j : V) (θ : ℝ)
    (hθ : (greenAt d V j j - 1) * (Real.exp θ - 1) < 1) :
    (∀ᵐ a ∂arrowMeasure d, walkOdo d V h a j ≠ ⊤) ∧
    ∫⁻ a, ENNReal.ofReal (Real.exp (θ * ((walkOdo d V h a j).toNat : ℝ))) ∂arrowMeasure d
      ≤ ENNReal.ofReal (Real.exp
          ((Real.exp θ - 1) / (1 - (greenAt d V j j - 1) * (Real.exp θ - 1))
            * meanVisits d V h j)) := by
  have hg : greenAt d V j j = greenMat d V j j := by
    unfold greenAt
    rw [dite_eq_left ⟨j.2, j.2⟩]
  rw [hg] at hθ ⊢
  set net := gridNet d V with hnet
  set w : V → ℤ := fun i => (h i : ℤ) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => Int.natCast_nonneg _
  set res : (Site d → ℕ → Fin d × Bool) → V → ℕ → Fin d × Bool := fun a i k => a i k with hres
  have hresm : Measurable res :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Site d)
  have hmap : (arrowMeasure d).map res = Inv.futLaw net := arrow_fut V
  have hae : ∀ᵐ a ∂arrowMeasure d, ∀ᶠ M in atTop, Solved V w M (res a) := by
    refine ae_of_ae_map (p := fun f => ∀ᶠ M in atTop, Solved V w M f) hresm.aemeasurable ?_
    rw [hmap]
    exact ae_solved V w hw0
  have hodo : ∀ a M, Solved V w M (res a) →
      walkOdo d V h a j = (Inv.stop net w M (res a) j : ℕ∞) :=
    fun a M hs => (walkOdo_solved V h a M hs j).1
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with a ha
    obtain ⟨M, hM⟩ := ha.exists
    rw [hodo a M hM]
    exact ENat.natCast_ne_top _
  obtain ⟨c, hc, hpos, hmean⟩ := tilt_exists V j θ hθ
  rw [← hc]
  set v : V → ℝ := fun x => 1 + c * greenMat d V x j with hv
  set K := ∑ y, (w y : ℝ) * Real.log (v y) with hK
  set F : ℕ → (V → ℕ → Fin d × Bool) → ℝ≥0∞ := fun M f =>
    if Solved V w M f then ENNReal.ofReal (Real.exp (θ * Inv.stop net w M f j)) else 0 with hF
  have hFm : ∀ M, Measurable (F M) := by
    intro M
    refine measurable_of_proj V M _ fun f => ?_
    have h1 := stop_fill V w M f
    have h2 : Solved V w M (InvT.fill M (InvT.proj M f)) ↔ Solved V w M f := by
      unfold Solved
      simp only [h1.1, h1.2]
    simp only [hF, hnet, h2, h1.1]
  have hFint : ∀ M, ∫⁻ f, F M f ∂Inv.futLaw net ≤ ENNReal.ofReal (Real.exp K) := by
    intro M
    have hpt : ∀ f, F M f ≤ ENNReal.ofReal (Real.exp K)
        * ENNReal.ofReal (Real.exp (Inv.tot (tiltX V v θ j) f (Inv.stop net w M f))) := by
      intro f
      simp only [hF]
      split_ifs with hs
      swap
      · exact zero_le
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_))
      have heq : ∀ i : V, (Inv.arrF net f (Inv.stop net w M f) i : ℝ) - Inv.stop net w M f i
          = -(w i : ℝ) := by
        intro i
        have h1 := hs i
        have h2 := (((InvExplore_holds V (fun _ => Fin d × Bool) net w M).2 f).2).1 i
        have h3 : 0 ≤ Inv.arrF net f (Inv.stop net w M f) i :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
        have h4 := hw0 i
        rw [← hnet] at h1
        have : w i + Inv.arrF net f (Inv.stop net w M f) i = Inv.stop net w M f i := by
          rcases Nat.eq_zero_or_pos (Inv.stop net w M f i) with h | h
          · omega
          · have := h2 h
            omega
        have e : Inv.arrF net f (Inv.stop net w M f) i - Inv.stop net w M f i = -(w i) := by omega
        exact_mod_cast e
      rw [hnet] at heq ⊢
      rw [tot_tilt]
      simp only [heq, neg_mul, Finset.sum_neg_distrib]
      rw [← hK]
      ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_right' (tilt_le_one V (tiltX V v θ j) hmean w M)
  have hlim : ∫⁻ a, ENNReal.ofReal (Real.exp (θ * ((walkOdo d V h a j).toNat : ℝ)))
      ∂arrowMeasure d = ∫⁻ a, liminf (fun M => F M (res a)) atTop ∂arrowMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with a ha
    refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' (ha.mono fun M hM => ?_))).symm
    simp only [hF, ite_eq_left hM, hodo a M hM, ENat.toNat_natCast]
  have hbound : ∫⁻ a, ENNReal.ofReal (Real.exp (θ * ((walkOdo d V h a j).toNat : ℝ)))
      ∂arrowMeasure d ≤ ENNReal.ofReal (Real.exp K) := by
    rw [hlim]
    refine (lintegral_liminf_le fun M => (hFm M).comp hresm).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun M => ?_)
    change ∫⁻ a, F M (res a) ∂arrowMeasure d ≤ _
    rw [← lintegral_map (hFm M) hresm, hmap]
    exact hFint M
  refine hbound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hKle : K ≤ ∑ y, (w y : ℝ) * (c * greenMat d V y j) := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hw0 y)
    have := Real.log_le_sub_one_of_pos (hpos y)
    simpa [hv] using this
  refine hKle.trans_eq ?_
  unfold meanVisits pot Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [G_symm V y j]
  simp only [hw, Int.cast_natCast]
  ring

theorem _root_.ArwPaired.WalkMgf1_holds : ArwPaired.WalkMgf1 :=
  fun V h j θ hθ => walkMgf_anyDim V h j θ hθ

end ArwPoint

#print axioms ArwPaired.WalkMgf1_holds
