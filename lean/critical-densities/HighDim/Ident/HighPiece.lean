/-
Proposition `high` for the stochastic sandpile (l.208-212). Where one of the potentials `G_Q h` is
below `k/2` the walk count already deviates. Elsewhere `h` is split in halves `h₁`, `h₂`. Either
filling with `h₁` leaves an empty site, and then two walk counts deviate, or the sandpile is read
after three stages: filling, walks of `h₂`, one particle per site. The parities after two stages
are nearly uniform and the lists of the third stage are fresh, so the last configuration has at
most three times the stationary probability.
-/
import HighDim.Ident.Pieces
import ArwPoint.FillAbelian
import ArwPoint.WalkMgf
import ArwPoint.Toppling
import ArwPoint.TupleBalance
import ArwPoint.EventMeas
import ArwStacks.GreenBasic
import ArwDensity.OdoVMeas

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {d : ℕ}

/-! ### Jump lists without sleep attempts -/

private def stk (X : Site d → ℕ → Fin d × Bool) : Site d → ℕ → Instr d := fun y k => some (X y k)

private lemma measurable_stk (h : Site d → ℕ) :
    Measurable fun X : Site d → ℕ → Fin d × Bool => ((h, stk X) : Stacks d) := by
  refine measurable_const.prodMk (Measurable.of_eval fun y => Measurable.of_eval fun k => ?_)
  exact (Measurable.of_discrete (f := fun p : Fin d × Bool => (some p : Instr d))).comp
    ((measurable_pi_apply k).comp (measurable_pi_apply y))

private lemma runList_local (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d) (l : List (Site d))
    (e : ∀ y k, k < l.count y → ins y k = ins' y k) :
    runList d (h, ins) l = runList d (h, ins') l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have ih := ih fun y k hk => e y k (by rw [List.count_append]; omega)
    have ea : ins a (l.count a) = ins' a (l.count a) :=
      e a _ (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [runList_snoc, runList_snoc, ← ih]
    unfold toppleAt
    rw [runList_snd]
    change (useInstr d a (ins a (l.count a)) _, _) = (useInstr d a (ins' a (l.count a)) _, _)
    rw [ea]

private lemma runList_take_local (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (l : List (Site d)) (e : ∀ y k, k < l.count y → ins y k = ins' y k) (k : ℕ) :
    runList d (h, ins) (l.take k) = runList d (h, ins') (l.take k) :=
  runList_local h ins ins' _ fun y j hj =>
    e y j (lt_of_lt_of_le hj ((List.take_sublist k l).count_le y))

private lemma legal_local (V : Finset (Site d)) (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (l : List (Site d)) (e : ∀ y k, k < l.count y → ins y k = ins' y k)
    (hl : Legal d V (h, ins) l) : Legal d V (h, ins') l := by
  intro k hk
  rw [← runList_take_local h ins ins' l e k]
  exact hl k hk

private lemma fillLegal_local (V : Finset (Site d)) (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (l : List (Site d)) (e : ∀ y k, k < l.count y → ins y k = ins' y k)
    (hl : FillLegal d V (h, ins) l) : FillLegal d V (h, ins') l := by
  intro k hk
  rw [← runList_take_local h ins ins' l e k]
  exact hl k hk

/-! ### The walk count and the filling odometer are stopping heights -/

private lemma walk_stop (V : Finset (Site d)) (h : Site d → ℕ) (X Y : Site d → ℕ → Fin d × Bool)
    (hX : ∀ x, walkOdo d V h X x ≠ ⊤)
    (e : ∀ y k, k < (walkOdo d V h X y).toNat → Y y k = X y k) :
    ∀ x, walkOdo d V h Y x = walkOdo d V h X x := by
  obtain ⟨l, hl, hs⟩ := exists_stable_list V (h, stk X) hX
  have hc : ∀ x, walkOdo d V h X x = (l.count x : ℕ∞) := fun x => odoV_eq_count V _ l hl hs x
  have e' : ∀ y k, k < l.count y → stk X y k = stk Y y k := fun y k hk => by
    have := e y k (by rw [hc y]; simpa using hk)
    simp only [stk, this]
  have hl' := legal_local V h _ _ l e' hl
  have hr := runList_local h _ _ l e'
  intro x
  rw [hc x]
  exact odoV_eq_count V (h, stk Y) l hl' (fun y hy => by rw [← hr]; exact hs y hy) x

private lemma fill_stop (V : Finset (Site d)) (h : Site d → ℕ) (X Y : Site d → ℕ → Fin d × Bool)
    (hX : ∀ x, fillOdo d V (h, stk X) x ≠ ⊤)
    (e : ∀ y k, k < (fillOdo d V (h, stk X) y).toNat → Y y k = X y k) :
    ∀ x, fillOdo d V (h, stk Y) x = fillOdo d V (h, stk X) x := by
  obtain ⟨l, hl, hmax⟩ := fill_max V (h, stk X) hX
  have e' : ∀ y k, k < l.count y → stk X y k = stk Y y k := fun y k hk => by
    have := e y k (by rw [hmax y]; simpa using hk)
    simp only [stk, this]
  have hr := runList_local h _ _ l e'
  have hlY := fillLegal_local V h _ _ l e' hl
  intro x
  rw [hmax x]
  refine le_antisymm (iSup₂_le fun l' (hl' : FillLegal d V (h, stk Y) l') => ?_) (fill_le hlY x)
  obtain ⟨m, hm, hc'⟩ := fill_join hlY hl'
  cases m with
  | nil =>
    have := hc' x
    rw [List.append_nil] at this
    exact ENat.natCast_le_natCast.2 (by omega)
  | cons a m =>
    have h1 := hm l.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      List.take_left] at h1
    have h2 := (fill_final hl hmax a h1.1).1
    rw [← hr, fill_two hl] at h1
    omega

/-! ### Measurability -/

private lemma measurable_walk (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun X : Site d → ℕ → Fin d × Bool => walkOdo d V h X x :=
  (odoVMeas_holds d V x).comp (measurable_stk h)

private lemma measurableSet_of_entries (S : Finset (Site d × ℕ))
    (A : Set (Site d → ℕ → Fin d × Bool))
    (hA : ∀ X Y, (∀ p ∈ S, X p.1 p.2 = Y p.1 p.2) → X ∈ A → Y ∈ A) : MeasurableSet A := by
  set r : (Site d → ℕ → Fin d × Bool) → (S → Fin d × Bool) := fun X p => X p.1.1 p.1.2 with hr
  have hm : Measurable r := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  have e : A = r ⁻¹' (r '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) fun X hX => ?_
    obtain ⟨Y, h', he⟩ := hX
    exact hA Y X (fun p hp => congrFun he ⟨p, hp⟩) h'
  rw [e]
  exact hm (Set.toFinite (r '' A)).measurableSet

private lemma measurableSet_fillLegal (V : Finset (Site d)) (h : Site d → ℕ) (l : List (Site d)) :
    MeasurableSet {X : Site d → ℕ → Fin d × Bool | FillLegal d V (h, stk X) l} := by
  refine measurableSet_of_entries (l.toFinset ×ˢ Finset.range l.length) _ fun X Y e hl =>
    fillLegal_local V h _ _ l (fun y k hk => ?_) hl
  have : X y k = Y y k := by
    refine e (y, k) (Finset.mem_product.2 ⟨?_, ?_⟩)
    · exact List.mem_toFinset.2 (List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le k) hk))
    · exact Finset.mem_range.2 (lt_of_lt_of_le hk List.count_le_length)
  simp only [stk, this]

private lemma measurable_fill (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun X : Site d → ℕ → Fin d × Bool => fillOdo d V (h, stk X) x := by
  have hle : ∀ a : ℕ∞,
      MeasurableSet {X : Site d → ℕ → Fin d × Bool | fillOdo d V (h, stk X) x ≤ a} := by
    intro a
    have e : {X : Site d → ℕ → Fin d × Bool | fillOdo d V (h, stk X) x ≤ a}
        = ⋂ l : List (Site d),
          ({X | FillLegal d V (h, stk X) l}ᶜ ∪ {_X | (l.count x : ℕ∞) ≤ a}) := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun H l => ?_, fun H => iSup₂_le fun l hl => ?_⟩
      · by_cases hl : FillLegal d V (h, stk X) l
        · exact Or.inr (le_trans (fill_le hl x) H)
        · exact Or.inl hl
      · exact (H l).resolve_left (not_not_intro hl)
    rw [e]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_fillLegal V h l).compl.union (MeasurableSet.const _)
  refine measurable_to_countable' fun b => ?_
  have e : (fun X : Site d → ℕ → Fin d × Bool => fillOdo d V (h, stk X) x) ⁻¹' {b}
      = {X | fillOdo d V (h, stk X) x ≤ b} \
        ⋃ (a : ℕ∞) (_ : a < b), {X | fillOdo d V (h, stk X) x ≤ a} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun hb => ⟨hb.le, fun a ha => hb ▸ ha⟩,
      fun hb => le_antisymm hb.1 (not_lt.1 fun hc => lt_irrefl _ (hb.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hle a)

/-! ### The lists above a stopping height are fresh -/

private lemma arrowLaw_prob [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

private lemma arrowMeasure_prob [NeZero d] : IsProbabilityMeasure (arrowMeasure d) := by
  have := arrowLaw_prob (d := d)
  unfold arrowMeasure
  infer_instance

private lemma stage [NeZero d] (fresh : ShiftFresh) (Q : Finset (Site d))
    (U : (Site d → ℕ → Fin d × Bool) → Site d → ℕ∞)
    (hm : ∀ x, Measurable fun X => U X x) (hfin : ∀ᵐ X ∂arrowMeasure d, ∀ x, U X x ≠ ⊤)
    (hout : ∀ X, ∀ x ∉ Q, U X x = 0)
    (hstop : ∀ X Y, (∀ x, U X x ≠ ⊤) → (∀ y k, k < (U X y).toNat → Y y k = X y k) →
      ∀ x, U Y x = U X x) :
    Measurable (fun X x => (U X x).toNat) ∧
    MeasurePreserving (fun X => ((fun x => (U X x).toNat), fun y k => X y ((U X y).toNat + k)))
      (arrowMeasure d)
      (((arrowMeasure d).map fun X x => (U X x).toNat).prod (arrowMeasure d)) := by
  set V : (Site d → ℕ → Fin d × Bool) → Site d → ℕ := fun X x => (U X x).toNat with hVdef
  have hV : Measurable V := Measurable.of_eval fun x =>
    (Measurable.of_discrete (f := fun a : ℕ∞ => a.toNat)).comp (hm x)
  refine ⟨hV, ?_⟩
  have hG : MeasurableSet {X | ∀ x, U X x ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => (hm x (measurableSet_singleton ⊤)).compl
  have hc : (Set.range V).Countable := by
    have : Set.range V ⊆
        Set.range (fun (f : Q → ℕ) (x : Site d) => if h : x ∈ Q then f ⟨x, h⟩ else 0) := by
      rintro _ ⟨X, rfl⟩
      refine ⟨fun x => V X x, funext fun x => ?_⟩
      by_cases hx : x ∈ Q
      · simp [hx]
      · simp [hx, hVdef, hout X x hx]
    exact (Set.countable_range _).mono this
  have := arrowLaw_prob (d := d)
  refine fresh (Site d) (Fin d × Bool) (fun _ => arrowLaw d) V _ hV hG hc hfin fun X hX Y hY => ?_
  have := hstop X Y hX hY
  exact ⟨fun x => by rw [this x]; exact hX x, funext fun x => congrArg ENat.toNat (this x)⟩

/-! ### Potentials and walk counts -/

private lemma walk_mono (V : Finset (Site d)) {h h' : Site d → ℕ} (hh : ∀ x ∈ V, h x ≤ h' x)
    (a : Site d → ℕ → Fin d × Bool) (x : Site d) : walkOdo d V h a x ≤ walkOdo d V h' a x := by
  set s : Site d → ℕ → Instr d := fun y k => some (a y k)
  have run : ∀ l : List (Site d), (∀ y ∈ l, y ∈ V) →
      (runList d (h, s) l).2 = (runList d (h', s) l).2 ∧
        ∀ x ∈ V, ∃ m n : ℕ, m ≤ n ∧ (runList d (h, s) l).1 x = some m ∧
          (runList d (h', s) l).1 x = some n := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => ⟨rfl, fun x hx => ⟨h x, h' x, hh x hx, rfl, rfl⟩⟩
    | append_singleton l b ih =>
      intro hl
      obtain ⟨h2, h1⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
      have hb : b ∈ V := hl b (List.mem_append_right _ (List.mem_singleton_self b))
      rw [runList_snoc, runList_snoc]
      refine ⟨by simp only [toppleAt, h2], fun x hx => ?_⟩
      simp only [toppleAt, h2, s, useInstr]
      set p := a b ((runList d (h', s) l).2 b)
      have left : ∀ y ∈ V, ∃ m n : ℕ, m ≤ n ∧
          Function.update (runList d (h, s) l).1 b
            (some (actives ((runList d (h, s) l).1 b) - 1)) y = some m ∧
          Function.update (runList d (h', s) l).1 b
            (some (actives ((runList d (h', s) l).1 b) - 1)) y = some n := by
        intro y hy
        by_cases e : y = b
        · subst e
          obtain ⟨m, n, hmn, e1, e2⟩ := h1 y hy
          refine ⟨m - 1, n - 1, Nat.sub_le_sub_right hmn 1, ?_, ?_⟩
          · rw [Function.update_self, e1]; rfl
          · rw [Function.update_self, e2]; rfl
        · rw [Function.update_of_ne e, Function.update_of_ne e]
          exact h1 y hy
      obtain ⟨m, n, hmn, e1, e2⟩ := left x hx
      by_cases hz : x = nbr b p
      · subst hz
        refine ⟨m + 1, n + 1, Nat.succ_le_succ hmn, ?_, ?_⟩
        · rw [Function.update_self, e1]; rfl
        · rw [Function.update_self, e2]; rfl
      · refine ⟨m, n, hmn, ?_, ?_⟩
        · rw [Function.update_of_ne hz, e1]
        · rw [Function.update_of_ne hz, e2]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (fun k hk => ?_) le_rfl
  have hmem : ∀ y ∈ l.take k, y ∈ V := fun y hy => by
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem (List.mem_of_mem_take hy)
    exact e ▸ (hl n hn).1
  obtain ⟨m, n, hmn, e1, e2⟩ := (run _ hmem).2 _ (hl k hk).1
  refine ⟨(hl k hk).1, ?_⟩
  have := (hl k hk).2
  rw [e1] at this
  rw [e2]
  exact lt_of_lt_of_le this hmn

private lemma mean_le (Q : Finset (Site d)) (hg : ∀ i j : Q, 0 ≤ greenMat d Q i j)
    (u v w : Site d → ℕ) (b c : ℕ) (h : ∀ x, u x ≤ b * v x + c * w x) (j : Q) :
    meanVisits d Q u j ≤ b * meanVisits d Q v j + c * meanVisits d Q w j := by
  simp only [meanVisits, pot, Matrix.mulVec, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (u i : ℝ) ≤ b * v i + c * w i := by exact_mod_cast h i
  have := mul_le_mul_of_nonneg_left hi (hg j i)
  linarith

private lemma mean_nonneg (Q : Finset (Site d)) (hg : ∀ i j : Q, 0 ≤ greenMat d Q i j)
    (u : Site d → ℕ) (j : Q) : 0 ≤ meanVisits d Q u j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hg j i) (Nat.cast_nonneg _)

private lemma upper_tail [NeZero d] {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {Q : Finset (Site d)}
    {h : Site d → ℕ} {j : Q} (_ : 0 ≤ meanVisits d Q h j)
    (conc : ∀ t : ℝ, 0 < t → arrowMeasure d {a | ∀ n : ℕ, walkOdo d Q h a j = n →
        t ≤ |(n : ℝ) - meanVisits d Q h j|}
      ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2 / (L * (meanVisits d Q h j + t)))))
    (s : ℝ) (hs : 0 < s) (hw : meanVisits d Q h j ≤ s / 2) :
    arrowMeasure d {a | ∀ n : ℕ, walkOdo d Q h a j = n → s ≤ n}
      ≤ ENNReal.ofReal (2 * Real.exp (-c * s / (4 * L))) := by
  set w := meanVisits d Q h j with hwdef
  have ht : 0 < s - w := by linarith
  have hsub : {a | ∀ n : ℕ, walkOdo d Q h a j = n → s ≤ n} ⊆
      {a | ∀ n : ℕ, walkOdo d Q h a j = n → s - w ≤ |(n : ℝ) - w|} := by
    intro a ha n hn
    have := ha n hn
    exact le_trans (by linarith) (le_abs_self _)
  refine le_trans (measure_mono hsub) (le_trans (conc _ ht) ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
  rw [show w + (s - w) = s by ring, neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff,
    div_le_div_iff₀ (by positivity) (mul_pos hL hs)]
  have hsq : (s / 2) ^ 2 ≤ (s - w) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * c * L)
  nlinarith

private lemma lower_tail [NeZero d] {c L : ℝ} (hL : 0 < L) {Q : Finset (Site d)} {h : Site d → ℕ}
    {j : Q}
    (conc : ∀ t : ℝ, 0 < t → arrowMeasure d {a | ∀ n : ℕ, walkOdo d Q h a j = n →
        t ≤ |(n : ℝ) - meanVisits d Q h j|}
      ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2 / (L * (meanVisits d Q h j + t)))))
    (s : ℝ) (hw0 : 0 < meanVisits d Q h j) (hw : s ≤ meanVisits d Q h j / 2) :
    arrowMeasure d {a | ∃ n : ℕ, walkOdo d Q h a j = n ∧ (n : ℝ) < s}
      ≤ ENNReal.ofReal (2 * Real.exp (-c * meanVisits d Q h j / (6 * L))) := by
  set w := meanVisits d Q h j with hwdef
  have hsub : {a | ∃ n : ℕ, walkOdo d Q h a j = n ∧ (n : ℝ) < s} ⊆
      {a | ∀ n : ℕ, walkOdo d Q h a j = n → w / 2 ≤ |(n : ℝ) - w|} := by
    rintro a ⟨m, hm, hms⟩ n hn
    have : m = n := by exact_mod_cast hm.symm.trans hn
    subst this
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  refine le_trans (measure_mono hsub) (le_trans (conc _ (half_pos hw0)) (le_of_eq ?_))
  congr 3
  field_simp
  ring

/-! ### The piece -/

theorem HighPiece_holds : HighPiece := by
  intro _ conc dom fillA weaveP fresh parity three terminal d _ hd
  obtain ⟨c0, hc0, conc⟩ := conc d hd
  obtain ⟨c1, hc1, parity⟩ := parity d hd
  obtain ⟨C, hC, green⟩ := ArwStacks.GreenBasicAll_holds d hd
  refine ⟨c0 / 64, by positivity, max (32 * C) (4 / c1), 4, fun n hn z h => ?_⟩
  intro Q E k hk
  have hprob := arrowMeasure_prob (d := d)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := gBound d n with hLdef
  have hL : 0 < L := by
    rw [hLdef]; unfold gBound
    split_ifs
    · linarith
    · exact Real.log_pos (by linarith)
  have hcard0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have hnn : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hk1 : 32 * C * (n : ℝ) ^ 2 ≤ k :=
    le_trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (mul_nonneg hL.le hcard0))
      hnn.le (le_trans (by positivity) (le_max_left _ _))) hk
  have hk2 : 4 * (L * Q.card) ≤ c1 * k := by
    have : 4 / c1 * (L * Q.card) ≤ k :=
      le_trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hnn.le)
        (mul_nonneg hL.le hcard0) (le_trans (by positivity) (le_max_right (32 * C) _))) hk
    rw [div_mul_eq_mul_div, div_le_iff₀ hc1] at this
    linarith
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  -- potentials
  have hg : ∀ i j : Q, 0 ≤ greenMat d Q i j := fun i j =>
    ((green n hn z Q subset_rfl).2 i j).1
  have hone : ∀ j : Q, meanVisits d Q (fun _ => 1) j ≤ C * (n : ℝ) ^ 2 := fun j => by
    have := (green n hn z Q subset_rfl).1 j
    simpa only [meanVisits, Nat.cast_one] using this
  have hconc : ∀ (h' : Site d → ℕ) (j : Q) (t : ℝ), 0 < t →
      arrowMeasure d {a | ∀ m : ℕ, walkOdo d Q h' a j = m → t ≤ |(m : ℝ) - meanVisits d Q h' j|}
        ≤ ENNReal.ofReal (2 * Real.exp (-c0 * t ^ 2 / (L * (meanVisits d Q h' j + t)))) :=
    fun h' j t ht => conc n hn z h' j t ht
  set e : ℝ := Real.exp (-(c0 / 64) * k / L) with he
  have hexp : ∀ x : ℝ, c0 / 64 * k / L ≤ x → Real.exp (-x) ≤ e := fun x hx => by
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul, neg_div]
    exact neg_le_neg hx
  have hck : 0 ≤ c0 * k / L := by positivity
  have htail : ∀ (h' : Site d → ℕ) (j : Q) (s : ℝ), (k : ℝ) / 16 ≤ s →
      meanVisits d Q h' j ≤ s / 2 →
      arrowMeasure d {a | ∀ m : ℕ, walkOdo d Q h' a j = m → s ≤ m} ≤ ENNReal.ofReal (2 * e) := by
    intro h' j s hs hw
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    refine le_trans (upper_tail hc0 hL (mean_nonneg Q hg h' j) (hconc h' j) s hs0 hw)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le))
    rw [neg_mul, neg_div]
    refine hexp _ ?_
    rw [div_le_div_iff₀ hL (by positivity)]
    have := mul_le_mul_of_nonneg_left hs (mul_pos hc0 hL).le
    linarith
  -- domination by walks
  have dom' : ∀ (h' : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d),
      (ssmModel d).jumps Q h' a x ≤ walkOdo d Q h' a x := by
    intro h' a x
    obtain ⟨-, harr, hj, -⟩ := weaveP d 1 one_pos
    have inf : ∀ y ∈ Q, {j | weave (fun _ => false) a y j ≠ none}.Infinite := fun y _ => by
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 3 * m + 1)
        (fun a b hab => by simpa using hab) fun m => ?_
      simp [weave, weaveSite]
    have earr : (arwModel d 1).arrow (weave (fun _ => false) a) = a :=
      funext fun y => funext fun m => harr _ a y m
    have := dom d 1 Q h' _ inf x
    rw [earr] at this
    exact le_of_eq_of_le (hj Q h' a x) this
  have fin : ∀ h' : Site d → ℕ, ∀ᵐ a ∂arrowMeasure d, ∀ x, walkOdo d Q h' a x ≠ ⊤ := by
    intro h'
    have : ∀ᵐ a ∂arrowMeasure d, ∀ j : Q, walkOdo d Q h' a j ≠ ⊤ :=
      ae_all_iff.2 fun j => (WalkMgf_holds d hd Q h' j 0 (by simp)).1
    filter_upwards [this] with a ha x
    by_cases hx : x ∈ Q
    · exact ha ⟨x, hx⟩
    · rw [walkOdo, odoV_eq_zero_of_notMem _ hx]
      exact ENat.zero_ne_top
  by_cases hlow : ∃ j : Q, meanVisits d Q h j < k / 2
  · obtain ⟨j, hj⟩ := hlow
    have hcard : (1 : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_pos.2 ⟨j.1, j.2⟩
    have hsub : {ω : Site d → ℕ → Fin d × Bool | (∀ j : Q, (k : ℕ∞) ≤ (ssmModel d).jumps Q h ω j) ∧
          (fun j : Q => (ssmModel d).occ Q h ω j) ∈ E}
        ⊆ {a | ∀ m : ℕ, walkOdo d Q h a j = m → (k : ℝ) ≤ m} := by
      intro a ha m hm
      have : (k : ℕ∞) ≤ (m : ℕ∞) := hm ▸ le_trans (ha.1 j) (dom' h a j)
      exact_mod_cast this
    have := htail h j k (by linarith) hj.le
    refine le_trans (measure_mono hsub) (le_trans this (le_trans
      (ENNReal.ofReal_le_ofReal ?_) le_add_self))
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  push Not at hlow
  set h1 : Site d → ℕ := fun x => h x / 2 with h1def
  set h2 : Site d → ℕ := fun x => h x - h x / 2 with h2def
  have hsum : (fun y => h1 y + h2 y) = h := funext fun y => by
    simp only [h1def, h2def]
    omega
  have hw1 : ∀ j : Q, (k : ℝ) / 8 ≤ meanVisits d Q h1 j := fun j => by
    have := mean_le Q hg h h1 (fun _ => 1) 2 1 (fun x => by simp only [h1def]; omega) j
    have := hone j
    have := hlow j
    push_cast at *
    linarith
  have hw2 : ∀ j : Q, (k : ℝ) / 4 ≤ meanVisits d Q h2 j := fun j => by
    have := mean_le Q hg h h2 h2 2 0 (fun x => by simp only [h2def]; omega) j
    have := hlow j
    push_cast at *
    linarith
  -- the two stages
  have out : ∀ (h' : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool), ∀ x ∉ Q,
      walkOdo d Q h' a x = 0 := fun h' a x hx => odoV_eq_zero_of_notMem _ hx
  have fout : ∀ (a : Site d → ℕ → Fin d × Bool), ∀ x ∉ Q, fillOdo d Q (h1, stk a) x = 0 :=
    fun a x hx => le_antisymm (le_of_le_of_eq (fillOdo_le_odoV Q _ x)
      (odoV_eq_zero_of_notMem _ hx)) zero_le
  have ffin : ∀ᵐ a ∂arrowMeasure d, ∀ x, fillOdo d Q (h1, stk a) x ≠ ⊤ := by
    filter_upwards [fin h1] with a ha x
    exact ne_top_of_le_ne_top (ha x) (fillOdo_le_odoV Q _ x)
  obtain ⟨hm1, hP1⟩ := stage fresh Q (fun a x => fillOdo d Q (h1, stk a) x)
    (measurable_fill Q h1) ffin fout (fun X Y hX hY => fill_stop Q h1 X Y hX hY)
  obtain ⟨hm2, hP2⟩ := stage fresh Q (fun a x => walkOdo d Q h2 a x)
    (measurable_walk Q h2) (fin h2) (out h2) (fun X Y hX hY => walk_stop Q h2 X Y hX hY)
  set u1 : (Site d → ℕ → Fin d × Bool) → Site d → ℕ :=
    fun a x => (fillOdo d Q (h1, stk a) x).toNat with u1def
  set a1 : (Site d → ℕ → Fin d × Bool) → Site d → ℕ → Fin d × Bool :=
    fun a y m => a y (u1 a y + m) with a1def
  set u2 : (Site d → ℕ → Fin d × Bool) → Site d → ℕ :=
    fun a x => (walkOdo d Q h2 a x).toNat with u2def
  set a2 : (Site d → ℕ → Fin d × Bool) → Site d → ℕ → Fin d × Bool :=
    fun a y m => a y (u2 a y + m) with a2def
  change MeasurePreserving (fun a => (u1 a, a1 a)) (arrowMeasure d)
    (((arrowMeasure d).map u1).prod (arrowMeasure d)) at hP1
  change MeasurePreserving (fun a => (u2 a, a2 a)) (arrowMeasure d)
    (((arrowMeasure d).map u2).prod (arrowMeasure d)) at hP2
  change Measurable u1 at hm1
  change Measurable u2 at hm2
  set ν1 := (arrowMeasure d).map u1 with ν1def
  set ν2 := (arrowMeasure d).map u2 with ν2def
  have : IsProbabilityMeasure ν1 := by rw [ν1def]; infer_instance
  have : IsProbabilityMeasure ν2 := by rw [ν2def]; infer_instance
  have hΦ : MeasurePreserving (fun a => (u1 a, (u2 (a1 a), a2 (a1 a)))) (arrowMeasure d)
      (ν1.prod (ν2.prod (arrowMeasure d))) :=
    ((MeasurePreserving.id ν1).prod hP2).comp hP1
  have law1 : MeasurePreserving a1 (arrowMeasure d) (arrowMeasure d) :=
    measurePreserving_snd.comp hP1
  have law2 : MeasurePreserving (fun a => a2 (a1 a)) (arrowMeasure d) (arrowMeasure d) :=
    (measurePreserving_snd.comp hP2).comp law1
  -- the events
  set B : (Q → Bool) → Set (Site d → ℕ → Fin d × Bool) := fun β =>
    {b | (fun j : Q => (arwModel d 1).occ Q (fun _ => 1) (weave (extendBits Q β) b) j) ∈ E}
    with Bdef
  have hB : ∀ β, MeasurableSet (B β) := by
    intro β
    have hw := (weaveP d 1 one_pos).1 (extendBits Q β)
    have hocc : Measurable fun b : Site d → ℕ → Fin d × Bool =>
        fun j : Q => (arwModel d 1).occ Q (fun _ => 1) (weave (extendBits Q β) b) j := by
      refine Measurable.of_eval fun j => measurable_to_countable' fun v => ?_
      have hg' : Measurable fun b : Site d → ℕ → Fin d × Bool =>
          (((fun _ => 1), weave (extendBits Q β) b) : Stacks d) := measurable_const.prodMk hw
      have := hg' (measurableSet_occ (lam := 1) Q j.1 v)
      convert this using 1
      ext b
      exact eq_comm
    exact hocc (Set.toFinite E).measurableSet
  set T : (Q → Bool) → Set ((Site d → ℕ) × (Site d → ℕ) × (Site d → ℕ → Fin d × Bool)) :=
    fun β => {p | (∀ j : Q, decide ((p.1 j + p.2.1 j) % 2 = 1) = β j) ∧ p.2.2 ∈ B β} with Tdef
  have hT : ∀ β, MeasurableSet (T β) := by
    intro β
    refine MeasurableSet.inter ?_ ((measurable_snd.comp measurable_snd) (hB β))
    have : {p : (Site d → ℕ) × (Site d → ℕ) × (Site d → ℕ → Fin d × Bool) |
          ∀ j : Q, decide ((p.1 j + p.2.1 j) % 2 = 1) = β j}
        = ⋂ j : Q, (fun p => (p.1 j.1, p.2.1 j.1)) ⁻¹'
            {q : ℕ × ℕ | decide ((q.1 + q.2) % 2 = 1) = β j} := by
      ext p
      simp
    change MeasurableSet {p : (Site d → ℕ) × (Site d → ℕ) × (Site d → ℕ → Fin d × Bool) |
      ∀ j : Q, decide ((p.1 j + p.2.1 j) % 2 = 1) = β j}
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    exact (((measurable_pi_apply j.1).comp measurable_fst).prodMk
      ((measurable_pi_apply j.1).comp (measurable_fst.comp measurable_snd)))
      (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | decide ((q.1 + q.2) % 2 = 1) = β j}))
  set Lo : Q → Set (Site d → ℕ → Fin d × Bool) := fun x =>
    {a | ∃ m : ℕ, walkOdo d Q h1 a x = m ∧ (m : ℝ) < k / 16} with Lodef
  set Up : Q → Set (Site d → ℕ → Fin d × Bool) := fun x =>
    a1 ⁻¹' {b | ∀ m : ℕ, walkOdo d Q (fun _ => 1) b x = m → (k : ℝ) / 16 ≤ m} with Updef
  have key : ∀ᵐ a ∂arrowMeasure d,
      (∀ j : Q, (k : ℕ∞) ≤ (ssmModel d).jumps Q h a j) ∧
        (fun j : Q => (ssmModel d).occ Q h a j) ∈ E →
      a ∈ (⋃ x : Q, (Lo x ∪ Up x)) ∪
        ⋃ β : Q → Bool, (fun a => (u1 a, (u2 (a1 a), a2 (a1 a)))) ⁻¹' T β := by
    filter_upwards [fin h, fin h1, law2.quasiMeasurePreserving.ae (fin fun _ => 1)]
      with a hf hf1 hf2 ⟨_, hE⟩
    have inf : ∀ y, {j | stk a y j ≠ none}.Infinite := fun y => by
      simp [stk, Set.infinite_univ]
    obtain ⟨-, hle, -, hwalk, hzero⟩ := fillA d Q h1 (stk a) inf hf1
    by_cases hall : ∀ x ∈ Q, partCount d (h1, stk a) (u1 a) x = 1
    · refine Or.inr (Set.mem_iUnion.2
        ⟨fun j => decide ((u1 a j + u2 (a1 a) j) % 2 = 1), fun j => rfl, ?_⟩)
      have hπ : extendBits Q (fun j : Q => decide ((u1 a j + u2 (a1 a) j) % 2 = 1))
          = fun y => decide ((u1 a y + u2 (a1 a) y) % 2 = 1) := by
        funext y
        unfold extendBits
        split_ifs with hy
        · rfl
        · have e1 : u1 a y = 0 := by simp only [u1def, fout a y hy, ENat.toNat_zero]
          have e2 : u2 (a1 a) y = 0 := by simp only [u2def, out h2 _ y hy, ENat.toNat_zero]
          simp [e1, e2]
      have t : ∀ x ∈ Q,
          (ssmModel d).occ Q (fun y => h1 y + h2 y) a x
            = (arwModel d 1).occ Q (fun _ => 1)
                (weave (fun y => decide ((u1 a y + u2 (a1 a) y) % 2 = 1)) (a2 (a1 a))) x := by
        intro x hx
        exact (three d Q h1 h2 a (by rw [hsum]; exact hf) hf2 hall x hx).2
      rw [hsum] at t
      change (fun j : Q => (arwModel d 1).occ Q (fun _ => 1)
        (weave (extendBits Q fun j : Q => decide ((u1 a j + u2 (a1 a) j) % 2 = 1)) (a2 (a1 a))) j) ∈ E
      rw [hπ]
      have eocc : (fun j : Q => (ssmModel d).occ Q h a j)
          = fun j : Q => (arwModel d 1).occ Q (fun _ => 1)
              (weave (fun y => decide ((u1 a y + u2 (a1 a) y) % 2 = 1)) (a2 (a1 a))) j :=
        funext fun j => t j j.2
      exact eocc ▸ hE
    · push Not at hall
      obtain ⟨x, hx, hne⟩ := hall
      have h0 : partCount d (h1, stk a) (u1 a) x = 0 := by
        have h' : (if x ∈ Q then partCount d (h1, stk a) (u1 a) x else 0) ≤ 1 := hle x hx
        rw [ite_eq_left hx] at h'
        omega
      refine Or.inl (Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩)
      set ζ : Site d → ℕ := fun y => if y ∈ Q then partCount d (h1, stk a) (u1 a) y else 0 with ζdef
      have earr : (fun y m => (stk a y (Nat.nth (fun j => stk a y j ≠ none) m)).getD (0, true))
          = a := by
        funext y m
        rw [Nat.nth_of_forall fun j _ => by simp [stk]]
        rfl
      have earr1 : (fun y m => (shiftIns d (u1 a) (stk a) y
            (Nat.nth (fun j => shiftIns d (u1 a) (stk a) y j ≠ none) m)).getD (0, true))
          = a1 a := by
        funext y m
        rw [Nat.nth_of_forall fun j _ => by simp [stk, shiftIns]]
        rfl
      have hz : jumpsOut d (h1, stk a) x (u1 a x) = 0 :=
        hzero x hx (by
          change (if x ∈ Q then partCount d (h1, stk a) (u1 a) x else 0) = 0
          rw [ite_eq_left hx]; exact h0)
      have hw : walkOdo d Q h1 a x = walkOdo d Q ζ (a1 a) x := by
        have := hwalk x hx
        beta_reduce at this
        rw [earr, earr1] at this
        refine this.trans ?_
        change (jumpsOut d (h1, stk a) x (u1 a x) : ℕ∞) + walkOdo d Q ζ (a1 a) x = _
        rw [hz, Nat.cast_zero, zero_add]
      have hmono : walkOdo d Q h1 a x ≤ walkOdo d Q (fun _ => 1) (a1 a) x := by
        rw [hw]
        refine walk_mono Q (fun y hy => ?_) _ x
        have h' : (if y ∈ Q then partCount d (h1, stk a) (u1 a) y else 0) ≤ 1 := hle y hy
        exact h'
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hf1 x)
      by_cases hlt : (m : ℝ) < k / 16
      · exact Or.inl ⟨m, hm.symm, hlt⟩
      · refine Or.inr fun m' hm' => ?_
        rw [← hm, hm'] at hmono
        have : (m : ℝ) ≤ m' := by exact_mod_cast hmono
        linarith [not_lt.1 hlt]
  -- the probabilities
  have hLo : ∀ x : Q, arrowMeasure d (Lo x) ≤ ENNReal.ofReal (2 * e) := by
    intro x
    have hw0 : 0 < meanVisits d Q h1 x := lt_of_lt_of_le (by positivity) (hw1 x)
    refine le_trans (lower_tail hL (hconc h1 x) (k / 16) hw0 (by linarith [hw1 x]))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le))
    rw [neg_mul, neg_div]
    refine hexp _ ?_
    rw [div_le_div_iff₀ hL (by positivity)]
    have := mul_le_mul_of_nonneg_left (hw1 x) (mul_pos hc0 hL).le
    have : 0 ≤ c0 * k * L := by positivity
    nlinarith
  have hUp : ∀ x : Q, arrowMeasure d (Up x) ≤ ENNReal.ofReal (2 * e) := by
    intro x
    refine le_trans (Measure.le_map_apply law1.measurable.aemeasurable _) ?_
    rw [law1.map_eq]
    refine htail (fun _ => 1) x _ le_rfl (le_trans (hone x) ?_)
    linarith
  have hpar : ∀ β : Q → Bool,
      arrowMeasure d ((fun a => (u1 a, (u2 (a1 a), a2 (a1 a)))) ⁻¹' T β)
        ≤ 3 * ((2⁻¹ : ℝ≥0∞) ^ Q.card * arrowMeasure d (B β)) := by
    intro β
    rw [hΦ.measure_preimage (hT β).nullMeasurableSet, Measure.prod_apply (hT β), ← mul_assoc]
    refine le_trans (lintegral_mono (g := fun _ => 3 * (2⁻¹ : ℝ≥0∞) ^ Q.card * arrowMeasure d (B β))
      fun v => ?_) (by rw [lintegral_const, measure_univ, mul_one])
    have eT : Prod.mk v ⁻¹' T β
        = {w : Site d → ℕ | ∀ j : Q, decide ((v j + w j) % 2 = 1) = β j} ×ˢ B β := by
      ext p
      rfl
    rw [eT, Measure.prod_prod]
    refine mul_le_mul_left ?_ _
    have hmeas : MeasurableSet {w : Site d → ℕ | ∀ j : Q, decide ((v j + w j) % 2 = 1) = β j} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j => ?_
      have hj : Measurable fun w : Site d → ℕ => w j.1 := measurable_pi_apply j.1
      exact hj (MeasurableSet.of_discrete (s := {q : ℕ | decide ((v j + q) % 2 = 1) = β j}))
    rw [ν2def, Measure.map_apply hm2 hmeas]
    set β' : Q → Bool := fun j => xor (decide (v j % 2 = 1)) (β j) with β'def
    have hsub : u2 ⁻¹' {w : Site d → ℕ | ∀ j : Q, decide ((v j + w j) % 2 = 1) = β j}
        ⊆ {a | ∀ j : Q, (walkOdo d Q h2 a j).toNat % 2 = (β' j).toNat} := by
      intro b hb j
      have := hb j
      change u2 b j % 2 = (xor (decide (v j % 2 = 1)) (β j)).toNat
      rcases Nat.mod_two_eq_zero_or_one (v j) with hv | hv <;> cases hβ : β j <;>
        simp [hv, hβ] at this ⊢ <;> omega
    have hp := parity n hn z h2 ((k : ℝ) / 4) (by positivity) hw2 β'
    refine le_trans (measure_mono hsub) (le_trans hp ?_)
    have hsmall : (2 : ℝ) ^ Q.card * Real.exp (-c1 * (k / 4) / L) ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hpow : (2 : ℝ) ^ Q.card ≤ Real.exp Q.card := by
        rw [← Real.exp_one_pow]
        exact pow_le_pow_left₀ two_pos.le h2e _
      refine le_trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have : (Q.card : ℝ) ≤ c1 * (k / 4) / L := by
        rw [le_div_iff₀ hL]
        linarith
      rw [neg_mul, neg_div]
      linarith
    have h3 : (3 : ℝ≥0∞) * (2⁻¹) ^ Q.card = ENNReal.ofReal ((1 / 2) ^ Q.card * 3) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, mul_comm]
    rw [h3]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hfirst : arrowMeasure d (⋃ x : Q, (Lo x ∪ Up x))
      ≤ ENNReal.ofReal (4 * Q.card * e) := by
    refine le_trans (measure_iUnion_fintype_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun x _ =>
      le_trans (measure_union_le _ _) (add_le_add (hLo x) (hUp x))) (le_of_eq ?_)
    have he0 : 0 ≤ 2 * e := mul_nonneg two_pos.le (Real.exp_pos _).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_add he0 he0, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hsecond : arrowMeasure d
        (⋃ β : Q → Bool, (fun a => (u1 a, (u2 (a1 a), a2 (a1 a)))) ⁻¹' T β)
      ≤ 3 * (gridNet d Q).stat parityBits E := by
    refine le_trans (measure_iUnion_fintype_le _ _)
      (le_trans (Finset.sum_le_sum fun β _ => hpar β) (le_of_eq ?_))
    rw [← Finset.mul_sum, ← terminal d hd Q E]
  refine le_trans (measure_mono_ae (t := (⋃ x : Q, (Lo x ∪ Up x)) ∪
    ⋃ β : Q → Bool, (fun a => (u1 a, (u2 (a1 a), a2 (a1 a)))) ⁻¹' T β) key) ?_
  refine le_trans (measure_union_le _ _) ?_
  rw [add_comm]
  exact add_le_add hsecond hfirst

end ArwHighDim
