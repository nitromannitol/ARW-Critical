/-
The tails of the number of jumps (l.140-188).

The walk is the tree with full history. Up to the `(2d)^{Bk k}`-th vertex that tree is the tree of
depth `h`, outside an event of probability `(2d)^{-(2k+1)}`, and with full retention the number of
jumps is the number of vertices minus one. The tail of the tree of depth `h` follows from its Laplace
transform and the continuity theorem.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

namespace ArwHighDim.Seeded

open MeasureTheory Filter Set ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

variable {d : ℕ}

/-! ## Measurability -/

lemma TailJ_pos_congr (ω ω' : Marks d) :
    ∀ k : ℕ, (∀ i ≤ k, ω i = ω' i) → pos ω k = pos ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h
    cases k with
    | zero => simp [pos]
    | succ n =>
      have hp : parent (n + 1) < n + 1 := by unfold parent; omega
      rw [pos, pos, ih _ hp fun i hi => h i (by omega), h (n + 1) le_rfl]

lemma TailJ_data_congr (seed : Bool) (h : ℕ∞) (ω ω' : Marks d) :
    ∀ k : ℕ, (∀ i ≤ k, ω i = ω' i) → data seed h ω k = data seed h ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hd : ∀ j < k, data seed h ω j = data seed h ω' j := fun j hj =>
      ih j hj fun i hi => hk i (by omega)
    have hpos : ∀ j ≤ k, pos ω j = pos ω' j := fun j hj =>
      TailJ_pos_congr ω ω' j fun i hi => hk i (by omega)
    have hprior : (((Finset.range k).attach.filter fun j =>
          (data seed h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
          ⟨Subtype.val, Subtype.val_injective⟩)
        = (((Finset.range k).attach.filter fun j =>
          (data seed h ω' j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω' j.1 = pos ω' k).map
          ⟨Subtype.val, Subtype.val_injective⟩) := by
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      have hj : j.1 < k := Finset.mem_range.1 j.2
      rw [hd _ hj, hpos _ hj.le, hpos k le_rfl]
    have hmax : ∀ (P : Finset ℕ), (∀ j ∈ P, j < k) → ∀ hp : P.Nonempty,
        (ω (P.max' hp)).2.1 = (ω' (P.max' hp)).2.1 := fun P hP hp => by
      rw [hk _ (hP _ (P.max'_mem hp)).le]
    have hlt : ∀ j ∈ (((Finset.range k).attach.filter fun j =>
        (data seed h ω' j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω' j.1 = pos ω' k).map
        ⟨Subtype.val, Subtype.val_injective⟩), j < k := by
      intro j hj
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hj
      exact Finset.mem_range.1 a.2
    rw [data.eq_def seed h ω k, data.eq_def seed h ω' k]
    simp only [hprior]
    refine Prod.ext ?_ ?_
    · simp only
      by_cases h0 : k = 0
      · simp [h0]
      · have hp : parent k < k := by unfold parent; omega
        simp only [h0, dite_false, hd _ hp, hk k le_rfl, hk (parent k) hp.le]
    · simp only
      split
      · rename_i hp
        exact hmax _ hlt hp
      · rw [hk k le_rfl]

lemma TailJ_data_meas (seed : Bool) (h : ℕ∞) (k : ℕ) :
    Measurable fun ω : Marks d => data seed h ω k := by
  let e : (Fin (k + 1) → Mark d) → Marks d := fun m i =>
    if hi : i < k + 1 then m ⟨i, hi⟩ else (0, false, false, false)
  have h1 : (fun ω : Marks d => data seed h ω k)
      = (fun m => data seed h (e m) k) ∘ fun ω (i : Fin (k + 1)) => ω i := by
    funext ω
    refine TailJ_data_congr seed h _ _ k fun i hi => ?_
    have : i < k + 1 := by omega
    show ω i = dite _ _ _
    simp only [dite_eq_left this]
  rw [h1]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

lemma TailJ_alive_meas (seed : Bool) (h : ℕ∞) (k : ℕ) :
    MeasurableSet {ω : Marks d | Alive seed h ω k} :=
  (measurable_fst.comp (TailJ_data_meas seed h k)) (measurableSet_singleton true)

lemma TailJ_emitted_meas (seed : Bool) (h : ℕ∞) (k : ℕ) :
    Measurable fun ω : Marks d => (emitted seed h ω k : ℝ≥0∞) := by
  have h1 : Measurable fun ω : Marks d => ((data seed h ω k).2, (ω k).2.1) :=
    (measurable_snd.comp (TailJ_data_meas seed h k)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k)))
  have h2 : (fun ω : Marks d => (emitted seed h ω k : ℝ≥0∞))
      = (fun p : Bool × Bool => ((1 + p.1.toNat - p.2.toNat : ℕ) : ℝ≥0∞))
        ∘ fun ω => ((data seed h ω k).2, (ω k).2.1) := by
    funext ω
    simp only [emitted, Function.comp_apply]
  rw [h2]
  exact (measurable_of_countable _).comp h1

open scoped Classical in
lemma TailJ_jumpTotal_meas (seed : Bool) (h : ℕ∞) :
    Measurable (jumpTotal seed h : Marks d → ℝ≥0∞) := by
  unfold jumpTotal
  exact Measurable.tsum fun k => Measurable.ite (TailJ_alive_meas seed h k)
    (TailJ_emitted_meas seed h k) measurable_const

/-! ## Jumps and vertices -/

lemma TailJ_alive_succ (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) (hk : k ≠ 0)
    (hret : (ω k).2.2.2 = true) :
    Alive seed h ω k ↔ Alive seed h ω (parent k) ∧ childNo k < emitted seed h ω (parent k) := by
  unfold Alive emitted
  rw [data.eq_def seed h ω k]
  simp only [hk, dite_false, hret, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  omega

open scoped Classical in
/-- With full retention the vertices are the root and one for each jump. -/
lemma TailJ_count (seed : Bool) (h : ℕ∞) (ω : Marks d)
    (hret : ∀ k, (ω k).2.2.2 = true) :
    (∑' k, if Alive seed h ω k then (1 : ℝ≥0∞) else 0) = 1 + jumpTotal seed h ω := by
  set f : ℕ → ℝ≥0∞ := fun k => if Alive seed h ω k then 1 else 0 with hf
  have h0 : f 0 = 1 := by
    have : Alive seed h ω 0 := by unfold Alive; rw [data.eq_def seed h ω 0]; simp
    simp [hf, this]
  have hpair : ∀ u, f (2 * u + 1) + f (2 * u + 1 + 1)
      = if Alive seed h ω u then (emitted seed h ω u : ℝ≥0∞) else 0 := by
    intro u
    have p1 : parent (2 * u + 1) = u := by unfold parent; omega
    have p2 : parent (2 * u + 1 + 1) = u := by unfold parent; omega
    have c1 : childNo (2 * u + 1) = 0 := by unfold childNo; omega
    have c2 : childNo (2 * u + 1 + 1) = 1 := by unfold childNo; omega
    have a1 := TailJ_alive_succ seed h ω (2 * u + 1) (by omega) (hret _)
    have a2 := TailJ_alive_succ seed h ω (2 * u + 1 + 1) (by omega) (hret _)
    rw [p1, c1] at a1
    rw [p2, c2] at a2
    have hle : emitted seed h ω u ≤ 2 := by
      unfold emitted
      have := Bool.toNat_le (data seed h ω u).2
      omega
    simp only [hf, a1, a2]
    by_cases hu : Alive seed h ω u
    · simp only [hu, true_and, ite_true]
      interval_cases emitted seed h ω u <;> norm_num
    · simp [hu]
  show ∑' k, f k = _
  rw [tsum_eq_zero_add' ENNReal.summable, h0]
  congr 1
  unfold jumpTotal
  rw [← tsum_even_add_odd (f := fun k => f (k + 1)) ENNReal.summable ENNReal.summable,
    ← ENNReal.tsum_add]
  exact tsum_congr hpair

/-! ## The two trees up to the `N`-th vertex -/

lemma TailJ_rank_succ (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    rankA seed h ω (k + 1)
      = rankA seed h ω k + (open scoped Classical in if Alive seed h ω k then 1 else 0) := by
  classical
  unfold rankA
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- If every vertex before `v` has rank below `N`, the two trees agree below `v`. -/
lemma TailJ_agree (h : ℕ∞) (ω : Marks d) (N : ℕ)
    (hgood : ∀ v, Alive true h ω v → rankA true h ω v < N → data true ⊤ ω v = data true h ω v) :
    ∀ v, (∀ j < v, rankA true h ω j < N) →
      (∀ j < v, (Alive true ⊤ ω j ↔ Alive true h ω j) ∧
        (Alive true h ω j → data true ⊤ ω j = data true h ω j)) := by
  intro v hv j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have halive : Alive true ⊤ ω j ↔ Alive true h ω j := by
      by_cases h0 : j = 0
      · subst h0
        unfold Alive
        rw [data.eq_def true ⊤ ω 0, data.eq_def true h ω 0]
        simp
      · have hp : parent j < j := by unfold parent; omega
        have hIH := ih (parent j) hp (hp.trans hj)
        unfold Alive
        rw [data.eq_def true ⊤ ω j, data.eq_def true h ω j]
        simp only [h0, dite_false, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨h1, h2⟩, h4⟩
          have h3 : Alive true h ω (parent j) := hIH.1.1 h1
          rw [hIH.2 h3] at h4
          exact ⟨⟨h3, h2⟩, h4⟩
        · rintro ⟨⟨h1, h2⟩, h4⟩
          have h3 := hIH.2 h1
          exact ⟨⟨hIH.1.2 h1, h2⟩, by rw [h3]; exact h4⟩
    exact ⟨halive, fun ha => hgood j ha (hv j hj)⟩

open scoped Classical in
/-- On the good event both numbers of jumps are on the same side of every level below `N - 1`. -/
lemma TailJ_same (h : ℕ∞) (ω : Marks d) (N : ℕ) (hret : ∀ k, (ω k).2.2.2 = true)
    (hgood : ∀ v, Alive true h ω v → rankA true h ω v < N → data true ⊤ ω v = data true h ω v)
    (y : ℝ≥0∞) (hy : y + 1 ≤ N) :
    y ≤ jumpTotal true ⊤ ω ↔ y ≤ jumpTotal true h ω := by
  by_cases hall : ∀ v, rankA true h ω v < N
  · have hag : ∀ j, (Alive true ⊤ ω j ↔ Alive true h ω j) ∧
        (Alive true h ω j → data true ⊤ ω j = data true h ω j) := fun j =>
      TailJ_agree h ω N hgood (j + 1) (fun i _ => hall i) j (Nat.lt_succ_self j)
    have : jumpTotal true ⊤ ω = jumpTotal true h ω := by
      unfold jumpTotal
      refine tsum_congr fun k => ?_
      by_cases ha : Alive true h ω k
      · rw [ite_eq_left ha, ite_eq_left ((hag k).1.2 ha)]
        unfold emitted
        rw [(hag k).2 ha]
      · rw [ite_eq_right ha, ite_eq_right (mt (hag k).1.1 ha)]
    rw [this]
  · push Not at hall
    set v₀ := Nat.find hall with hv₀
    have hv0 : N ≤ rankA true h ω v₀ := Nat.find_spec hall
    have hlt : ∀ j < v₀, rankA true h ω j < N := fun j hj => not_le.1 (Nat.find_min hall hj)
    have hag := TailJ_agree h ω N hgood v₀ hlt
    have hbig : ∀ g : ℕ∞, N ≤ rankA true g ω v₀ → y ≤ jumpTotal true g ω := by
      intro g hg
      have h1 : (N : ℝ≥0∞) ≤ ∑' k, if Alive true g ω k then (1 : ℝ≥0∞) else 0 := by
        refine le_trans (b := ∑ k ∈ Finset.range v₀, if Alive true g ω k then (1 : ℝ≥0∞) else 0)
          ?_ (ENNReal.sum_le_tsum _)
        rw [Finset.sum_boole]
        exact_mod_cast hg
      rw [TailJ_count true g ω hret] at h1
      have h2 := hy.trans h1
      rw [add_comm 1] at h2
      exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h2
    have htop : rankA true ⊤ ω v₀ = rankA true h ω v₀ := by
      unfold rankA
      congr 1
      exact Finset.filter_congr fun j hj => (hag j (Finset.mem_range.1 hj)).1
    exact iff_of_true (hbig ⊤ (htop ▸ hv0)) (hbig h hv0)

/-! ## The retention bits -/

lemma TailJ_ret_ae (lam r : ℝ) : ∀ᵐ ω ∂marksLaw d lam r 1, ∀ k, (ω k).2.2.2 = true := by
  rw [ae_all_iff]
  intro k
  have hmark : ∀ᵐ m ∂markLaw d lam r 1, m.2.2.2 = true := by
    have h1 : ∀ᵐ b ∂coin01 1, b = true := by
      have : coin01 1 = Measure.dirac true := by
        simp [coin01, coin]
      rw [this, ae_dirac_eq]
      exact rfl
    unfold markLaw
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h1))
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r 1) k
  exact hmp.quasiMeasurePreserving.ae hmark

/-! ## The walk and the tree of full history -/

lemma TailJ_pos_meas (i : ℕ) : Measurable fun ω : Marks d => pos ω i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero => simp only [pos]; exact measurable_const
    | succ i =>
      have hp : parent (i + 1) < i + 1 := by unfold parent; omega
      simp only [pos]
      exact (measurable_of_countable fun p : Site d × Site d => p.1 + p.2).comp
        ((ih _ hp).prodMk (measurable_fst.comp (measurable_pi_apply _)))

lemma TailJ_isNew_meas (seed : Bool) (h : ℕ∞) (m : ℕ) :
    MeasurableSet {ω : Marks d | IsNew seed h ω m} := by
  have h1 : {ω : Marks d | IsNew seed h ω m} = ⋂ j, ⋂ (_ : j < m),
      ({ω | Alive seed h ω j}ᶜ ∪ {_ω | ¬ Below (top h m) j} ∪ {ω | pos ω j ≠ pos ω m}) := by
    ext ω
    simp only [IsNew, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    refine forall₂_congr fun j _ => ?_
    tauto
  rw [h1]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  refine ((TailJ_alive_meas seed h j).compl.union (MeasurableSet.const _)).union ?_
  have h2 : {ω : Marks d | pos ω j ≠ pos ω m}
      = (fun ω : Marks d => (pos ω j, pos ω m)) ⁻¹' {p | p.1 ≠ p.2} := rfl
  rw [h2]
  exact ((TailJ_pos_meas j).prodMk (TailJ_pos_meas m)) MeasurableSet.of_discrete

lemma TailJ_newCount_meas (seed : Bool) (h : ℕ∞) :
    Measurable (newCount seed h : Marks d → ℝ≥0∞) := by
  classical
  unfold newCount
  exact Measurable.tsum fun m => Measurable.ite
    ((TailJ_alive_meas seed h m).inter (TailJ_isNew_meas seed h m)) measurable_const
    measurable_const

lemma TailJ_runList_snoc (ω : Env d) (l : List (Site d)) (x : Site d) :
    ArwThreshold.runList ω (l ++ [x]) = toppleAt d (stk ω) (ArwThreshold.runList ω l) x := by
  simp [ArwThreshold.runList, List.foldl_append]

/-- The numbers of instructions used along a list do not depend on the environment. -/
lemma TailJ_runList_snd (ω ω' : Env d) (l : List (Site d)) :
    (ArwThreshold.runList ω l).2 = (ArwThreshold.runList ω' l).2 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => simp only [TailJ_runList_snoc, toppleAt, ih]

lemma TailJ_useInstr_congr (x y : Site d) (m : Instr d) (η ζ : Site d → Option ℕ)
    (hx : η x = ζ x) (hy : η y = ζ y) : useInstr d x m η y = useInstr d x m ζ y := by
  cases m with
  | none =>
    simp only [useInstr, Function.update_apply]
    split_ifs <;> simp [hx, hy]
  | some p =>
    by_cases h : y = nbr x p
    · subst h
      simp only [useInstr, Function.update_self]
      refine congrArg arrive ?_
      simp only [Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy
    · simp only [useInstr, Function.update_of_ne h, Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy

lemma TailJ_runList_meas [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
    (l : List (Site d)) :
    ∀ y : Site d, Measurable fun ω : Env d => (ArwThreshold.runList ω l).1 y := by
  induction l using List.reverseRecOn with
  | nil =>
    intro y
    have h1 : Measurable fun ω : Env d => ω.1 y := (measurable_pi_apply y).comp measurable_fst
    exact (measurable_of_countable (fun b : Bool =>
      if y = 0 then (some 1 : Option ℕ) else if b then none else some 0)).comp h1
  | append_singleton l x ih =>
    intro y
    set n : ℕ := (ArwThreshold.runList ((fun _ => false, fun _ _ => none) : Env d) l).2 x with hn
    have e : (fun ω : Env d => (ArwThreshold.runList ω (l ++ [x])).1 y) =
        (fun q : (Option ℕ × Option ℕ) × Instr d =>
            useInstr d x q.2 (Function.update (fun _ => q.1.1) y q.1.2) y) ∘
          fun ω => (((ArwThreshold.runList ω l).1 x, (ArwThreshold.runList ω l).1 y), ω.2 x n) := by
      funext ω
      have hc : (ArwThreshold.runList ω l).2 x = n := by
        rw [hn]
        exact congrFun (TailJ_runList_snd ω _ l) x
      simp only [TailJ_runList_snoc, toppleAt, hc, Function.comp_apply, stk]
      refine TailJ_useInstr_congr x y _ _ _ ?_ ?_
      · rcases eq_or_ne x y with h | h
        · subst h
          simp
        · simp [h]
      · simp
    rw [e]
    have hm : Measurable fun ω : Env d => ω.2 x n :=
      (measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_snd)
    exact (measurable_of_countable _).comp (((ih x).prodMk (ih y)).prodMk hm)

lemma TailJ_active_meas (l : List (Site d)) (y : Site d) :
    MeasurableSet {ω : Env d | 0 < actives ((ArwThreshold.runList ω l).1 y)} := by
  let : MeasurableSpace (Option ℕ) := ⊤
  exact TailJ_runList_meas l y (MeasurableSet.of_discrete (s := {o : Option ℕ | 0 < actives o}))

lemma TailJ_legal_meas (l : List (Site d)) :
    MeasurableSet {ω : Env d | ArwThreshold.Legal ω l} := by
  have e : {ω : Env d | ArwThreshold.Legal ω l} = ⋂ (k : ℕ) (h : k < l.length),
      {ω | 0 < actives ((ArwThreshold.runList ω (l.take k)).1 l[k])} := by
    ext ω
    simp only [ArwThreshold.Legal, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => TailJ_active_meas _ _

lemma TailJ_jumpCount_meas (l : List (Site d)) :
    Measurable fun ω : Env d => (jumpCount ω l : ℝ≥0∞) := by
  classical
  have h1 : (fun ω : Env d => (jumpCount ω l : ℝ≥0∞))
      = fun ω => ∑ x ∈ l.toFinset, ∑ j ∈ Finset.range (l.count x),
          if ω.2 x j ≠ none then (1 : ℝ≥0∞) else 0 := by
    funext ω
    unfold jumpCount
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jumpsOut
    rw [Finset.sum_boole]
    rfl
  rw [h1]
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ =>
    Measurable.ite ?_ measurable_const measurable_const
  have hm : Measurable fun ω : Env d => ω.2 x j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
  exact hm (MeasurableSet.of_discrete (s := {i : Instr d | i ≠ none}))

lemma TailJ_J_meas : Measurable fun ω : Env d => (ArwThreshold.J ω : ℝ≥0∞) := by
  classical
  have h1 : (fun ω : Env d => (ArwThreshold.J ω : ℝ≥0∞))
      = fun ω => ⨆ l : List (Site d),
          if ArwThreshold.Legal ω l then (jumpCount ω l : ℝ≥0∞) else 0 := by
    funext ω
    unfold ArwThreshold.J
    rw [ENat.toENNReal_iSup]
    refine iSup_congr fun l => ?_
    rw [ENat.toENNReal_iSup]
    split
    · rename_i hl
      rw [iSup_pos hl, ENat.toENNReal_coe]
    · rename_i hl
      rw [iSup_neg hl, bot_eq_zero]
  rw [h1]
  exact Measurable.iSup fun l =>
    Measurable.ite (TailJ_legal_meas l) (TailJ_jumpCount_meas l) measurable_const

lemma TailJ_R_meas : Measurable fun ω : Env d => (ArwThreshold.R ω : ℝ≥0∞) := by
  have h1 : (fun ω : Env d => (ArwThreshold.R ω : ℝ≥0∞))
      = fun ω => ∑' x, (Visited ω).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext ω
    unfold ArwThreshold.R
    rw [← ENNReal.tsum_set_one, tsum_subtype (Visited ω) (fun _ => (1 : ℝ≥0∞))]
  rw [h1]
  refine Measurable.tsum fun x => ?_
  have h2 : (fun ω : Env d => (Visited ω).indicator (fun _ => (1 : ℝ≥0∞)) x)
      = {ω : Env d | x ∈ Visited ω}.indicator fun _ => 1 := by
    funext ω
    rfl
  rw [h2]
  have h3 : {ω : Env d | x ∈ Visited ω} = ⋃ l : List (Site d),
      ({ω | ArwThreshold.Legal ω l} ∩ {ω | 0 < actives ((ArwThreshold.runList ω l).1 x)}) := by
    ext ω
    simp only [Visited, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [h3]
  exact measurable_const.indicator
    (MeasurableSet.iUnion fun l => (TailJ_legal_meas l).inter (TailJ_active_meas l x))

/-- The walk identity, for one measurable set of pairs (range, number of jumps). -/
lemma TailJ_walk (hWalk : WalkTreeGoal) (d : ℕ) (lam r : ℝ) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (S : Set (ℝ≥0∞ × ℝ≥0∞)) (hS : MeasurableSet S) :
    (law d lam r).real {ω | ((R ω : ℝ≥0∞), (J ω : ℝ≥0∞)) ∈ S}
      = (marksLaw d lam r 1).real {ω | (newCount true ⊤ ω, jumpTotal true ⊤ ω) ∈ S} := by
  have hmap := hWalk d lam r hd hlam hr
  have hg : Measurable fun ω : Marks d => (newCount true ⊤ ω, jumpTotal true ⊤ ω) :=
    (TailJ_newCount_meas true ⊤).prodMk (TailJ_jumpTotal_meas true ⊤)
  have hf : Measurable fun ω : Env d => ((R ω : ℝ≥0∞), (J ω : ℝ≥0∞)) :=
    TailJ_R_meas.prodMk TailJ_J_meas
  have := congrArg (fun ν : Measure (ℝ≥0∞ × ℝ≥0∞) => ν.real S) hmap
  simp only [measureReal_def] at this ⊢
  rw [Measure.map_apply hf hS, Measure.map_apply hg hS] at this
  exact this

/-- Levels of order `n` lie below the reach of the coupling. -/
lemma TailJ_level (d k : ℕ) (hd : 0 < d) (x nd : ℝ) (hx : 0 ≤ x) (hnd0 : 0 ≤ nd)
    (hnd : nd ≤ (2 * d : ℝ) ^ (2 * k)) (hdx : x + 2 ≤ (d : ℝ)) :
    ENNReal.ofReal (x * nd) + 1 ≤ (((2 * d) ^ Bk k : ℕ) : ℝ≥0∞) := by
  have hD : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : x * nd + 1 ≤ (((2 * d) ^ Bk k : ℕ) : ℝ) := by
    have h2 : x * nd ≤ x * (2 * d : ℝ) ^ (2 * k) := mul_le_mul_of_nonneg_left hnd hx
    have h3 : (1 : ℝ) ≤ (2 * d : ℝ) ^ (2 * k) := one_le_pow₀ hD
    have h4 : x + 1 ≤ (2 * d : ℝ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have h5 : (2 * d : ℝ) ^ (2 * k + 1) ≤ (2 * d : ℝ) ^ Bk k :=
      pow_le_pow_right₀ hD (by unfold Bk; omega)
    have h6 : (((2 * d) ^ Bk k : ℕ) : ℝ) = (2 * d : ℝ) ^ Bk k := by push_cast; ring
    calc x * nd + 1 ≤ (x + 1) * (2 * d : ℝ) ^ (2 * k) := by nlinarith
      _ ≤ (2 * d) * (2 * d : ℝ) ^ (2 * k) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (2 * d : ℝ) ^ (2 * k + 1) := by rw [pow_succ]; ring
      _ ≤ (((2 * d) ^ Bk k : ℕ) : ℝ) := by rw [h6]; exact h5
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg hx hnd0) zero_le_one,
    ← ENNReal.ofReal_natCast ((2 * d) ^ Bk k)]
  exact ENNReal.ofReal_le_ofReal h1

/-- `r → s` from the scaling of `r - r_h`. -/
lemma TailJ_r_tendsto (hRh : RhRootGoal) (lam : ℝ) (hlam : 0 < lam) (h : ℕ) (h4 : 4 ≤ h)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (r : ℕ → ℝ) (a : ℝ)
    (hra : Tendsto (fun d => Real.sqrt (n d) * (r d - rh d lam h)) atTop (𝓝 a)) :
    Tendsto r atTop (𝓝 (sOf lam)) := by
  have hsqrt : Tendsto (fun d => Real.sqrt (n d)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h1 : Tendsto (fun d => r d - rh d lam h) atTop (𝓝 0) := by
    have := hra.mul hsqrt.inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hsqrt.eventually_gt_atTop 0] with d hd
    rw [Pi.inv_apply]
    field_simp
  have := h1.add (hRh lam hlam h h4).1
  rw [zero_add] at this
  exact this.congr fun d => by ring

/-- The event on which the two trees differ. -/
def TailJ_bad (h N : ℕ) (d : ℕ) : Set (Marks d) :=
  {ω | ∃ v, Alive true h ω v ∧ rankA true h ω v < N ∧
    (data true ⊤ ω v ≠ data true h ω v ∨ ¬ (IsNew true ⊤ ω v ↔ IsNew true h ω v))}

/-! ## The theorem -/

theorem TailJStmt_holds : TailJStmt := by
  intro hBL hCouple hCont hWalk hRh lam hlam k h hk h4 hh n hn hnD r a hra x hx
  have h4h : 4 ≤ h := by omega
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := by
    unfold sOf; rw [div_lt_one (by linarith)]; linarith
  have hr : Tendsto r atTop (𝓝 (sOf lam)) :=
    TailJ_r_tendsto hRh lam hlam h h4h n hn r a hra
  obtain ⟨ρ, hρ, hC⟩ := hCouple lam hlam k h hk h4 hh
  -- the law of the tree of depth `h`
  set μ : ℕ → Measure ℝ≥0∞ := fun d => (marksLaw d lam (r d) 1).map (jumpTotal true h) with hμ
  have hprob : ∀ d, IsProbabilityMeasure (marksLaw d lam (r d) 1) := fun d => by
    unfold marksLaw; infer_instance
  have hμp : ∀ d, IsProbabilityMeasure (μ d) := fun d => by
    have := hprob d
    exact (Measure.isProbabilityMeasure_map_iff (TailJ_jumpTotal_meas true h).aemeasurable).2
      inferInstance
  have hlap : ∀ t : ℝ, 0 < t → Tendsto (fun d => Real.sqrt (n d) *
      ∫ X, 1 - expNeg (t / n d) X ∂μ d) atTop
      (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * sOf lam * uOf lam * t)) / (2 * sOf lam))) := by
    intro t ht
    refine (hBL lam hlam h h4h n hn r a hra t ht).congr fun d => ?_
    have hm : Measurable fun X : ℝ≥0∞ => 1 - expNeg (t / n d) X := by
      unfold expNeg
      exact measurable_const.sub (Measurable.ite (measurableSet_singleton ⊤) measurable_const
        ((measurable_const.mul ENNReal.measurable_toReal).exp))
    rw [hμ]
    simp only
    rw [integral_map (TailJ_jumpTotal_meas true h).aemeasurable hm.aestronglyMeasurable]
  have htree := hCont lam hlam a n hn μ hμp hlap x hx
  -- the walk is within `(2d)^{-(2k+1)}` of it
  have herr : ∀ᶠ d in atTop, |Real.sqrt (n d) *
        (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (J ω : ℝ≥0∞)}
      - Real.sqrt (n d) * (μ d).real {X | ENNReal.ofReal (x * n d) ≤ X}|
      ≤ ((2 * d : ℝ))⁻¹ := by
    have hNbig : ∀ᶠ d : ℕ in atTop, x + 2 ≤ (d : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have hrρ : ∀ᶠ d in atTop, |r d - sOf lam| ≤ ρ := by
      have := (Metric.tendsto_nhds.1 hr) ρ hρ
      filter_upwards [this] with d hd
      exact le_of_lt (by simpa [Real.dist_eq] using hd)
    have hr01 : ∀ᶠ d in atTop, r d ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hr.eventually_const_lt hs0, hr.eventually_lt_const hs1] with d h1 h2
      exact ⟨h1.le, h2.le⟩
    filter_upwards [hC, hnD, hNbig, hrρ, hr01, eventually_gt_atTop 0] with d hCd hnd hdx hrd hr1 hd0
    have := hprob d
    set y := ENNReal.ofReal (x * n d) with hy
    set N := (2 * d) ^ Bk k with hN
    have hD : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      linarith
    have hyN : y + 1 ≤ (N : ℝ≥0∞) :=
      TailJ_level d k hd0 x (n d) hx.le (Nat.cast_nonneg _) hnd hdx
    -- the walk side is the tree of full history
    have hwalk : (law d lam (r d)).real {ω | y ≤ (J ω : ℝ≥0∞)}
        = (marksLaw d lam (r d) 1).real {ω | y ≤ jumpTotal true ⊤ ω} :=
      TailJ_walk hWalk d lam (r d) hd0 hlam hr1 {p | y ≤ p.2}
        (measurableSet_le measurable_const measurable_snd)
    have htreeμ : (μ d).real {X | y ≤ X}
        = (marksLaw d lam (r d) 1).real {ω | y ≤ jumpTotal true h ω} := by
      rw [hμ]
      simp only [measureReal_def]
      rw [Measure.map_apply (s := {X : ℝ≥0∞ | y ≤ X}) (TailJ_jumpTotal_meas true h)
        (measurableSet_le measurable_const measurable_id)]
      rfl
    -- the two events differ inside the bad event of the coupling
    set bad : Set (Marks d) := TailJ_bad h N d with hbad
    have hb : (marksLaw d lam (r d) 1).real bad ≤ tauOf d ^ (2 * k + 1) := hCd (r d) hrd true
    have hsub : ∀ s t : Set (Marks d),
        (∀ᵐ ω ∂marksLaw d lam (r d) 1, ω ∉ bad → (ω ∈ s ↔ ω ∈ t)) →
        (marksLaw d lam (r d) 1).real s
          ≤ (marksLaw d lam (r d) 1).real t + (marksLaw d lam (r d) 1).real bad := by
      intro s t hst
      have h1 : marksLaw d lam (r d) 1 s ≤ marksLaw d lam (r d) 1 (t ∪ bad) := by
        refine measure_mono_ae ?_
        filter_upwards [hst] with ω hω hs
        by_cases hb' : ω ∈ bad
        · exact Or.inr hb'
        · exact Or.inl ((hω hb').1 hs)
      refine le_trans ?_ (measureReal_union_le t bad)
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1
    have hae : ∀ᵐ ω ∂marksLaw d lam (r d) 1, ω ∉ bad →
        (y ≤ jumpTotal true ⊤ ω ↔ y ≤ jumpTotal true h ω) := by
      filter_upwards [TailJ_ret_ae (d := d) lam (r d)] with ω hret hnb
      refine TailJ_same h ω N hret (fun v ha hv => ?_) y hyN
      by_contra hne
      exact hnb ⟨v, ha, hv, Or.inl hne⟩
    have hdiff : |(law d lam (r d)).real {ω | y ≤ (J ω : ℝ≥0∞)} - (μ d).real {X | y ≤ X}|
        ≤ tauOf d ^ (2 * k + 1) := by
      rw [hwalk, htreeμ, abs_sub_le_iff]
      constructor
      · have := hsub {ω | y ≤ jumpTotal true ⊤ ω} {ω | y ≤ jumpTotal true h ω} hae
        linarith
      · have := hsub {ω | y ≤ jumpTotal true h ω} {ω | y ≤ jumpTotal true ⊤ ω}
          (hae.mono fun ω h1 h2 => (h1 h2).symm)
        linarith
    have hsq : Real.sqrt (n d) ≤ (2 * d : ℝ) ^ k := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm k 2]
      exact hnd
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (mul_le_mul hsq hdiff (abs_nonneg _) (by positivity)) ?_
    have htau : tauOf d = (2 * d : ℝ)⁻¹ := by unfold tauOf; rw [one_div]
    have hD0 : (2 * d : ℝ) ≠ 0 := by positivity
    have e : (2 * d : ℝ) ^ k * tauOf d ^ (2 * k + 1) = (2 * d : ℝ)⁻¹ ^ (k + 1) := by
      rw [htau, show 2 * k + 1 = k + (k + 1) by ring, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hD0, one_pow, one_mul]
    rw [e]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hD) (Nat.succ_ne_zero k)
  have h0 : Tendsto (fun d : ℕ => ((2 * d : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).inv_tendsto_atTop
  have hz := squeeze_zero_norm' (herr.mono fun d hd => by rwa [Real.norm_eq_abs]) h0
  have := hz.add htree
  rw [zero_add] at this
  exact this.congr fun d => by ring

end ArwHighDim.Seeded
