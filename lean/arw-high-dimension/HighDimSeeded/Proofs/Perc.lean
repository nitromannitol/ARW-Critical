import HighDimSeeded.UpperPerc

/-! The exploration of the open cluster of the plane: no site is examined twice, a bounded
cluster forces a closed circuit, and a fixed set is examined and found closed rarely. -/

open MeasureTheory LatticeProb LatticeProb.Percolation LatticeProb.Percolation.Peierls
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace Perc

variable (b : ℕ → Bool)

lemma clRun_succ (n : ℕ) : clRun b (n + 1) = clStep (clRun b n) (b n) := by
  unfold clRun
  rw [List.range_succ, List.map_append, List.foldl_append]
  rfl

/-- The sites which an open examination of `z` adds. -/
def fresh (c : Cl) (z : ℤ × ℤ) : List (ℤ × ℤ) := (nbr2 z).filter fun y => y ∉ c.seen

lemma mem_fresh {c : Cl} {z y : ℤ × ℤ} : y ∈ fresh c z ↔ y ∈ nbr2 z ∧ y ∉ c.seen := by
  simp [fresh]

lemma step_nil {c : Cl} (h : c.queue = []) (o : Bool) : clStep c o = c := by
  unfold clStep
  rw [h]

lemma step_true {c : Cl} {z : ℤ × ℤ} {q : List (ℤ × ℤ)} (h : c.queue = z :: q) :
    clStep c true = ⟨c.seen ++ fresh c z, q ++ fresh c z, c.openCount + 1⟩ := by
  unfold clStep fresh
  rw [h]
  rfl

lemma step_false {c : Cl} {z : ℤ × ℤ} {q : List (ℤ × ℤ)} (h : c.queue = z :: q) :
    clStep c false = ⟨c.seen, q, c.openCount⟩ := by
  unfold clStep
  rw [h]
  rfl

lemma nbr2_nodup (z : ℤ × ℤ) : (nbr2 z).Nodup := by
  simp [nbr2, Prod.ext_iff]
  omega

lemma invariant (n : ℕ) : (clRun b n).queue.Nodup ∧
    (∀ x ∈ (clRun b n).queue, x ∈ (clRun b n).seen) ∧
    ∀ m < n, ∀ x, exam b m = some x → x ∈ (clRun b n).seen ∧ x ∉ (clRun b n).queue := by
  induction n with
  | zero => simp [clRun]
  | succ n ih =>
    obtain ⟨hnd, hsub, hex⟩ := ih
    rw [clRun_succ]
    cases hq : (clRun b n).queue with
    | nil =>
      rw [step_nil hq]
      refine ⟨hnd, hsub, fun m hm x hx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
      · exact hex m h x hx
      · simp [exam, hq] at hx
    | cons z q =>
      rw [hq] at hnd hsub hex
      obtain ⟨hzq, hqnd⟩ := List.nodup_cons.1 hnd
      have hz : z ∈ (clRun b n).seen := hsub z List.mem_cons_self
      have hhead : exam b n = some z := by simp [exam, hq]
      have old (m : ℕ) (hm : m < n + 1) (x : ℤ × ℤ) (hx : exam b m = some x) :
          x ∈ (clRun b n).seen ∧ x ∉ q := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
        · exact ⟨(hex m h x hx).1, fun hxq => (hex m h x hx).2 (List.mem_cons_of_mem _ hxq)⟩
        · rw [hhead, Option.some.injEq] at hx
          exact hx ▸ ⟨hz, hzq⟩
      cases b n
      · rw [step_false hq]
        exact ⟨hqnd, fun x hx => hsub x (List.mem_cons_of_mem _ hx), old⟩
      · rw [step_true hq]
        refine ⟨?_, fun x hx => ?_, fun m hm x hx => ?_⟩
        · refine List.nodup_append.2 ⟨hqnd, (nbr2_nodup z).filter _, fun a ha c hc e => ?_⟩
          exact (mem_fresh.1 hc).2 (e ▸ hsub a (List.mem_cons_of_mem _ ha))
        · rcases List.mem_append.1 hx with h | h
          · exact List.mem_append_left _ (hsub x (List.mem_cons_of_mem _ h))
          · exact List.mem_append_right _ h
        · obtain ⟨h1, h2⟩ := old m hm x hx
          refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
          rcases List.mem_append.1 h with h | h
          · exact h2 h
          · exact (mem_fresh.1 h).2 h1

lemma once : PercOnceStmt := by
  intro b n m x hn hm
  have key (n m : ℕ) (hnm : n < m) (hn : exam b n = some x) (hm : exam b m = some x) : False :=
    ((invariant b m).2.2 n hnm x hn).2 (List.mem_of_mem_head? hm)
  rcases lt_trichotomy n m with h | h | h
  · exact (key n m h hn hm).elim
  · exact h
  · exact (key m n h hm hn).elim

/-! ## The circuit -/

lemma seen_mono {m n : ℕ} (h : m ≤ n) {x : ℤ × ℤ} (hx : x ∈ (clRun b m).seen) :
    x ∈ (clRun b n).seen := by
  induction n, h using Nat.le_induction with
  | base => exact hx
  | succ n _ ih =>
    rw [clRun_succ]
    cases hq : (clRun b n).queue with
    | nil => rwa [step_nil hq]
    | cons z q =>
      cases b n
      · rwa [step_false hq]
      · rw [step_true hq]
        exact List.mem_append_left _ ih

lemma queue_nil_mono {m n : ℕ} (h : m ≤ n) (hm : (clRun b m).queue = []) :
    (clRun b n).queue = [] := by
  induction n, h using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => rw [clRun_succ, step_nil ih, ih]

lemma queue_length (n : ℕ) : (clRun b n).queue = [] ∨
    (clRun b n).queue.length + n ≤ 1 + 4 * (clRun b n).openCount := by
  induction n with
  | zero => right; simp [clRun]
  | succ n ih =>
    rw [clRun_succ]
    cases hq : (clRun b n).queue with
    | nil => left; rw [step_nil hq, hq]
    | cons z q =>
      rw [hq] at ih
      have h := ih.resolve_left (List.cons_ne_nil _ _)
      rw [List.length_cons] at h
      right
      cases b n
      · rw [step_false hq]
        change q.length + (n + 1) ≤ 1 + 4 * (clRun b n).openCount
        omega
      · rw [step_true hq]
        have h4 : (fresh (clRun b n) z).length ≤ 4 := (List.length_filter_le _ _).trans_eq rfl
        change (q ++ fresh (clRun b n) z).length + (n + 1) ≤ 1 + 4 * ((clRun b n).openCount + 1)
        rw [List.length_append]
        omega

lemma seen_examined (n : ℕ) : ∀ x ∈ (clRun b n).seen,
    x ∈ (clRun b n).queue ∨ ∃ m < n, exam b m = some x := by
  induction n with
  | zero => simp [clRun]
  | succ n ih =>
    intro x hx
    have lift : (∃ m < n, exam b m = some x) → ∃ m < n + 1, exam b m = some x :=
      fun ⟨m, hm, e⟩ => ⟨m, hm.trans (Nat.lt_succ_self n), e⟩
    rw [clRun_succ] at hx ⊢
    cases hq : (clRun b n).queue with
    | nil =>
      rw [step_nil hq] at hx ⊢
      exact (ih x hx).imp_right lift
    | cons z q =>
      have hhead : exam b n = some z := by simp [exam, hq]
      have old (hx : x ∈ (clRun b n).seen) : x ∈ q ∨ ∃ m < n + 1, exam b m = some x := by
        rcases ih x hx with h | h
        · rw [hq] at h
          rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ⟨n, Nat.lt_succ_self n, hhead⟩
          · exact Or.inl h
        · exact Or.inr (lift h)
      cases hb : b n
      · rw [hb, step_false hq] at hx
        rw [step_false hq]
        exact old hx
      · rw [hb, step_true hq] at hx
        rw [step_true hq]
        rcases List.mem_append.1 hx with h | h
        · exact (old h).imp_left (List.mem_append_left _)
        · exact Or.inl (List.mem_append_right _ h)

lemma nbr_seen {n : ℕ} {x y : ℤ × ℤ} (hx : exam b n = some x) (hb : b n = true)
    (hy : y ∈ nbr2 x) : y ∈ (clRun b (n + 1)).seen := by
  rw [clRun_succ, hb]
  cases hq : (clRun b n).queue with
  | nil => simp [exam, hq] at hx
  | cons z q =>
    have : z = x := by simpa [exam, hq] using hx
    subst this
    rw [step_true hq]
    by_cases h : y ∈ (clRun b n).seen
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (mem_fresh.2 ⟨hy, h⟩)

lemma planeSite_injective : Function.Injective planeSite := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma adj_nbr2 {u v : LatticeProb.Site 2} (h : (lattice 2).Adj u v) :
    planeSite v ∈ nbr2 (planeSite u) := by
  obtain ⟨i, h | h⟩ := h
  · fin_cases i <;> simp [h, planeSite, LatticeProb.unit, nbr2]
  · fin_cases i <;> simp [h, planeSite, LatticeProb.unit, nbr2]

lemma circuit : PercCircuitStmt := by
  classical
  intro once b hb0 hbdd
  obtain ⟨N, hN⟩ := not_forall.1 hbdd
  rw [not_exists] at hN
  have hempty : (clRun b (4 * N + 2)).queue = [] := by
    refine (queue_length b _).resolve_right fun h => ?_
    have := hN (4 * N + 2)
    omega
  set n0 := 4 * N + 2 with hn0
  set ω : LatticeProb.Site 2 → Bool := fun x => decide (¬ ExClosed b (planeSite x)) with hω
  have h00 : exam b 0 = some (planeSite 0) := rfl
  have h0 : ω 0 = true := by
    rw [hω]
    refine decide_eq_true fun ⟨n, hn, hbn⟩ => ?_
    rw [once b n 0 _ hn h00, hb0] at hbn
    exact Bool.noConfusion hbn
  -- every site of the component is examined and open
  have hcomp : ∀ y ∈ componentIn {z | ω z = true} 0,
      ∃ m, exam b m = some (planeSite y) ∧ b m = true := by
    rintro y ⟨hx, hy, hr⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have key : ∀ v : {z | ω z = true},
        Relation.ReflTransGen ((SimpleGraph.induce {z | ω z = true} (lattice 2)).Adj) ⟨0, hx⟩ v →
          ∃ m, exam b m = some (planeSite v.1) ∧ b m = true := by
      intro v hv
      induction hv with
      | refl => exact ⟨0, h00, hb0⟩
      | @tail u v _ huv ih =>
        obtain ⟨m, hm, hbm⟩ := ih
        have hmn : m < n0 := by
          by_contra h
          have := queue_nil_mono b (not_lt.1 h) hempty
          simp [exam, this] at hm
        have hseen : planeSite v.1 ∈ (clRun b n0).seen :=
          seen_mono b hmn (nbr_seen b hm hbm (adj_nbr2 huv))
        rcases seen_examined b n0 _ hseen with h | ⟨m', _, hm'⟩
        · rw [hempty] at h
          exact absurd h List.not_mem_nil
        refine ⟨m', hm', ?_⟩
        by_contra hf
        exact (of_decide_eq_true v.2) ⟨m', hm', Bool.eq_false_iff.2 hf⟩
    exact key ⟨y, hy⟩ hr
  have hfin : (componentIn {z | ω z = true} 0).Finite := by
    refine Set.Finite.subset (((clRun b n0).seen.finite_toSet).preimage
      planeSite_injective.injOn) fun y hy => ?_
    obtain ⟨m, hm, _⟩ := hcomp y hy
    have hmn : m < n0 := by
      by_contra h
      have := queue_nil_mono b (not_lt.1 h) hempty
      simp [exam, this] at hm
    exact seen_mono b hmn.le ((invariant b m).2.1 _ (List.mem_of_mem_head? hm))
  obtain ⟨j, z, hz, F, hzF, hF, hconn, hclosed⟩ := originBad_of_finite h0 hfin
  refine ⟨j, z, hz, F, hzF, hF, hconn, fun x hx => ?_⟩
  exact not_not.1 (of_decide_eq_false (hclosed x hx))

/-! ## A fixed set of sites -/

/-- The answers before time `n` are those of `p`. -/
def cyl (n : ℕ) (p : ℕ → Bool) : Set (ℕ → Bool) := {b | ∀ i : Fin n, b i = p i}

/-- Every site of `F` is examined and found closed in the times `n, ..., n + k - 1`. -/
def found (n k : ℕ) (F : Finset (ℤ × ℤ)) : Set (ℕ → Bool) :=
  {b | ∀ x ∈ F, ∃ m, n ≤ m ∧ m < n + k ∧ exam b m = some x ∧ b m = false}

lemma exam_congr {b p : ℕ → Bool} {n : ℕ} (h : ∀ i < n, b i = p i) : exam b n = exam p n := by
  unfold exam clRun
  rw [List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]

lemma mem_cyl_succ (n : ℕ) (p : ℕ → Bool) (o : Bool) (b : ℕ → Bool) :
    b ∈ cyl (n + 1) (Function.update p n o) ↔ b ∈ cyl n p ∧ b n = o := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have h' := h i.castSucc
      rwa [Fin.val_castSucc, Function.update_of_ne i.2.ne] at h'
    · have h' := h (Fin.last n)
      rwa [Fin.val_last, Function.update_self] at h'
  · rintro ⟨h, ho⟩ i
    rcases eq_or_ne (i : ℕ) n with e | e
    · rw [e, Function.update_self, ho]
    · rw [Function.update_of_ne e]
      exact h ⟨i, lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) e⟩

variable (η : ℝ) (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]

lemma found_le (hη : 0 ≤ η)
    (hμ : ∀ (n : ℕ) (past : Fin n → Bool),
      (1 - η) * μ.real {b | ∀ i : Fin n, b i = past i}
        ≤ μ.real {b | (∀ i : Fin n, b i = past i) ∧ b n = true})
    (k : ℕ) : ∀ (n : ℕ) (p : ℕ → Bool) (F : Finset (ℤ × ℤ)),
      (∀ x ∈ F, ∀ m < n, exam p m ≠ some x) →
        μ.real (cyl n p ∩ found n k F) ≤ η ^ F.card * μ.real (cyl n p) := by
  induction k with
  | zero =>
    intro n p F _
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty, pow_zero, one_mul]
      exact measureReal_mono Set.inter_subset_left
    · have : cyl n p ∩ found n 0 F = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun b hb => ?_
        obtain ⟨m, h1, h2, _⟩ := hb.2 x hx
        omega
      rw [this, measureReal_empty]
      exact mul_nonneg (pow_nonneg hη _) measureReal_nonneg
  | succ k ih =>
    intro n p F hF
    set C := cyl n p with hC
    set Cs : Bool → Set (ℕ → Bool) := fun o => cyl (n + 1) (Function.update p n o) with hCs
    have hmemC (o : Bool) (b : ℕ → Bool) : b ∈ Cs o ↔ b ∈ C ∧ b n = o := mem_cyl_succ n p o b
    have hexam (o : Bool) (m : ℕ) (hm : m ≤ n) : exam (Function.update p n o) m = exam p m :=
      exam_congr fun i hi => Function.update_of_ne (hi.trans_le hm).ne _ _
    have hnow (b : ℕ → Bool) (hb : b ∈ C) : exam b n = exam p n :=
      exam_congr fun i hi => hb ⟨i, hi⟩
    have hmeas : MeasurableSet {b : ℕ → Bool | b n = true} :=
      measurableSet_eq_fun (measurable_pi_apply n) measurable_const
    have ht : C ∩ {b | b n = true} = Cs true := by
      ext b
      rw [hmemC]
      rfl
    have hf : C \ {b | b n = true} = Cs false := by
      ext b
      rw [hmemC]
      simp
    have hsplit : μ.real (Cs true) + μ.real (Cs false) = μ.real C := by
      rw [← ht, ← hf]
      exact measureReal_inter_add_sdiff hmeas
    have hclosed : μ.real (Cs false) ≤ η * μ.real C := by
      have h : (1 - η) * μ.real C ≤ μ.real (C ∩ {b | b n = true}) := hμ n fun i => p i
      rw [ht] at h
      linarith
    have hcover : C ∩ found n (k + 1) F
        ⊆ Cs true ∩ found n (k + 1) F ∪ Cs false ∩ found n (k + 1) F := by
      intro b hb
      cases h : b n
      · exact Or.inr ⟨(hmemC _ _).2 ⟨hb.1, h⟩, hb.2⟩
      · exact Or.inl ⟨(hmemC _ _).2 ⟨hb.1, h⟩, hb.2⟩
    refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans ?_)
    -- the sites which remain after time `n`
    have later (o : Bool) (G : Finset (ℤ × ℤ)) (hGF : G ⊆ F)
        (hG : ∀ x ∈ G, exam p n ≠ some x) :
        μ.real (Cs o ∩ found n (k + 1) F) ≤ η ^ G.card * μ.real (Cs o) := by
      refine (measureReal_mono ?_).trans
        (ih (n + 1) (Function.update p n o) G fun x hx m hm => ?_)
      · intro b hb
        refine ⟨hb.1, fun x hx => ?_⟩
        obtain ⟨m, h1, h2, h3, h4⟩ := hb.2 x (hGF hx)
        have hmn : m ≠ n := by
          rintro rfl
          rw [hnow b ((hmemC _ _).1 hb.1).1] at h3
          exact hG x hx h3
        exact ⟨m, by omega, by omega, h3, h4⟩
      · rw [hexam o m (Nat.lt_succ_iff.1 hm)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
        · exact hF x (hGF hx) m h
        · exact hG x hx
    by_cases hx0 : ∃ x0 ∈ F, exam p n = some x0
    swap
    · have hG : ∀ x ∈ F, exam p n ≠ some x := fun x hx h => hx0 ⟨x, hx, h⟩
      refine (add_le_add (later true F subset_rfl hG) (later false F subset_rfl hG)).trans_eq ?_
      rw [← mul_add, hsplit]
    obtain ⟨x0, hx0F, hx0⟩ := hx0
    have htrue : Cs true ∩ found n (k + 1) F = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun b hb => ?_
      have hbC := (hmemC _ _).1 hb.1
      obtain ⟨m, _, _, h3, h4⟩ := hb.2 x0 hx0F
      rw [once b m n x0 h3 ((hnow b hbC.1).trans hx0), hbC.2] at h4
      exact Bool.noConfusion h4
    have hfalse := later false (F.erase x0) (Finset.erase_subset _ _) fun x hx h => by
      rw [hx0, Option.some.injEq] at h
      exact (Finset.mem_erase.1 hx).1 h.symm
    rw [htrue, measureReal_empty, zero_add]
    refine hfalse.trans ((mul_le_mul_of_nonneg_left hclosed (pow_nonneg hη _)).trans_eq ?_)
    rw [← mul_assoc, ← pow_succ, Finset.card_erase_add_one hx0F]

lemma animal : PercAnimalStmt := by
  intro _ η μ _ hη hμ F
  have hN (N : ℕ) : μ (found 0 N F) ≤ ENNReal.ofReal (η ^ F.card) := by
    have h := found_le η μ hη hμ N 0 (fun _ => false) F fun _ _ m hm => (Nat.not_lt_zero m hm).elim
    have hu : cyl 0 (fun _ => false) = Set.univ := Set.eq_univ_of_forall fun b i => i.elim0
    rw [hu, Set.univ_inter, probReal_univ, mul_one] at h
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h
  have hmono : Monotone fun N => found 0 N F := by
    intro N M h b hb x hx
    obtain ⟨m, h1, h2, h3⟩ := hb x hx
    exact ⟨m, h1, by omega, h3⟩
  have hU : {b | ∀ x ∈ F, ExClosed b x} ⊆ ⋃ N, found 0 N F := by
    intro b hb
    choose! m hm using hb
    refine Set.mem_iUnion.2 ⟨F.sup m + 1, fun x hx => ⟨m x, Nat.zero_le _, ?_, hm x hx⟩⟩
    rw [Nat.zero_add]
    exact Nat.lt_succ_of_le (Finset.le_sup hx)
  refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg hη _) ((measure_mono hU).trans ?_)
  rw [hmono.measure_iUnion]
  exact iSup_le hN

end Perc

theorem PercOnceStmt_holds : PercOnceStmt := Perc.once
theorem PercCircuitStmt_holds : PercCircuitStmt := Perc.circuit
theorem PercAnimalStmt_holds : PercAnimalStmt := Perc.animal

end ArwHighDim.Seeded
