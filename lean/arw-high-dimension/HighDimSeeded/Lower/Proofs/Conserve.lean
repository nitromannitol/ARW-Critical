/-
Conservation of particles for the weak stabilization of the torus with nothing held: the occupied
sites at the end and the killed jumps are the sleepers and the particles at the start. The mean
number of killed jumps is `1 - p` times the mean number of jumps, since the retention of an
instruction is independent of the event that the instruction is used.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.Shared.Counts
import HighDimSeeded.Proofs.StabExists

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open Counts

/-! ### The event that an instruction is used -/

section Used
variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ}

/-- Some legal list with `i` topplings at `x` leaves `x` active. -/
private def Used (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (x : V) (i : ℕ) : Set (KEnvV V d) :=
  {κ | ∃ l : List V, LegalW nxt Set.univ ∅ α κ l ∧ l.count x = i ∧
    0 < actives ((runListK nxt α κ l).1 x)}

private lemma used_congr {κ κ' : KEnvV V d} (ha : κ.1.1 = κ'.1.1) {l : List V}
    (h : ∀ y j, j < l.count y → κ.1.2 y j = κ'.1.2 y j ∧ κ.2 y j = κ'.2 y j) (x : V)
    (hu : LegalW nxt Set.univ ∅ α κ l ∧ 0 < actives ((runListK nxt α κ l).1 x)) :
    LegalW nxt Set.univ ∅ α κ' l ∧ 0 < actives ((runListK nxt α κ' l).1 x) := by
  refine ⟨fun k hk => ?_, by rw [← run_congr ha l h]; exact hu.2⟩
  rw [← run_congr ha (l.take k) fun y j hj =>
    h y j (hj.trans_le ((List.take_sublist k l).count_le y))]
  exact hu.1 k hk

/-- A legal list reads finitely many instructions, so the event is measurable. -/
private lemma meas_used [Fintype V] (x : V) (i : ℕ) :
    MeasurableSet (Used (d := d) nxt α x i) := by
  have one : ∀ l : List V, MeasurableSet {κ : KEnvV V d |
      LegalW nxt Set.univ ∅ α κ l ∧ 0 < actives ((runListK nxt α κ l).1 x)} := by
    intro l
    let f : KEnvV V d → (V → Bool) × (V → Fin l.length → Instr d) × (V → Fin l.length → Bool) :=
      fun κ => (κ.1.1, fun y j => κ.1.2 y j, fun y j => κ.2 y j)
    have hf : Measurable f := by fun_prop
    have e : {κ : KEnvV V d | LegalW nxt Set.univ ∅ α κ l
          ∧ 0 < actives ((runListK nxt α κ l).1 x)}
        = f ⁻¹' (f '' {κ | LegalW nxt Set.univ ∅ α κ l
          ∧ 0 < actives ((runListK nxt α κ l).1 x)}) := by
      refine (Set.subset_preimage_image _ _).antisymm ?_
      rintro κ ⟨κ', h', e⟩
      simp only [f, Prod.mk.injEq] at e
      refine used_congr e.1 (fun y j hj => ?_) x h'
      have hjl : j < l.length := by
        have h1 := List.count_le_length (a := y) (l := l)
        have h2 : κ'.1.1 = κ.1.1 := e.1
        omega
      exact ⟨congrFun (congrFun e.2.1 y) ⟨j, hjl⟩, congrFun (congrFun e.2.2 y) ⟨j, hjl⟩⟩
    rw [e]
    exact hf (Set.to_countable _).measurableSet
  have e : Used (d := d) nxt α x i = ⋃ (l : List V) (_ : l.count x = i),
      {κ | LegalW nxt Set.univ ∅ α κ l ∧ 0 < actives ((runListK nxt α κ l).1 x)} := by
    ext κ
    simp only [Used, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact exists_congr fun l => and_left_comm
  rw [e]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => one l

/-- The event does not depend on the retention of the instruction in question. -/
private lemma used_retention {x : V} {i : ℕ} {κ κ' : KEnvV V d} (ha : κ.1.1 = κ'.1.1)
    (hi : κ.1.2 = κ'.1.2) (hk : ∀ y j, (y, j) ≠ (x, i) → κ.2 y j = κ'.2 y j)
    (h : κ ∈ Used nxt α x i) : κ' ∈ Used nxt α x i := by
  obtain ⟨l, hl, hc, hact⟩ := h
  have hr : ∀ y j, j < l.count y → κ.1.2 y j = κ'.1.2 y j ∧ κ.2 y j = κ'.2 y j := by
    intro y j hj
    refine ⟨by rw [hi], hk y j fun h => ?_⟩
    have h1 : y = x := congrArg Prod.fst h
    have h2 : j = i := congrArg Prod.snd h
    subst h1 h2
    omega
  have := used_congr ha hr x ⟨hl, hact⟩
  exact ⟨l, this.1, hc, this.2⟩

/-- With a stabilizing list, the instructions used by some legal list are those which it uses. -/
private lemma used_iff {κ : KEnvV V d} {L : List V} (hL : LegalW nxt Set.univ ∅ α κ L)
    (hmax : ∀ l, LegalW nxt Set.univ ∅ α κ l → ∀ x, l.count x ≤ L.count x) (x : V) (i : ℕ) :
    κ ∈ Used nxt α x i ↔ i < L.count x := by
  constructor
  · rintro ⟨l, hl, hc, hact⟩
    have h1 : LegalW nxt Set.univ ∅ α κ (l ++ [x]) := by
      intro k hk
      rcases lt_or_ge k l.length with hk' | hk'
      · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
        exact hl k hk'
      · have : k = l.length := by rw [List.length_append, List.length_singleton] at hk; omega
        subst this
        rw [List.getElem_append_right le_rfl, List.take_left' rfl]
        simpa [keepsW] using hact
    have := hmax _ h1 x
    rw [List.count_append, List.count_singleton_self] at this
    omega
  · intro h
    have key : ∀ M : List V, i < M.count x →
        ∃ l t : List V, M = l ++ x :: t ∧ l.count x = i := by
      intro M
      induction M using List.reverseRecOn with
      | nil => simp
      | append_singleton M y ih =>
        intro h
        rcases lt_or_ge i (M.count x) with h1 | h1
        · obtain ⟨l, t, hM, hc⟩ := ih h1
          exact ⟨l, t ++ [y], by rw [hM, List.append_assoc, List.cons_append], hc⟩
        · rw [List.count_append, List.count_singleton] at h
          split_ifs at h with hy
          · have : y = x := by simpa using hy
            subst this
            exact ⟨M, [], rfl, by omega⟩
          · omega
    obtain ⟨l, t, hLt, hc⟩ := key L h
    have h1 : LegalW nxt Set.univ ∅ α κ (l ++ [x]) := by
      intro k hk
      have hk' : k < L.length := by
        rw [hLt]; simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢; omega
      have e : L = (l ++ [x]) ++ t := by rw [hLt, List.append_assoc, List.singleton_append]
      have := hL k hk'
      simp only [e] at this
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    obtain ⟨hl, _, ha⟩ := legal_prefix h1
    exact ⟨l, hl, hc, by simpa [keepsW] using ha⟩

end Used

/-! ### Conservation -/

theorem ConserveStmt_holds : ConserveStmt := by
  classical
  intro d n lam r p hd hlam hr hp α
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := by
    have : coin01 r = coin r := by rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
    rw [← this]
    infer_instance
  set μ := lawT d n lam r p with hμ
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; unfold lawT lawKV; infer_instance
  -- the retention of one instruction
  have hret : ∀ (x : Torus d n) (i : ℕ) (S : Set (KEnvV (Torus d n) d)), MeasurableSet S →
      (∀ (κ : KEnvV (Torus d n) d) (b : Bool),
        (κ.1, Function.update κ.2 x (Function.update (κ.2 x) i b)) ∈ S ↔ κ ∈ S) →
      μ (S ∩ {κ | κ.2 x i = false}) = ENNReal.ofReal (1 - p) * μ S := by
    intro x i S hS hinv
    have hm : MeasurableSet (S ∩ {κ : KEnvV (Torus d n) d | κ.2 x i = false}) :=
      hS.inter ((show Measurable fun κ : KEnvV (Torus d n) d => κ.2 x i by fun_prop)
        (measurableSet_singleton false))
    have h1 : coin01 p {false} = ENNReal.ofReal (1 - p) := by
      rw [coin01, min_eq_left hp.2.le, max_eq_right hp.1]
      simp [coin]
    rw [hμ]
    unfold lawT lawKV
    rw [Measure.prod_apply hm, Measure.prod_apply hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ab => ?_
    have h := indep_entry (coin01 p) x i (Prod.mk ab ⁻¹' S) (hS.preimage measurable_prodMk_left)
      (fun g b => hinv (ab, g) b) {false} (measurableSet_singleton _)
    rw [h1] at h
    exact h
  have hsl : ∀ x : Torus d n, μ {κ | κ.1.1 x = true} = ENNReal.ofReal r := by
    intro x
    have h : MeasurePreserving (fun κ : KEnvV (Torus d n) d => κ.1.1 x) μ (coin r) := by
      rw [hμ]
      unfold lawT lawKV
      exact (measurePreserving_eval_infinitePi (fun _ : Torus d n => coin r) x).comp
        (measurePreserving_fst.comp measurePreserving_fst)
    have h1 : coin r {true} = ENNReal.ofReal r := by simp [coin]
    rw [← h1]
    exact h.measure_preimage (measurableSet_singleton true).nullMeasurableSet
  have hocc : ∀ x : Torus d n, MeasurableSet (occT α ∅ x : Set (KEnvV (Torus d n) d)) := by
    intro x
    have h := ((MeasWStmt_holds (Torus d n) d tstep Set.univ
      ↑(∅ : Finset (Torus d n)) α).2 x).2.1 (some 0)
    have e : (occT α ∅ x : Set (KEnvV (Torus d n) d))
        = {κ | (holdK tstep Set.univ ↑(∅ : Finset (Torus d n)) α κ).1 x = some 0}ᶜ := by
      ext κ
      simp [occT, occW, holdT]
    rw [e]
    exact h.compl
  set U : Torus d n → ℕ → Set (KEnvV (Torus d n) d) :=
    fun x i => Used tstep α x i ∩ {κ | κ.1.2 x i ≠ none} with hU
  have hUm : ∀ x i, MeasurableSet (U x i) := fun x i => (meas_used x i).inter
    ((show Measurable fun κ : KEnvV (Torus d n) d => κ.1.2 x i by fun_prop)
      (MeasurableSet.of_discrete (s := {a : Instr d | a ≠ none})))
  have hKm : ∀ x i, MeasurableSet (U x i ∩ {κ | κ.2 x i = false}) := fun x i => (hUm x i).inter
    ((show Measurable fun κ : KEnvV (Torus d n) d => κ.2 x i by fun_prop)
      (measurableSet_singleton false))
  have hkill : ∀ x i, μ (U x i ∩ {κ | κ.2 x i = false}) = ENNReal.ofReal (1 - p) * μ (U x i) := by
    intro x i
    refine hret x i _ (hUm x i) fun κ b => ?_
    set κ' : KEnvV (Torus d n) d :=
      (κ.1, Function.update κ.2 x (Function.update (κ.2 x) i b)) with hκ'
    have hsame : ∀ y j, (y, j) ≠ (x, i) → κ'.2 y j = κ.2 y j := by
      intro y j h
      by_cases hy : y = x
      · subst hy
        have hj : j ≠ i := fun hj => h (by rw [hj])
        simp [hκ', Function.update_of_ne hj]
      · simp [hκ', Function.update_of_ne hy]
    exact and_congr
      ⟨used_retention (κ := κ') (κ' := κ) rfl rfl hsame,
        used_retention (κ := κ) (κ' := κ') rfl rfl fun y j h => (hsame y j h).symm⟩ Iff.rfl
  have ind1 : ∀ s : Set (KEnvV (Torus d n) d), MeasurableSet s →
      Measurable (s.indicator fun _ => (1 : ℝ≥0∞)) ∧
        (∫⁻ κ, s.indicator (fun _ => (1 : ℝ≥0∞)) κ ∂μ) = μ s := fun s hs =>
    ⟨measurable_const.indicator hs, lintegral_indicator_one hs⟩
  have sum1 : ∀ s : Torus d n → Set (KEnvV (Torus d n) d), (∀ x, MeasurableSet (s x)) →
      Measurable (fun κ => ∑ x, (s x).indicator (fun _ => (1 : ℝ≥0∞)) κ) ∧
        (∫⁻ κ, ∑ x, (s x).indicator (fun _ => (1 : ℝ≥0∞)) κ ∂μ) = ∑ x, μ (s x) := by
    intro s hs
    refine ⟨Finset.measurable_fun_sum _ fun x _ => (ind1 _ (hs x)).1, ?_⟩
    rw [lintegral_finsetSum _ fun x _ => (ind1 _ (hs x)).1]
    exact Finset.sum_congr rfl fun x _ => (ind1 _ (hs x)).2
  have sum2 : ∀ s : Torus d n → ℕ → Set (KEnvV (Torus d n) d), (∀ x i, MeasurableSet (s x i)) →
      Measurable (fun κ => ∑ x, ∑' i, (s x i).indicator (fun _ => (1 : ℝ≥0∞)) κ) ∧
        (∫⁻ κ, ∑ x, ∑' i, (s x i).indicator (fun _ => (1 : ℝ≥0∞)) κ ∂μ)
          = ∑ x, ∑' i, μ (s x i) := by
    intro s hs
    have hm : ∀ x, Measurable fun κ => ∑' i, (s x i).indicator (fun _ => (1 : ℝ≥0∞)) κ :=
      fun x => Measurable.tsum fun i => (ind1 _ (hs x i)).1
    refine ⟨Finset.measurable_fun_sum _ fun x _ => hm x, ?_⟩
    rw [lintegral_finsetSum _ fun x _ => hm x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_tsum fun i => (ind1 _ (hs x i)).1.aemeasurable]
    exact tsum_congr fun i => (ind1 _ (hs x i)).2
  -- the balance in one environment
  have hae : ∀ᵐ κ ∂μ,
      (∑ x, (occT α ∅ x).indicator (fun _ => (1 : ℝ≥0∞)) κ)
          + (∑ x, ∑' i, (U x i ∩ {κ | κ.2 x i = false}).indicator (fun _ => (1 : ℝ≥0∞)) κ)
        = (∑ x, {κ : KEnvV (Torus d n) d | κ.1.1 x = true}.indicator (fun _ => (1 : ℝ≥0∞)) κ)
          + (sizeT α : ℝ≥0∞)
      ∧ jumpsW κ (holdT α ∅ κ).2 = ∑ x, ∑' i, (U x i).indicator (fun _ => (1 : ℝ≥0∞)) κ := by
    filter_upwards [StabExistsStmt_holds (Torus d n) d tstep lam r p hd hlam hr hp Set.univ ∅ α]
      with κ ⟨L, hLl, hLs⟩
    obtain ⟨hmax, hhold, -⟩ :=
      LeastWStmt_holds (Torus d n) d tstep Set.univ ∅ α κ L hLl hLs
    have hT : holdT α ∅ κ = runListK tstep α κ L := by
      rw [holdT, Finset.coe_empty, hhold]
    have huse := used_iff hLl hmax
    have count : ∀ (P : Torus d n → ℕ → Prop) [∀ x, DecidablePred (P x)]
        (s : Torus d n → ℕ → Set (KEnvV (Torus d n) d)),
        (∀ x i, κ ∈ s x i ↔ i < L.count x ∧ P x i) →
        (∑ x, ∑' i, (s x i).indicator (fun _ => (1 : ℝ≥0∞)) κ)
          = ((∑ x, ((Finset.range (L.count x)).filter (P x)).card : ℕ) : ℝ≥0∞) := by
      intro P _ s h
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [tsum_eq_sum (s := Finset.range (L.count x)) fun i hi => Set.indicator_of_notMem
        (fun hc => hi (Finset.mem_range.2 ((h x i).1 hc).1)) _, Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Set.indicator_apply, h x i, Finset.mem_range.1 hi, true_and]
    constructor
    swap
    · rw [count (fun x i => κ.1.2 x i ≠ none) U fun x i => and_congr_left' (huse x i), hT,
        jumpsW, tsum_fintype, Nat.cast_sum]
      simp only [run_count]
      try congr!
    have hbal := particles (nxt := tstep) (α := α) Finset.univ κ L hLl
      fun y _ => ⟨Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
    have hend : ∀ x, cnt ((runListK tstep α κ L).1 x)
        = if κ ∈ occT α ∅ x then 1 else 0 := by
      intro x
      have hst := hLs x (Set.mem_univ x)
      simp only [keepsW, Set.mem_empty_iff_false, ite_false] at hst
      simp only [occT, Set.mem_ofPred_eq, hT, occW]
      cases hc : (runListK tstep α κ L).1 x with
      | none => simp [cnt]
      | some k =>
        rw [hc] at hst
        simp only [actives, Option.getD_some] at hst
        obtain rfl : k = 0 := by omega
        simp [cnt]
    have hstart : ∀ x, cnt (initK α κ.1.1 x) = (if κ.1.1 x = true then 1 else 0) + α x := by
      intro x
      have h : ∀ (m : ℕ) (o : Option ℕ), cnt (arrive^[m] o) = cnt o + m := by
        intro m o
        induction m with
        | zero => simp
        | succ m ih => rw [Function.iterate_succ_apply', cnt_arrive, ih, add_assoc]
      rw [initK, h]
      cases κ.1.1 x <;> simp [cnt]
    have hsize : ∑ x, α x = sizeT α := (Finsupp.sum_fintype α (fun _ k => k) fun _ => rfl).symm
    simp only [hend, hstart, Finset.sum_add_distrib, hsize] at hbal
    rw [count (fun x i => κ.1.2 x i ≠ none ∧ κ.2 x i = false)
      (fun x i => U x i ∩ {κ | κ.2 x i = false}) fun x i =>
        (and_congr_left' (and_congr_left' (huse x i))).trans and_assoc]
    have h1 : ∀ (s : Torus d n → Set (KEnvV (Torus d n) d)),
        (∑ x, (s x).indicator (fun _ => (1 : ℝ≥0∞)) κ)
          = ((∑ x, if κ ∈ s x then 1 else 0 : ℕ) : ℝ≥0∞) := by
      intro s
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply]
    rw [h1, h1, ← Nat.cast_add, ← Nat.cast_add]
    refine congrArg _ ?_
    convert hbal using 0
    congr!
  -- the expectations
  set J := ∫⁻ κ, jumpsW κ (holdT α ∅ κ).2 ∂μ with hJ
  set A := ∑ x : Torus d n, μ (occT α ∅ x) with hAdef
  have hJsum : J = ∑ x, ∑' i, μ (U x i) := by
    rw [← (sum2 U hUm).2]
    exact lintegral_congr_ae (hae.mono fun κ h => h.2)
  have hmean : A + ENNReal.ofReal (1 - p) * J
      = (Fintype.card (Torus d n) : ℝ≥0∞) * ENNReal.ofReal r + sizeT α := by
    have h := lintegral_congr_ae (hae.mono fun κ h => h.1)
    have hSm : ∀ x : Torus d n, MeasurableSet {κ : KEnvV (Torus d n) d | κ.1.1 x = true} :=
      fun x => (show Measurable fun κ : KEnvV (Torus d n) d => κ.1.1 x by fun_prop)
        (measurableSet_singleton true)
    rw [lintegral_add_left (sum1 _ hocc).1, lintegral_add_left (sum1 _ hSm).1, (sum1 _ hocc).2,
      (sum2 _ hKm).2, (sum1 _ hSm).2, lintegral_const, measure_univ, mul_one] at h
    have hk : ∑ x, ∑' i, μ (U x i ∩ {κ | κ.2 x i = false}) = ENNReal.ofReal (1 - p) * J := by
      rw [hJsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => hkill x i
    rw [hk, Finset.sum_congr rfl fun x _ => hsl x, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    exact h
  have hAfin : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun x _ => measure_ne_top _ _
  have hrhs : (Fintype.card (Torus d n) : ℝ≥0∞) * ENNReal.ofReal r + sizeT α ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
      ENNReal.natCast_ne_top _⟩
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hJfin : J ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp1).ne', add_top] at hmean
    exact hrhs hmean.symm
  refine ⟨hJfin, ?_⟩
  have hU1 : Usum lam r p α
      = A.toReal - (Fintype.card (Torus d n) : ℝ) * r := by
    have h : ∀ v : Torus d n, Lf lam r p α ∅ ∅ {v} = μ.real (occT α ∅ v) - r := by
      intro v
      have e : ∀ κ : KEnvV (Torus d n) d, ind (occT α ∅ v) κ
          = (occT α ∅ v).indicator (1 : KEnvV (Torus d n) d → ℝ) κ := fun κ => rfl
      have hi : Integrable ((occT α ∅ v).indicator (1 : KEnvV (Torus d n) d → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator (hocc v)
      simp only [Lf, Finset.prod_empty, Finset.prod_singleton, one_mul, e, ← hμ]
      rw [integral_sub hi (integrable_const r),
        integral_indicator_one (hocc v), integral_const, probReal_univ, one_smul]
    rw [Usum, Finset.sum_congr rfl fun v _ => h v, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hAdef,
      ENNReal.toReal_sum fun x _ => measure_ne_top _ _]
    rfl
  have h := congrArg ENNReal.toReal hmean
  rw [ENNReal.toReal_add hAfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin),
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (ENNReal.natCast_ne_top _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hp1.le, ENNReal.toReal_ofReal hr.1] at h
  rw [hU1]
  linarith

end ArwHighDim.Seeded.Lower
