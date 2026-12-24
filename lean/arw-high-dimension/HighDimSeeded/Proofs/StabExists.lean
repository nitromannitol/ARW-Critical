/-
On a finite vertex set and with killing the weak stabilization ends: `StabExistsStmt`. A toppling
which uses a jump that is not retained destroys one particle, the particles are finitely many, and
almost surely every vertex has infinitely many such instructions.
-/
import HighDimSeeded.Shared
import HighDimSeeded.Proofs.Shared.RunK
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded

section
variable {V : Type} [DecidableEq V] {d : ℕ}

open scoped Classical in
/-- Along a legal list, the particles destroyed at any one vertex are bounded by the particles at
the start. -/
private lemma total_run [Fintype V] (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ)
    (κ : KEnvV V d) (z : V) (l : List V) (h : LegalW nxt D H α κ l) :
    (∑ y, RunK.cnt ((runListK nxt α κ l).1 y))
        + ((Finset.range (l.count z)).filter fun i => κ.1.2 z i ≠ none ∧ κ.2 z i = false).card
      ≤ ∑ y, RunK.cnt (initK α κ.1.1 y) := by
  induction l using List.reverseRecOn with
  | nil => simp [runListK]
  | append_singleton l y ih =>
    obtain ⟨hl, -, hk⟩ := RunK.legalW_snoc.1 h
    have ha : 0 < actives ((runListK nxt α κ l).1 y) := lt_of_le_of_lt (Nat.zero_le _) hk
    have ih' := ih hl
    have hs := (RunK.sum_useK (nxt := nxt) Finset.univ (Finset.mem_univ y)
      (fun _ => Finset.mem_univ _) (κ.1.2 y ((runListK nxt α κ l).2 y))
      (κ.2 y ((runListK nxt α κ l).2 y)) (runListK nxt α κ l).1 ha).le
    rw [RunK.run_count] at hs
    have hrun : (runListK nxt α κ (l ++ [y])).1
        = useK nxt y (κ.1.2 y (l.count y)) (κ.2 y (l.count y)) (runListK nxt α κ l).1 := by
      rw [RunK.run_snoc]
      simp only [toppleK, RunK.run_count]
    rw [hrun, List.count_append, List.count_singleton]
    by_cases hzy : y = z
    · subst hzy
      simp only [beq_self_eq_true, ite_true]
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs at hs ⊢ with hk
      · rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · omega
    · rw [ite_eq_right (by simpa using hzy), add_zero]
      omega

/-- If every vertex has infinitely many jumps which are not retained, a stabilizing list
exists. -/
private lemma exists_stable [Fintype V] (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ)
    (κ : KEnvV V d) (hκ : ∀ z : V, {i : ℕ | κ.1.2 z i ≠ none ∧ κ.2 z i = false}.Infinite) :
    ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l := by
  classical
  by_contra hno
  have next : ∀ l, LegalW nxt D H α κ l → ∃ y, LegalW nxt D H α κ (l ++ [y]) := by
    intro l hl
    have hs : ¬ StableW nxt D H α κ l := fun hs => hno ⟨l, hl, hs⟩
    simp only [StableW, not_forall, not_le] at hs
    obtain ⟨y, hy, ha⟩ := hs
    exact ⟨y, RunK.legalW_snoc.2 ⟨hl, hy, ha⟩⟩
  have long : ∀ n : ℕ, ∃ l, LegalW nxt D H α κ l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], fun k hk => absurd hk (by simp), rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, hn⟩ := ih
      obtain ⟨y, hy⟩ := next l hl
      exact ⟨l ++ [y], hy, by simp [hn]⟩
  set P := ∑ y, RunK.cnt (initK α κ.1.1 y) with hP
  have many : ∀ z : V, ∃ N : ℕ,
      P < ((Finset.range N).filter fun i => κ.1.2 z i ≠ none ∧ κ.2 z i = false).card := by
    intro z
    obtain ⟨t, ht, hcard⟩ := (hκ z).exists_subset_card_eq (P + 1)
    refine ⟨t.sup id + 1, ?_⟩
    have hsub : t ⊆ (Finset.range (t.sup id + 1)).filter
        fun i => κ.1.2 z i ≠ none ∧ κ.2 z i = false := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), ht hi⟩
    have := Finset.card_le_card hsub
    omega
  choose N hN using many
  obtain ⟨l, hl, hlen⟩ := long (∑ z, N z + 1)
  have : ∃ z, N z ≤ l.count z := by
    by_contra hc
    push Not at hc
    have h1 : ∑ z, Multiset.count z (l : Multiset V) = Multiset.card (l : Multiset V) :=
      Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a
    simp only [Multiset.coe_count, Multiset.coe_card] at h1
    have h2 : ∑ z, l.count z ≤ ∑ z, N z := Finset.sum_le_sum fun z _ => (hc z).le
    omega
  obtain ⟨z, hz⟩ := this
  have h1 := total_run nxt D H α κ z l hl
  have h2 : ((Finset.range (N z)).filter fun i => κ.1.2 z i ≠ none ∧ κ.2 z i = false).card
      ≤ ((Finset.range (l.count z)).filter fun i => κ.1.2 z i ≠ none ∧ κ.2 z i = false).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hz))
  have h3 := hN z
  omega

end

/-! ### The probability -/

/-- A field of independent variables leaves a set of probability below one at some index of every
infinite set. -/
private lemma ae_exists_notMem {V β : Type} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (E : Set β) (hE : MeasurableSet E) (hlt : ν E < 1) (z : V)
    (J : Set ℕ) (hJ : J.Infinite) :
    ∀ᵐ f ∂(Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => ν),
      ∃ i ∈ J, f z i ∉ E := by
  rw [ae_iff]
  have hle : ∀ k : ℕ, (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => ν)
      {f | ¬ ∃ i ∈ J, f z i ∉ E} ≤ ν E ^ k := by
    intro k
    obtain ⟨t, ht, hcard⟩ := hJ.exists_subset_card_eq k
    calc (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => ν)
          {f | ¬ ∃ i ∈ J, f z i ∉ E}
        ≤ (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => ν)
            ((fun f => f z) ⁻¹' Set.pi (t : Set ℕ) fun _ => E) := by
          refine measure_mono fun f hf i hi => ?_
          simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hf
          exact hf i (ht hi)
      _ = (Measure.infinitePi fun _ : ℕ => ν) (Set.pi (t : Set ℕ) fun _ => E) :=
          (measurePreserving_eval_infinitePi
              (fun _ : V => Measure.infinitePi fun _ : ℕ => ν) z).measure_preimage
            (MeasurableSet.pi t.countable_toSet fun _ _ => hE).nullMeasurableSet
      _ = ν E ^ k := by
          rw [Measure.infinitePi_pi _ fun _ _ => hE, Finset.prod_const, hcard]
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle) bot_le

theorem StabExistsStmt_holds : StabExistsStmt := by
  intro V _ _ d nxt lam r p hd hlam hr hp D H α
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr
  have hs : instrLaw d lam {none} < 1 := RunK.instrLaw_sleep_lt_one d hlam
  have hq : coin01 p {true} < 1 := by
    have h1 : coin01 p {true} = ENNReal.ofReal p := by
      rw [coin01, min_eq_left hp.2.le, max_eq_right hp.1]
      simp [coin]
    rw [h1, ENNReal.ofReal_lt_one]
    exact hp.2
  have key : ∀ᵐ κ ∂lawKV V d lam r p,
      ∀ (z : V) (N : ℕ), ∃ i, N < i ∧ κ.1.2 z i ≠ none ∧ κ.2 z i = false := by
    have hm : MeasurableSet {κ : KEnvV V d |
        ∀ (z : V) (N : ℕ), ∃ i, N < i ∧ κ.1.2 z i ≠ none ∧ κ.2 z i = false} := by
      simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
      refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun N =>
        MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
      · exact (show Measurable fun κ : KEnvV V d => κ.1.2 z i by fun_prop)
          (MeasurableSet.of_discrete (s := {a : Instr d | a ≠ none}))
      · exact (show Measurable fun κ : KEnvV V d => κ.2 z i by fun_prop)
          (measurableSet_singleton false)
    unfold lawKV
    rw [Measure.ae_prod_iff_ae_ae hm]
    have hjump : ∀ᵐ b ∂(Measure.infinitePi fun _ : V =>
        Measure.infinitePi fun _ : ℕ => instrLaw d lam),
        ∀ (z : V) (N : ℕ), ∃ i ∈ Set.Ioi N, b z i ∉ ({none} : Set (Instr d)) :=
      ae_all_iff.2 fun z => ae_all_iff.2 fun N =>
        ae_exists_notMem _ _ (MeasurableSet.of_discrete) hs z _ (Set.Ioi_infinite N)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hjump] with ab hab
    refine ae_all_iff.2 fun z => ae_all_iff.2 fun N => ?_
    have hJ : {i : ℕ | N < i ∧ ab.2 z i ≠ none}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun a => ?_
      obtain ⟨i, hi, hne⟩ := hab z (max N a)
      exact ⟨i, ⟨(le_max_left _ _).trans_lt hi, hne⟩, (le_max_right _ _).trans_lt hi⟩
    filter_upwards [ae_exists_notMem (coin01 p) {true} (measurableSet_singleton _) hq z _ hJ]
      with c hc
    obtain ⟨i, hi, hne⟩ := hc
    exact ⟨i, hi.1, hi.2, by simpa using hne⟩
  filter_upwards [key] with κ hκ
  refine exists_stable nxt D H α κ fun z => Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨i, hi, h1, h2⟩ := hκ z a
  exact ⟨i, ⟨h1, h2⟩, hi⟩

end ArwHighDim.Seeded
