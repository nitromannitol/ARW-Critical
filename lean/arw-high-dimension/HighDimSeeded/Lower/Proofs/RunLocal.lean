/-
Almost surely every stack has jump instructions arbitrarily far, and then the release reads only
the instructions and coins below the counts which it reaches.
-/
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold Filter
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## The stacks have infinitely many jumps -/

private lemma ae_manyJumps (d n : ℕ) (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ∀ᵐ κ ∂lawT d n lam r p, ManyJumps (insOf κ) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  have hsing : MeasurableSet ({none} : Set (Instr d)) := trivial
  have hc : instrLaw d lam {none} < 1 := by
    have e : instrLaw d lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
      unfold instrLaw
      simp [Measure.dirac_apply' _ hsing]
    rw [e, ENNReal.ofReal_lt_one, div_lt_one (by positivity)]
    linarith
  have hmiss : ∀ N : ℕ, ν {w | ∀ k, N ≤ k → w k = none} = 0 := by
    intro N
    have hle : ∀ m : ℕ, ν {w | ∀ k, N ≤ k → w k = none} ≤ instrLaw d lam {none} ^ m := by
      intro m
      have hbox : ν (Set.pi ((Finset.range m).image (N + ·) : Set ℕ) fun _ => {none}) =
          instrLaw d lam {none} ^ m := by
        rw [hν, Measure.infinitePi_pi _ (fun _ _ => hsing), Finset.prod_const,
          Finset.card_image_of_injective _ (add_right_injective N), Finset.card_range]
      rw [← hbox]
      refine measure_mono fun w hw k hk => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
      exact hw _ (Nat.le_add_right N i)
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) hle)
      zero_le
  unfold ManyJumps insOf
  simp only [ae_all_iff]
  intro x N
  rw [ae_iff]
  set T : Set (ℕ → Instr d) := {w | ∀ k, N ≤ k → w k = none} with hT
  have hTm : MeasurableSet T := by
    have e : T = ⋂ k, ⋂ _ : N ≤ k, (fun w : ℕ → Instr d => w k) ⁻¹' {none} := by
      ext w; simp [hT]
    rw [e]
    exact .iInter fun k => .iInter fun _ => measurable_pi_apply k hsing
  have e : {κ : KEnvV (Torus d n) d | ¬ ∃ k, N ≤ k ∧ κ.1.2 x k ≠ none}
      = (Set.univ ×ˢ (Function.eval x ⁻¹' T)) ×ˢ Set.univ := by
    ext κ
    simp [hT]
  have h0 : (Measure.infinitePi fun _ : Torus d n => ν) (Function.eval x ⁻¹' T) = 0 := by
    rw [(measurePreserving_eval_infinitePi (fun _ : Torus d n => ν) x).measure_preimage
      hTm.nullMeasurableSet]
    exact hmiss N
  rw [e]
  unfold lawT lawKV
  rw [Measure.prod_prod, Measure.prod_prod, ← hν, h0, mul_zero, zero_mul]

/-! ## The release reads only below its counts -/

section Local

variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V)

private abbrev Rel (V : Type) := (Conf V × (V → ℕ)) × List V

private def Agree (m : V → ℕ) (κ κ' : KEnvV V d) : Prop :=
  ∀ x k, k < m x → κ'.1.2 x k = κ.1.2 x k ∧ κ'.2 x k = κ.2 x k

private lemma emit_count (κ : KEnvV V d) (y : V) (q : Rel V) :
    (emitW nxt κ y q).1.2 = Function.update q.1.2 y (q.1.2 y + 1) := by
  unfold emitW
  cases h : κ.1.2 y (q.1.2 y) <;> simp [h]

private lemma emit_le (κ : KEnvV V d) (y : V) (q : Rel V) : q.1.2 ≤ (emitW nxt κ y q).1.2 := by
  rw [emit_count]
  intro x
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [h]

private lemma iter_le (κ : KEnvV V d) (y : V) (q : Rel V) (k : ℕ) :
    q.1.2 ≤ ((emitW nxt κ y)^[k] q).1.2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (emit_le nxt κ y _)

private lemma iter_local {m : V → ℕ} {κ κ' : KEnvV V d} (h : Agree m κ κ') (y : V) (q : Rel V)
    (k : ℕ) (hk : ((emitW nxt κ y)^[k] q).1.2 ≤ m) :
    (emitW nxt κ' y)^[k] q = (emitW nxt κ y)^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk
    have h1 := ih ((emit_le nxt κ y _).trans hk)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
    set t := (emitW nxt κ y)^[k] q with ht
    have hlt : t.1.2 y < m y := by
      have := hk y
      rw [emit_count, Function.update_self] at this
      exact this
    obtain ⟨hi, hc⟩ := h y _ hlt
    unfold emitW
    simp only [hi, hc]

/-- With jumps arbitrarily far, the number of active particles at `y` goes down. -/
private lemma iter_drop (κ : KEnvV V d) (y : V) (t : ℕ) :
    ∀ q : Rel V, 0 < actives (q.1.1 y) → κ.1.2 y (q.1.2 y + t) ≠ none →
      ∃ k, actives (((emitW nxt κ y)^[k] q).1.1 y) < actives (q.1.1 y) := by
  have jump : ∀ q : Rel V, 0 < actives (q.1.1 y) → κ.1.2 y (q.1.2 y) ≠ none →
      actives ((emitW nxt κ y q).1.1 y) < actives (q.1.1 y) := by
    intro q ha hj
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hj
    have : (emitW nxt κ y q).1.1 = leave q.1.1 y := by
      unfold emitW
      simp [he]
    rw [this]
    simp only [leave, Function.update_self]
    change actives (q.1.1 y) - 1 < actives (q.1.1 y)
    omega
  induction t with
  | zero => exact fun q ha hj => ⟨1, jump q ha hj⟩
  | succ t ih =>
    intro q ha hj
    by_cases h0 : κ.1.2 y (q.1.2 y) = none
    · have hconf : (emitW nxt κ y q).1.1 = attempt q.1.1 y := by
        unfold emitW
        simp [h0]
      have hle : actives ((emitW nxt κ y q).1.1 y) ≤ actives (q.1.1 y) := by
        rw [hconf]
        simp only [attempt, Function.update_self]
        unfold sleepTry actives
        split <;> simp
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨1, hlt⟩
      have hcnt : (emitW nxt κ y q).1.2 y = q.1.2 y + 1 := by
        rw [emit_count, Function.update_self]
      obtain ⟨k, hk⟩ := ih (emitW nxt κ y q) (heq ▸ ha)
        (by rw [hcnt, add_assoc, add_comm 1]; exact hj)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← heq]
      exact hk
    · exact ⟨1, jump q ha h0⟩

private lemma iter_stops (κ : KEnvV V d) (y : V) (hj : ∀ N, ∃ k, N ≤ k ∧ κ.1.2 y k ≠ none)
    (b : ℕ) (q : Rel V) : ∃ k, actives (((emitW nxt κ y)^[k] q).1.1 y) ≤ b := by
  induction h : actives (q.1.1 y) using Nat.strong_induction_on generalizing q with
  | _ a ih =>
    by_cases hb : a ≤ b
    · exact ⟨0, h ▸ hb⟩
    obtain ⟨j, hj1, hj2⟩ := hj (q.1.2 y)
    obtain ⟨k₁, hk₁⟩ := iter_drop nxt κ y (j - q.1.2 y) q (by omega)
      (by rwa [Nat.add_sub_cancel' hj1])
    obtain ⟨k₂, hk₂⟩ := ih _ (h ▸ hk₁) _ rfl
    exact ⟨k₂ + k₁, by rwa [Function.iterate_add_apply]⟩

variable {m : V → ℕ} {κ κ' : KEnvV V d}

private lemma local_le (H : Set V) (y : V) (s : Conf V × (V → ℕ)) :
    s.2 ≤ (localW nxt κ H y s).1.2 := by
  by_cases h : ∃ k, actives (((emitW nxt κ y)^[k] (s, [])).1.1 y) ≤ keepsW H y
  · obtain ⟨K, _, _, e⟩ := localW_spec nxt κ H y s h
    rw [e]
    exact iter_le nxt κ y (s, []) K
  · rw [localW_none nxt κ H y s h]

private lemma local_local (hag : Agree m κ κ') (hj : ∀ y N, ∃ k, N ≤ k ∧ κ.1.2 y k ≠ none)
    (H : Set V) (y : V) (s : Conf V × (V → ℕ)) (hm : (localW nxt κ H y s).1.2 ≤ m) :
    localW nxt κ' H y s = localW nxt κ H y s := by
  obtain ⟨K, h1, h2, e⟩ := localW_spec nxt κ H y s
    (iter_stops nxt κ y (hj y) (keepsW H y) (s, []))
  rw [e] at hm ⊢
  have same : ∀ k ≤ K, (emitW nxt κ' y)^[k] (s, []) = (emitW nxt κ y)^[k] (s, []) := by
    intro k hk
    refine iter_local nxt hag y _ k (le_trans ?_ hm)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply]
    exact iter_le nxt κ y _ i
  rw [← same K le_rfl]
  refine localW_eq nxt κ' H y s K (by rw [same K le_rfl]; exact h1) fun k hk => ?_
  rw [same k hk.le]
  exact h2 k hk

private lemma fold_le (H : Set V) (l : List V) (q : Rel V) :
    q.1.2 ≤ (l.foldl (deliverW nxt κ H) q).1.2 := by
  induction l generalizing q with
  | nil => exact le_rfl
  | cons y l ih =>
    refine le_trans ?_ (ih _)
    exact local_le nxt H y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)

private lemma fold_local (hag : Agree m κ κ') (hj : ∀ y N, ∃ k, N ≤ k ∧ κ.1.2 y k ≠ none)
    (H : Set V) (l : List V) (q : Rel V) (hm : (l.foldl (deliverW nxt κ H) q).1.2 ≤ m) :
    l.foldl (deliverW nxt κ' H) q = l.foldl (deliverW nxt κ H) q := by
  induction l generalizing q with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons] at hm
    have h1 : deliverW nxt κ' H q y = deliverW nxt κ H q y := by
      have := local_local nxt hag hj H y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)
        ((fold_le nxt H l (deliverW nxt κ H q y)).trans hm)
      unfold deliverW
      rw [this]
    rw [List.foldl_cons, List.foldl_cons, h1]
    exact ih _ hm

private lemma level_local (hag : Agree m κ κ') (hj : ∀ y N, ∃ k, N ≤ k ∧ κ.1.2 y k ≠ none)
    (H : Set V) (z : V) (s : Conf V × (V → ℕ)) (b : ℕ)
    (hm : (levelW nxt κ H z s b).1.2 ≤ m) : levelW nxt κ' H z s b = levelW nxt κ H z s b := by
  induction b with
  | zero => exact local_local nxt hag hj H z s hm
  | succ b ih =>
    simp only [levelW] at hm ⊢
    rw [ih ((fold_le nxt H (levelW nxt κ H z s b).2 ((levelW nxt κ H z s b).1, [])).trans hm)]
    exact fold_local nxt hag hj H _ _ hm

/-- The release reads only below its counts, from any start. -/
lemma levelW_below (hag : ∀ x k, k < m x → κ'.1.2 x k = κ.1.2 x k ∧ κ'.2 x k = κ.2 x k)
    (hj : ∀ y N, ∃ k, N ≤ k ∧ κ.1.2 y k ≠ none) (H : Set V) (z : V) (s : Conf V × (V → ℕ))
    (b : ℕ) (hm : (levelW nxt κ H z s b).1.2 ≤ m) :
    levelW nxt κ' H z s b = levelW nxt κ H z s b :=
  level_local nxt hag hj H z s b hm

lemma levelW_counts_mono (κ : KEnvV V d) (H : Set V) (z : V) (s : Conf V × (V → ℕ)) :
    Monotone fun k => (levelW nxt κ H z s k).1.2 :=
  monotone_nat_of_le_succ fun k =>
    fold_le nxt H (levelW nxt κ H z s k).2 ((levelW nxt κ H z s k).1, [])

lemma le_levelW_counts (κ : KEnvV V d) (H : Set V) (z : V) (s : Conf V × (V → ℕ)) (k : ℕ) :
    s.2 ≤ (levelW nxt κ H z s k).1.2 :=
  (local_le nxt H z s).trans (levelW_counts_mono nxt κ H z s (Nat.zero_le k))

end Local

theorem RunLocalStmt_holds : RunLocalStmt := by
  intro d n
  refine ⟨fun lam r p hd hlam hr _ => ae_manyJumps d n lam r p hd hlam hr, ?_⟩
  intro i i' j st b hj hag
  exact level_local tstep (κ := envOf i) (κ' := envOf i') (m := (runI i j st b).1.2) hag hj ∅ j
    (st, fun _ => 0) b le_rfl

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.RunLocalStmt_holds
