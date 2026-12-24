/-
The continuation of a release ends almost surely: from a state without active particles, after
finitely many depths no delivery is pending.
-/
import HighDimSeeded.Lower.Cuts.Explo
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.EmitStops
import HighDimSeeded.Lower.Proofs.Shared.DeliveryHistory
import HighDimSeeded.Lower.Proofs.Shared.LevelList
import HighDimSeeded.Lower.Proofs.Shared.TruncErr
import HighDimSeeded.Proofs.Shared.Counts

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ} {κ : KEnvV (Torus d n) d}

private abbrev St (d n : ℕ) := (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)

/-! ## A delivery leaves no active particle and uses an instruction -/

private lemma emit_off {y x : Torus d n} (h : x ≠ y) (q : St d n) :
    (emitW tstep κ y q).1.1 x = q.1.1 x := by
  unfold emitW
  dsimp only
  cases κ.1.2 y (q.1.2 y) <;> exact Function.update_of_ne h _ _

private lemma iter_off {y x : Torus d n} (h : x ≠ y) (q : St d n) (m : ℕ) :
    ((emitW tstep κ y)^[m] q).1.1 x = q.1.1 x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', emit_off h, ih]

private lemma local_off {y x : Torus d n} (h : x ≠ y) (s : Conf (Torus d n) × (Torus d n → ℕ)) :
    (localW tstep κ ∅ y s).1.1 x = s.1 x := by
  unfold localW
  split_ifs
  · exact iter_off h _ _
  · rfl

private lemma local_full (hJ : ExploJumps κ) (y : Torus d n)
    (s : Conf (Torus d n) × (Torus d n → ℕ)) :
    actives ((localW tstep κ ∅ y s).1.1 y) = 0
      ∧ (0 < actives (s.1 y) → s.2 y < (localW tstep κ ∅ y s).1.2 y) := by
  have hk : keepsW (∅ : Set (Torus d n)) y = 0 := by simp [keepsW]
  have h : ∃ m, actives (((emitW tstep κ y)^[m] (s, [])).1.1 y)
      ≤ keepsW (∅ : Set (Torus d n)) y := by
    obtain ⟨m, hm⟩ := emit_stops κ hJ y (s, [])
    exact ⟨m, by rw [hm]; exact Nat.zero_le _⟩
  unfold localW
  rw [dite_eq_left h]
  have hf := (Nat.find_spec h).trans_eq hk
  refine ⟨Nat.le_zero.1 hf, fun hs => ?_⟩
  rw [(emit_iter κ y (s, []) _).1]
  have : Nat.find h ≠ 0 := by
    intro h0
    rw [h0] at hf
    exact absurd hf (not_le.2 hs)
  exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero this)

private lemma deliver_full (hJ : ExploJumps κ) (y : Torus d n) (q : St d n)
    (hq : ∀ x, actives (q.1.1 x) = 0) :
    (∀ x, actives ((deliverW tstep κ ∅ q y).1.1 x) = 0)
      ∧ ∑ x, q.1.2 x < ∑ x, (deliverW tstep κ ∅ q y).1.2 x := by
  have h := local_full hJ y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)
  have ha : 0 < actives (Function.update q.1.1 y (arrive (q.1.1 y)) y) := by
    rw [Function.update_self]
    cases q.1.1 y with
    | none => exact Nat.succ_pos 1
    | some a => exact Nat.succ_pos a
  constructor
  · intro x
    change actives ((localW tstep κ ∅ y _).1.1 x) = 0
    by_cases hx : x = y
    · subst hx
      exact h.1
    · rw [local_off hx]
      change actives (Function.update q.1.1 y (arrive (q.1.1 y)) x) = 0
      rw [Function.update_of_ne hx]
      exact hq x
  · refine Finset.sum_lt_sum (fun x _ => ?_) ⟨y, Finset.mem_univ _, h.2 ha⟩
    exact (local_hist (nxt := tstep) (κ := κ) (j := y) (H := ∅) y
      (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)).1 x

private lemma fold_full (hJ : ExploJumps κ) (l : List (Torus d n)) : ∀ q : St d n,
    (∀ x, actives (q.1.1 x) = 0) →
      (∀ x, actives ((l.foldl (deliverW tstep κ ∅) q).1.1 x) = 0)
        ∧ ∑ x, q.1.2 x + l.length ≤ ∑ x, (l.foldl (deliverW tstep κ ∅) q).1.2 x := by
  induction l with
  | nil => exact fun q hq => ⟨hq, le_rfl⟩
  | cons y l ih =>
    intro q hq
    have h1 := deliver_full hJ y q hq
    have h2 := ih _ h1.1
    refine ⟨h2.1, ?_⟩
    rw [List.foldl_cons, List.length_cons]
    have h3 := h1.2
    have h4 := h2.2
    omega

lemma cont_stable (hJ : ExploJumps κ) {st : Conf (Torus d n)}
    (hst : ∀ x, actives (st x) = 0) (pend : List (Torus d n)) (k : ℕ) :
    ∀ x, actives ((contW κ st pend k).1.1 x) = 0 := by
  induction k with
  | zero => exact hst
  | succ k ih => exact (fold_full hJ _ ((contW κ st pend k).1, []) ih).1

lemma cont_ends (hJ : ExploJumps κ) {st : Conf (Torus d n)}
    (hst : ∀ x, actives (st x) = 0) (pend : List (Torus d n)) (B : ℕ)
    (hB : ∀ k, ∑ x, (contW κ st pend k).1.2 x ≤ B) : ∃ K, (contW κ st pend K).2 = [] := by
  by_contra h
  have key : ∀ k, k ≤ ∑ x, (contW κ st pend k).1.2 x := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := (fold_full hJ (contW κ st pend k).2 ((contW κ st pend k).1, [])
        (cont_stable hJ hst pend k)).2
      have h2 : 0 < (contW κ st pend k).2.length :=
        List.length_pos_iff.2 fun h0 => h ⟨k, h0⟩
      change k + 1 ≤ ∑ x, ((contW κ st pend k).2.foldl (deliverW tstep κ ∅)
        ((contW κ st pend k).1, [])).1.2 x
      change ∑ x, (contW κ st pend k).1.2 x + (contW κ st pend k).2.length ≤ _ at h1
      omega
  exact absurd ((key (B + 1)).trans (hB (B + 1))) (by omega)

/-! ## A bound on the length of the legal lists, for every choice of the sleepers -/

lemma bound_ae (least : LeastStmt) (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (α : Torus d n →₀ ℕ) :
    ∀ᵐ κ ∂lawT d n lam r p, ∀ a : Torus d n → Bool, ∃ B : ℕ,
      ∀ l, LegalW tstep Set.univ ∅ α ((a, κ.1.2), κ.2) l → l.length ≤ B := by
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hc : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin s) := by
    intro s hs
    constructor
    simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hs.1 (sub_nonneg.2 hs.2), add_sub_cancel, ENNReal.ofReal_one]
  have h2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have := hc _ h2
  have := hc _ hr
  set ι1 : Measure (Torus d n → ℕ → Instr d) :=
    Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam
  set ι2 : Measure (Torus d n → ℕ → Bool) :=
    Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p
  set Q : (Torus d n → Bool) → (Torus d n → ℕ → Instr d) × (Torus d n → ℕ → Bool) → Prop :=
    fun a i => ∃ B : ℕ, ∀ l, LegalW tstep Set.univ ∅ α ((a, i.1), i.2) l → l.length ≤ B
    with hQ
  have hlaw : ∀ s : ℝ, lawT d n lam s p = Measure.map MeasurableEquiv.prodAssoc.symm
      ((Measure.pi fun _ : Torus d n => coin s).prod (ι1.prod ι2)) ∨
      ¬ IsProbabilityMeasure (coin s) := by
    intro s
    by_cases h : IsProbabilityMeasure (coin s)
    · left
      unfold lawT lawKV
      rw [Measure.infinitePi_eq_pi]
      exact ((measurePreserving_prodAssoc _ ι1 ι2).symm MeasurableEquiv.prodAssoc).map_eq.symm
    · exact Or.inr h
  have hnull : ∀ a, (ι1.prod ι2) {i | ¬ Q a i} = 0 := by
    intro a
    have h0 : lawT d n lam (1 / 2) p {κ | ¬ Q κ.1.1 (κ.1.2, κ.2)} = 0 := by
      rw [← ae_iff]
      filter_upwards [least d n lam (1 / 2) p hd hlam h2 hp α ∅] with κ hκ
      obtain ⟨L, -, -, -, hmax, -⟩ := hκ
      refine ⟨∑ x, L.count x, fun l hl => ?_⟩
      have hm := hmax l (by simpa using hl)
      have e : ∀ w : List (Torus d n), ∑ x, w.count x = w.length := fun w => by
        have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (w : Multiset (Torus d n)))
          (fun x _ => Finset.mem_univ x)
        simpa only [Multiset.coe_count, Multiset.coe_card] using h
      rw [← e l]
      exact Finset.sum_le_sum fun x _ => hm x
    rcases hlaw (1 / 2) with h | h
    swap
    · exact absurd (hc _ h2) h
    rw [h, MeasurableEquiv.map_apply] at h0
    have h1 : (Measure.pi fun _ : Torus d n => coin (1 / 2)) {a} ≠ 0 := by
      rw [Measure.pi_singleton, Finset.prod_ne_zero_iff]
      intro x _
      unfold coin
      cases a x <;> simp
      norm_num
    have h3 : (Measure.pi fun _ : Torus d n => coin (1 / 2)) {a} * (ι1.prod ι2) {i | ¬ Q a i}
        = 0 := by
      rw [← Measure.prod_prod]
      refine measure_mono_null ?_ h0
      rintro ⟨b, i⟩ ⟨rfl, hi⟩
      exact hi
    exact (mul_eq_zero.1 h3).resolve_left h1
  rcases hlaw r with h | h
  swap
  · exact absurd (hc _ hr) h
  rw [ae_iff, h, MeasurableEquiv.map_apply]
  refine measure_mono_null (t := Set.univ ×ˢ ⋃ a, {i | ¬ Q a i}) ?_ ?_
  · rintro ⟨b, i⟩ hb
    obtain ⟨a, ha⟩ := not_forall.1 hb
    exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨a, ha⟩⟩
  · rw [Measure.prod_prod, measure_iUnion_null hnull, mul_zero]

/-! ## The continuation ends -/

/-- Almost surely, from every state without active particles and every list of pending deliveries,
some depth has no pending delivery. -/
theorem cont_ends_ae (least : LeastStmt) (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ κ ∂lawT d n lam r p, ∀ (st : Conf (Torus d n)) (pend : List (Torus d n)),
      (∀ x, actives (st x) = 0) → ∃ K, (contW κ st pend K).2 = [] := by
  filter_upwards [ae_all_iff.2 fun α : Torus d n →₀ ℕ => bound_ae (n := n) least hd hlam hr hp α,
    explo_jumps_ae n hd (p := p) hlam hr] with κ hb hJ
  intro st pend hst
  set α : Torus d n →₀ ℕ := Multiset.toFinsupp (pend : Multiset (Torus d n)) with hα
  have hαx : ∀ x, α x = pend.count x := fun x => by simp [hα]
  set a : Torus d n → Bool := fun x => decide (st x = none) with ha
  set κ' : KEnvV (Torus d n) d := ((a, κ.1.2), κ.2) with hκ'
  obtain ⟨B, hB⟩ := hb α a
  have hc : ∀ m, contW κ' st pend m = contW κ st pend m := by
    intro m
    have h1 : deliverW tstep κ' ∅ = deliverW tstep κ ∅ := rfl
    induction m with
    | zero => rfl
    | succ m ih => simp only [contW, ih, h1]
  have hJ' : ExploJumps κ' := hJ
  obtain ⟨K, hK⟩ := cont_ends hJ' hst pend B fun m => by
    obtain ⟨l, hl⟩ := contW_rep κ' st pend m
    have h0 : ((fun x => arrive^[pend.count x] (st x), fun _ => 0) :
        Conf (Torus d n) × (Torus d n → ℕ)) = (initK α κ'.1.1, fun _ => 0) := by
      refine Prod.ext (funext fun x => ?_) rfl
      change arrive^[pend.count x] (st x) = arrive^[α x] (if a x then none else some 0)
      rw [hαx]
      congr 1
      have h := hst x
      rcases hx : st x with _ | k
      · simp [ha, hx]
      · rw [hx] at h
        change k = 0 at h
        simp [ha, hx, h]
    rw [h0] at hl
    have hleg : LegalW tstep Set.univ ∅ α κ' l := (legalW_iff_legalFrom tstep ∅ κ' α l).2 hl.1
    have hcnt : ∀ x, (contW κ' st pend m).1.2 x = l.count x := by
      intro x
      rw [← Counts.run_count (nxt := tstep) (α := α) κ' l x]
      change _ = (l.foldl (toppleK tstep κ') (initK α κ'.1.1, fun _ => 0)).2 x
      rw [hl.2]
    have e : ∑ x, (contW κ' st pend m).1.2 x = l.length := by
      simp only [hcnt]
      have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset (Torus d n)))
        (fun x _ => Finset.mem_univ x)
      simpa only [Multiset.coe_count, Multiset.coe_card] using h
    rw [e]
    exact hB l hleg
  exact ⟨K, hc K ▸ hK⟩

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.cont_ends_ae
