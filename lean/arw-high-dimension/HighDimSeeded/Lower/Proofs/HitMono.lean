/-
The probability that a given site receives a later delivery (o.302): it does not decrease when
pending deliveries are added, and it does not depend on the bit stored at that site.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.DeliveryHistory
import HighDimSeeded.Lower.Proofs.Shared.LevelList
import HighDimSeeded.Lower.Proofs.Shared.ContEnds
import HighDimSeeded.Lower.Proofs.Least
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.Shared.Counts

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ} {κ : KEnvV (Torus d n) d} {j : Torus d n}

private abbrev St (d n : ℕ) := (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)

/-! ## The stored bit at `j` (every environment) -/

private def Off (j : Torus d n) (q q' : St d n) : Prop :=
  q.1.2 = q'.1.2 ∧ q.2 = q'.2 ∧ ∀ x, x ≠ j → q.1.1 x = q'.1.1 x

private lemma emit_offj {y : Torus d n} (hy : y ≠ j) {q q' : St d n} (h : Off j q q') :
    Off j (emitW tstep κ y q) (emitW tstep κ y q') := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold emitW
  dsimp only
  rw [h1, h2]
  have hu : ∀ v : Option ℕ, ∀ x, x ≠ j →
      Function.update q.1.1 y v x = Function.update q'.1.1 y v x := by
    intro v x hx
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy, h3 x hx]
  cases κ.1.2 y (q'.1.2 y) with
  | none =>
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    dsimp only [attempt]
    rw [h3 y hy]
    exact hu _ x hx
  | some e =>
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    dsimp only [leave]
    rw [h3 y hy]
    exact hu _ x hx

private lemma local_offj {y : Torus d n} (hy : y ≠ j) {s s' : Conf (Torus d n) × (Torus d n → ℕ)}
    (h : Off j (s, []) (s', [])) :
    Off j (localW tstep κ ∅ y s) (localW tstep κ ∅ y s') := by
  have hm : ∀ m, Off j ((emitW tstep κ y)^[m] (s, [])) ((emitW tstep κ y)^[m] (s', [])) := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact emit_offj hy ih
  have hP : ∀ m, actives (((emitW tstep κ y)^[m] (s, [])).1.1 y)
        ≤ keepsW (∅ : Set (Torus d n)) y
      ↔ actives (((emitW tstep κ y)^[m] (s', [])).1.1 y) ≤ keepsW (∅ : Set (Torus d n)) y :=
    fun m => by rw [(hm m).2.2 y hy]
  unfold localW
  by_cases h1 : ∃ m, actives (((emitW tstep κ y)^[m] (s, [])).1.1 y)
      ≤ keepsW (∅ : Set (Torus d n)) y
  · have h2 := h1.imp fun m => (hP m).1
    rw [dite_eq_left h1, dite_eq_left h2, Nat.find_congr' (hp := h1) (hq := h2) (hP _)]
    exact hm _
  · have h2 : ¬ ∃ m, actives (((emitW tstep κ y)^[m] (s', [])).1.1 y)
        ≤ keepsW (∅ : Set (Torus d n)) y := fun ⟨m, hm'⟩ => h1 ⟨m, (hP m).2 hm'⟩
    rw [dite_eq_right h1, dite_eq_right h2]
    exact h

private lemma fold_offj (l : List (Torus d n)) (hl : j ∉ l) : ∀ q q' : St d n, Off j q q' →
    Off j (l.foldl (deliverW tstep κ ∅) q) (l.foldl (deliverW tstep κ ∅) q') := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons y l ih =>
    intro q q' h
    rw [List.mem_cons, not_or] at hl
    refine ih hl.2 _ _ ?_
    have hy : y ≠ j := Ne.symm hl.1
    have h0 : Off j ((Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2), [])
        ((Function.update q'.1.1 y (arrive (q'.1.1 y)), q'.1.2), []) := by
      refine ⟨h.1, rfl, fun x hx => ?_⟩
      change Function.update q.1.1 y (arrive (q.1.1 y)) x
        = Function.update q'.1.1 y (arrive (q'.1.1 y)) x
      by_cases hxy : x = y
      · subst hxy
        rw [Function.update_self, Function.update_self, h.2.2 _ hx]
      · rw [Function.update_of_ne hxy, Function.update_of_ne hxy, h.2.2 x hx]
    have h1 := local_offj (κ := κ) hy h0
    refine ⟨h1.1, ?_, h1.2.2⟩
    change q.2 ++ _ = q'.2 ++ _
    rw [h.2.1, h1.2.1]

private lemma cont_offj {st st' : Conf (Torus d n)} (h : ∀ x, x ≠ j → st x = st' x)
    (pend : List (Torus d n))
    (hit : ∃ k, j ∈ (contW κ st pend k).2) : ∃ k, j ∈ (contW κ st' pend k).2 := by
  classical
  have key : ∀ k, (∀ i < k, j ∉ (contW κ st pend i).2) →
      Off j (contW κ st pend k) (contW κ st' pend k) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, rfl, h⟩
    | succ k ih =>
      intro hk
      have h1 := ih fun i hi => hk i (hi.trans (Nat.lt_succ_self _))
      change Off j ((contW κ st pend k).2.foldl (deliverW tstep κ ∅) ((contW κ st pend k).1, []))
        ((contW κ st' pend k).2.foldl (deliverW tstep κ ∅) ((contW κ st' pend k).1, []))
      rw [← h1.2.1]
      exact fold_offj _ (hk k (Nat.lt_succ_self _)) _ _ ⟨h1.1, rfl, h1.2.2⟩
  refine ⟨Nat.find hit, ?_⟩
  rw [← (key _ fun i hi => Nat.find_min hit hi).2.1]
  exact Nat.find_spec hit

/-! ## The statement -/

theorem HitMonoStmt_of (least : LeastStmt) : HitMonoStmt := by
  intro d n lam r p hd hlam hr hp st j pend pend' hst hsub
  constructor
  swap
  · unfold hitProb
    have h1 : ∀ x, x ≠ j → Function.update st j none x = Function.update st j (some 0) x :=
      fun x hx => by rw [Function.update_of_ne hx, Function.update_of_ne hx]
    congr 1
    ext κ
    exact ⟨cont_offj h1 pend, cont_offj (fun x hx => (h1 x hx).symm) pend⟩
  have := TruncErr.isProbabilityMeasure_lawT (n := n) (p := p) hd hlam hr
  obtain ⟨extra, hex⟩ : ∃ extra, pend'.Perm (pend ++ extra) := by
    obtain ⟨l, h1, h2⟩ := hsub
    obtain ⟨extra, h3⟩ := h2.exists_perm_append
    exact ⟨extra, h3.trans (h1.append_right _)⟩
  set α : Torus d n →₀ ℕ := Multiset.toFinsupp (pend' : Multiset (Torus d n)) with hα
  have hαx : ∀ x, α x = pend'.count x := fun x => by simp [hα]
  have hst0 : ∀ x, actives (st x) = 0 := fun x => by
    rcases hst x with h | h <;> rw [h] <;> rfl
  unfold hitProb
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [cont_ends_ae (n := n) least hd hlam hr hp,
    explo_jumps_ae n hd (p := p) hlam hr] with κ hend hJ
  rintro ⟨k, hk⟩
  set a : Torus d n → Bool := fun x => decide (st x = none) with ha
  set κ' : KEnvV (Torus d n) d := ((a, κ.1.2), κ.2) with hκ'
  have hc : ∀ (s : Conf (Torus d n)) (w : List (Torus d n)) (m : ℕ),
      contW κ' s w m = contW κ s w m := by
    intro s w m
    have h1 : deliverW tstep κ' ∅ = deliverW tstep κ ∅ := rfl
    induction m with
    | zero => rfl
    | succ m ih => simp only [contW, ih, h1]
  set s0 : Conf (Torus d n) × (Torus d n → ℕ) := (initK α κ'.1.1, fun _ => 0) with hs0
  have h0 : ∀ w : List (Torus d n), (∀ x, w.count x = pend'.count x) →
      ((fun x => arrive^[w.count x] (st x), fun _ => 0) :
        Conf (Torus d n) × (Torus d n → ℕ)) = s0 := by
    intro w hw
    refine Prod.ext (funext fun x => ?_) rfl
    change arrive^[w.count x] (st x) = arrive^[α x] (if a x then none else some 0)
    rw [hαx, hw]
    congr 1
    rcases hst x with h | h <;> simp [ha, h]
  -- the lists of the two processes
  have hP : ∀ m, ∃ l, LevelRep tstep ∅ κ' s0 (contW κ' st pend m).1
      ((contW κ' st pend m).2 ++ extra) l := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], ?_⟩
      have h1 := levelRep_nil tstep ∅ κ' (st, fun _ => 0) (pend ++ extra)
      rwa [h0 _ fun x => (hex.count_eq x).symm] at h1
    | succ m ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨l', hl', -, -⟩ := foldW_rep tstep ∅ κ' _ _ _ _ hl
      have e : ∀ (todo : List (Torus d n)) (q : St d n) (o : List (Torus d n)),
          todo.foldl (deliverW tstep κ' ∅) (q.1, o ++ q.2)
            = ((todo.foldl (deliverW tstep κ' ∅) q).1,
              o ++ (todo.foldl (deliverW tstep κ' ∅) q).2) := by
        intro todo
        induction todo with
        | nil => exact fun _ _ => rfl
        | cons y t ih =>
          intro q o
          have h1 : deliverW tstep κ' ∅ (q.1, o ++ q.2) y
              = ((deliverW tstep κ' ∅ q y).1, o ++ (deliverW tstep κ' ∅ q y).2) := by
            unfold deliverW
            dsimp only
            rw [List.append_assoc]
          rw [List.foldl_cons, List.foldl_cons, h1]
          exact ih _ _
      have e1 := e (contW κ' st pend m).2 ((contW κ' st pend m).1, []) extra
      rw [List.append_nil] at e1
      rw [e1] at hl'
      refine ⟨l ++ l', hl'.1, hl'.2.trans (Prod.ext (funext fun x => ?_) rfl)⟩
      change arrive^[(extra ++ (contW κ' st pend (m + 1)).2).count x] _
        = arrive^[((contW κ' st pend (m + 1)).2 ++ extra).count x] _
      rw [List.perm_append_comm.count_eq x]
      rfl
  have hP' : ∀ m, ∃ l,
      LevelRep tstep ∅ κ' s0 (contW κ' st pend' m).1 (contW κ' st pend' m).2 l := by
    intro m
    have h1 := contW_rep κ' st pend' m
    rwa [h0 pend' fun _ => rfl] at h1
  have hleg : ∀ (s : Conf (Torus d n) × (Torus d n → ℕ)) (w l : List (Torus d n)),
      LevelRep tstep ∅ κ' s0 s w l → LegalW tstep Set.univ ∅ α κ' l := fun s w l h =>
    (legalW_iff_legalFrom tstep ∅ κ' α l).2 h.1
  have hrun : ∀ (s : Conf (Torus d n) × (Torus d n → ℕ)) (w l : List (Torus d n)),
      LevelRep tstep ∅ κ' s0 s w l →
        runListK tstep α κ' l = (fun x => arrive^[w.count x] (s.1 x), s.2) := fun s w l h => h.2
  have hcnt : ∀ (s : Conf (Torus d n) × (Torus d n → ℕ)) (w l : List (Torus d n)),
      LevelRep tstep ∅ κ' s0 s w l → ∀ x, s.2 x = l.count x := by
    intro s w l h x
    rw [← Counts.run_count (nxt := tstep) (α := α) κ' l x, hrun s w l h]
  have hJ' : ExploJumps κ' := hJ
  obtain ⟨K, hK⟩ : ∃ K, (contW κ' st pend' K).2 = [] :=
    (hend st pend' hst0).imp fun K h => by rwa [hc]
  obtain ⟨L, hL⟩ := hP' K
  have hstab : StableW tstep Set.univ ∅ α κ' L := by
    intro x _
    rw [hrun _ _ _ hL]
    change actives (arrive^[(contW κ' st pend' K).2.count x] _) ≤ _
    rw [hK, List.count_nil, Function.iterate_zero_apply, cont_stable hJ' hst0 pend' K x]
    exact Nat.zero_le _
  obtain ⟨l, hl⟩ := hP k
  have hle := (LeastWStmt_holds (Torus d n) d tstep Set.univ ∅ α κ' L (hleg _ _ _ hL) hstab).1 l
    (hleg _ _ _ hl)
  -- every retained jump into `j` of the first process is one of the second
  have hist : ∀ (w : List (Torus d n)) (k : ℕ), (∃ m ≤ k, j ∈ (contW κ st w m).2) ↔
      j ∈ w ∨ ∃ y i, 0 ≤ i ∧ i < (contW κ st w k).1.2 y ∧ Ret tstep κ j y i := fun w k =>
    cont_hist (nxt := tstep) (κ := κ) (j := j) (H := ∅) (contW κ st w) (fun _ => rfl) k
  have h1 := (hist pend k).1 ⟨k, le_rfl, hk⟩
  have h2 : j ∈ pend' ∨ ∃ y i, 0 ≤ i ∧ i < (contW κ st pend' K).1.2 y ∧ Ret tstep κ j y i := by
    rcases h1 with h1 | ⟨y, i, -, h3, h4⟩
    · exact Or.inl (hsub.subset h1)
    · refine Or.inr ⟨y, i, Nat.zero_le _, h3.trans_le ?_, h4⟩
      rw [← hc, ← hc, hcnt _ _ _ hl, hcnt _ _ _ hL]
      exact hle y
  obtain ⟨m, -, hm⟩ := (hist pend' K).2 h2
  exact ⟨m, hm⟩

theorem HitMonoStmt_holds : HitMonoStmt := HitMonoStmt_of LeastStmt_holds

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.HitMonoStmt_holds
