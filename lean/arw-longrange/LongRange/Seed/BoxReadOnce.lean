import LongRange.Seed.BoxReadState
import LongRange.Forest.AdaptReadPiece

/-!
In the reading of one box trial no place and no address is read twice.
-/

open MeasureTheory ArwMonotonicity

namespace ArwLongrange.StageB.BoxRead

open ArwLongrange.Forest.AdaptRead

variable {d : ℕ}

/-- What is kept of the step `s` in all later states. -/
lemma later (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (v : ℕ → ReadVal d) (s s' : ℕ) (h : (schedState x₀ v s).1.2 = (w, x) :: rest) (hs : s < s')
    (r' : Fin 4 → ReadVal d) :
    visits x (schedState x₀ v s) < visits x (schedState x₀ v s') ∧
    startBit x₀ x (schedState x₀ v s') r'
      = startBit x₀ x (schedState x₀ v s) (fun t => v (4 * s + t.val)) ∧
    nextFree x₀ x (schedState x₀ v s) (fun t => v (4 * s + t.val))
        + kids x₀ x (schedState x₀ v s) (fun t => v (4 * s + t.val))
      ≤ nextFree x₀ x (schedState x₀ v s') r' ∧
    w ∈ (schedState x₀ v s').1.1.map Visit.addr := by
  induction s', (Nat.succ_le_of_lt hs) using Nat.le_induction generalizing r' with
  | base =>
    rw [Nat.succ_eq_add_one, schedState_succ]
    refine ⟨?_, startBit_head _ _ _ _ _ _ _ h, (nextFree_head _ _ _ _ _ _ _ h).ge, ?_⟩
    · rw [visits_step _ _ _ _ _ _ _ h, ite_eq_left rfl]
      omega
    · rw [schedStep_cons _ _ _ _ _ _ h]
      simp
  | succ n hn ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) r'
    rw [schedState_succ]
    set σ := schedState x₀ v n with hσ
    set r : Fin 4 → ReadVal d := fun t => v (4 * n + t.val) with hr
    rcases hq : σ.1.2 with _ | ⟨⟨w', x'⟩, rest'⟩
    · rw [schedStep_nil _ _ _ hq]
      exact ⟨h1, h2, h3, h4⟩
    have hv : ∃ u ∈ σ.1.1, u.pos = x := (visits_pos x σ).1 (by omega)
    have hk : ∃ p ∈ σ.2, p.1 = x := ((good_state x₀ v n).keys x).2 hv
    have hw : w ∈ (schedStep x₀ r σ).1.1.map Visit.addr := by
      rw [schedStep_cons _ _ _ _ _ _ hq]
      exact List.mem_cons_of_mem _ h4
    refine ⟨?_, ?_, ?_, hw⟩
    · rw [visits_step _ _ _ _ _ _ _ hq]
      omega
    · by_cases hx : x' = x
      · subst hx
        rw [startBit_head _ _ _ _ _ _ _ hq, startBit_indep _ _ _ r r' hk, h2]
      · rw [startBit_other _ _ _ _ _ _ _ _ hq hx, h2]
    · by_cases hx : x' = x
      · subst hx
        rw [nextFree_head _ _ _ _ _ _ _ hq]
        have : nextFree x₀ x' σ r = nextFree x₀ x' σ r' := by
          unfold nextFree oldBit
          rw [startBit_indep _ _ _ r r' hk]
        omega
      · have : nextFree x₀ x (schedStep x₀ r σ) r' = nextFree x₀ x σ r' := by
          unfold nextFree
          rw [visits_step _ _ _ _ _ _ _ hq, ite_eq_right hx, Nat.add_zero,
            startBit_other _ _ _ _ _ _ _ _ hq hx, oldBit_other _ _ _ _ _ _ _ _ hq hx hv]
        omega

/-! ## Each read -/

lemma schedRead_congr (x₀ : Site d) (σ : SchedState d) (r r' : Fin 4 → ReadVal d) (t : ℕ)
    (ht : t < 4) (h : ∀ j : Fin 4, j.val < t → r j = r' j) :
    schedRead x₀ σ r t = schedRead x₀ σ r' t := by
  unfold schedRead
  rcases σ.1.2 with _ | ⟨⟨w, x⟩, rest⟩
  · rfl
  dsimp only
  by_cases h0 : t = 0
  · simp only [ite_eq_left h0]
  have e0 : r 0 = r' 0 := h 0 (by simp; omega)
  have es : startBit x₀ x σ r = startBit x₀ x σ r' := startBit_congr _ _ _ _ _ e0
  have eo : oldBit x₀ x σ r = oldBit x₀ x σ r' := by
    unfold oldBit
    rw [es]
  by_cases h1 : t = 1
  · simp only [ite_eq_right h0, ite_eq_left h1, es]
  have e1 : r 1 = r' 1 := h 1 (by simp; omega)
  simp only [ite_eq_right h0, ite_eq_right h1, es, eo, e1]

lemma boxSched_at (x₀ : Site d) (v : ℕ → ReadVal d) (s t : ℕ) (ht : t < 4) :
    boxSched x₀ (4 * s + t) (fun j => v j.val)
      = schedRead x₀ (schedState x₀ v s) (fun j => v (4 * s + j.val)) t := by
  set u : ℕ → ReadVal d := fun j => if h : j < 4 * s + t then v j else default with hu
  have h1 : (4 * s + t) / 4 = s := by omega
  have h2 : (4 * s + t) % 4 = t := by omega
  change schedRead x₀ (schedState x₀ u ((4 * s + t) / 4))
    (fun j => u (4 * ((4 * s + t) / 4) + j.val)) ((4 * s + t) % 4) = _
  rw [h1, h2]
  have hS : ∀ m ≤ s, schedState x₀ u m = schedState x₀ v m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [schedState_succ, schedState_succ, ih (by omega)]
      congr 1
      funext j
      have := j.isLt
      exact dite_eq_left (by omega)
  rw [hS s le_rfl]
  refine schedRead_congr _ _ _ _ _ ht fun j hj => ?_
  exact dite_eq_left (by omega)

lemma schedRead_cases (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (σ : SchedState d) (r : Fin 4 → ReadVal d) (t : ℕ) (q : Place d × Spot)
    (hq : σ.1.2 = (w, x) :: rest) (h : schedRead x₀ σ r t = some q) :
    (t = 0 ∧ visits x σ = 0 ∧ q = ((x, 0, 0), (w, 0))) ∨
    (t = 1 ∧ q = ((x, visits x σ + (startBit x₀ x σ r).toNat, 1), (w, 1))) ∨
    (2 ≤ t ∧ t - 2 < kids x₀ x σ r ∧
      q = ((x, nextFree x₀ x σ r + (t - 2), 2), (w ++ [Fin.ofNat 2 (t - 2)], 2))) := by
  unfold schedRead at h
  rw [hq] at h
  dsimp only at h
  split_ifs at h with h0 h1 h2 h3 h4
  all_goals
    simp only [Option.some.injEq] at h
    subst h
  · exact Or.inl ⟨h0, h1.1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · refine Or.inr (Or.inr ⟨by omega, h3, ?_⟩)
    unfold nextFree visits
    split_ifs
    rfl
  · refine Or.inr (Or.inr ⟨by omega, h3, ?_⟩)
    unfold nextFree visits
    split_ifs
    rfl

lemma schedRead_nil (x₀ : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) (t : ℕ)
    (h : σ.1.2 = []) : schedRead x₀ σ r t = none := by
  unfold schedRead
  rw [h]

/-! ## 6. No place and no address is read twice -/

lemma ofNat_two_ne {a b : ℕ} (ha : a < 2) (hb : b < 2) (h : a ≠ b) :
    Fin.ofNat 2 a ≠ Fin.ofNat 2 b := by
  intro e
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  omega

theorem boxSched_once (x₀ : Site d) : Once (boxSched x₀) := by
  intro v n n' q q' hn h h'
  wlog hlt : n < n' generalizing n n' q q'
  · have := this n' n q' q hn.symm h' h (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨s, t, ht, rfl⟩ : ∃ s t, t < 4 ∧ n = 4 * s + t :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by omega), by omega⟩
  obtain ⟨s', t', ht', rfl⟩ : ∃ s t, t < 4 ∧ n' = 4 * s + t :=
    ⟨n' / 4, n' % 4, Nat.mod_lt _ (by omega), by omega⟩
  rw [boxSched_at x₀ v s t ht] at h
  rw [boxSched_at x₀ v s' t' ht'] at h'
  rcases hq : (schedState x₀ v s).1.2 with _ | ⟨⟨w, x⟩, rest⟩
  · rw [schedRead_nil _ _ _ _ hq] at h
    simp at h
  rcases hq' : (schedState x₀ v s').1.2 with _ | ⟨⟨w', x'⟩, rest'⟩
  · rw [schedRead_nil _ _ _ _ hq'] at h'
    simp at h'
  have c := schedRead_cases _ _ _ _ _ _ _ _ hq h
  have c' := schedRead_cases _ _ _ _ _ _ _ _ hq' h'
  rcases eq_or_lt_of_le (show s ≤ s' by omega) with rfl | hss
  · obtain ⟨rfl, rfl⟩ : w = w' ∧ x = x' := by
      rw [hq] at hq'
      exact Prod.mk.inj (List.cons.inj hq').1
    have htt : t < t' := by omega
    rcases c with ⟨h0, -, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, -, rfl⟩ <;>
      rcases c' with ⟨h0', -, rfl⟩ | ⟨h1', rfl⟩ | ⟨h2', -, rfl⟩
    all_goals first
      | omega
      | (constructor <;> simp [Prod.ext_iff] <;> done)
      | skip
    have hne : Fin.ofNat 2 (t - 2) ≠ Fin.ofNat 2 (t' - 2) :=
      ofNat_two_ne (by omega) (by omega) (by omega)
    constructor
    · intro e
      have := (Prod.mk.inj (Prod.mk.inj e).2).1
      omega
    · intro e
      exact hne (List.cons.inj (List.append_cancel_left (Prod.mk.inj e).1)).1
  · obtain ⟨hvis, hst, hfree, hwd⟩ :=
      later x₀ x w rest v s s' hq hss (fun j => v (4 * s' + j.val))
    have hww : w ≠ w' := by
      rintro rfl
      have hnd := (good_state x₀ v s').nodup
      rw [hq'] at hnd
      exact (List.nodup_append.1 hnd).2.2 w hwd w (by simp) rfl
    have happ : ∀ a b : Fin 2, w ++ [a] ≠ w' ++ [b] := fun a b e =>
      hww (List.append_inj' e rfl).1
    constructor
    · intro e
      rcases c with ⟨h0, hv0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, hk, rfl⟩ <;>
        rcases c' with ⟨h0', hv0', rfl⟩ | ⟨h1', rfl⟩ | ⟨h2', hk', rfl⟩ <;>
        simp only [Prod.mk.injEq] at e <;>
        obtain ⟨rfl, hi, hc⟩ := e <;>
        first
          | omega
          | exact absurd hc (by decide)
          | (rw [hst] at hi; omega)
    · intro e
      rcases c with ⟨h0, -, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, -, rfl⟩ <;>
        rcases c' with ⟨h0', -, rfl⟩ | ⟨h1', rfl⟩ | ⟨h2', -, rfl⟩ <;>
        simp only [Prod.mk.injEq] at e <;>
        first
          | exact hww e.1
          | exact happ _ _ e.1
          | exact absurd e.2 (by decide)

/-! ## The reads of one step -/

lemma read_first (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (σ : SchedState d) (r : Fin 4 → ReadVal d) (h : σ.1.2 = (w, x) :: rest)
    (hn : visits x σ = 0) (hx : x ≠ x₀) :
    schedRead x₀ σ r 0 = some ((x, 0, 0), (w, 0)) := by
  unfold visits at hn
  simp only [schedRead, h, hn, ne_eq, hx, not_false_eq_true, and_self, ite_true]

lemma read_bit (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (σ : SchedState d) (r : Fin 4 → ReadVal d) (h : σ.1.2 = (w, x) :: rest) :
    schedRead x₀ σ r 1 = some ((x, visits x σ + (startBit x₀ x σ r).toNat, 1), (w, 1)) := by
  simp only [schedRead, h, visits, one_ne_zero, ite_false, ite_true]

lemma read_kid (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (σ : SchedState d) (r : Fin 4 → ReadVal d) (h : σ.1.2 = (w, x) :: rest) (t : ℕ)
    (ht : t < kids x₀ x σ r) :
    schedRead x₀ σ r (2 + t)
      = some ((x, nextFree x₀ x σ r + t, 2), (w ++ [Fin.ofNat 2 t], 2)) := by
  unfold kids at ht
  have h0 : 2 + t ≠ 0 := by omega
  have h1 : 2 + t ≠ 1 := by omega
  have h2 : 2 + t - 2 = t := by omega
  simp only [schedRead, h, nextFree, visits, h0, h1, h2, ht, ite_false, ite_true]
  rfl

end ArwLongrange.StageB.BoxRead
