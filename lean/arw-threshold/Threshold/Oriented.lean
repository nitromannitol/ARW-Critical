/-
From few expected meetings to a bounded exponential moment of the number of meetings.

The number of meetings is expanded at each meeting. After a meeting at time `n` the later
meetings are those of the two suffixes, so the moment up to time `M` is at most `1` plus
`(C - 1)` times the expected number of meetings times the largest moment at an earlier time.
-/
import Threshold.Pieces

namespace ArwThreshold

/-- The two words have each letter equally often among the first `n` letters. -/
private def Met {M k : ℕ} (σ τ : Fin M → Fin k) (n : ℕ) : Prop :=
  ∀ i : Fin k, (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ σ j = i).card
    = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card

open Classical in
/-- The positive times of meeting before the end of the words. -/
private noncomputable def times {M k : ℕ} (σ τ : Fin M → Fin k) : Finset ℕ :=
  (Finset.Ico 1 M).filter fun n => Met σ τ n

open Classical in
/-- The pairs of words of length `n` which meet at time `n`. -/
private noncomputable def pairs (n k : ℕ) : Finset ((Fin n → Fin k) × (Fin n → Fin k)) :=
  Finset.univ.filter fun z => ∀ i : Fin k,
    (Finset.univ.filter fun j => z.1 j = i).card = (Finset.univ.filter fun j => z.2 j = i).card

private noncomputable def moment (C : ℝ) (k M : ℕ) : ℝ :=
  ∑ σ : Fin M → Fin k, ∑ τ : Fin M → Fin k, C ^ (times σ τ).card

/-- A power expanded at each element of the set. -/
private lemma pow_card_eq (C : ℝ) (s : Finset ℕ) :
    C ^ s.card = 1 + (C - 1) * ∑ n ∈ s, C ^ (s.filter fun m => n < m).card := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : (insert a s).filter (fun m => a < m) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem ha]
    have h2 : ∀ n ∈ s, C ^ ((insert a s).filter fun m => n < m).card
        = C ^ (s.filter fun m => n < m).card := fun n hn => by
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (ha n hn).le)]
    rw [Finset.card_insert_of_notMem has, Finset.sum_insert has, h1, Finset.sum_congr rfl h2,
      pow_succ]
    linear_combination ih

private lemma card_split {n r k : ℕ} (a : Fin n → Fin k) (b : Fin r → Fin k) (j : ℕ)
    (i : Fin k) :
    (Finset.univ.filter fun x : Fin (n + r) => (x : ℕ) < n + j ∧ Fin.append a b x = i).card
      = (Finset.univ.filter fun x => a x = i).card
        + (Finset.univ.filter fun x : Fin r => (x : ℕ) < j ∧ b x = i).card := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h : (x : ℕ) < n + j := by omega
    simp [h]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp

private lemma met_self {n r k : ℕ} (a c : Fin n → Fin k) (b d : Fin r → Fin k) :
    Met (Fin.append a b) (Fin.append c d) n ↔ ∀ i : Fin k,
      (Finset.univ.filter fun x => a x = i).card
        = (Finset.univ.filter fun x => c x = i).card := by
  refine forall_congr' fun i => ?_
  have h1 := card_split a b 0 i
  have h2 := card_split c d 0 i
  simp only [add_zero, Nat.not_lt_zero, false_and, Finset.filter_false,
    Finset.card_empty] at h1 h2
  rw [h1, h2]

private lemma met_add {n r k : ℕ} {a c : Fin n → Fin k} (b d : Fin r → Fin k)
    (h : ∀ i : Fin k, (Finset.univ.filter fun x => a x = i).card
      = (Finset.univ.filter fun x => c x = i).card) (j : ℕ) :
    Met (Fin.append a b) (Fin.append c d) (n + j) ↔ Met b d j := by
  refine forall_congr' fun i => ?_
  rw [card_split, card_split, h i, add_left_cancel_iff]

/-- After a meeting the later meetings are those of the suffixes. -/
private lemma card_later {n r k : ℕ} {a c : Fin n → Fin k} (b d : Fin r → Fin k)
    (h : ∀ i : Fin k, (Finset.univ.filter fun x => a x = i).card
      = (Finset.univ.filter fun x => c x = i).card) :
    ((times (Fin.append a b) (Fin.append c d)).filter fun m => n < m).card
      = (times b d).card := by
  classical
  have e : (times (Fin.append a b) (Fin.append c d)).filter (fun m => n < m)
      = (times b d).map (addLeftEmbedding n) := by
    ext m
    simp only [times, Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h4
      rw [add_assoc] at h2 h3 ⊢
      exact ⟨j + 1, ⟨⟨by omega, by omega⟩, (met_add b d h _).1 h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨⟨by omega, by omega⟩, (met_add b d h _).2 h3⟩, by omega⟩
  rw [e, Finset.card_map]

private lemma sum_append {n r k : ℕ} (f : (Fin (n + r) → Fin k) → ℝ) :
    ∑ σ, f σ = ∑ a : Fin n → Fin k, ∑ b : Fin r → Fin k, f (Fin.append a b) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv n r), Fintype.sum_prod_type]
  rfl

/-- The moment restricted to a meeting at time `n` factorizes. -/
private lemma sum_meeting (C : ℝ) (k n r : ℕ) :
    open Classical in
    (∑ σ : Fin (n + r) → Fin k, ∑ τ : Fin (n + r) → Fin k,
      if Met σ τ n then C ^ ((times σ τ).filter fun m => n < m).card else 0)
      = (pairs n k).card * moment C k r := by
  classical
  have e : ∀ a c : Fin n → Fin k,
      (∑ b : Fin r → Fin k, ∑ d : Fin r → Fin k,
        if Met (Fin.append a b) (Fin.append c d) n then
          C ^ ((times (Fin.append a b) (Fin.append c d)).filter fun m => n < m).card else 0)
      = if (a, c) ∈ pairs n k then moment C k r else 0 := by
    intro a c
    have hm : (a, c) ∈ pairs n k ↔ ∀ i : Fin k, (Finset.univ.filter fun x => a x = i).card
        = (Finset.univ.filter fun x => c x = i).card := by simp [pairs]
    split_ifs with h
    · rw [hm] at h
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      rw [ite_eq_left ((met_self a c b d).2 h), card_later b d h]
    · rw [hm] at h
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ =>
        ite_eq_right (mt (met_self a c b d).1 h)
  rw [sum_append]
  simp_rw [sum_append (n := n) (r := r)]
  have e2 : ∀ a : Fin n → Fin k,
      (∑ b : Fin r → Fin k, ∑ c : Fin n → Fin k, ∑ d : Fin r → Fin k,
        if Met (Fin.append a b) (Fin.append c d) n then
          C ^ ((times (Fin.append a b) (Fin.append c d)).filter fun m => n < m).card else 0)
      = ∑ c : Fin n → Fin k, if (a, c) ∈ pairs n k then moment C k r else 0 := fun a => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => e a c
  simp_rw [e2]
  rw [← Fintype.sum_prod_type' (fun a c => if (a, c) ∈ pairs n k then moment C k r else 0),
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private lemma moment_eq (C : ℝ) (k M : ℕ) :
    open Classical in
    moment C k M = (k : ℝ) ^ (2 * M) + (C - 1) * ∑ n ∈ Finset.Ico 1 M,
      ∑ σ : Fin M → Fin k, ∑ τ : Fin M → Fin k,
        if Met σ τ n then C ^ ((times σ τ).filter fun m => n < m).card else 0 := by
  classical
  have e : ∀ σ τ : Fin M → Fin k, C ^ (times σ τ).card
      = 1 + (C - 1) * ∑ n ∈ Finset.Ico 1 M,
        if Met σ τ n then C ^ ((times σ τ).filter fun m => n < m).card else 0 := by
    intro σ τ
    rw [pow_card_eq]
    conv_lhs => arg 2; arg 2; rw [times, Finset.sum_filter]
    rfl
  unfold moment
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · simp [two_mul, pow_add]
  congr 1
  rw [Finset.sum_comm (s := Finset.Ico 1 M)]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm

theorem OrientedStep_holds : OrientedStep := by
  intro hR C hC
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  obtain ⟨k, hk, hsum⟩ := hR (1 / (2 * C)) (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the moment is at most `2`, by induction on the length
  have hmain : ∀ M, moment C k M ≤ 2 * (k : ℝ) ^ (2 * M) := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      have hterm : ∀ n ∈ Finset.Ico 1 M,
          (open Classical in
          ∑ σ : Fin M → Fin k, ∑ τ : Fin M → Fin k,
            if Met σ τ n then C ^ ((times σ τ).filter fun m => n < m).card else 0)
          ≤ meetP k n * (2 * (k : ℝ) ^ (2 * M)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn.2.le
        rw [sum_meeting]
        have hp : meetP k n = (pairs n k).card / (k : ℝ) ^ (2 * n) := by
          unfold meetP pairs
          rfl
        refine (mul_le_mul_of_nonneg_left (ih r (by omega)) (Nat.cast_nonneg _)).trans_eq ?_
        rw [hp, mul_add, pow_add]
        field_simp
      have hp0 : ∀ n, 0 ≤ meetP k n := fun n => by
        unfold meetP
        positivity
      have hS : ∑ n ∈ Finset.Ico 1 M, meetP k n ≤ 1 / (2 * C) :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
          fun n _ _ => hp0 n).trans (hsum M)
      have hpow : (0 : ℝ) ≤ (k : ℝ) ^ (2 * M) := by positivity
      have h := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul] at h
      have h' := h.trans (mul_le_mul_of_nonneg_right hS (mul_nonneg zero_le_two hpow))
      rw [moment_eq]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (sub_nonneg.2 hC))).trans ?_
      have h1 : (C - 1) * (1 / (2 * C) * (2 * (k : ℝ) ^ (2 * M)))
          = (k : ℝ) ^ (2 * M) - (k : ℝ) ^ (2 * M) / C := by
        field_simp
      rw [h1]
      linarith [div_nonneg hpow hC0.le]
  refine ⟨k, hk, 2 * C, fun M => ?_⟩
  classical
  -- the time `0` is always a meeting
  have h0 : ∀ σ τ : Fin M → Fin k,
      C ^ ((Finset.range M).filter fun n => ∀ i : Fin k,
        (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ σ j = i).card
          = (Finset.univ.filter fun j : Fin M => (j : ℕ) < n ∧ τ j = i).card).card
        ≤ C * C ^ (times σ τ).card := by
    intro σ τ
    rw [← pow_succ']
    refine pow_le_pow_right₀ hC ((Finset.card_le_card (t := insert 0 (times σ τ))
      fun n hn => ?_).trans (Finset.card_insert_le _ _))
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, hn.1⟩, hn.2⟩)
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => h0 σ τ).trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hmain M) hC0.le).trans_eq ?_
  ring

end ArwThreshold
