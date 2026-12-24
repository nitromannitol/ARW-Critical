import PeriodicBall.Simulation

/-!
# Periodic sandpiles with a ball as limit: the legal order

Row 10 (lines 351-359 of the text named in `Root.lean`): one send of the auxiliary rule from the
cell `x` is a sequence of legal topplings. With `i = r(x)` the detectors of group `i` topple once
each, then the transmitters of group `i`, and then the hub if `i` is the last direction.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

noncomputable section

namespace LegalOrder

open Simulation

variable {d : ℕ}

/-! ## Several vertices topple once each -/

/-- One toppling at each vertex of `S`. -/
def ind (S : Finset (Vertex d)) : Vertex d → ℤ := fun v => if v ∈ S then 1 else 0

theorem ind_nonneg (S : Finset (Vertex d)) (v : Vertex d) : 0 ≤ ind S v := by
  unfold ind
  split_ifs <;> simp

/-- Topplings elsewhere can only help. -/
theorem chips_mono (Γ : DetectorGraphs d) (σ u u' : Vertex d → ℤ) (v : Vertex d)
    (h : ∀ w, u w ≤ u' w) (hv : u v = u' v) : chips Γ σ u v ≤ chips Γ σ u' v := by
  have hf := neighborSet_finite Γ v
  have h1 : ∑ᶠ w ∈ (graph Γ).neighborSet v, u w ≤ ∑ᶠ w ∈ (graph Γ).neighborSet v, u' w := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
    exact Finset.sum_le_sum fun w _ => h w
  unfold chips
  rw [hv]
  linarith

/-- A vertex that topples loses as many chips as its degree. -/
theorem chips_topple (Γ : DetectorGraphs d) (σ u : Vertex d → ℤ) (v : Vertex d) :
    chips Γ σ (u + Pi.single v 1) v = chips Γ σ u v - deg Γ v := by
  have h1 : ∑ᶠ w ∈ (graph Γ).neighborSet v, (u + Pi.single v 1 : Vertex d → ℤ) w =
      ∑ᶠ w ∈ (graph Γ).neighborSet v, u w :=
    finsum_mem_congr rfl fun w hw => by
      have hne : w ≠ v := ((SimpleGraph.mem_neighborSet _ _ _).1 hw).ne'
      rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  have h2 : (u + Pi.single v 1 : Vertex d → ℤ) v = u v + 1 := by simp
  unfold chips
  rw [h1, h2]
  ring

theorem legal_batch {Γ : DetectorGraphs d} {σ u : Vertex d → ℤ} (hu : Legal Γ σ u)
    (S : Finset (Vertex d)) (h : ∀ v ∈ S, (deg Γ v : ℤ) ≤ chips Γ σ u v) :
    Legal Γ σ (u + ind S) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : u + ind ∅ = u := by
      funext v
      simp [ind]
    rw [h1]
    exact hu
  | insert v S hv ih =>
    have h1 := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    have h2 : u v = (u + ind S) v := by simp [ind, hv]
    have h3 : ∀ w, u w ≤ (u + ind S) w := fun w => by
      have := ind_nonneg S w
      rw [Pi.add_apply]
      linarith
    have h4 := h1.topple v ((h v (Finset.mem_insert_self v S)).trans (chips_mono Γ σ _ _ v h3 h2))
    have h5 : u + ind (insert v S) = u + ind S + Pi.single v 1 := by
      funext w
      by_cases hw : w = v
      · rw [hw]
        simp [ind, hv]
      · simp [ind, hw]
    rw [h5]
    exact h4

/-- The detectors of group `i` in the cell `x`. -/
def detectors (x : Cell d) (i : Dir d) : Finset (Vertex d) :=
  Finset.univ.image fun l : Label d => (x, .A i l)

/-- The transmitters of group `i` in the cell `x`. -/
def transmitters (x : Cell d) (i : Dir d) : Finset (Vertex d) :=
  Finset.univ.image fun p : Label d × Dir d => (x, .B i p.1 p.2)

theorem mem_detectors {x y : Cell d} {i : Dir d} {k : Kind d} :
    (y, k) ∈ detectors x i ↔ y = x ∧ ∃ l, k = .A i l := by
  constructor
  · intro h
    obtain ⟨l, -, h⟩ := Finset.mem_image.1 h
    cases h
    exact ⟨rfl, l, rfl⟩
  · rintro ⟨rfl, l, rfl⟩
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩

theorem mem_transmitters {x y : Cell d} {i : Dir d} {k : Kind d} :
    (y, k) ∈ transmitters x i ↔ y = x ∧ ∃ l j, k = .B i l j := by
  constructor
  · intro h
    obtain ⟨⟨l, j⟩, -, h⟩ := Finset.mem_image.1 h
    cases h
    exact ⟨rfl, l, j, rfl⟩
  · rintro ⟨rfl, l, j, rfl⟩
    exact Finset.mem_image.2 ⟨(l, j), Finset.mem_univ _, rfl⟩

/-- The transmitters of group `i` gain a chip from each of the `6d` detectors of the group. -/
theorem chips_after_detectors (Γ : DetectorGraphs d) (σ u : Vertex d → ℤ) (x : Cell d)
    (i : Dir d) (l : Label d) (j : Dir d) :
    chips Γ σ u (x, .B i l j) + 6 * d ≤ chips Γ σ (u + ind (detectors x i)) (x, .B i l j) := by
  have hA : ∀ b : Label d, ind (detectors x i) (x, .A i b) = 1 := fun b =>
    if_pos (mem_detectors.2 ⟨rfl, b, rfl⟩)
  have hB : ind (detectors x i) (x, .B i l j) = 0 := by simp [ind, mem_detectors]
  have hc : ∑ _b : Label d, (1 : ℤ) = 6 * d := by
    rw [Finset.sum_const, Finset.card_univ, card_label, nsmul_eq_mul]
    push_cast
    ring
  have h0 := ind_nonneg (detectors x i) (x, .H)
  have h1 : 0 ≤ ∑ p : {b // b ≠ l} × Dir d, ind (detectors x i) (x, .B i p.1.1 p.2) :=
    Finset.sum_nonneg fun _ _ => ind_nonneg _ _
  have h2 : 0 ≤ ∑ s : Dir d,
      ind (detectors x i) (x + step s, if s = i then .A j l else .B (opp i) l j) :=
    Finset.sum_nonneg fun _ _ => ind_nonneg _ _
  rw [chips, chips, sum_transmitter, sum_transmitter]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hA, hB, hc]
  linarith

/-! ## The counts after one send -/

theorem idx_lt (i : Dir d) : idx i < 2 * d := by
  obtain ⟨j, s⟩ := i
  have hj := j.2
  cases s
  · change 2 * j.val + 0 < 2 * d
    omega
  · change 2 * j.val + 1 < 2 * d
    omega

theorem idx_injective : Function.Injective (idx (d := d)) := by
  rintro ⟨j, s⟩ ⟨j', s'⟩ h
  cases s <;> cases s'
  · have h1 : 2 * j.val + 0 = 2 * j'.val + 0 := h
    have h2 : j.val = j'.val := by omega
    exact Prod.ext (Fin.ext h2) rfl
  · have h1 : 2 * j.val + 0 = 2 * j'.val + 1 := h
    omega
  · have h1 : 2 * j.val + 1 = 2 * j'.val + 0 := h
    omega
  · have h1 : 2 * j.val + 1 = 2 * j'.val + 1 := h
    have h2 : j.val = j'.val := by omega
    exact Prod.ext (Fin.ext h2) rfl

theorem exists_idx {r : ℤ} (h0 : 0 ≤ r) (h1 : r < 2 * d) : ∃ i : Dir d, (idx i : ℤ) = r := by
  lift r to ℕ using h0
  refine ⟨(⟨r / 2, by omega⟩, decide (r % 2 = 1)), ?_⟩
  simp only [idx, decide_eq_true_eq]
  split_ifs <;> omega

theorem succ_div_mod (hd : 0 < d) (p : ℤ) :
    (p + 1) / (2 * d : ℤ) =
        p / (2 * d : ℤ) + (if p % (2 * d : ℤ) = 2 * d - 1 then 1 else 0) ∧
      (p + 1) % (2 * d : ℤ) =
        if p % (2 * d : ℤ) = 2 * d - 1 then 0 else p % (2 * d : ℤ) + 1 := by
  obtain ⟨h0, h1⟩ := emod_bounds hd p
  have h2 := Int.mul_ediv_add_emod p (2 * d)
  have hk : (0 : ℤ) < 2 * d := by omega
  generalize p % (2 * d : ℤ) = r at h0 h1 h2 ⊢
  split_ifs with h
  · refine (Int.ediv_emod_unique hk).2 ⟨?_, le_refl _, hk⟩
    rw [h] at h2
    linear_combination h2
  · refine (Int.ediv_emod_unique hk).2 ⟨by linear_combination h2, by omega, by omega⟩

theorem sent_succ (hd : 0 < d) (p : ℤ) (i : Dir d) :
    sent (p + 1) i = sent p i + if (idx i : ℤ) = p % (2 * d : ℤ) then 1 else 0 := by
  obtain ⟨h0, h1⟩ := emod_bounds hd p
  have hi := idx_lt i
  unfold sent bitR
  rw [(succ_div_mod hd p).1, (succ_div_mod hd p).2]
  generalize p % (2 * d : ℤ) = r at h0 h1 ⊢
  generalize p / (2 * d : ℤ) = q
  split_ifs <;> omega

/-- The toppling of the hub of `x`, which follows if `r(x)` is the last direction. -/
def hubStep (F : Cell d → ℤ) (x : Cell d) : Vertex d → ℤ :=
  if F x % (2 * d : ℤ) = 2 * d - 1 then Pi.single ((x, .H) : Vertex d) (1 : ℤ) else 0

/-- The counts of (eq:encode) after a send from `x`, with `i = r(x)`. -/
theorem encode_send (hd : 0 < d) (t F : Cell d → ℤ) (x : Cell d) (i : Dir d)
    (hi : (idx i : ℤ) = F x % (2 * d : ℤ)) :
    encode t (F + Pi.single x 1) = encode t F + ind (detectors x i) + ind (transmitters x i) +
      hubStep F x := by
  have hx : (F + Pi.single x 1 : Cell d → ℤ) x = F x + 1 := by simp
  have hy : ∀ y, y ≠ x → (F + Pi.single x 1 : Cell d → ℤ) y = F y := fun y hy => by
    rw [Pi.add_apply, Pi.single_eq_of_ne hy, add_zero]
  have hs : ∀ y i', sent ((F + Pi.single x 1 : Cell d → ℤ) y) i' =
      sent (F y) i' + if y = x ∧ i' = i then 1 else 0 := by
    intro y i'
    by_cases h : y = x
    · rw [h, hx, sent_succ hd]
      by_cases h' : i' = i
      · simp [h', hi]
      · have h2 : ¬ (idx i' : ℤ) = F x % (2 * d : ℤ) := fun e =>
          h' (idx_injective (by exact_mod_cast e.trans hi.symm))
        simp [h', h2]
    · rw [hy y h]
      simp [h]
  have hz : ∀ v : Vertex d, v ≠ (x, .H) → hubStep F x v = 0 := by
    intro v hv
    unfold hubStep
    split_ifs
    · exact Pi.single_eq_of_ne hv _
    · rfl
  funext ⟨y, k⟩
  cases k with
  | H =>
    have e1 : ind (detectors x i) (y, .H) = 0 := by simp [ind, mem_detectors]
    have e2 : ind (transmitters x i) (y, .H) = 0 := by simp [ind, mem_transmitters]
    change t y + (F + Pi.single x 1 : Cell d → ℤ) y / (2 * d : ℤ) =
      t y + F y / (2 * d : ℤ) + ind (detectors x i) (y, .H) + ind (transmitters x i) (y, .H) +
        hubStep F x (y, .H)
    rw [e1, e2]
    by_cases h : y = x
    · rw [h, hx, (succ_div_mod hd (F x)).1]
      unfold hubStep
      split_ifs
      · rw [Pi.single_eq_same]
        ring
      · simp
    · rw [hy y h, hz _ fun e => h (congrArg Prod.fst e)]
      ring
  | A i' l =>
    have e1 : ind (detectors x i) (y, .A i' l) = if y = x ∧ i' = i then 1 else 0 := by
      simp [ind, mem_detectors]
    have e2 : ind (transmitters x i) (y, .A i' l) = 0 := by simp [ind, mem_transmitters]
    change sent ((F + Pi.single x 1 : Cell d → ℤ) y) i' =
      sent (F y) i' + ind (detectors x i) (y, .A i' l) + ind (transmitters x i) (y, .A i' l) +
        hubStep F x (y, .A i' l)
    rw [e1, e2, hs, hz _ (by simp)]
    ring
  | B i' l j =>
    have e1 : ind (detectors x i) (y, .B i' l j) = 0 := by simp [ind, mem_detectors]
    have e2 : ind (transmitters x i) (y, .B i' l j) = if y = x ∧ i' = i then 1 else 0 := by
      simp [ind, mem_transmitters]
    change sent ((F + Pi.single x 1 : Cell d → ℤ) y) i' =
      sent (F y) i' + ind (detectors x i) (y, .B i' l j) +
        ind (transmitters x i) (y, .B i' l j) +
        hubStep F x (y, .B i' l j)
    rw [e1, e2, hs, hz _ (by simp)]
    ring

/-! ## One send is legal -/

/-- For a start `σ` whose heights are those of the input `a`, a send is legal. -/
theorem legal_send (h9 : Row09) (hd2 : 2 ≤ d) (Γ : DetectorGraphs d) (a : Cell d → ℤ)
    (σ : Vertex d → ℤ) (t : Cell d → ℤ)
    (hσ : ∀ F, chips Γ σ (encode t F) = chips Γ (cellInput a) (encode 0 F)) {F : Cell d → ℤ}
    (hF : Legal Γ σ (encode t F)) (x : Cell d) (hx : (bigK d : ℤ) < height a F x) :
    Legal Γ σ (encode t (F + Pi.single x 1)) := by
  have hd : 0 < d := by omega
  obtain ⟨-, det, tra, -, -⟩ := h9 d hd2 Γ a F
  obtain ⟨hr0, hr1⟩ := emod_bounds hd (F x)
  obtain ⟨i, hi⟩ := exists_idx hr0 hr1
  have hb : bitR (F x) i = 0 := by
    unfold bitR
    rw [hi]
    simp
  have L1 : Legal Γ σ (encode t F + ind (detectors x i)) := by
    refine legal_batch hF _ ?_
    rintro ⟨y, k⟩ hv
    obtain ⟨hyx, l, rfl⟩ := mem_detectors.1 hv
    rw [hyx, hσ, det, deg_detector, hb]
    push_cast
    rw [hi]
    linarith
  have L2 : Legal Γ σ (encode t F + ind (detectors x i) + ind (transmitters x i)) := by
    refine legal_batch L1 _ ?_
    rintro ⟨y, k⟩ hv
    obtain ⟨hyx, l, j, rfl⟩ := mem_transmitters.1 hv
    have h1 := chips_after_detectors Γ σ (encode t F) x i l j
    have h2 := (abs_le.1 (tra x i l j)).1
    rw [hσ] at h1
    rw [hb] at h2
    rw [hyx, deg_transmitter]
    linarith
  rw [encode_send hd t F x i hi]
  unfold hubStep
  split_ifs with hc
  · refine L2.topple (x, .H) ?_
    have h3 := (h9 d hd2 Γ a (F + Pi.single x 1)).1 x
    have h4 := congrFun (hσ (F + Pi.single x 1)) (x, .H)
    have h5 : (F + Pi.single x 1 : Cell d → ℤ) x % (2 * d : ℤ) = 0 := by
      rw [show (F + Pi.single x 1 : Cell d → ℤ) x = F x + 1 by simp, (succ_div_mod hd _).2,
        if_pos hc]
    rw [h5, mul_zero] at h3
    rw [h3, encode_send hd t F x i hi, hubStep, if_pos hc, chips_topple] at h4
    linarith
  · rw [add_zero]
    exact L2

/-! ## The two starts -/

theorem sent_zero (i : Dir d) : sent 0 i = 0 := by
  have h : ¬ (idx i : ℤ) < 0 := by omega
  simp [sent, bitR, h]

theorem encode_point_zero (m : ℕ) :
    encode (point m) (0 : Cell d → ℤ) = Pi.single ((0 : Cell d), .H) (m : ℤ) := by
  funext ⟨y, k⟩
  cases k with
  | H =>
    change point m y + 0 / (2 * d : ℤ) = _
    by_cases hy : y = 0
    · subst hy
      simp [point]
    · have h2 : ((y, .H) : Vertex d) ≠ (0, .H) := fun h => hy (congrArg Prod.fst h)
      rw [point, Pi.single_eq_of_ne hy, Pi.single_eq_of_ne h2]
      simp
  | A i l =>
    rw [Pi.single_eq_of_ne (by simp)]
    exact sent_zero i
  | B i l j =>
    rw [Pi.single_eq_of_ne (by simp)]
    exact sent_zero i

theorem encode_zero : encode 0 (0 : Cell d → ℤ) = 0 := by
  funext ⟨y, k⟩
  cases k with
  | H =>
    change (0 : ℤ) + 0 / (2 * d : ℤ) = 0
    simp
  | A i l => exact sent_zero i
  | B i l j => exact sent_zero i

/-- From `D n` chips the hub of the cell `0` can topple `n` times. -/
theorem legal_hub (hd : 0 < d) (Γ : DetectorGraphs d) (n m : ℕ) (hm : m ≤ n) :
    Legal Γ (source ((0 : Cell d), .H) (bigD d * n)) (encode (point m) 0) := by
  induction m with
  | zero =>
    rw [encode_point_zero, Nat.cast_zero, Pi.single_zero]
    exact Legal.zero
  | succ m ih =>
    have h1 : chips Γ (source ((0 : Cell d), .H) (bigD d * n)) (encode (point m) 0) (0, .H) =
        bigD d * n - bigD d * m := by
      rw [chips_hub hd]
      simp [source, point, full]
    have h2 : (deg Γ ((0 : Cell d), .H) : ℤ) ≤
        chips Γ (source ((0 : Cell d), .H) (bigD d * n)) (encode (point m) 0) (0, .H) := by
      rw [h1, deg_hub]
      have h3 : (0 : ℤ) ≤ n - m - 1 := by omega
      have h4 := mul_nonneg (Int.natCast_nonneg (bigD d)) h3
      linarith
    have h5 := (ih (by omega)).topple _ h2
    rw [encode_point_zero, ← Pi.single_add] at h5
    rw [encode_point_zero, Nat.cast_succ]
    exact h5

end LegalOrder

open LegalOrder

/-- **Row 10**. The degrees come from the lists of neighbours in `Simulation.lean`; row 11 is not
needed. -/
theorem row10_of (h9 : Row09) (_h11 : Row11) : Row10 := by
  intro d hd2 Γ
  refine ⟨fun a F hF => ?_, fun n F hF => ?_⟩
  · induction hF with
    | zero =>
      rw [encode_zero]
      exact Legal.zero
    | send r x h ih => exact legal_send h9 hd2 Γ a _ 0 (fun _ => rfl) ih x h
  · induction hF with
    | zero => exact legal_hub (by omega) Γ n n le_rfl
    | send r x h ih =>
      exact legal_send h9 hd2 Γ (point n) _ (point n)
        (fun F => (h9 d hd2 Γ (point n) F).2.2.2.1 n) ih x h

end

end LaplacianGrowth.PeriodicBall
