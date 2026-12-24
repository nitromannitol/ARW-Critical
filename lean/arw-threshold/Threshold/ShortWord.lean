/-
The words whose displacement is short: the letters between two times of a walk, counted for one
gap (l. 157).
-/
import Threshold.ShortHit

open ArwMonotonicity ArwDensity
open scoped Nat

namespace ArwThreshold

namespace ShortGood

variable {b n g : ℕ}

/-- The `ℓ¹` norm. -/
def l1 (y : Site b) : ℕ := ∑ k, (y k).natAbs

/-- The bad event for the letters between two times. -/
def BadWord (v : Fin g → Fin b × Bool) : Prop :=
  Heat.ep v = 0 ∨ (3 ≤ g ∧ l1 (Heat.ep v) ≤ 2)

/-- The letters from time `i` on. -/
def win {i : ℕ} (h : i + g ≤ n) (w : Fin n → Fin b × Bool) : Fin g → Fin b × Bool :=
  fun s => w ⟨i + s, by omega⟩

/-! ## The walk -/

lemma pos_succ (w : Fin n → Fin b × Bool) (k : ℕ) (hk : k < n) :
    pos w (k + 1) = pos w k + Heat.step (w ⟨k, hk⟩) := by
  have hk' : k < (List.ofFn w).length := by simpa using hk
  unfold pos
  rw [List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons,
    List.foldl_nil, Heat.nbr_eq_add, List.getElem_ofFn]

lemma pos_add (w : Fin n → Fin b × Bool) (i g : ℕ) (h : i + g ≤ n) :
    pos w (i + g) = pos w i + Heat.ep (win h w) := by
  induction g with
  | zero => simp [Heat.ep]
  | succ g ih =>
    rw [← add_assoc, pos_succ w (i + g) (by omega), ih (by omega), add_assoc]
    congr 1
    unfold Heat.ep
    rw [Fin.sum_univ_castSucc]
    rfl

/-! ## Words with a short displacement -/

/-- If no two letters share an axis then the displacement is as long as the word. -/
lemma l1_of_distinct (v : Fin g → Fin b × Bool) (h : ∀ s t, (v s).1 = (v t).1 → s = t) :
    l1 (Heat.ep v) = g := by
  have key : ∀ k, (Heat.ep v k).natAbs = ∑ s, (Heat.step (v s) k).natAbs := by
    intro k
    have h0 : ∀ s, (v s).1 ≠ k → Heat.step (v s) k = 0 := fun s hs => by
      simp [Heat.step, nbr, Ne.symm hs]
    unfold Heat.ep
    rw [Finset.sum_apply]
    by_cases hk : ∃ s, (v s).1 = k
    · obtain ⟨s, hs⟩ := hk
      have h1 : ∀ t, t ≠ s → Heat.step (v t) k = 0 := fun t ht =>
        h0 t fun e => ht (h t s (e.trans hs.symm))
      rw [Finset.sum_eq_single s (fun t _ ht => h1 t ht) (by simp),
        Finset.sum_eq_single s (fun t _ ht => by rw [h1 t ht]; rfl) (by simp)]
    · rw [not_exists] at hk
      rw [Finset.sum_eq_zero fun s _ => h0 s (hk s),
        Finset.sum_eq_zero fun s _ => by rw [h0 s (hk s)]; rfl]
      rfl
  unfold l1
  simp only [key]
  rw [Finset.sum_comm]
  simp [ShortHit.sum_natAbs_step]

/-- One unit step brings a site other than the origin closer to it. -/
lemma peel (y : Site b) (hy : y ≠ 0) : ∃ a, l1 (y - Heat.step a) + 1 = l1 y := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hk
  refine ⟨(k, decide (0 < y k)), ?_⟩
  have h0 : ∀ m ∈ Finset.univ.erase k,
      ((y - Heat.step (k, decide (0 < y k))) m).natAbs = (y m).natAbs := fun m hm => by
    have : m ≠ k := Finset.ne_of_mem_erase hm
    simp [Heat.step, nbr, this]
  have h1 : ((y - Heat.step (k, decide (0 < y k))) k).natAbs + 1 = (y k).natAbs := by
    by_cases hpos : 0 < y k
    · simp [Heat.step, nbr, hpos]
      omega
    · simp [Heat.step, nbr, hpos]
      omega
  unfold l1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k), Finset.sum_congr rfl h0, add_assoc, h1]

lemma eq_zero_of_l1 {y : Site b} (h : l1 y = 0) : y = 0 := by
  funext k
  exact Int.natAbs_eq_zero.1 (Finset.sum_eq_zero_iff.1 h k (Finset.mem_univ k))

/-- A unit step or nothing. -/
def ostep (o : Option (Fin b × Bool)) : Site b := o.elim 0 Heat.step

lemma ball_two (y : Site b) (h : l1 y ≤ 2) :
    ∃ p : Option (Fin b × Bool) × Option (Fin b × Bool), ostep p.1 + ostep p.2 = y := by
  by_cases h0 : y = 0
  · exact ⟨(none, none), by simp [ostep, h0]⟩
  obtain ⟨a, ha⟩ := peel y h0
  by_cases h1 : y - Heat.step a = 0
  · exact ⟨(some a, none), by simp [ostep, sub_eq_zero.1 h1]⟩
  obtain ⟨c, hc⟩ := peel _ h1
  have h2 := eq_zero_of_l1 (y := y - Heat.step a - Heat.step c) (by omega)
  rw [sub_sub, sub_eq_zero] at h2
  exact ⟨(some a, some c), h2.symm⟩

/-! ## Counting words -/

lemma card_same_axis (s t : Fin g) (hst : s ≠ t) :
    open Classical in
    (Finset.univ.filter fun v : Fin g → Fin b × Bool => (v s).1 = (v t).1).card
      ≤ (2 * b) ^ (g - 1) * 2 := by
  classical
  refine (Finset.card_le_card_of_injOn
    (t := (Finset.univ : Finset (({k : Fin g // k ≠ t} → Fin b × Bool) × Bool)))
    (fun v => (fun k => v k.1, (v t).2)) (fun _ _ => Finset.mem_univ _) ?_).trans (le_of_eq ?_)
  · intro v hv v' hv' e
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hv hv'
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    have hne : ∀ k, k ≠ t → v k = v' k := fun k hk => congrFun e1 ⟨k, hk⟩
    funext k
    rcases eq_or_ne k t with rfl | hk
    · refine Prod.ext ?_ e2
      rw [← hv.2, ← hv'.2, hne s hst]
    · exact hne k hk
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, mul_comm b 2]

lemma card_close_small (h3 : 3 ≤ g) (h9 : g ≤ 9) :
    open Classical in
    (Finset.univ.filter fun v : Fin g → Fin b × Bool => l1 (Heat.ep v) ≤ 2).card
      ≤ 81 * ((2 * b) ^ (g - 1) * 2) := by
  classical
  set P := (Finset.univ : Finset (Fin g × Fin g)).filter fun p => p.1 ≠ p.2 with hP
  have hsub : (Finset.univ.filter fun v : Fin g → Fin b × Bool => l1 (Heat.ep v) ≤ 2)
      ⊆ P.biUnion fun p => Finset.univ.filter fun v => (v p.1).1 = (v p.2).1 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have : ¬∀ s t, (v s).1 = (v t).1 → s = t := fun h => by
      have := l1_of_distinct v h
      omega
    simp only [not_forall] at this
    obtain ⟨s, t, e, hst⟩ := this
    exact Finset.mem_biUnion.2 ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ((2 * b) ^ (g - 1) * 2) fun p hp =>
    card_same_axis p.1 p.2 (Finset.mem_filter.1 hp).2).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul h9 h9

lemma card_close_large (hH : HeatPiece) (hb : 1 ≤ b) (h10 : 10 ≤ g) :
    open Classical in
    (Finset.univ.filter fun v : Fin g → Fin b × Bool => l1 (Heat.ep v) ≤ 2).card * (2 * b) ^ 5
      ≤ (2 * b + 1) ^ 2 * (945 * (2 * b) ^ g) := by
  classical
  have hsub : (Finset.univ.filter fun v : Fin g → Fin b × Bool => l1 (Heat.ep v) ≤ 2)
      ⊆ (Finset.univ : Finset (Option (Fin b × Bool) × Option (Fin b × Bool))).biUnion
        fun p => Finset.univ.filter fun v => pos v g = ostep p.1 + ostep p.2 := by
    intro v hv
    obtain ⟨p, hp⟩ := ball_two _ (Finset.mem_filter.1 hv).2
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Heat.pos_length, hp]⟩⟩
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (945 * (2 * b) ^ g) fun p _ => ?_).trans (le_of_eq ?_)
  · exact hH b hb 5 g _ h10
  · rw [smul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring

/-! ## The bound at one gap -/

/-- The bound for the probability of the bad event at gap `g`. -/
noncomputable def c (b g : ℕ) : ℝ :=
  if g = 1 then 0 else if g = 2 then 1 / (2 * b) else if g < 10 then 81 / b else 266 / b ^ 3

lemma card_bad (hH : HeatPiece) (hb : 1 ≤ b) (hg : 1 ≤ g) :
    open Classical in
    ((Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v).card : ℝ)
      ≤ c b g * (2 * b) ^ g := by
  classical
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  unfold c
  split_ifs with h1 h2 h10
  · have : (Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun v _ hv => ?_
      rcases hv with h | ⟨h, -⟩
      · have := l1_of_distinct v fun s t _ => Fin.ext (by omega)
        rw [h] at this
        simp [l1] at this
        omega
      · omega
    simp [this]
  · have h : (Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v).card * (2 * b) ^ 1
        ≤ (2 * 1 - 1)‼ * (2 * b) ^ g := by
      refine le_trans (le_of_eq ?_) (hH b hb 1 g 0 (by omega))
      congr 2
      refine Finset.filter_congr fun v _ => ?_
      rw [Heat.pos_length]
      exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩
    rw [show (2 * 1 - 1)‼ = 1 from rfl, one_mul, pow_one] at h
    have hR : ((Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v).card : ℝ)
        * (2 * b) ≤ (2 * b) ^ g := by exact_mod_cast h
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hR
  all_goals
    have hsub : (Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v).card
        ≤ (Finset.univ.filter fun v : Fin g → Fin b × Bool => l1 (Heat.ep v) ≤ 2).card := by
      refine Finset.card_le_card fun v hv => ?_
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, hv.2.elim (fun h => ?_) And.right⟩
      simp [h, l1]
  · have h := hsub.trans (card_close_small (b := b) (g := g) (by omega) (by omega))
    have hR : ((Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v).card : ℝ)
        ≤ 81 * ((2 * b) ^ (g - 1) * 2) := by exact_mod_cast h
    refine hR.trans (le_of_eq ?_)
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  · have h := (Nat.mul_le_mul_right _ hsub).trans
      (card_close_large (b := b) (g := g) hH hb (by omega))
    have hR : ((Finset.univ.filter fun v : Fin g → Fin b × Bool => BadWord v).card : ℝ)
        * (2 * b) ^ 5 ≤ (2 * b + 1) ^ 2 * (945 * (2 * b) ^ g) := by exact_mod_cast h
    have h3 : (2 * (b : ℝ) + 1) ^ 2 ≤ 9 * b ^ 2 := by nlinarith
    refine le_of_mul_le_mul_right (a := (2 * (b : ℝ)) ^ 5) (hR.trans ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    have e : 266 / (b : ℝ) ^ 3 * (2 * b) ^ g * (2 * b) ^ 5
        = (8512 * b ^ 2) * (2 * b) ^ g := by
      field_simp
      ring
    rw [e]
    have : (0 : ℝ) ≤ b ^ 2 * (2 * b) ^ g := by positivity
    nlinarith

end ShortGood

end ArwThreshold
