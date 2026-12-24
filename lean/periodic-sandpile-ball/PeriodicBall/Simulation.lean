import PeriodicBall.Root

/-!
# Periodic sandpiles with a ball as limit: the heights of the simulation

Row 9 (lines 329-349, 361-363 and 528-534 of the text named in `Root.lean`). The neighbours of a
vertex of each of the three types are listed as the image of a finite type under an injective map.
Sums over the neighbours and the degrees follow, then the heights for the counts of (eq:encode). No
property of a run is used, only the counts `F`, so the heights hold for every integer function `F`.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

noncomputable section

namespace Simulation

variable {d : ℕ}

/-! ## Directions -/

theorem opp_opp (i : Dir d) : opp (opp i) = i := by simp [opp]

theorem opp_ne (i : Dir d) : opp i ≠ i := by
  intro h
  have h2 := congrArg Prod.snd h
  simp [opp] at h2

theorem step_opp (i : Dir d) : step (opp i) = -step i := by
  obtain ⟨j, s⟩ := i
  cases s <;> simp [step, opp, Pi.single_neg]

theorem step_ne_zero (i : Dir d) : step i ≠ 0 := by
  obtain ⟨j, s⟩ := i
  intro h
  have h1 := congrFun h j
  cases s <;> simp [step] at h1

theorem step_injective : Function.Injective (step (d := d)) := by
  rintro ⟨j, s⟩ ⟨j', s'⟩ h
  have h1 := congrFun h j
  by_cases hj : j = j'
  · subst hj
    cases s <;> cases s' <;> first | rfl | (exfalso; norm_num [step] at h1)
  · exfalso
    cases s <;> cases s' <;> simp [step, hj] at h1

theorem card_label : Fintype.card (Label d) = 6 * d := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

theorem card_directions : Fintype.card (Dir d) = 2 * d := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-! ## The neighbours -/

/-- The neighbours of the hub. -/
def hubNbr (x : Cell d) : (Dir d × Label d) ⊕ (Dir d × Label d × Dir d) → Vertex d
  | .inl p => (x, .A p.1 p.2)
  | .inr p => (x, .B p.1 p.2.1 p.2.2)

/-- The neighbours of the detector `A_i(x, l)`. -/
def detNbr (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (l : Label d) :
    Unit ⊕ {b // (Γ.G i).Adj l b} ⊕ (Label d × Dir d) ⊕ Dir d → Vertex d
  | .inl _ => (x, .H)
  | .inr (.inl b) => (x, .A i b.1)
  | .inr (.inr (.inl p)) => (x, .B i p.1 p.2)
  | .inr (.inr (.inr s)) => (x + step s, .B (opp s) l i)

/-- The neighbours of the transmitter `B_i(x, l, j)`. -/
def traNbr (x : Cell d) (i : Dir d) (l : Label d) (j : Dir d) :
    Unit ⊕ Label d ⊕ ({b // b ≠ l} × Dir d) ⊕ Dir d → Vertex d
  | .inl _ => (x, .H)
  | .inr (.inl b) => (x, .A i b)
  | .inr (.inr (.inl p)) => (x, .B i p.1.1 p.2)
  | .inr (.inr (.inr s)) => (x + step s, if s = i then .A j l else .B (opp i) l j)

theorem hubNbr_injective (x : Cell d) : Function.Injective (hubNbr x) := by
  rintro (⟨i, l⟩ | ⟨i, l, j⟩) (⟨i', l'⟩ | ⟨i', l', j'⟩) h <;> first
    | (exfalso; simp [hubNbr] at h; done)
    | simpa [hubNbr] using h

theorem detNbr_injective (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (l : Label d) :
    Function.Injective (detNbr Γ x i l) := by
  rintro (_ | ⟨b, hb⟩ | ⟨b, j⟩ | s) (_ | ⟨b', hb'⟩ | ⟨b', j'⟩ | s') h <;> first
    | rfl
    | (exfalso; have h1 := congrArg Prod.fst h; simp [detNbr, step_ne_zero] at h1; done)
    | (exfalso; simp [detNbr] at h; done)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
        (step_injective (add_left_cancel (show x + step s = x + step s' from congrArg Prod.fst h)))
    | simpa [detNbr] using h

theorem traNbr_injective (x : Cell d) (i : Dir d) (l : Label d) (j : Dir d) :
    Function.Injective (traNbr x i l j) := by
  rintro (_ | b | ⟨⟨b, hb⟩, j₁⟩ | s) (_ | b' | ⟨⟨b', hb'⟩, j₁'⟩ | s') h <;> first
    | rfl
    | (exfalso; have h1 := congrArg Prod.fst h; simp [traNbr, step_ne_zero] at h1; done)
    | (exfalso; simp [traNbr] at h; done)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
        (step_injective (add_left_cancel (show x + step s = x + step s' from congrArg Prod.fst h)))
    | simpa [traNbr] using h

theorem neighborSet_hub (Γ : DetectorGraphs d) (x : Cell d) :
    (graph Γ).neighborSet (x, .H) = Set.range (hubNbr x) := by
  ext w
  rw [SimpleGraph.mem_neighborSet, graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · cases h with
      | hub _ k hk =>
        cases k with
        | H => exact absurd rfl hk
        | A i l => exact ⟨.inl (i, l), rfl⟩
        | B i l j => exact ⟨.inr (i, l, j), rfl⟩
    · cases h with
      | hub _ _ hk => exact absurd rfl hk
  · rintro ⟨⟨i, l⟩ | ⟨i, l, j⟩, rfl⟩
    · exact ⟨by simp [hubNbr], .inl (.hub x _ (by simp))⟩
    · exact ⟨by simp [hubNbr], .inl (.hub x _ (by simp))⟩

theorem neighborSet_detector (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (l : Label d) :
    (graph Γ).neighborSet (x, .A i l) = Set.range (detNbr Γ x i l) := by
  ext w
  rw [SimpleGraph.mem_neighborSet, graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · cases h with
      | detectorTransmitter _ _ _ b j => exact ⟨.inr (.inr (.inl (b, j))), rfl⟩
      | detectors _ _ _ b h => exact ⟨.inr (.inl ⟨b, h⟩), rfl⟩
    · cases h with
      | hub _ _ hk => exact ⟨.inl (), rfl⟩
      | detectors _ _ b _ h => exact ⟨.inr (.inl ⟨b, h.symm⟩), rfl⟩
      | toDetector y s _ _ =>
        exact ⟨.inr (.inr (.inr (opp s))), by simp [detNbr, step_opp, opp_opp]⟩
  · rintro ⟨_ | ⟨b, hb⟩ | ⟨b, j⟩ | s, rfl⟩
    · exact ⟨by simp [detNbr], .inr (.hub x _ (by simp))⟩
    · exact ⟨by simpa [detNbr] using hb.ne, .inl (.detectors x i l b hb)⟩
    · exact ⟨by simp [detNbr], .inl (.detectorTransmitter x i l b j)⟩
    · have h := Edge.toDetector (Γ := Γ) (x + step s) (opp s) l i
      rw [step_opp, add_neg_cancel_right] at h
      exact ⟨by simp [detNbr], .inr h⟩

theorem neighborSet_transmitter (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (l : Label d)
    (j : Dir d) : (graph Γ).neighborSet (x, .B i l j) = Set.range (traNbr x i l j) := by
  ext w
  rw [SimpleGraph.mem_neighborSet, graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · cases h with
      | transmitters _ _ _ b _ j' h => exact ⟨.inr (.inr (.inl (⟨b, h.symm⟩, j'))), rfl⟩
      | toDetector x i l j => exact ⟨.inr (.inr (.inr i)), by simp [traNbr]⟩
      | across x i l j s hs => exact ⟨.inr (.inr (.inr s)), by simp [traNbr, hs]⟩
    · cases h with
      | hub _ _ hk => exact ⟨.inl (), rfl⟩
      | detectorTransmitter _ _ b _ _ => exact ⟨.inr (.inl b), rfl⟩
      | transmitters _ _ b _ j' _ h => exact ⟨.inr (.inr (.inl (⟨b, h⟩, j'))), rfl⟩
      | across y i' _ _ s hs =>
        have h2 : opp s ≠ opp i' := fun h => hs (by simpa [opp_opp] using congrArg opp h)
        exact ⟨.inr (.inr (.inr (opp s))), by simp [traNbr, h2, step_opp, opp_opp]⟩
  · rintro ⟨_ | b | ⟨⟨b, hb⟩, j'⟩ | s, rfl⟩
    · exact ⟨by simp [traNbr], .inr (.hub x _ (by simp))⟩
    · exact ⟨by simp [traNbr], .inr (.detectorTransmitter x i b l j)⟩
    · exact ⟨by simp [traNbr, hb.symm], .inl (.transmitters x i l b j j' hb.symm)⟩
    · by_cases hs : s = i
      · subst hs
        exact ⟨by simp [traNbr],
          .inl (by simpa [traNbr] using Edge.toDetector (Γ := Γ) x _ l j)⟩
      · exact ⟨by simp [traNbr, hs, (opp_ne i).symm],
          .inl (by simpa [traNbr, hs] using Edge.across (Γ := Γ) x i l j s hs)⟩

theorem neighborSet_finite (Γ : DetectorGraphs d) (v : Vertex d) :
    ((graph Γ).neighborSet v).Finite := by
  obtain ⟨x, _ | ⟨i, l⟩ | ⟨i, l, j⟩⟩ := v
  · rw [neighborSet_hub]; exact Set.finite_range _
  · rw [neighborSet_detector]; exact Set.finite_range _
  · rw [neighborSet_transmitter]; exact Set.finite_range _

/-! ## Sums over the neighbours -/

instance (Γ : DetectorGraphs d) (i : Dir d) (l : Label d) :
    Fintype {b // (Γ.G i).Adj l b} := Fintype.ofFinite _

theorem sum_hub (Γ : DetectorGraphs d) (f : Vertex d → ℤ) (x : Cell d) :
    ∑ᶠ w ∈ (graph Γ).neighborSet (x, .H), f w =
      ∑ p : Dir d × Label d, f (x, .A p.1 p.2) +
        ∑ p : Dir d × Label d × Dir d, f (x, .B p.1 p.2.1 p.2.2) := by
  rw [neighborSet_hub, finsum_mem_range (hubNbr_injective x), finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type]
  rfl

theorem sum_detector (Γ : DetectorGraphs d) (f : Vertex d → ℤ) (x : Cell d) (i : Dir d)
    (l : Label d) :
    ∑ᶠ w ∈ (graph Γ).neighborSet (x, .A i l), f w =
      f (x, .H) + (∑ b : {b // (Γ.G i).Adj l b}, f (x, .A i b.1) +
        (∑ p : Label d × Dir d, f (x, .B i p.1 p.2) +
          ∑ s : Dir d, f (x + step s, .B (opp s) l i))) := by
  rw [neighborSet_detector, finsum_mem_range (detNbr_injective Γ x i l), finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem sum_transmitter (Γ : DetectorGraphs d) (f : Vertex d → ℤ) (x : Cell d) (i : Dir d)
    (l : Label d) (j : Dir d) :
    ∑ᶠ w ∈ (graph Γ).neighborSet (x, .B i l j), f w =
      f (x, .H) + (∑ b : Label d, f (x, .A i b) +
        (∑ p : {b // b ≠ l} × Dir d, f (x, .B i p.1.1 p.2) +
          ∑ s : Dir d, f (x + step s, if s = i then .A j l else .B (opp i) l j))) := by
  rw [neighborSet_transmitter, finsum_mem_range (traNbr_injective x i l j),
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  rfl

theorem card_adj (Γ : DetectorGraphs d) (i : Dir d) (l : Label d) :
    Fintype.card {b // (Γ.G i).Adj l b} = idx i := by
  rw [← Nat.card_eq_fintype_card]
  exact Γ.regular i l

theorem card_ne (l : Label d) : (Fintype.card {b // b ≠ l} : ℤ) = 6 * d - 1 := by
  have h : 0 < Fintype.card (Label d) := Fintype.card_pos_iff.2 ⟨l⟩
  have h1 : Fintype.card {b // b ≠ l} = Fintype.card (Label d) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [card_label] at h h1
  omega

/-! ## The degrees -/

theorem deg_hub (Γ : DetectorGraphs d) (x : Cell d) : deg Γ (x, .H) = bigD d := by
  rw [deg, neighborSet_hub, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (hubNbr_injective x),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod (Dir d) (Label d × Dir d),
    Fintype.card_prod (Label d) (Dir d), Fintype.card_prod (Dir d) (Label d), card_label,
    card_directions, bigD]
  ring

theorem deg_detector (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (l : Label d) :
    deg Γ (x, .A i l) = bigK d + 1 + idx i := by
  rw [deg, neighborSet_detector, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (detNbr_injective Γ x i l), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, card_adj, Fintype.card_prod, card_label,
    card_directions, Fintype.card_unit, bigK]
  ring

theorem deg_transmitter (Γ : DetectorGraphs d) (x : Cell d) (i : Dir d) (l : Label d)
    (j : Dir d) : (deg Γ (x, .B i l j) : ℤ) = bigK d + 4 * d + 1 := by
  rw [deg, neighborSet_transmitter, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (traNbr_injective x i l j), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod {b // b ≠ l} (Dir d),
    card_label, card_directions, Fintype.card_unit, bigK]
  push_cast
  rw [card_ne]
  ring

/-! ## The counts of one cell -/

theorem sum_range_bits (m : ℤ) (hm : 0 ≤ m) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((if 2 * (j : ℤ) + 1 < m then (1 : ℤ) else 0) +
      if 2 * (j : ℤ) < m then 1 else 0) = min m (2 * n) := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    split_ifs <;> omega

theorem emod_bounds (hd : 0 < d) (p : ℤ) : 0 ≤ p % (2 * d : ℤ) ∧ p % (2 * d : ℤ) < 2 * d :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem sum_bitR (hd : 0 < d) (p : ℤ) : ∑ i : Dir d, bitR p i = p % (2 * d : ℤ) := by
  obtain ⟨h0, h1⟩ := emod_bounds hd p
  have h2 : ∑ i : Dir d, bitR p i = ∑ j : Fin d,
      (fun j : ℕ => (if 2 * (j : ℤ) + 1 < p % (2 * d : ℤ) then (1 : ℤ) else 0) +
        if 2 * (j : ℤ) < p % (2 * d : ℤ) then 1 else 0) j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp [bitR, idx]
  have h3 := sum_range_bits _ h0 d
  rw [Finset.sum_range] at h3
  rw [h2]
  exact h3.trans (min_eq_left h1.le)

theorem sum_sent (hd : 0 < d) (p : ℤ) : ∑ i : Dir d, sent p i = p := by
  simp only [sent]
  rw [Finset.sum_add_distrib, sum_bitR hd, Finset.sum_const, Finset.card_univ, card_directions,
    nsmul_eq_mul]
  push_cast
  exact Int.mul_ediv_add_emod p (2 * d)

theorem bitR_bounds (p : ℤ) (i : Dir d) : 0 ≤ bitR p i ∧ bitR p i ≤ 1 := by
  unfold bitR
  split_ifs <;> simp

theorem abs_sent_sub (p : ℤ) (i j : Dir d) : |sent p i - sent p j| ≤ 1 := by
  have h1 := bitR_bounds p i
  have h2 := bitR_bounds p j
  unfold sent
  rw [abs_le]
  constructor <;> linarith

/-! ## The heights -/

theorem chips_hub (hd : 0 < d) (Γ : DetectorGraphs d) (σ : Vertex d → ℤ) (t F : Cell d → ℤ)
    (x : Cell d) : chips Γ σ (encode t F) (x, .H) =
      σ (x, .H) + 6 * d * (2 * d + 1) * F x - bigD d * (t x + full F x) := by
  have h1 : ∑ p : Dir d × Label d, sent (F x) p.1 = 6 * d * F x := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_label, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_sent hd]
    push_cast
    ring
  have h2 : ∑ p : Dir d × Label d × Dir d, sent (F x) p.1 = 12 * d ^ 2 * F x := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod (Label d) (Dir d),
      card_label, card_directions, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_sent hd]
    push_cast
    ring
  rw [chips, sum_hub, deg_hub]
  simp only [encode]
  rw [h1, h2]
  ring

theorem chips_detector (Γ : DetectorGraphs d) (σ : Vertex d → ℤ) (t F : Cell d → ℤ)
    (x : Cell d) (i : Dir d) (l : Label d) : chips Γ σ (encode t F) (x, .A i l) =
      σ (x, .A i l) + t x + full F x + ∑ s : Dir d, sent (F (x + step s)) (opp s) -
        (2 * d + 1) * sent (F x) i := by
  rw [chips, sum_detector, deg_detector]
  simp only [encode]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, card_adj,
    Fintype.card_prod, card_label, card_directions, nsmul_eq_mul, nsmul_eq_mul, bigK]
  push_cast
  ring

theorem chips_transmitter (Γ : DetectorGraphs d) (σ : Vertex d → ℤ) (t F : Cell d → ℤ)
    (x : Cell d) (i : Dir d) (l : Label d) (j : Dir d) :
    chips Γ σ (encode t F) (x, .B i l j) =
      σ (x, .B i l j) + t x + full F x +
        ∑ s : Dir d, sent (F (x + step s)) (if s = i then j else opp i) -
        (2 * d + 1) * sent (F x) i := by
  have h : ∀ s : Dir d,
      encode t F (x + step s, if s = i then .A j l else .B (opp i) l j) =
        sent (F (x + step s)) (if s = i then j else opp i) := by
    intro s
    split_ifs <;> rfl
  rw [chips, sum_transmitter, deg_transmitter]
  simp only [h]
  simp only [encode]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod {b // b ≠ l} (Dir d), card_label, card_directions, nsmul_eq_mul,
    nsmul_eq_mul, bigK]
  push_cast
  rw [card_ne]
  ring

end Simulation

open Simulation

/-- **Row 9**, without a hypothesis: the neighbours are listed above from the definition of the
edges, and of the rule only the counts are used. -/
theorem row09_holds : Row09 := by
  intro d hd2 Γ a F
  have hd : 0 < d := by omega
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hdiv : ∀ x, 2 * (d : ℤ) * full F x + F x % (2 * d : ℤ) = F x := fun x =>
    Int.mul_ediv_add_emod (F x) (2 * d)
  have hsent : ∀ x i, sent (F x) i = full F x + bitR (F x) i := fun _ _ => rfl
  have hub : ∀ x, chips Γ (cellInput a) (encode 0 F) (x, .H) =
      6 * d * (2 * d + 1) * (F x % (2 * d : ℤ)) := by
    intro x
    have h0 : cellInput a (x, .H) = 0 := by simp [cellInput]
    rw [chips_hub hd, h0, bigD, Pi.zero_apply]
    push_cast
    linear_combination (-(6 * (d : ℤ) * (2 * d + 1))) * hdiv x
  have det : ∀ (x : Cell d) (i : Dir d) (l : Label d),
      chips Γ (cellInput a) (encode 0 F) (x, .A i l) =
        height a F x + F x % (2 * d : ℤ) - (2 * d + 1) * bitR (F x) i := by
    intro x i l
    have h0 : cellInput a (x, .A i l) = a x := by simp [cellInput]
    rw [chips_detector, h0, Pi.zero_apply, hsent, height]
    linear_combination (-1 : ℤ) * hdiv x
  have tra : ∀ (x : Cell d) (i : Dir d) (l : Label d) (j : Dir d),
      |chips Γ (cellInput a) (encode 0 F) (x, .B i l j) -
        (height a F x + F x % (2 * d : ℤ) - (2 * d + 1) * bitR (F x) i)| ≤ 2 * d := by
    intro x i l j
    have h0 : cellInput a (x, .B i l j) = a x := by simp [cellInput]
    have h1 : chips Γ (cellInput a) (encode 0 F) (x, .B i l j) -
        (height a F x + F x % (2 * d : ℤ) - (2 * d + 1) * bitR (F x) i) =
        ∑ s : Dir d, (sent (F (x + step s)) (if s = i then j else opp i) -
          sent (F (x + step s)) (opp s)) := by
      rw [Finset.sum_sub_distrib, chips_transmitter, h0, Pi.zero_apply, hsent, height]
      linear_combination (-1 : ℤ) * hdiv x
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun s _ => abs_sent_sub _ _ _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, card_directions, nsmul_eq_mul]
    push_cast
    linarith
  refine ⟨hub, det, tra, ?_, ?_⟩
  · intro n
    funext ⟨x, k⟩
    have h0 : ∀ k : Kind d, k ≠ .H → source ((0 : Cell d), .H) (bigD d * n) (x, k) = 0 := by
      intro k hk
      exact Pi.single_eq_of_ne (fun h => hk (congrArg Prod.snd h)) _
    cases k with
    | H =>
      have h1 : source ((0 : Cell d), .H) (bigD d * n) (x, .H) = bigD d * point n x := by
        by_cases hx : x = 0
        · subst hx
          simp [source, point]
        · have h2 : ((x, .H) : Vertex d) ≠ (0, .H) := fun h => hx (congrArg Prod.fst h)
          simp [source, point, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne h2]
      rw [chips_hub hd, chips_hub hd, h1]
      simp only [cellInput, Pi.zero_apply, if_true]
      ring
    | A i l =>
      rw [chips_detector, chips_detector, h0 _ (by simp)]
      simp [cellInput]
    | B i l j =>
      rw [chips_transmitter, chips_transmitter, h0 _ (by simp)]
      simp [cellInput]
  · rintro hF ⟨x, k⟩
    have hx := hF.stop x
    obtain ⟨hr0, hr1⟩ := emod_bounds hd (F x)
    cases k with
    | H =>
      rw [hub, deg_hub, bigD]
      push_cast
      have h : 0 < 6 * (d : ℤ) * (2 * d + 1) * (2 * d - F x % (2 * d : ℤ)) := by
        apply mul_pos
        · positivity
        · linarith
      linarith [h, show 6 * (d : ℤ) * (2 * d + 1) * (2 * d - F x % (2 * d : ℤ)) =
        12 * d ^ 2 * (2 * d + 1) - 6 * d * (2 * d + 1) * (F x % (2 * d : ℤ)) by ring]
    | A i l =>
      rw [det, deg_detector]
      push_cast
      have hi : (0 : ℤ) ≤ idx i := by positivity
      unfold bitR
      split_ifs with h
      · linarith
      · linarith
    | B i l j =>
      have h1 := (abs_le.1 (tra x i l j)).2
      have h2 := mul_nonneg (show (0 : ℤ) ≤ 2 * d + 1 by positivity) (bitR_bounds (F x) i).1
      rw [deg_transmitter]
      linarith

/-- **Row 9** in the form of the plan. Rows 7 and 8 are not needed. -/
theorem row09_of (_h7 : Row07) (_h8 : Row08) : Row09 := row09_holds

end

end LaplacianGrowth.PeriodicBall
