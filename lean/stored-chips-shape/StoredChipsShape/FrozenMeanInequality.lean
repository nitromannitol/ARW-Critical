import StoredChipsShape.FrozenDirectionSwap

/-!
`FrozenMeanInequality` (S l.403-407): the balance of the mean numbers in the frozen process, and the
inequality for the average over two steps. Every direction is used equally often in the mean, by the
exchange of two directions at one place.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ}

/-! ### The means -/

private theorem stackLaw_prob (R : Rule) (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
  have h2 : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have h3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
  have h4 : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by unfold heightLaw; infer_instance
  unfold stackLaw
  infer_instance

section Means

variable {R : Rule} [NeZero d] {k : ℕ} {V : Finset (Site d)} {t : Site d → ℕ}

/-- The mean number of particles that `y` sends in a direction is `1 / (2d)` of the mean number of
its jumps. -/
private theorem integral_sentTo (h11 : FrozenProcessFacts) (y : Site d) (p : Fin d × Bool) :
    Integrable (fun ω : DirSt d × HtSt R d =>
        (sentTo ω.1 y (nbr y p) (frozenMade k V t ω y) : ℝ)) (stackLaw R d fun _ => 0) ∧
      ∫ ω, (sentTo ω.1 y (nbr y p) (frozenMade k V t ω y) : ℝ) ∂(stackLaw R d fun _ => 0)
        = meanJumps R d k V t y / (2 * (d : ℝ)) := by
  have hprob := stackLaw_prob R d
  obtain ⟨hA, -, hM⟩ := h11 R d k
  have hcast : ∀ ω : DirSt d × HtSt R d,
      (frozenMade k V t ω y : ℕ∞) = frozenJumps k V t ω.1 ω.2 y := fun ω =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top k)
      ((hA V t ω.1 ω.2).2.2.1 y))
  have hle : ∀ ω : DirSt d × HtSt R d, frozenMade k V t ω y ≤ k := fun ω => by
    have h := (hA V t ω.1 ω.2).2.2.1 y
    rw [← hcast ω] at h
    exact_mod_cast h
  have hmade : Measurable fun ω : DirSt d × HtSt R d => frozenMade k V t ω y :=
    (measurable_of_countable ENat.toNat).comp ((hM V t).1 y)
  let F : Fin d × Bool → ℕ → DirSt d × HtSt R d → ℝ := fun q i ω =>
    if i < frozenMade k V t ω y ∧ ω.1 y i = q then 1 else 0
  have hFm : ∀ q i, Measurable (F q i) := by
    intro q i
    have h1 : MeasurableSet {ω : DirSt d × HtSt R d | i < frozenMade k V t ω y} :=
      hmade (measurableSet_Ioi (a := i))
    have h2 : Measurable fun ω : DirSt d × HtSt R d => ω.1 y i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply y).comp measurable_fst)
    have h3 : MeasurableSet {ω : DirSt d × HtSt R d | ω.1 y i = q} :=
      h2 (measurableSet_singleton q)
    exact Measurable.ite (h1.inter h3) measurable_const measurable_const
  have hFi : ∀ q i, Integrable (F q i) (stackLaw R d fun _ => 0) := fun q i => by
    refine Integrable.of_bound (hFm q i).aestronglyMeasurable (1 : ℝ) (.of_forall fun ω => ?_)
    change ‖(if i < frozenMade k V t ω y ∧ ω.1 y i = q then (1 : ℝ) else 0)‖ ≤ 1
    split_ifs <;> simp
  have hsent : ∀ q (ω : DirSt d × HtSt R d),
      (sentTo ω.1 y (nbr y q) (frozenMade k V t ω y) : ℝ) = ∑ i ∈ Finset.range k, F q i ω :=
    fun q ω => sentTo_nbr ω.1 y q (hle ω)
  have hSi : ∀ q, Integrable (fun ω : DirSt d × HtSt R d =>
      (sentTo ω.1 y (nbr y q) (frozenMade k V t ω y) : ℝ)) (stackLaw R d fun _ => 0) := by
    intro q
    simp only [hsent]
    exact integrable_finsetSum _ fun i _ => hFi q i
  -- two directions have the same mean at every place
  have hswap : ∀ q i, ∫ ω, F q i ω ∂(stackLaw R d fun _ => 0)
      = ∫ ω, F p i ω ∂(stackLaw R d fun _ => 0) := by
    intro q i
    have hh : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
      have h3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
        unfold chainLaw; infer_instance
      unfold heightLaw
      infer_instance
    have hd : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
    have hT : MeasurePreserving (Prod.map (turn y i (Equiv.swap p q)) (id : HtSt R d → HtSt R d))
        (stackLaw R d fun _ => 0) (stackLaw R d fun _ => 0) :=
      (measurePreserving_turn y i (Equiv.swap p q)).prod (MeasurePreserving.id _)
    have hmap := integral_map (μ := stackLaw R d fun _ => 0) hT.measurable.aemeasurable (f := F q i)
      (hFm q i).aestronglyMeasurable
    rw [hT.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have hag : ∀ x l, ¬ (x = y ∧ l = i) → turn y i (Equiv.swap p q) ω.1 x l = ω.1 x l :=
      fun x l h => ite_eq_right h
    have hat : turn y i (Equiv.swap p q) ω.1 y i = Equiv.swap p q (ω.1 y i) :=
      ite_eq_left ⟨rfl, rfl⟩
    have hlt : i < frozenMade k V t (turn y i (Equiv.swap p q) ω.1, ω.2) y
        ↔ i < frozenMade k V t ω y := by
      have h1 : (frozenMade k V t (turn y i (Equiv.swap p q) ω.1, ω.2) y : ℕ∞)
          = frozenJumps k V t (turn y i (Equiv.swap p q) ω.1) ω.2 y := hcast _
      have h2 := hcast ω
      rw [← not_le, ← not_le, not_iff_not]
      constructor
      · intro h
        have h' : frozenJumps k V t (turn y i (Equiv.swap p q) ω.1) ω.2 y ≤ i := by
          rw [← h1]; exact_mod_cast h
        have := frozenJumps_le_of_agree (e := turn y i (Equiv.swap p q) ω.1) (e' := ω.1)
          (hA V t _ ω.2).1 (fun x l hxl => (hag x l hxl).symm) h'
        rw [← h2] at this
        exact_mod_cast this
      · intro h
        have h' : frozenJumps k V t ω.1 ω.2 y ≤ i := by rw [← h2]; exact_mod_cast h
        have := frozenJumps_le_of_agree (e := ω.1) (e' := turn y i (Equiv.swap p q) ω.1)
          (hA V t _ ω.2).1 hag h'
        rw [← h1] at this
        exact_mod_cast this
    have hval : turn y i (Equiv.swap p q) ω.1 y i = q ↔ ω.1 y i = p := by
      rw [hat, ← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    change (if i < frozenMade k V t (turn y i (Equiv.swap p q) ω.1, ω.2) y
        ∧ turn y i (Equiv.swap p q) ω.1 y i = q then (1 : ℝ) else 0)
      = if i < frozenMade k V t ω y ∧ ω.1 y i = p then (1 : ℝ) else 0
    simp only [hlt, hval]
  have hsame : ∀ q, ∫ ω, (sentTo ω.1 y (nbr y q) (frozenMade k V t ω y) : ℝ)
        ∂(stackLaw R d fun _ => 0)
      = ∫ ω, (sentTo ω.1 y (nbr y p) (frozenMade k V t ω y) : ℝ) ∂(stackLaw R d fun _ => 0) := by
    intro q
    simp only [hsent]
    rw [integral_finsetSum _ fun i _ => hFi q i, integral_finsetSum _ fun i _ => hFi p i]
    exact Finset.sum_congr rfl fun i _ => hswap q i
  refine ⟨hSi p, ?_⟩
  have htot : meanJumps R d k V t y = ∑ q : Fin d × Bool,
      ∫ ω, (sentTo ω.1 y (nbr y q) (frozenMade k V t ω y) : ℝ) ∂(stackLaw R d fun _ => 0) := by
    rw [← integral_finsetSum _ fun q _ => hSi q]
    unfold meanJumps
    exact integral_congr_ae (.of_forall fun ω => (sum_sentTo ω.1 y _).symm)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [htot, Finset.sum_congr rfl fun q _ => hsame q, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [eq_div_iff (mul_ne_zero two_ne_zero hd0)]
  ring

/-- The balance at a site without input: `s = P m - m`. -/
private theorem meanFinal_eq (h11 : FrozenProcessFacts) {j : Site d} (hj : j ∈ V) (ht : t j = 0) :
    meanFinal R d k V t j = nbrAvg (meanJumps R d k V t) j - meanJumps R d k V t j := by
  have hsend : ∀ q : Fin d × Bool, Integrable (fun ω : DirSt d × HtSt R d =>
        (sentTo ω.1 (nbr j q) j (frozenMade k V t ω (nbr j q)) : ℝ)) (stackLaw R d fun _ => 0) ∧
      ∫ ω, (sentTo ω.1 (nbr j q) j (frozenMade k V t ω (nbr j q)) : ℝ)
        ∂(stackLaw R d fun _ => 0) = meanJumps R d k V t (nbr j q) / (2 * (d : ℝ)) := by
    intro q
    have h := integral_sentTo (R := R) (k := k) (V := V) (t := t) h11 (nbr j q) (q.1, !q.2)
    rwa [ArwPoint.nbr_back] at h
  have hmadeI : Integrable (fun ω : DirSt d × HtSt R d => (frozenMade k V t ω j : ℝ))
      (stackLaw R d fun _ => 0) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Fin d × Bool)) fun p _ =>
      (integral_sentTo (R := R) (k := k) (V := V) (t := t) h11 j p).1
    simpa only [sum_sentTo] using h
  have hpt : ∀ ω : DirSt d × HtSt R d, (frozenFinal k V t ω j : ℝ)
      = (∑ q : Fin d × Bool, (sentTo ω.1 (nbr j q) j (frozenMade k V t ω (nbr j q)) : ℝ))
        - (frozenMade k V t ω j : ℝ) := by
    intro ω
    have h0 : ∀ y ∉ V, frozenMade k V t ω y = 0 := fun y hy =>
      (congrArg ENat.toNat (((h11 R d k).1 V t ω.1 ω.2).2.1 y hy)).trans ENat.toNat_zero
    unfold frozenFinal frozenArrived
    rw [ite_eq_left hj, ht, zero_add, deliver_eq V ω.1 h0 j]
    simp only [Int.cast_sub, Int.cast_sum, Nat.cast_sum, Int.cast_natCast]
  unfold meanFinal
  simp only [hpt]
  rw [integral_sub (integrable_finsetSum _ fun q _ => (hsend q).1) hmadeI,
    integral_finsetSum _ fun q _ => (hsend q).1, Finset.sum_congr rfl fun q _ => (hsend q).2,
    ← Finset.sum_div]
  rfl

end Means

/-! ### Sites away from the boundary -/

private theorem inside {x z : Site d} {L : ℕ} (h : supNorm (z - x) + 2 ≤ L) :
    z ∈ centred x L ∧ ¬ OnInner x L z := by
  constructor
  · simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo]
    intro i
    have h1 : (z i - x i).natAbs ≤ supNorm (z - x) :=
      Finset.le_sup (f := fun l => ((z - x) l).natAbs) (Finset.mem_univ i)
    constructor <;> omega
  · intro h1
    unfold OnInner at h1
    omega

private theorem supNorm_nbr_sub_le (x y : Site d) (p : Fin d × Bool) :
    supNorm (nbr y p - x) ≤ supNorm (y - x) + 1 := by
  refine Finset.sup_le fun l _ => ?_
  have h1 : (y l - x l).natAbs ≤ supNorm (y - x) :=
    Finset.le_sup (f := fun l => ((y - x) l).natAbs) (Finset.mem_univ l)
  have h2 : (nbr y p l - y l).natAbs ≤ 1 := by
    by_cases h : l = p.1
    · rw [h, Trap.nbr_self]
      split_ifs <;> omega
    · rw [Trap.nbr_other y p h]
      omega
  change (nbr y p l - x l).natAbs ≤ _
  omega

/-! ### The proof -/

/-- `FrozenMeanInequality` from `FrozenProcessFacts` and `PairTrap`. -/
theorem frozenMeanInequality_holds : FrozenProcessFacts → PairTrap → FrozenMeanInequality := by
  intro h11 h12 R d _ k hk x L t ht m
  have hbal : ∀ j ∈ centred x L, t j = 0 →
      meanFinal R d k (centred x L) t j = nbrAvg m j - m j := fun j hj h0 =>
    meanFinal_eq h11 hj h0
  refine ⟨hbal, fun y hy => ?_⟩
  have hzero : ∀ z, supNorm (z - x) + 2 ≤ L →
      z ∈ centred x L ∧ meanFinal R d k (centred x L) t z = nbrAvg m z - m z := fun z hz =>
    ⟨(inside hz).1, hbal z (inside hz).1
      (not_not.1 fun h => (inside hz).2 (ht z (inside hz).1 h))⟩
  obtain ⟨hyV, hsy⟩ := hzero y (by omega)
  have hnb : ∀ p, nbr y p ∈ centred x L ∧
      meanFinal R d k (centred x L) t (nbr y p) = nbrAvg m (nbr y p) - m (nbr y p) := fun p =>
    hzero _ (by have := supNorm_nbr_sub_le x y p; omega)
  set c : ℝ := (R.K 0 1).toReal / (2 * (d : ℝ)) with hc
  have htrap : ∀ p, c * m y / k ≤ (nbrAvg m y - m y) + (nbrAvg m (nbr y p) - m (nbr y p)) := by
    intro p
    have h := h12 R d k hk x L t ht y hyV (nbr y p) (hnb p).1 (Trap.adj_nbr y p)
    have h' := h.2.trans h.1
    rw [hsy, (hnb p).2] at h'
    exact h'
  have hd : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin d × Bool))) => htrap p
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_sub_distrib,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  have hPm : nbrAvg m y * (2 * (d : ℝ)) = ∑ p : Fin d × Bool, m (nbr y p) :=
    ((div_eq_iff hd.ne').1 rfl).symm
  change _ ≤ (∑ p : Fin d × Bool, nbrAvg m (nbr y p)) / (2 * (d : ℝ))
  rw [le_div_iff₀ hd]
  have e : (1 + c / k) * m y * (2 * (d : ℝ))
      = m y * (2 * (d : ℝ)) + (d : ℝ) * 2 * (c * m y / k) := by ring
  rw [e]
  linarith

end HeightStacks.Shape
