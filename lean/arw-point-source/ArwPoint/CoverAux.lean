/-
The local events of the covering of a long empty path: they depend on the instructions of a cube.
Also the facts about odometers of finite sets which are needed to pass from an arbitrary domain to
a finite one.
-/
import ArwPoint.PiecesB
import ArwPoint.BoxFinite
import ArwPoint.CapStab
import ArwPoint.CapIndep
import ArwPoint.StabCongr

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

lemma mem_nbox_iff (c w : Site d) (r : ℕ) :
    w ∈ nbox c r ↔ ∀ i, c i - r ≤ w i ∧ w i ≤ c i + r := by
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Almost surely every list of instructions has infinitely many jumps and every finite set has a
finite odometer, for all initial configurations at once. -/
lemma ae_odoV_finite [NeZero d] (hbf : BoxFiniteC) (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ins ∂instrMeasure d lam, (∀ y, {j | ins y j ≠ none}.Infinite) ∧
      ∀ (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d), odoV d V (h, ins) x ≠ ⊤ := by
  have h1 : ∀ᵐ ins ∂instrMeasure d lam, ∀ (V : Finset (Site d)) (g : Site d →₀ ℕ),
      (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (⇑g, ins) x ≠ ⊤ :=
    ae_all_iff.2 fun V => ae_all_iff.2 fun g => hbf d hd lam hlam V g
  filter_upwards [h1] with ins h
  refine ⟨(h ∅ 0).1, fun V g x => ?_⟩
  set g' : Site d →₀ ℕ := Finsupp.onFinset V (fun y => if y ∈ V then g y else 0)
    fun y hy => by
      by_contra hV
      simp [hV] at hy with hg'
  have e : odoV d V (g, ins) x = odoV d V (⇑g', ins) x :=
    odoV_congr_on V (g, ins) (⇑g', ins) (fun y hy => ⟨by simp [g', hy], rfl⟩) x
  rw [e]
  exact (h V g').2 x

/-- The number of jumps grows with the finite set. -/
lemma jumps_mono_finset [NeZero d] (lam : ℝ) {Q W : Finset (Site d)} (hQW : Q ⊆ W)
    (h : Site d → ℕ) (ins : Site d → ℕ → Instr d) (x : Site d)
    (hfin : odoV d W (h, ins) x ≠ ⊤) :
    (arwModel d lam).jumps Q h ins x ≤ (arwModel d lam).jumps W h ins x := by
  have hle : odoV d Q (h, ins) x ≤ odoV d W (h, ins) x := odoV_mono hQW (h, ins) x
  have hQ : odoV d Q (h, ins) x ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  change (if odoV d Q (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d Q (h, ins) x).toNat : ℕ∞))
    ≤ if odoV d W (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d W (h, ins) x).toNat : ℕ∞)
  rw [ite_eq_right hQ, ite_eq_right hfin, Nat.cast_le]
  unfold jumpsOut
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono (ENat.toNat_le_toNat hle hfin)))

/-- A single finite set attains the odometer of `V` at all points of a finite set on which that
odometer is bounded. -/
lemma exists_finset_odoIn [NeZero d] (lam : ℝ) (V : Set (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d)
    (hfin : ∀ (Q : Finset (Site d)) (x : Site d), odoV d Q (h, ins) x ≠ ⊤)
    (F : Finset (Site d)) (hF : (F : Set (Site d)) ⊆ V) (T : ℕ)
    (hT : ∀ y ∈ F, odoIn (arwModel d lam) V h ins y ≤ (T : ℕ∞)) :
    ∃ W : Finset (Site d), F ⊆ W ∧ (W : Set (Site d)) ⊆ V ∧
      ∀ y ∈ F, (arwModel d lam).jumps W h ins y = odoIn (arwModel d lam) V h ins y := by
  have hQ : ∀ y, ∃ Q : Finset (Site d), (Q : Set (Site d)) ⊆ V ∧
      (y ∈ F → (arwModel d lam).jumps Q h ins y = odoIn (arwModel d lam) V h ins y) := by
    intro y
    by_cases hy : y ∈ F
    · have e : odoIn (arwModel d lam) V h ins y
          = ⨆ Q : {Q : Finset (Site d) // (Q : Set (Site d)) ⊆ V},
              (arwModel d lam).jumps Q.1 h ins y := by
        unfold odoIn
        exact iSup_subtype'
      have : Nonempty {Q : Finset (Site d) // (Q : Set (Site d)) ⊆ V} := ⟨⟨∅, by simp⟩⟩
      have hlt := (e ▸ hT y hy).trans_lt (ENat.natCast_lt_top T)
      obtain ⟨Q, hQ⟩ := ENat.exists_eq_iSup_of_lt_top hlt
      exact ⟨Q.1, Q.2, fun _ => hQ.trans e.symm⟩
    · exact ⟨∅, by simp, fun h => absurd h hy⟩
  choose Q hQV hQe using hQ
  have hW : ((F ∪ F.biUnion Q : Finset (Site d)) : Set (Site d)) ⊆ V := by
    rw [Finset.coe_union, Finset.coe_biUnion]
    exact Set.union_subset hF (Set.iUnion₂_subset fun y _ => hQV y)
  refine ⟨F ∪ F.biUnion Q, Finset.subset_union_left, hW, fun y hy => le_antisymm ?_ ?_⟩
  · exact le_iSup₂_of_le (F ∪ F.biUnion Q) hW le_rfl
  · rw [← hQe y hy]
    exact jumps_mono_finset lam ((Finset.subset_biUnion_of_mem Q hy).trans
      Finset.subset_union_right) h ins y (hfin _ y)

/-- An event of the pair (particles, instructions) in a cube about `0`, read at rate `0` in the
cube about `z`, depends on the instructions there. -/
lemma dependsOn_shift [NeZero d] (lam : ℝ) (z : Site d) (r b : ℕ) (hrb : r ≤ b)
    (B : Set ((Site d → ℕ) × (Site d → ℕ → Instr d))) (hB : MeasurableSet B)
    (hloc : LocalOn (arwModel d lam) (nbox (0 : Site d) r) B) :
    DependsOn (nbox z b)
      ((fun ins : Site d → ℕ → Instr d => ((0 : Site d → ℕ), fun y => ins (y + z))) ⁻¹' B) := by
  refine ⟨hB.preimage (measurable_const.prodMk
    (Measurable.of_eval fun y => measurable_pi_apply _)), fun ω ω' h => ?_⟩
  refine hloc (0, fun y => ω (y + z)) (0, fun y => ω' (y + z)) fun y hy => ⟨rfl, h _ ?_⟩
  rw [mem_nbox_iff] at hy ⊢
  intro i
  have := hy i
  simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
  omega

lemma dependsOn_DKEvent (K : ℕ) (x : Site d) (b : ℕ) (hb : K ^ 2 ≤ b) :
    DependsOn (nbox x b) (DKEvent d K x) := by
  refine ⟨measurableSet_le measurable_const (measurable_capJumps _ _ _ _), fun ω ω' h => ?_⟩
  have hsub : ∀ y ∈ nbox x (K ^ 2), ω y = ω' y := fun y hy => by
    refine h y ?_
    rw [mem_nbox_iff] at hy ⊢
    intro i
    have := hy i
    omega
  have hx : x ∈ nbox x (K ^ 2) := by
    rw [mem_nbox_iff]
    intro i
    omega
  have hcount : ∀ ω ω' : Site d → ℕ → Instr d, (∀ y ∈ nbox x (K ^ 2), ω y = ω' y) →
      capCount d (nbox x (K ^ 2)) K (dkInput d K x, ω) x
        ≤ capCount d (nbox x (K ^ 2)) K (dkInput d K x, ω') x := by
    intro ω ω' h
    refine iSup₂_le fun l hl => ?_
    have hmem : ∀ a ∈ l, a ∈ nbox x (K ^ 2) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      exact (hl.1 i hi).1
    refine le_iSup₂_of_le l (capLegal_congr (fun y i hi => ?_) hl) le_rfl
    rw [h y (hmem y (List.count_pos_iff.1 (Nat.zero_lt_of_lt hi)))]
  have e : capJumps d (nbox x (K ^ 2)) K (dkInput d K x, ω) x
      = capJumps d (nbox x (K ^ 2)) K (dkInput d K x, ω') x := by
    unfold capJumps
    rw [le_antisymm (hcount ω ω' hsub) (hcount ω' ω fun y hy => (hsub y hy).symm)]
    unfold jumpsOut
    simp only [hsub x hx]
  change 1 ≤ capJumps d (nbox x (K ^ 2)) K (dkInput d K x, ω) x
    ↔ 1 ≤ capJumps d (nbox x (K ^ 2)) K (dkInput d K x, ω') x
  rw [e]

/-- The bound for `D_K` with `K = r^2` decays exponentially in `r`. -/
lemma scale_bound (r c1 c : ℝ) (hr : 1 ≤ r) (hc1 : 0 < c1) (hc : c ≤ c1 / 2) :
    r ^ 2 * Real.exp (-c1 * ((r ^ 2 : ℝ)) ^ ((3 : ℝ) / 2))
      ≤ 2 / c1 * Real.exp (-c * r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have e : ((r ^ 2 : ℝ)) ^ ((3 : ℝ) / 2) = r ^ 3 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0, ← Real.rpow_natCast r 3]
    norm_num
  rw [e]
  set t := r ^ 3 with ht
  have h2 : r ^ 2 ≤ t := pow_le_pow_right₀ hr (by norm_num)
  have h3 : r ≤ t := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 3 by norm_num)
  have h4 : r ^ 2 ≤ 2 / c1 * Real.exp (c1 / 2 * t) := by
    have := Real.add_one_le_exp (c1 / 2 * t)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc1]
    nlinarith [mul_le_mul_of_nonneg_right h2 hc1.le]
  have h5 : c * r ≤ c1 / 2 * t :=
    (mul_le_mul_of_nonneg_right hc hr0).trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  calc r ^ 2 * Real.exp (-c1 * t)
      ≤ 2 / c1 * Real.exp (c1 / 2 * t) * Real.exp (-c1 * t) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 2 / c1 * Real.exp (-(c1 / 2 * t)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 2 / c1 * Real.exp (-c * r) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        linarith

end ArwPoint
