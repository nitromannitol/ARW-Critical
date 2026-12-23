import FourSectors.RateParts
import FourSectors.Entry

/-! # The limiting proportions of the four sectors

After `n` particles exactly `n` sites are occupied, the origin among them, and every other occupied site was first
entered from exactly one direction. By the four-sector theorem and the inner bound of the shape theorem, the sites first
entered from direction `d` contain all lattice points of a disk of radius `r - C log r` in the sector of `d`, up to a
bounded number of points; counting lattice points in sectors gives a lower bound for each proportion. Since the four
proportions sum to one, as do their claimed limits, the lower bounds also give upper bounds. -/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace ProportionsProofs

open EntryProofs

/-- The sites other than the origin, occupied after `n` particles, that were first entered from direction `d`. -/
def entered (d : Fin 4) (n : ℕ) : Set Z2 := {z : Z2 | (released n).σ z = 1 ∧ z ≠ 0 ∧ FirstEntry z d}

lemma mem_entered {d : Fin 4} {n : ℕ} {z : Z2} :
    z ∈ entered d n ↔ (released n).σ z = 1 ∧ z ≠ 0 ∧ FirstEntry z d := Iff.rfl

/-- No site is occupied before any particle is released. -/
lemma occ_zero : EntryProofs.occ 0 = ∅ := by
  ext x
  simp only [EntryProofs.occ, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact fun hx => absurd hx (show (0 : ℤ) ≠ 1 by norm_num)

/-- Each particle adds the site where it settles. -/
lemma occ_succ (n : ℕ) : EntryProofs.occ (n + 1) = insert (endsAt n) (EntryProofs.occ n) := by
  ext x
  simp only [EntryProofs.occ, Set.mem_setOf_eq, Set.mem_insert_iff, sigma_succ, Pi.add_apply]
  by_cases h : x = endsAt n
  · subst h
    simp [sigma_endsAt]
  · rw [Pi.single_eq_of_ne h, add_zero]
    simp [h]

/-- After `n` particles exactly `n` sites are occupied. -/
lemma occ_card (n : ℕ) : (EntryProofs.occ n).Finite ∧ (EntryProofs.occ n).ncard = n := by
  induction n with
  | zero => rw [occ_zero]; exact ⟨Set.finite_empty, Set.ncard_empty _⟩
  | succ n ih =>
    have hnot : endsAt n ∉ EntryProofs.occ n := fun h => by
      have h' : (released n).σ (endsAt n) = 1 := h
      rw [sigma_endsAt] at h'
      exact absurd h' (by norm_num)
    rw [occ_succ]
    exact ⟨ih.1.insert _, by rw [Set.ncard_insert_of_notMem hnot ih.1, ih.2]⟩

/-- The first particle settles at the origin, which stays occupied. -/
lemma zero_mem_occ {n : ℕ} (hn : 1 ≤ n) : (0 : Z2) ∈ EntryProofs.occ n := by
  have h1 : (released 1).σ 0 = 1 := by
    have h := congrFun (sigma_succ 0) 0
    have h0 := sigma_endsAt 0
    rw [endsAt_zero] at h0 h
    rw [Pi.add_apply, Pi.single_eq_same, h0] at h
    simpa using h
  have hle : (released 1).σ 0 ≤ (released n).σ 0 := sigma_mono 0 hn
  by_contra h
  have h0 : (released n).σ 0 = 0 := by
    rw [(EntryProofs.occ_spec n).1, Set.indicator_of_notMem h]
  omega

lemma entered_finite (d : Fin 4) (n : ℕ) : (entered d n).Finite :=
  (occ_card n).1.subset fun _ hz => (mem_entered.1 hz).1

lemma entered_disjoint (hE : Entry) {d d' : Fin 4} (h : d ≠ d') (n : ℕ) :
    Disjoint (entered d n) (entered d' n) :=
  Set.disjoint_left.2 fun z hz hz' => by
    rw [mem_entered] at hz hz'
    exact h ((hE z hz.2.1).1.unique hz.2.2 hz'.2.2)

/-- The occupied sites other than the origin split according to the direction of their first entry. -/
lemma entered_union (hE : Entry) (n : ℕ) :
    entered 0 n ∪ entered 1 n ∪ entered 2 n ∪ entered 3 n = EntryProofs.occ n \ {0} := by
  ext z
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, mem_entered]
  constructor
  · rintro (((h | h) | h) | h) <;> exact ⟨h.1, h.2.1⟩
  · rintro ⟨hz, hz0⟩
    obtain ⟨d, hd, -⟩ := (hE z hz0).1
    fin_cases d
    · exact Or.inl (Or.inl (Or.inl ⟨hz, hz0, hd⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hz, hz0, hd⟩))
    · exact Or.inl (Or.inr ⟨hz, hz0, hd⟩)
    · exact Or.inr ⟨hz, hz0, hd⟩

/-- The four counts add up to the number of occupied sites other than the origin. -/
lemma sum_entered (hE : Entry) {n : ℕ} (hn : 1 ≤ n) :
    (entered 0 n).ncard + (entered 1 n).ncard + (entered 2 n).ncard + (entered 3 n).ncard = n - 1 := by
  have hf := fun d => entered_finite d n
  have D : ∀ d d' : Fin 4, d ≠ d' → Disjoint (entered d n) (entered d' n) :=
    fun d d' h => entered_disjoint hE h n
  have h := congrArg Set.ncard (entered_union hE n)
  rw [Set.ncard_sdiff_singleton_of_mem (zero_mem_occ hn), (occ_card n).2,
    Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2
      ⟨D 0 3 (by decide), D 1 3 (by decide)⟩, D 2 3 (by decide)⟩) (((hf 0).union (hf 1)).union (hf 2)) (hf 3),
    Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨D 0 2 (by decide), D 1 2 (by decide)⟩)
      ((hf 0).union (hf 1)) (hf 2),
    Set.ncard_union_eq (D 0 1 (by decide)) (hf 0) (hf 1)] at h
  exact h

/-- If four numbers sum to one, as do four others, and each of the first exceeds the corresponding second by more
than `-δ`, then each of the first is less than the corresponding second plus `3 δ`. -/
lemma upper_of_sum (x p : Fin 4 → ℝ) (hx : ∑ i, x i = 1) (hp : ∑ i, p i = 1) (δ : ℝ)
    (h : ∀ i, p i - δ < x i) (d : Fin 4) : x d < p d + 3 * δ := by
  rw [Fin.sum_univ_four] at hx hp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The radius `√(n/π)` of the disk of area `n`. -/
noncomputable def rad (n : ℕ) : ℝ := Real.sqrt (n / Real.pi)

lemma tendsto_rad : Tendsto rad atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos)

lemma pi_mul_rad_sq (n : ℕ) : Real.pi * rad n ^ 2 = n := by
  rw [rad, Real.sq_sqrt (by positivity)]
  field_simp

/-- The inner radius `r - C log r` has ratio tending to one with `r`. -/
lemma tendsto_inner_div (C : ℝ) :
    Tendsto (fun n => (rad n - C * Real.log (rad n)) / rad n) atTop (nhds 1) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub
    ((hlog.comp tendsto_rad).const_mul C)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_rad.eventually_gt_atTop 0] with n hn
  show 1 - C * (Real.log (rad n) / rad n) = (rad n - C * Real.log (rad n)) / rad n
  rw [sub_div, div_self hn.ne', mul_div_assoc]

/-- The inner radius `r - C log r` tends to infinity. -/
lemma tendsto_inner (C : ℝ) : Tendsto (fun n => rad n - C * Real.log (rad n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_rad.atTop_div_const two_pos)
  filter_upwards [(tendsto_inner_div C).eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)),
    tendsto_rad.eventually_gt_atTop 0] with n h1 h2
  rw [lt_div_iff₀ h2] at h1
  linarith

/-- If a count `f s` is asymptotic to `q π s²`, then the count at the inner radius `r - C log r`, minus a constant,
divided by `n - 1`, tends to `q`, where `π r² = n`. -/
lemma tendsto_count (C : ℝ) (f : ℝ → ℝ) (q K : ℝ)
    (hf : Tendsto (fun s => f s / (Real.pi * s ^ 2)) atTop (nhds q)) :
    Tendsto (fun n : ℕ => (f (rad n - C * Real.log (rad n)) - K) / ((n : ℝ) - 1)) atTop (nhds q) := by
  have h1 := hf.comp (tendsto_inner C)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + -1)) atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (-1 : ℝ)
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun n : ℕ => K / ((n : ℝ) + -1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have h2 := (h1.mul (((tendsto_inner_div C).pow 2).mul hn)).sub hK
  rw [show q * ((1 : ℝ) ^ 2 * 1) - 0 = q by ring] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_inner C).eventually_gt_atTop 0, tendsto_rad.eventually_gt_atTop 0,
    eventually_ge_atTop 2] with n hρ hr hn2
  have hρ' : rad n - C * Real.log (rad n) ≠ 0 := hρ.ne'
  have hr' : rad n ≠ 0 := hr.ne'
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  show f (rad n - C * Real.log (rad n)) / (Real.pi * (rad n - C * Real.log (rad n)) ^ 2) *
      (((rad n - C * Real.log (rad n)) / rad n) ^ 2 * ((n : ℝ) / ((n : ℝ) + -1))) - K / ((n : ℝ) + -1) =
    (f (rad n - C * Real.log (rad n)) - K) / ((n : ℝ) - 1)
  rw [← pi_mul_rad_sq n] at h2n ⊢
  rw [← sub_eq_add_neg]
  have hd : Real.pi * rad n ^ 2 - 1 ≠ 0 := (by linarith : (0 : ℝ) < Real.pi * rad n ^ 2 - 1).ne'
  field_simp

/-- The number of lattice points other than the origin in the open disk of radius `s` whose angle lies in the sector
of direction `d` at margin `e`. -/
noncomputable def sectorPoints (e : ℝ) (d : Fin 4) (s : ℝ) : ℝ :=
  ({z : Z2 | z ≠ 0 ∧ zdNorm z < s ∧ InSector e (angle z) d}.ncard : ℝ)

/-- The lower bound: for every `ε > 0`, eventually the proportion of sites first entered from direction `d` exceeds
its claimed limit minus `ε`. -/
lemma lower (hc : SectorCount) (h1 : Theorem1) (hS : ShapeLog) (d : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d - ε < ((entered d n).ncard : ℝ) / ((n : ℝ) - 1) := by
  obtain ⟨C, r₀, -, -, hshape⟩ := hS
  have hpi := Real.pi_pos
  obtain ⟨e, he0, he8, heε⟩ : ∃ e : ℝ, 0 < e ∧ e < Real.pi / 8 ∧ e / Real.pi ≤ ε / 4 := by
    refine ⟨min (Real.pi / 16) (Real.pi * ε / 4), lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    rw [div_le_iff₀ hpi]
    calc min (Real.pi / 16) (Real.pi * ε / 4) ≤ Real.pi * ε / 4 := min_le_right _ _
      _ = ε / 4 * Real.pi := by ring
  obtain ⟨R, hR⟩ := h1 e he0
  -- The claimed limit and the limit of the sector counts differ by `e / π`.
  have hqp : (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d - ε / 4 ≤
      ((![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] : Fin 4 → ℝ) d - 2 * e) / (2 * Real.pi) := by
    have hw : (![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] : Fin 4 → ℝ) d =
        2 * Real.pi * (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d := by
      fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> ring
    rw [hw, sub_div, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0),
      mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    linarith
  have hlim := tendsto_count C (sectorPoints e d) _ ((zdBall 2 R).ncard : ℝ) (hc e he0.le he8 d)
  -- The sector points of the inner disk lie in `entered d n`, except those of norm less than `R`.
  have hcount : ∀ᶠ n : ℕ in atTop,
      (sectorPoints e d (rad n - C * Real.log (rad n)) - ((zdBall 2 R).ncard : ℝ)) / ((n : ℝ) - 1) ≤
        ((entered d n).ncard : ℝ) / ((n : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop 2, tendsto_rad.eventually_ge_atTop r₀] with n hn hr
    have hsub : zdBall 2 (rad n - C * Real.log (rad n)) ⊆ EntryProofs.occ n :=
      (hshape (EntryProofs.agg n (by omega)) hr).1
    have hincl : {z : Z2 | z ≠ 0 ∧ zdNorm z < rad n - C * Real.log (rad n) ∧ InSector e (angle z) d} ⊆
        entered d n ∪ zdBall 2 R := by
      rintro z ⟨hz0, hzρ, hzs⟩
      by_cases hzR : zdNorm z < R
      · exact Or.inr hzR
      · exact Or.inl (mem_entered.2 ⟨hsub hzρ, hz0, hR z (not_lt.1 hzR) d hzs⟩)
    have hle := (Set.ncard_le_ncard hincl
      ((entered_finite d n).union (PolynomialGrowth.finite_zdBall R))).trans (Set.ncard_union_le _ _)
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_div_iff_of_pos_right hpos]
    have : sectorPoints e d (rad n - C * Real.log (rad n)) ≤
        ((entered d n).ncard : ℝ) + ((zdBall 2 R).ncard : ℝ) := by
      unfold sectorPoints
      exact_mod_cast hle
    linarith
  filter_upwards [hcount, hlim.eventually (lt_mem_nhds (sub_lt_self _ (by positivity : (0 : ℝ) < ε / 4)))]
    with n hn hn'
  linarith

end ProportionsProofs

open ProportionsProofs in
/-- The limiting proportions: among the first `n` occupied sites other than the origin, the shares first entered from
the east, north, west and south tend to `1/2`, `1/8`, `1/4` and `1/8`. -/
theorem proportions_of (hc : SectorCount) (h1 : Theorem1) (hE : Entry) (hS : ShapeLog) : LimitingProportions := by
  intro d
  have hp : ∑ i, (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    norm_num
  -- For `n ≥ 2` the four proportions sum to one.
  have hsum : ∀ᶠ n : ℕ in atTop, ∑ i, ((entered i n).ncard : ℝ) / ((n : ℝ) - 1) = 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h := sum_entered hE (by omega : 1 ≤ n)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hR : ((entered 0 n).ncard : ℝ) + (entered 1 n).ncard + (entered 2 n).ncard + (entered 3 n).ncard =
        (n : ℝ) - 1 := by
      rw [← hcast]
      exact_mod_cast h
    rw [← Finset.sum_div, Fin.sum_univ_four, hR, div_self hpos.ne']
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [lower hc h1 hS d (((![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d - a) / 2) (by linarith)]
      with n hn
    change a < ((entered d n).ncard : ℝ) / ((n : ℝ) - 1)
    linarith
  · filter_upwards [eventually_all.2 fun i =>
      lower hc h1 hS i ((a - (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d) / 4) (by linarith), hsum]
      with n hn hs
    change ((entered d n).ncard : ℝ) / ((n : ℝ) - 1) < a
    have : ((entered d n).ncard : ℝ) / ((n : ℝ) - 1) <
        (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d + 3 * ((a - (![1 / 2, 1 / 8, 1 / 4, 1 / 8] : Fin 4 → ℝ) d) / 4) :=
      upper_of_sum (fun i => ((entered i n).ncard : ℝ) / ((n : ℝ) - 1)) _ hs hp _ hn d
    linarith

end AlignedRotor.FourSectors
