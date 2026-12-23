/-
Many scales are central.

Being central at level `n` is a condition on the two binary digits after the first `n`, in each coordinate, so it
holds on a quarter of every dyadic square of side `2^{-n}`. For the levels `n0 + 2k` the digits are disjoint.
The area with a given set of central indices is therefore at most a product, and the tail follows from the
exponential moment with weight `1/2`.
-/
import FinalRotors.G9c
import FinalRotors.G9bCond

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9cCentral

/-- A finer dyadic square determines the coarser one. -/
private theorem dyadOf_mono {k n : ℕ} (hk : k ≤ n) {z w : ℂ} (h : dyadOf n z = dyadOf n w) :
    dyadOf k z = dyadOf k w := by
  have co : ∀ x : ℝ, ⌊(2 : ℝ) ^ k * x⌋ = ⌊(2 : ℝ) ^ n * x⌋ / ((2 ^ (n - k) : ℕ) : ℤ) := by
    intro x
    rw [← Int.floor_div_natCast]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    push_cast
    field_simp
  have c0 : ⌊(2 : ℝ) ^ n * z.re⌋ = ⌊(2 : ℝ) ^ n * w.re⌋ := congrFun h 0
  have c1 : ⌊(2 : ℝ) ^ n * z.im⌋ = ⌊(2 : ℝ) ^ n * w.im⌋ := congrFun h 1
  unfold dyadOf
  rw [co z.re, co w.re, co z.im, co w.im, c0, c1]

private theorem usq_eq : usq = dyad 0 0 := by
  ext lam
  rw [G9bCond.mem_dyad]
  simp [usq, and_assoc]

/-- Central at level `n` is read off the square of level `n + 2`. -/
private theorem central_sat {n : ℕ} {z w : ℂ} (h : dyadOf (n + 2) z = dyadOf (n + 2) w) :
    Central n z ↔ Central n w := by
  have digit : ∀ y : ℝ, Int.fract y ∈ Set.Ico (1 / 4 : ℝ) (3 / 4) ↔ ⌊4 * y⌋ - 4 * ⌊y⌋ ∈ Set.Ico (1 : ℤ) 3 := by
    intro y
    have e : ⌊4 * y⌋ - 4 * ⌊y⌋ = ⌊4 * Int.fract y⌋ := by
      have s : 4 * Int.fract y = 4 * y - ((4 * ⌊y⌋ : ℤ) : ℝ) := by
        rw [Int.fract]
        push_cast
        ring
      rw [s, Int.floor_sub_intCast]
    rw [e, Set.mem_Ico, Set.mem_Ico, Int.le_floor, Int.floor_lt]
    push_cast
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have low : ∀ x : ℝ, ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ (n + 2) * x⌋ / 4 := by
    intro x
    have := Int.floor_div_natCast ((2 : ℝ) ^ (n + 2) * x) 4
    rw [show (2 : ℝ) ^ (n + 2) * x / ((4 : ℕ) : ℝ) = 2 ^ n * x by rw [pow_add]; push_cast; ring] at this
    exact this
  have high : ∀ x : ℝ, 4 * ((2 : ℝ) ^ n * x) = 2 ^ (n + 2) * x := fun x => by
    rw [pow_add]
    ring
  have c0 : ⌊(2 : ℝ) ^ (n + 2) * z.re⌋ = ⌊(2 : ℝ) ^ (n + 2) * w.re⌋ := congrFun h 0
  have c1 : ⌊(2 : ℝ) ^ (n + 2) * z.im⌋ = ⌊(2 : ℝ) ^ (n + 2) * w.im⌋ := congrFun h 1
  unfold Central
  rw [digit, digit, digit, digit, high, high, high, high, low z.re, low w.re, low z.im, low w.im, c0, c1]

/-- The central part of a dyadic square has a quarter of its area. -/
private theorem central_part (n : ℕ) (a : Z2) :
    MeasurableSet (dyad n a ∩ {lam | Central n lam}) ∧
      volume (dyad n a ∩ {lam | Central n lam}) = ENNReal.ofReal (1 / 4 * (1 / 2 ^ n) ^ 2) := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have co : ∀ (x : ℝ) (k : ℤ), (((k : ℝ) / 2 ^ n ≤ x ∧ x < ((k : ℝ) + 1) / 2 ^ n) ∧
      Int.fract ((2 : ℝ) ^ n * x) ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)) ↔
      x ∈ Set.Ico (((k : ℝ) + 1 / 4) / 2 ^ n) (((k : ℝ) + 3 / 4) / 2 ^ n) := by
    intro x k
    simp only [Set.mem_Ico, div_le_iff₀ p, lt_div_iff₀ p, mul_comm x]
    constructor
    · rintro ⟨⟨lo, hi⟩, f⟩
      have e : ⌊(2 : ℝ) ^ n * x⌋ = k := Int.floor_eq_iff.2 ⟨lo, hi⟩
      rw [Int.fract, e] at f
      exact ⟨by linarith [f.1], by linarith [f.2]⟩
    · rintro ⟨lo, hi⟩
      have e : ⌊(2 : ℝ) ^ n * x⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [Int.fract, e]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have set_eq : dyad n a ∩ {lam | Central n lam} = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (((a 0 : ℝ) + 1 / 4) / 2 ^ n) (((a 0 : ℝ) + 3 / 4) / 2 ^ n) ×ˢ
        Set.Ico (((a 1 : ℝ) + 1 / 4) / 2 ^ n) (((a 1 : ℝ) + 3 / 4) / 2 ^ n)) := by
    ext lam
    rw [Set.mem_inter_iff, G9bCond.mem_dyad]
    refine Iff.trans ?_ (and_congr (co lam.re (a 0)) (co lam.im (a 1)))
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  have len : ∀ x : ℝ, (x + 3 / 4) / 2 ^ n - (x + 1 / 4) / 2 ^ n = 1 / 2 / 2 ^ n := fun x => by ring
  rw [set_eq]
  refine ⟨Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico), ?_⟩
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico, len, len, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The points of the square at which the central indices below `m` are those of `S`. -/
private def cells (n0 m : ℕ) (S : Finset ℕ) : Set ℂ :=
  usq ∩ {lam | ∀ k < m, (Central (n0 + 2 * k) lam ↔ k ∈ S)}

private theorem cells_volume (n0 m : ℕ) : ∀ S : Finset ℕ, S ⊆ Finset.range m →
    volume (cells n0 m S) ≤ ENNReal.ofReal ((1 / 4) ^ S.card * (3 / 4) ^ (m - S.card)) := by
  classical
  induction m with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := by simpa using hS
    have e : cells n0 0 ∅ = dyad 0 0 := by
      rw [← usq_eq]
      ext lam
      simp [cells]
    rw [e, G9bCond.volume_dyad]
    simp
  | succ m ih =>
    intro S hS
    set n := n0 + 2 * m with hn
    set S' := S.erase m with hS'
    have sub' : S' ⊆ Finset.range m := by
      intro k hk
      obtain ⟨ne, mem⟩ := Finset.mem_erase.1 hk
      have := Finset.mem_range.1 (hS mem)
      exact Finset.mem_range.2 (by omega)
    have mem' : ∀ k < m, (k ∈ S ↔ k ∈ S') := by
      intro k hk
      rw [hS', Finset.mem_erase]
      exact ⟨fun h => ⟨hk.ne, h⟩, fun h => h.2⟩
    have saturated : ∀ z w : ℂ, dyadOf n z = dyadOf n w → z ∈ cells n0 m S' → w ∈ cells n0 m S' := by
      intro z w same hz
      refine ⟨?_, fun k hk => ?_⟩
      · have h := hz.1
        rw [usq_eq] at h ⊢
        exact (dyadOf_mono (Nat.zero_le n) same).symm.trans h
      · exact (central_sat (dyadOf_mono (by omega) same)).symm.trans (hz.2 k hk)
    have fin : (dyadOf n '' cells n0 m S').Finite := by
      have sub : dyadOf n '' cells n0 m S' ⊆ ↑(Fintype.piFinset fun _ : Fin 2 =>
          Finset.Ico (0 : ℤ) (2 ^ n)) := by
        rintro b ⟨lam, hlam, rfl⟩
        obtain ⟨r0, r1, i0, i1⟩ := hlam.1
        have co : ∀ x : ℝ, 0 ≤ x → x < 1 → ⌊(2 : ℝ) ^ n * x⌋ ∈ Finset.Ico (0 : ℤ) (2 ^ n) := by
          intro x x0 x1
          rw [Finset.mem_Ico]
          refine ⟨Int.floor_nonneg.2 (mul_nonneg (by positivity) x0), Int.floor_lt.2 ?_⟩
          push_cast
          exact mul_lt_of_lt_one_right (by positivity) x1
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        exact Fin.forall_fin_two.2 ⟨co _ r0 r1, co _ i0 i1⟩
      exact (Finset.finite_toSet _).subset sub
    have whole : ⋃ b ∈ fin.toFinset, dyad n b = cells n0 m S' := by
      ext lam
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨b, hb, hlam⟩
        obtain ⟨z, hz, e⟩ := fin.mem_toFinset.1 hb
        exact saturated z lam (e.trans (Eq.symm hlam)) hz
      · exact fun h => ⟨_, fin.mem_toFinset.2 (Set.mem_image_of_mem _ h), rfl⟩
    have total : ∑ b ∈ fin.toFinset, volume (dyad n b) = volume (cells n0 m S') := by
      refine Eq.trans ?_ (congrArg volume whole)
      refine (measure_biUnion_finset ?_ fun b _ => G9bCond.measurableSet_dyad _ _).symm
      intro b _ b' _ ne
      exact Set.disjoint_left.2 fun lam h h' => ne (h.symm.trans h')
    set c : ℝ := if m ∈ S then 1 / 4 else 3 / 4 with hc
    have c0 : 0 ≤ c := by
      rw [hc]
      split_ifs <;> norm_num
    have part : ∀ b, volume (dyad n b ∩ {lam | Central n lam ↔ m ∈ S})
        ≤ ENNReal.ofReal c * volume (dyad n b) := by
      intro b
      obtain ⟨meas, vol⟩ := central_part n b
      rw [G9bCond.volume_dyad, ← ENNReal.ofReal_mul c0]
      by_cases h : m ∈ S
      · have e : dyad n b ∩ {lam | Central n lam ↔ m ∈ S} = dyad n b ∩ {lam | Central n lam} := by
          simp [h]
        rw [e, vol, hc, if_pos h]
      · have e : dyad n b ∩ {lam | Central n lam ↔ m ∈ S}
            = dyad n b \ (dyad n b ∩ {lam | Central n lam}) := by
          ext lam
          simp [h]
        rw [e, measure_sdiff Set.inter_subset_left meas.nullMeasurableSet (by rw [vol]; exact ENNReal.ofReal_ne_top),
          vol, G9bCond.volume_dyad, ← ENNReal.ofReal_sub _ (by positivity), hc, if_neg h]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have cover : cells n0 (m + 1) S ⊆ ⋃ b ∈ fin.toFinset, (dyad n b ∩ {lam | Central n lam ↔ m ∈ S}) := by
      intro lam hlam
      have old : lam ∈ cells n0 m S' :=
        ⟨hlam.1, fun k hk => (hlam.2 k (by omega)).trans (mem' k hk)⟩
      exact Set.mem_biUnion (fin.mem_toFinset.2 (Set.mem_image_of_mem _ old)) ⟨rfl, hlam.2 m (by omega)⟩
    refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun b _ => part b).trans ?_
    rw [← Finset.mul_sum, total]
    refine (mul_le_mul_right (ih S' sub') _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul c0]
    congr 1
    have le : S'.card ≤ m := by simpa using Finset.card_le_card sub'
    by_cases h : m ∈ S
    · have e : S.card = S'.card + 1 := (Finset.card_erase_add_one h).symm
      rw [hc, if_pos h, e, show m + 1 - (S'.card + 1) = m - S'.card by omega, pow_succ]
      ring
    · have e : S' = S := Finset.erase_eq_of_notMem h
      rw [hc, if_neg h, ← e, show m + 1 - S'.card = (m - S'.card) + 1 by omega, pow_succ]
      ring

end G9cCentral

open G9cCentral in
open Classical in
theorem centralMany_holds : centralMany := by
  intro n0 m
  set F := (Finset.range m).powerset.filter fun S => 8 * S.card < m with hF
  have cover : {lam ∈ usq | 8 * ((Finset.range m).filter fun k => Central (n0 + 2 * k) lam).card < m}
      ⊆ ⋃ S ∈ F, cells n0 m S := by
    rintro lam ⟨hu, few⟩
    refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), few⟩)
      ⟨hu, fun k hk => ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  have each : ∀ S ∈ F, volume (cells n0 m S)
      ≤ ENNReal.ofReal ((1 / 4) ^ S.card * (3 / 4) ^ (m - S.card)) := fun S hS =>
    cells_volume n0 m S (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1)
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum each).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have weight : ∀ S ∈ F, (1 / 4 : ℝ) ^ S.card * (3 / 4) ^ (m - S.card)
      ≤ (2 : ℝ) ^ ((m : ℝ) / 8) * ((1 / 8) ^ S.card * (3 / 4) ^ (m - S.card)) := by
    intro S hS
    have few : 8 * S.card < m := (Finset.mem_filter.1 hS).2
    have one : 1 ≤ (2 : ℝ) ^ ((m : ℝ) / 8) * (1 / 2) ^ S.card := by
      have e : (1 / 2 : ℝ) ^ S.card = (2 : ℝ) ^ (-(S.card : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
      rw [e, ← Real.rpow_add two_pos]
      refine Real.one_le_rpow one_le_two ?_
      have : 8 * (S.card : ℝ) ≤ m := by exact_mod_cast few.le
      linarith
    have s : (1 / 8 : ℝ) ^ S.card = (1 / 2) ^ S.card * (1 / 4) ^ S.card := by
      rw [← mul_pow]
      norm_num
    rw [s]
    refine (le_mul_of_one_le_left (by positivity) one).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum weight).trans ?_
  rw [← Finset.mul_sum]
  have all : ∑ S ∈ F, (1 / 8 : ℝ) ^ S.card * (3 / 4) ^ (m - S.card) ≤ (7 / 8) ^ m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun S _ _ => by positivity).trans (le_of_eq ?_)
    have h := Finset.sum_pow_mul_eq_add_pow (1 / 8 : ℝ) (3 / 4) (Finset.range m)
    rw [Finset.card_range] at h
    rw [h]
    norm_num
  refine (mul_le_mul_of_nonneg_left all (by positivity)).trans ?_
  have seven : (7 / 8 : ℝ) ^ m ≤ Real.exp (-(1 / 8)) ^ m := by
    refine pow_le_pow_left₀ (by norm_num) ?_ m
    have := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  refine (mul_le_mul_of_nonneg_left seven (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have l2 := Real.log_two_lt_d9
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

end FinalRotors

#print axioms FinalRotors.centralMany_holds
