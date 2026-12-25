import StoredChipsShape.Claims

/-!
`AnnulusCounts` (S l.414-418): the exceptional events of the growth estimate at input `0`.
Almost surely, from some value `M` on, none of them happens at a site within `K M^8` of the origin.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration poissonInput)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape.GrowthEvents

lemma natAbs_le_sup {d : ℕ} (x : Site d) (k : Fin d) : (x k).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)

lemma supNorm_neg' {d : ℕ} (x : Site d) : supNorm (0 - x) = supNorm x := by
  unfold supNorm
  refine Finset.sup_congr rfl fun k _ => ?_
  change ((0 : ℤ) - x k).natAbs = (x k).natAbs
  omega

/-! ### The exceptional events -/

section Rare

variable {R : Rule} {d : ℕ} [NeZero d]

/-- In some finite set the site `x` makes `M` jumps, the input is `0` near `x`, and no site at
distance at most `√M` makes `(1 + κ) M` jumps. -/
def BadAt (κ : ℝ) (M : ℕ) (x : Site d) : Set (DirSt d × HtSt R d) :=
  {ω | ∃ (W : Finset (Site d)) (t : Site d → ℕ),
    (∀ y, (supNorm (y - x) : ℝ) < Real.sqrt M → t y = 0) ∧ madeJumps W t ω x = M ∧
    ∀ y, (supNorm (y - x) : ℝ) ≤ Real.sqrt M → (madeJumps W t ω y : ℝ) < (1 + κ) * M}

/-- The Poisson input of mean `0` is `0`. -/
lemma stack_le {A : Set (DirSt d × HtSt R d)}
    {S : Set ((Site d → ℕ) × DirSt d × HtSt R d)}
    (h : ∀ ω ∈ A, ((0 : Site d → ℕ), ω) ∈ S) :
    (stackLaw R d fun _ => 0) A ≤ testLaw R d 0 S := by
  have h2 : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have h3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
  have h4 : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by unfold heightLaw; infer_instance
  have h5 : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  have h0 : poissonMeasure 0 {0} = 1 := by
    rw [poissonMeasure_singleton]
    simp
  have h1 : poissonInput d 0 {(0 : Site d → ℕ)} = 1 := by
    unfold poissonInput
    rw [Measure.infinitePi_singleton]
    simp only [Pi.zero_apply, h0, tprod_one]
  calc (stackLaw R d fun _ => 0) A
      = poissonInput d 0 {(0 : Site d → ℕ)} * (stackLaw R d fun _ => 0) A := by rw [h1, one_mul]
    _ = testLaw R d 0 ({(0 : Site d → ℕ)} ×ˢ A) := by
        unfold testLaw
        exact (Measure.prod_prod _ _).symm
    _ ≤ testLaw R d 0 S := by
        refine measure_mono ?_
        rintro ⟨a, ω⟩ ⟨ha, hω⟩
        obtain rfl : a = 0 := ha
        exact h ω hω

lemma card_centred (d L : ℕ) : (centred (0 : Site d) L).card ≤ (2 * L) ^ d := by
  unfold centred
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin d, (Finset.Ioo ((0 : Site d) i - L) ((0 : Site d) i + L)).card
      ≤ ∏ _i : Fin d, 2 * L := Finset.prod_le_prod fun i _ => by
        rw [Int.card_Ioo]
        omega
    _ = (2 * L) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma mem_centred_zero {d L : ℕ} {x : Site d} (h : supNorm x ≤ L) :
    x ∈ centred (0 : Site d) (L + 1) := by
  refine Fintype.mem_piFinset.2 fun k => Finset.mem_Ioo.2 ?_
  have h1 := (natAbs_le_sup x k).trans h
  change (0 : ℤ) - ((L + 1 : ℕ) : ℤ) < x k ∧ x k < (0 : ℤ) + ((L + 1 : ℕ) : ℤ)
  omega

/-- Almost surely, from some value `M` on, the event happens at no site within `K M^8`. -/
lemma rare (κ : ℝ) (h : ∀ N : ℕ, ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ x : Site d,
    (stackLaw R d fun _ => 0) (BadAt κ M x) ≤ ENNReal.ofReal (C / (M : ℝ) ^ N)) (K : ℕ) :
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ M : ℕ in atTop, ∀ x : Site d,
      supNorm x ≤ K * M ^ 8 → ω ∉ BadAt κ M x := by
  obtain ⟨C, hC⟩ := h (8 * d + 2)
  let s : ℕ → Set (DirSt d × HtSt R d) := fun M =>
    {ω | 1 ≤ M ∧ ∃ x : Site d, supNorm x ≤ K * M ^ 8 ∧ ω ∈ BadAt κ M x}
  have hs : ∀ M : ℕ, (stackLaw R d fun _ => 0) (s M) ≤
      ENNReal.ofReal ((2 * K + 2 : ℝ) ^ d * |C| * (1 / (M : ℝ) ^ 2)) := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have e : s 0 = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
        have h1 : 1 ≤ 0 := hω.1
        omega
      rw [e, measure_empty]
      exact zero_le
    · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hM0 : (0 : ℝ) < M := by linarith
      have hsub : s M ⊆ ⋃ x ∈ centred (0 : Site d) (K * M ^ 8 + 1), BadAt κ M x := by
        rintro ω ⟨-, x, hx, hω⟩
        exact Set.mem_iUnion₂.2 ⟨x, mem_centred_zero hx, hω⟩
      have hcard : ((centred (0 : Site d) (K * M ^ 8 + 1)).card : ℝ) ≤
          ((2 * K + 2) * (M : ℝ) ^ 8) ^ d := by
        have h1 : ((centred (0 : Site d) (K * M ^ 8 + 1)).card : ℝ) ≤
            (2 * ((K : ℝ) * (M : ℝ) ^ 8 + 1)) ^ d := by
          exact_mod_cast card_centred d (K * M ^ 8 + 1)
        have h2 : (1 : ℝ) ≤ (M : ℝ) ^ 8 := one_le_pow₀ hM1
        exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
      calc (stackLaw R d fun _ => 0) (s M)
          ≤ ∑ x ∈ centred (0 : Site d) (K * M ^ 8 + 1),
              (stackLaw R d fun _ => 0) (BadAt κ M x) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _x ∈ centred (0 : Site d) (K * M ^ 8 + 1),
              ENNReal.ofReal (|C| / (M : ℝ) ^ (8 * d + 2)) :=
            Finset.sum_le_sum fun x _ => (hC M hM x).trans (ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)))
        _ = ENNReal.ofReal ((centred (0 : Site d) (K * M ^ 8 + 1)).card *
              (|C| / (M : ℝ) ^ (8 * d + 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((2 * K + 2 : ℝ) ^ d * |C| * (1 / (M : ℝ) ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ((centred (0 : Site d) (K * M ^ 8 + 1)).card : ℝ) *
                  (|C| / (M : ℝ) ^ (8 * d + 2))
                ≤ ((2 * K + 2) * (M : ℝ) ^ 8) ^ d * (|C| / (M : ℝ) ^ (8 * d + 2)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = (2 * K + 2 : ℝ) ^ d * |C| * (1 / (M : ℝ) ^ 2) := by
                  rw [mul_pow, ← pow_mul, pow_add]
                  field_simp
  have hsum : Summable fun M : ℕ => (2 * K + 2 : ℝ) ^ d * |C| * (1 / (M : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have hae := ae_eventually_notMem (μ := stackLaw R d fun _ => 0) (s := s)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hs))
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with M h1 h2 x hx hbad
  exact h1 ⟨h2, x, hx, hbad⟩

end Rare

end HeightStacks.Shape.GrowthEvents
