/- Fixation below the density for every input law (`FixationBelow`): almost surely the numbers of
jumps of the origin in the centred cubes are bounded, by growth of the jump counts and
Borel-Cantelli. -/
import StoredChipsThreshold.InputLaw
import StoredChipsThreshold.JumpCountEquation

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The jump counts depend on the input only on the window. -/
private lemma jumps_congr_input {B : ℕ} (V : Finset (Site d)) {t t' : Site d → ℕ} (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (h : ∀ x ∈ V, t x = t' x) :
    jumps V t e b = jumps V t' e b := by
  have hr : required V t e b = required V t' e b := by
    funext u x
    by_cases hx : x ∈ V
    · simp only [required, hx, ↓reduceIte, h x hx]
    · simp only [required, hx, ↓reduceIte]
  simp only [jumps, hr]

/-- Almost surely all jump counts of all centred cubes are finite, for every input law. -/
private lemma ae_jumps_cube (R : Rule) [NeZero d] (characterEquation : JumpCountEquation)
    (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂iidLaw R d ν, ∀ n x, jumps (centred 0 n) ω.1 ω.2.1 ω.2.2 x ≠ ⊤ := by
  have h : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (n m : ℕ) (x : Site d),
      jumps (centred 0 n) (fun _ => m) ω.1 ω.2 x ≠ ⊤ :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_jumps_ne_top R _ _ _
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  have h' : ∀ᵐ ω ∂iidLaw R d ν, ∀ (n m : ℕ) (x : Site d),
      jumps (centred 0 n) (fun _ => m) ω.2.1 ω.2.2 x ≠ ⊤ :=
    Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h'] with ω hω n x
  set V := centred (0 : Site d) n
  set m := V.sup ω.1
  set t' : Site d → ℕ := fun y => if y ∈ V then ω.1 y else 0 with ht'
  have h1 : jumps V ω.1 ω.2.1 ω.2.2 = jumps V t' ω.2.1 ω.2.2 :=
    jumps_congr_input V _ _ fun y hy => by simp only [ht', hy, ↓reduceIte]
  have h2 : jumps V t' ω.2.1 ω.2.2 ≤ jumps V (fun _ => m) ω.2.1 ω.2.2 := by
    refine (characterEquation R d).2.2.1 V V t' _ _ _ subset_rfl fun y => ?_
    by_cases hy : y ∈ V
    · simp only [ht', hy, ↓reduceIte]
      exact Finset.le_sup hy
    · simp only [ht', hy, ↓reduceIte]
      exact Nat.zero_le _
  rw [h1]
  exact ne_top_of_le_ne_top (hω n m x) (h2 x)

/-- The sites of supremum norm at most `r` lie in the centred cube of radius `r + 1`. -/
private lemma mem_centred_of_supNorm {x : Site d} {r : ℕ} (h : supNorm x ≤ r) :
    x ∈ centred (0 : Site d) (r + 1) := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
  have hi : (x i).natAbs ≤ r :=
    (Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ i)).trans h
  simp only [Pi.zero_apply]
  omega

private lemma card_centred_succ (r : ℕ) :
    (centred (0 : Site d) (r + 1)).card = (2 * r + 1) ^ d := by
  have h : ∀ i : Fin d, (Finset.Ioo ((0 : Site d) i - ((r + 1 : ℕ) : ℤ))
      ((0 : Site d) i + ((r + 1 : ℕ) : ℤ))).card = 2 * r + 1 := fun i => by
    rw [Int.card_Ioo]
    simp only [Pi.zero_apply]
    omega
  rw [centred, Fintype.card_piFinset]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Borel-Cantelli over the windows: events of probability at most `C / M ^ (d + 2)` at the sites
of norm at most `C' √M` happen for finitely many values `M` only. -/
private lemma ae_eventually_windows {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ℕ → Site d → Set α) (C C' : ℝ) (hC' : 0 ≤ C')
    (h : ∀ M : ℕ, 1 ≤ M → ∀ x, μ (E M x) ≤ ENNReal.ofReal (C / (M : ℝ) ^ (d + 2))) :
    ∀ᵐ ω ∂μ, ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → 1 ≤ M → ∀ x : Site d,
      (supNorm x : ℝ) ≤ C' * Real.sqrt M → ω ∉ E M x := by
  set S : ℕ → Finset (Site d) := fun M => centred 0 (⌊C' * Real.sqrt M⌋₊ + 1) with hS
  set A : ℕ → Set α := fun k => ⋃ x ∈ S (k + 1), E (k + 1) x with hAdef
  set K : ℝ := (2 * C' + 1) ^ d * max C 0 with hK
  have hA : ∀ k, μ (A k) ≤ ENNReal.ofReal (K * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k
    have h1k : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hM : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h1k
    have hM0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hM
    have hcard : ((S (k + 1)).card : ℝ) ≤ (2 * C' + 1) ^ d * ((k + 1 : ℕ) : ℝ) ^ d := by
      simp only [hS]
      rw [card_centred_succ, ← mul_pow, Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
      have h1 : (⌊C' * Real.sqrt (k + 1 : ℕ)⌋₊ : ℝ) ≤ C' * Real.sqrt (k + 1 : ℕ) :=
        Nat.floor_le (mul_nonneg hC' (Real.sqrt_nonneg _))
      have h2 : Real.sqrt (k + 1 : ℕ) ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left hM0.le]
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hC'
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      nlinarith
    calc μ (A k) ≤ ∑ x ∈ S (k + 1), μ (E (k + 1) x) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ S (k + 1), ENNReal.ofReal (max C 0 / ((k + 1 : ℕ) : ℝ) ^ (d + 2)) := by
        refine Finset.sum_le_sum fun x _ => (h _ h1k x).trans ?_
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hM0.le _))
      _ = ENNReal.ofReal (((S (k + 1)).card : ℝ)
            * (max C 0 / ((k + 1 : ℕ) : ℝ) ^ (d + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right hcard
          (div_nonneg (le_max_right _ _) (pow_nonneg hM0.le _))).trans_eq ?_
        have := hM0.ne'
        rw [pow_add, hK]
        field_simp
  have hsum : Summable fun k : ℕ => K * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left K
  have hfin : ∑' k, μ (A k) ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hA)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 hω
  refine ⟨k₀ + 1, fun M hM h1 x hx hE => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  refine hk k (by omega) ?_
  simp only [hAdef, Set.mem_iUnion]
  exact ⟨x, mem_centred_of_supNorm (Nat.le_floor hx), hE⟩

theorem fixationBelow_holds : Iid.ArrivalsAsStacks → Iid.GrowthEstimate → GrowthChain →
    JumpCountEquation → Iid.FixationBelow := by
  intro h8 visitDeviation inputVisitDeviation characterEquation R d _ ρ hρ ν p hν hp
  have := hν.prob
  refine ((h8 R d).2.2.2 ν).2 ?_
  obtain ⟨κ, hκ, h⟩ := visitDeviation R d ρ hρ ν p hν hp
  obtain ⟨C', hC', hb⟩ := inputVisitDeviation d κ 1 hκ zero_le_one
  obtain ⟨C, hC⟩ := h (d + 2)
  filter_upwards [ae_jumps_cube R characterEquation ν,
    ae_eventually_windows (iidLaw R d ν) _ C C' hC'.le hC] with ω hfin hω
  obtain ⟨M₀, hM⟩ := hω
  refine ⟨max M₀ 1, fun n => ?_⟩
  set V := centred (0 : Site d) n
  set u := madeJumps V ω.1 ω.2 with hu
  have hju : ∀ x, jumps V ω.1 ω.2.1 ω.2.2 x = (u x : ℕ∞) := fun x =>
    (ENat.natCast_toNat (hfin n x)).symm
  rw [hju, Nat.cast_le]
  by_contra hlt
  have hbdd : ∃ m : ℕ, ∀ y, u y ≤ m := by
    refine ⟨V.sup u, fun y => ?_⟩
    by_cases hy : y ∈ V
    · exact Finset.le_sup hy
    · have h0 := ((characterEquation R d).1 V ω.1 ω.2.1 ω.2.2).2 y hy
      have : u y = 0 := by simp only [hu, madeJumps, h0, ENat.toNat_zero]
      omega
  obtain ⟨y, hy0, hbad, hy⟩ := hb u
    (fun x => ¬ ∃ (W : Finset (Site d)) (t : Site d → ℕ),
      (∀ y, (supNorm (y - x) : ℝ) < Real.sqrt (u x) → t y ≤ ω.1 y) ∧
      madeJumps W t ω.2 x = u x ∧
      ∀ y, (supNorm (y - x) : ℝ) ≤ Real.sqrt (u x) →
        (madeJumps W t ω.2 y : ℝ) < (1 + κ) * (u x : ℝ))
    (max M₀ 1) (le_max_right _ _) hbdd
    (fun x hg _ => by
      by_contra hno
      refine hg ⟨V, ω.1, fun y _ => le_rfl, rfl, fun y hy => ?_⟩
      by_contra hle
      exact hno ⟨y, by rwa [one_mul], not_lt.1 hle⟩) 0 (by omega)
  have hyn : (supNorm y : ℝ) ≤ C' * Real.sqrt (u y) := by
    rcases hy with rfl | ⟨x, _, _, hgrow, _, hyx⟩
    · have h0 : supNorm (0 : Site d) = 0 :=
        Nat.le_zero.1 (Finset.sup_le fun _ _ => by simp)
      rw [h0, Nat.cast_zero]
      exact mul_nonneg hC'.le (Real.sqrt_nonneg _)
    · rw [sub_zero] at hyx
      refine hyx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC'.le)
      nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) (u x))]
  exact hM (u y) ((le_max_left _ _).trans hy0) ((le_max_right _ _).trans hy0) y hyn
    (not_not.1 hbad)

end HeightStacks.Threshold
