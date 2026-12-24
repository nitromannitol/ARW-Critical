/-
The tail of the odometer of a cube (`spread.tex`, l.355-358): `p:grow` at the density `ρ_c`, at
every scale `2^j R0` and every centre, the tuple read from the stabilization of the cube.
-/
import Spread.Pieces
import ArwDensity.Means
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- No instruction is used outside the set which is stabilized. -/
private lemma jumpsV_of_not_mem (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) {x : Site d}
    (hx : x ∉ V) : jumpsV d V ω x = 0 := by
  have h : odoV d V ω x = 0 := by
    refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
    have : l.count x = 0 := by
      refine List.count_eq_zero.2 fun hm => hx ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hm
      exact (hl k hk).1
    simp [this]
  simp [jumpsV, h, jumpsOut]

/-- A translate of a lattice cube is a lattice cube. -/
private lemma isCube_shift {d : ℕ} {V : Finset (Site d)} (hV : IsCube V) (z : Site d) :
    IsCube (ArwDensity.shift d z V) := by
  obtain ⟨y, m, hm, rfl⟩ := hV
  refine ⟨y + z, m, hm, ?_⟩
  unfold ArwDensity.shift
  rw [Finset.map_map]
  congr 1
  ext a i
  simp [add_assoc]

/-- The tuple seen from `w` in the stabilization of the cube `V`. -/
private lemma stabilizes_of (balance : TupleBalance) (stab : SubStab) (cov : ShiftCov)
    {d : ℕ} [NeZero d] (lam : ℝ) (V : Finset (Site d)) (hV : IsCube V) (ω : Stacks d)
    (tame : Tame d ω.2) (w : Site d) (N R : ℕ)
    (cap : ∀ z ∈ nbox (0 : Site d) (N + 1), (jumpsV d V ω (z + w)).toNat ≤ 4 * R ^ 2) :
    let V' := ArwDensity.shift d (-w) V
    let ω' := shiftStacks w ω
    Stabilizes (arwModel d lam) N 4 R ω'.1 ω'.2
      ⟨↑V', ∅, fun z => (jumpsV d V' ω' z).toNat, fun z => finalOcc d V' ω' z⟩ := by
  intro V' ω'
  have hjumps : ∀ z, jumpsV d V' ω' z = jumpsV d V ω (z + w) := fun z => cov.1 d V ω w z
  have hfin : ∀ z, jumpsV d V' ω' z ≠ ⊤ := by
    intro z h
    rw [hjumps] at h
    have h0 : odoV d V ω (z + w) ≠ ⊤ := tame.2 V ω.1 (z + w)
    simp [jumpsV, h0] at h
  have hodo : ∀ z, odoV d V' (ω'.1, ω'.2) z ≠ ⊤ := by
    intro z h
    have h' : odoV d V' ω' z = ⊤ := h
    exact hfin z (by simp [jumpsV, h'])
  have hinput : input ω'.1 (∅ : Finset (Site d)) = ω'.1 := by
    funext z
    exact (by simp : ω'.1 z + (if z ∈ (∅ : Finset (Site d)) then 2 else 0) = ω'.1 z)
  refine ⟨Or.inl ⟨V', isCube_shift hV _, rfl⟩, Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [jumpsV_of_not_mem d V' ω' (by simpa using hz)]
  · intro z hz
    have := cap z hz
    rw [← hjumps] at this
    exact_mod_cast this
  · intro z _ hz
    have := balance d lam V' ω'.1 ω'.2 hodo z (by simpa using hz)
    simp only [hinput]
    exact this
  · intro Q _ hQ _ z hz
    have hQ' : Q ⊆ V' := by exact_mod_cast hQ
    have h := stab d lam V' Q hQ' ω'.1 ω'.2 hodo z hz
    simp only [hinput]
    refine ⟨?_, h.2.symm⟩
    exact (ENat.natCast_toNat (hfin z)).trans h.1.symm

/-- `BoxTail` at one dimension and rate, from `p:grow` there. -/
theorem boxTail_at (d : ℕ) [NeZero d] (lam : ℝ) (grow : GrowFor (arwModel d lam) (rhoC d lam))
    (tameAE : TameAE) (cov : ShiftCov) (balance : TupleBalance) (stab : SubStab)
    (doubling : Doubling) (scaleSum : ScaleSum) (hd : 1 ≤ d) (hlam : 0 < lam) :
    BoxTailAt d lam := by
  intro p hp
  have hp' : (p : ℝ) < rhoC d lam := by exact_mod_cast hp
  obtain ⟨A, -, c, hc, C, h⟩ := grow p hp'.ne 4 (by norm_num)
  obtain ⟨C', c', hc', hsum⟩ := scaleSum d (A + 1) c hc
  refine ⟨max C 0 * C', c', hc', fun V hV x R0 hR0 => ?_⟩
  choose B hBm _ hBP hB using h
  set μ := stackMeasure d lam p with hμ
  -- the bad event at scale `R` around `y`
  let E : ℕ → Site d → Set (Stacks d) := fun j y =>
    shiftStacks (x + y) ⁻¹' B (2 ^ j * R0) (Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega)))
  have htame : ∀ᵐ ω ∂μ, Tame d ω.2 := by
    have h2 := tameAE d lam (by omega) hlam
    have := isProbabilityMeasure_instrLaw d lam (by omega) hlam
    exact Measure.quasiMeasurePreserving_snd.ae h2
  have hsub : {ω : Stacks d | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d V ω x}
      ≤ᵐ[μ] ⋃ j : ℕ, ⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y := by
    filter_upwards [htame] with ω tame hω
    change ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d V ω x at hω
    change ω ∈ ⋃ j : ℕ, ⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y
    have hfin : ∀ z, jumpsV d V ω z ≠ ⊤ := fun z => by
      have h0 : odoV d V ω z ≠ ⊤ := tame.2 V ω.1 z
      simp [jumpsV, h0]
    let u : Site d → ℕ := fun z => (jumpsV d V ω (z + x)).toNat
    have hu : {z | u z ≠ 0}.Finite := by
      refine (V.finite_toSet.preimage (f := fun z => z + x) (add_left_injective x).injOn).subset ?_
      intro z hz
      by_contra hzV
      exact hz (by simp [u, jumpsV_of_not_mem d V ω (show z + x ∉ V from hzV)])
    have hu0 : R0 ^ 2 ≤ u 0 := by
      have h2 : ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d V ω x := by exact_mod_cast hω
      have := ENat.toNat_le_toNat h2 (hfin x)
      rw [ENat.toNat_natCast] at this
      simpa [u] using this
    obtain ⟨j, y, hy, hbig, hcap⟩ := doubling d u hu A R0 hR0 hu0
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩⟩
    have hR : 1 ≤ 2 ^ j * R0 := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega))
    change shiftStacks (x + y) ω ∈ B (2 ^ j * R0) hR
    by_contra hnot
    have hcap' : ∀ z ∈ nbox (0 : Site d) (A * (2 ^ j * R0) + 1),
        (jumpsV d V ω (z + (x + y))).toNat ≤ 4 * (2 ^ j * R0) ^ 2 := by
      intro z hz
      have hz' : z + y ∈ nbox y (A * (2 ^ j * R0) + 1) := by
        simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
          zero_add, Pi.add_apply] at hz ⊢
        intro i
        have := hz i
        omega
      have := hcap _ hz'
      rwa [show z + (x + y) = z + y + x by abel]
    have hst := stabilizes_of balance stab cov lam V hV ω tame (x + y) (A * (2 ^ j * R0))
      (2 ^ j * R0) hcap'
    refine (hB _ hR _ hnot _ hst ?_).1 hp' rfl
    have : (2 ^ j * R0) ^ 2 ≤ (jumpsV d (ArwDensity.shift d (-(x + y)) V)
        (shiftStacks (x + y) ω) 0).toNat := by
      rw [cov.1 d V ω (x + y) 0, zero_add, add_comm x y]
      exact hbig
    exact_mod_cast this
  -- the union bound
  have hE : ∀ j y, μ (E j y)
      ≤ ENNReal.ofReal (max C 0 * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))) := by
    intro j y
    have hR : 1 ≤ 2 ^ j * R0 := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega))
    change μ (shiftStacks (x + y) ⁻¹' B (2 ^ j * R0) hR) ≤ _
    rw [(cov.2 d lam p (x + y) (by omega) hlam).measure_preimage (hBm _ hR).nullMeasurableSet]
    refine (hBP _ hR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  let f : ℕ → ℝ := fun j => ((2 * ((A + 1) * (2 ^ j * R0)) + 1 : ℕ) : ℝ) ^ d
    * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))
  obtain ⟨hs, hle⟩ := hsum R0 hR0
  have hf0 : ∀ j, 0 ≤ max C 0 * f j := fun j =>
    mul_nonneg (le_max_right _ _) (by positivity)
  have hj : ∀ j, μ (⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y)
      ≤ ENNReal.ofReal (max C 0 * f j) := by
    intro j
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun y _ => hE j y).trans_eq ?_)
    rw [Finset.sum_const, card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [f]
    push_cast
    ring
  calc μ {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d V ω x}
      ≤ μ (⋃ j : ℕ, ⋃ y ∈ box d ((A + 1) * (2 ^ j * R0)), E j y) := measure_mono_ae hsub
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (max C 0 * f j) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hj)
    _ = ENNReal.ofReal (∑' j : ℕ, max C 0 * f j) :=
        (ENNReal.ofReal_tsum_of_nonneg hf0 (hs.mul_left _)).symm
    _ ≤ ENNReal.ofReal (max C 0 * C' * Real.exp (-c' * (R0 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (le_max_right _ _)

theorem BoxTail_holds : BoxTail :=
  fun grow tameAE cov balance stab doubling scaleSum d lam hd hlam =>
    have : NeZero d := ⟨by omega⟩
    boxTail_at d lam (grow d hd lam hlam) tameAE cov balance stab doubling scaleSum hd hlam

end ArwSpread
