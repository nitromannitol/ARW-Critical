/-
The chain of scales for the stochastic sandpile, run inside the box of radius `n` with two extra
particles on every site of the box of radius `r`. A site near the centre whose odometer is at least
`R₀²` passes, scale after scale, a larger odometer to a site at a larger distance, as long as the
growth events of all scales fail; the chain can only stop when the box of the current scale leaves
the box of radius `n`, and then the odometer there is of order `n²`.
-/
import HighDim.Ident.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

namespace ChainPiece

variable {d : ℕ}

lemma box_mem_iff (L : ℕ) (y : Site d) :
    y ∈ nbox (0 : Site d) L ↔ ∀ i, -(L : ℤ) ≤ y i ∧ y i ≤ L := by
  simp [nbox, Fintype.mem_piFinset]

lemma box_mem_mono {x : Site d} {L1 L2 : ℕ} (hx : x ∈ nbox (0 : Site d) L1) (h : L1 ≤ L2) :
    x ∈ nbox (0 : Site d) L2 := by
  rw [box_mem_iff] at hx ⊢
  intro i
  have := hx i
  omega

lemma box_mem_add {x y : Site d} {L1 L2 : ℕ} (hy : y ∈ nbox (0 : Site d) L1)
    (hx : x ∈ nbox (0 : Site d) L2) : y + x ∈ nbox (0 : Site d) (L1 + L2) := by
  rw [box_mem_iff] at hx hy ⊢
  intro i
  have h1 := hx i
  have h2 := hy i
  have h3 : (y + x) i = y i + x i := rfl
  push_cast
  omega

/-- The box about the origin seen from `z` consists of the sites `w` with `w + z` in the box. -/
lemma box_mem_image_sub (L : ℕ) (z w : Site d) :
    w ∈ (nbox (0 : Site d) L).image (fun y => y - z) ↔ w + z ∈ nbox (0 : Site d) L := by
  refine ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨_, h, add_sub_cancel_right w z⟩⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
  simpa using hy

/-- The box about the origin seen from `z` is a cube. -/
lemma box_image_isCube (L : ℕ) (z : Site d) :
    IsCube ((nbox (0 : Site d) L).image fun y => y - z) := by
  refine ⟨fun i => -(L : ℤ) - z i, 2 * L + 1, by omega, ?_⟩
  ext w
  rw [box_mem_image_sub]
  simp only [nbox, ArwDensity.shift, ArwDensity.cube, Finset.mem_map_equiv, Equiv.addRight_symm,
    Equiv.coe_addRight, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc, ← sub_eq_add_neg,
    Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  push_cast
  omega

/-- The conditions of a stabilization see the field and the seed only through the input, so a
seed may be traded for particles of the field. -/
lemma stab_reseed {m : Model d} {N : ℕ} {M : ℝ} {R : ℕ} {ν ν' : Site d → ℕ}
    {ω : Site d → m.α} {t : Tuple d} (hst : Stabilizes m N M R ν ω t) (S : Finset (Site d))
    (hS : IsCube S) (he : ArwPoint.input ν' S = ArwPoint.input ν t.S) :
    Stabilizes m N M R ν' ω ⟨t.V, S, t.u, t.η⟩ := by
  refine ⟨hst.domain, Or.inr hS, hst.vanish, hst.cap, fun y hy hyV => ?_,
    fun Q hQ hQV hQN y hy => ?_⟩
  · have := hst.balance y hy hyV
    rw [← he] at this
    exact this
  · have := hst.stab Q hQ hQV hQN y hy
    rw [← he] at this
    exact this

/-- One step of the chain. If the odometer at `x` is at least `R²` and the stabilization seen from
`x` is not a tuple of the excluded kind, then either a site within distance `A R + 1` of `x` has
an odometer above `4 R²`, or the box of radius `A R` about `x` leaves the box of radius `n`. -/
lemma chain_step [NeZero d] (hodo : SOdoBasics) (htup : SsmTupleC) (hd : 2 ≤ d)
    (A R r n : ℕ) (ν0 : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d)
    (hfin : ∀ y, sOdoV d (nbox 0 n) (ArwPoint.input ν0 (nbox 0 r), a) y ≠ ⊤)
    (hx : R ^ 2 ≤ (sOdoV d (nbox 0 n) (ArwPoint.input ν0 (nbox 0 r), a) x).toNat)
    (hno : ∀ t : Tuple d,
      Stabilizes (ssmModel d) (A * R) 4 R (shiftCfg x ν0) (shiftCfg x a) t →
      ((R : ℕ) : ℝ) ^ 2 ≤ t.u 0 → ↑(nbox (0 : Site d) (A * R)) ⊆ t.V → False) :
    (∃ y ∈ nbox (0 : Site d) (A * R + 1),
        4 * R ^ 2 < (sOdoV d (nbox 0 n) (ArwPoint.input ν0 (nbox 0 r), a) (y + x)).toNat) ∨
      ∃ y ∈ nbox (0 : Site d) (A * R), y + x ∉ nbox (0 : Site d) n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hcap, hin⟩ := hcon
  -- the two extra particles on the box of radius `r`, seen from `x`, form a seed
  have he : ArwPoint.input (shiftCfg x ν0) ((nbox (0 : Site d) r).image fun y => y - x)
      = ArwPoint.input (shiftCfg x (ArwPoint.input ν0 (nbox (0 : Site d) r)))
          (∅ : Finset (Site d)) := by
    funext z
    unfold ArwPoint.input shiftCfg
    rw [ite_eq_right (Finset.notMem_empty z), add_zero]
    beta_reduce
    by_cases hz : z + x ∈ nbox (0 : Site d) r
    · rw [ite_eq_left hz, ite_eq_left ((box_mem_image_sub r x z).2 hz)]
    · rw [ite_eq_right hz, ite_eq_right (mt (box_mem_image_sub r x z).1 hz)]
  set h := ArwPoint.input ν0 (nbox (0 : Site d) r)
  set W := (nbox (0 : Site d) n).image fun y => y - x
  have htr : ∀ y, sOdoV d W (shiftCfg x h, shiftCfg x a) y
      = sOdoV d (nbox 0 n) (h, a) (y + x) :=
    (hodo d).translate x (nbox 0 n) h a
  have hst := htup d (by omega) W (box_image_isCube n x) (shiftCfg x h) (shiftCfg x a)
    (fun y => by rw [htr]; exact hfin _) (A * R) R 4 (fun y hy => by
      rw [htr]
      exact_mod_cast hcap y hy)
  refine hno _ (stab_reseed hst _ (box_image_isCube r x) he) ?_ ?_
  · show ((R : ℕ) : ℝ) ^ 2 ≤ (((sOdoV d W (shiftCfg x h, shiftCfg x a) 0).toNat : ℕ) : ℝ)
    rw [htr, zero_add]
    exact_mod_cast hx
  · intro y hy
    exact Finset.mem_coe.2 ((box_mem_image_sub n x y).2 (hin y (Finset.mem_coe.1 hy)))

/-- Where the chain stops: a site `x` within `L < r + B + R` of the origin and a site `y` within
`B` of the origin with `y + x` outside the box of radius `n`. -/
lemma chain_gap {x y : Site d} {L B R n r : ℕ} (hy : y ∈ nbox (0 : Site d) B)
    (hx : x ∈ nbox (0 : Site d) L) (hL : L + 1 ≤ r + B + R) (hyn : y + x ∉ nbox (0 : Site d) n) :
    n - r - 1 ≤ 2 * B + R := by
  rw [box_mem_iff] at hy hx hyn
  push Not at hyn
  obtain ⟨i, hi⟩ := hyn
  have h1 := hy i
  have h2 := hx i
  have h3 : (y + x) i = y i + x i := rfl
  omega

/-- The square of `k / (2A + 1)` is at most `R²` when `k ≤ (2A + 1) R`. -/
lemma chain_sq_div_le (A R k : ℕ) (hk : k ≤ 2 * (A * R) + R) :
    ((k : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) + 1) ^ 2 ≤ (R : ℝ) ^ 2 := by
  have h1 : (k : ℝ) ≤ 2 * ((A : ℝ) * R) + R := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  calc (k : ℝ) ^ 2 ≤ ((2 * A + 1) * R) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (h1.trans_eq (by ring)) 2
    _ = (R : ℝ) ^ 2 * (2 * A + 1) ^ 2 := by ring

end ChainPiece

open ChainPiece in
/-- The chain of scales inside the box of radius `n`: if the odometer reaches `R₀²` on the box of
radius `r` and the growth events fail at every scale `2ʲ R₀` about every site near the centre,
then the odometer is at least `(n - r - 1)² / (2A + 1)²` somewhere in the box of radius `n`. -/
theorem ChainPiece_holds : ChainPiece := by
  intro hodo htup d _ hd A R0 r n _ hR0 ν0 a h hfin hx0 hno
  by_contra hcon
  push Not at hcon
  have hpos : ∀ j : ℕ, 1 ≤ 2 ^ j * R0 := fun j => Nat.mul_pos (Nat.two_pow_pos j) (by omega)
  -- a site with a positive odometer lies in the box of radius `n`
  have hin : ∀ (R : ℕ) (x : Site d), 1 ≤ R → R ^ 2 ≤ (sOdoV d (nbox 0 n) (h, a) x).toNat →
      x ∈ nbox (0 : Site d) n := by
    intro R x hR hx
    by_contra hxn
    rw [(hodo d).outside _ _ _ hxn, ENat.toNat_zero] at hx
    have := pow_pos (show 0 < R by omega) 2
    omega
  -- the chain never stops
  have hall : ∀ j : ℕ, ∃ x : Site d, ∃ L : ℕ, x ∈ nbox (0 : Site d) L ∧
      L + 1 ≤ r + A * (2 ^ j * R0) + 2 ^ j * R0 ∧
      (2 ^ j * R0) ^ 2 ≤ (sOdoV d (nbox 0 n) (h, a) x).toNat := by
    intro j
    induction j with
    | zero =>
      obtain ⟨x, hx, hle⟩ := hx0
      refine ⟨x, r, hx, ?_, ?_⟩
      · rw [pow_zero, one_mul]
        omega
      · rw [pow_zero, one_mul]
        rw [← ENat.natCast_toNat (hfin x)] at hle
        exact_mod_cast hle
    | succ j ih =>
      obtain ⟨x, L, hxL, hL, hxm⟩ := ih
      set R := 2 ^ j * R0 with hR
      have hR1 : 1 ≤ R := hpos j
      have e2 : 2 ^ (j + 1) * R0 = 2 * R := by rw [hR]; ring
      have hmem : x ∈ nbox (0 : Site d) (r + (A + 1) * R) :=
        box_mem_mono hxL (by rw [add_one_mul]; omega)
      rcases chain_step hodo htup hd A R r n ν0 a x hfin hxm (hno j x hmem) with
        ⟨y, hy, hym⟩ | ⟨y, hy, hyn⟩
      · refine ⟨y + x, A * R + 1 + L, box_mem_add hy hxL, ?_, ?_⟩
        · rw [e2, show A * (2 * R) = 2 * (A * R) by ring]
          omega
        · rw [e2, show (2 * R) ^ 2 = 4 * R ^ 2 by ring]
          exact hym.le
      · exfalso
        have hxn : x ∈ nbox (0 : Site d) n := hin R x hR1 hxm
        have hb := chain_sq_div_le A R (n - r - 1) (chain_gap hy hxL hL hyn)
        have hc := hcon x hxn
        have hxr : ((R : ℕ) : ℝ) ^ 2 ≤ ((sOdoV d (nbox 0 n) (h, a) x).toNat : ℝ) := by
          exact_mod_cast hxm
        linarith
  -- but the odometer is bounded on the box
  set K := ∑ y ∈ nbox (0 : Site d) n, (sOdoV d (nbox 0 n) (h, a) y).toNat
  obtain ⟨x, L, -, -, hxm⟩ := hall K
  have hxn := hin _ x (hpos _) hxm
  have h1 : (sOdoV d (nbox 0 n) (h, a) x).toNat ≤ K :=
    Finset.single_le_sum (f := fun y => (sOdoV d (nbox 0 n) (h, a) y).toNat)
      (fun _ _ => Nat.zero_le _) hxn
  have h2 : K < 2 ^ K := Nat.lt_two_pow_self
  have h3 : 2 ^ K ≤ 2 ^ K * R0 := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 2 ^ K * R0 ≤ (2 ^ K * R0) ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

end ArwHighDim
