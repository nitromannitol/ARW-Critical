/-
Pointwise bounds for the Green function of the simple random walk killed on leaving the
centred box of radius `L`, reduced to six statements.

The Green matrix of the project is `2d` times the killed Green function of the lattice library.
For `d ≥ 3` the killed Green function is at most the Green function of the whole lattice, which
decays like the distance to the power `2 - d`. For `d = 2` the killed Green function plus a
quarter of the potential kernel is harmonic in the box, so the maximum principle bounds it by the
values of the potential kernel just outside the box, and the potential kernel grows like
`(2 / π) log`. The lower bound in the box of half the side holds in every dimension by the lower
bound of the library for sets that contain a box.
-/
import ArwStacks.Green
import LatticeProb.Walk.GreenAndPotential.KilledGreenPlanarLower

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- The Green matrix `(I - P_V)⁻¹` of a finite set `V` is `2d` times the killed Green function
of the lattice library, for every pair of lattice points (both sides vanish when a point lies
outside `V`). -/
def GreenKilledEq : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (V : Finset (Site d)) (x y : Site d),
    greenAt d V x y
      = 2 * (d : ℝ) * LatticeProb.Graph.killedGreenReal (LatticeProb.lattice d)
          (V : Set (Site d)) x y

/-- Lower bound in the box of half the side: the killed Green function of the box of radius `L`
between the origin and a point of the box of radius `⌊L / 2⌋` is at least `c L^(2-d)`. -/
def KilledBoxLower : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 2 ≤ L → ∀ i ∈ box d (L / 2),
    c * (L : ℝ) ^ ((2 : ℤ) - d)
      ≤ LatticeProb.Graph.killedGreenReal (LatticeProb.lattice d) (box d L : Set (Site d)) 0 i

/-- In dimension at least three the Green function of the whole lattice at `x` is at most
`C (1 + |x|)^(2-d)`, with the maximum norm `|x|`. -/
def FreeGreenUpper : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ x : Site d,
    LatticeProb.srwGreenInf d x ≤ C * (1 + (supNorm x : ℝ)) ^ ((2 : ℤ) - d)

/-- In dimension at least three, `2d` times the killed Green function of any finite set is at
most the Green function of the whole lattice at the difference of the two points. -/
def KilledLeFree : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (V : Finset (Site d)) (x y : Site d),
    2 * (d : ℝ) * LatticeProb.Graph.killedGreenReal (LatticeProb.lattice d) (V : Set (Site d)) x y
      ≤ LatticeProb.srwGreenInf d (y - x)

/-- Maximum principle in the plane: if the potential kernel is at most `M` on the points of
maximum norm `L + 1`, then four times the killed Green function of the box of radius `L` from
the origin is at most `M` minus the potential kernel, at every point of the box. -/
def PlanarMaxPrinciple : Prop :=
  ∀ (L : ℕ) (M : ℝ), (∀ z : Site 2, supNorm z = L + 1 → LatticeProb.potentialKernel z ≤ M) →
    ∀ x ∈ box 2 L,
      4 * LatticeProb.Graph.killedGreenReal (LatticeProb.lattice 2) (box 2 L : Set (Site 2)) 0 x
        ≤ M - LatticeProb.potentialKernel x

/-- The potential kernel of the plane differs from `(2 / π) log (1 + |x|)` by at most a constant,
with the maximum norm `|x|`. -/
def PotentialLogBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : Site 2,
    |LatticeProb.potentialKernel x - 2 / Real.pi * Real.log (1 + (supNorm x : ℝ))| ≤ C

/-- The pointwise bounds for the Green function of the centred box follow from the six
statements above. -/
theorem GreenPointwise_of_pieces (hK : GreenKilledEq) (hL : KilledBoxLower)
    (hF : FreeGreenUpper) (hKF : KilledLeFree) (hM : PlanarMaxPrinciple)
    (hP : PotentialLogBound) : GreenPointwise := by
  intro d hd
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨c, hc, hlow⟩ := hL d hd
  -- The upper bounds, with one constant for the given dimension.
  obtain ⟨C, hC, hup⟩ : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ i ∈ box d L,
      (d = 2 → greenAt d (box d L) 0 i ≤
        C * (1 + max (Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))) 0)) ∧
      (2 < d → greenAt d (box d L) 0 i ≤ C * (1 + (supNorm i : ℝ)) ^ ((2 : ℤ) - d)) := by
    rcases Nat.lt_or_ge 2 d with h3 | h2
    · -- Dimension at least three: compare with the whole lattice.
      obtain ⟨C, hC, hFC⟩ := hF d h3
      refine ⟨C, hC, fun L _ i _ => ⟨fun h => absurd h (by omega), fun _ => ?_⟩⟩
      have h := hKF d h3 (box d L) 0 i
      rw [sub_zero] at h
      rw [hK d (by omega)]
      exact h.trans (hFC i)
    · -- Dimension two: the maximum principle with the potential kernel.
      obtain rfl : d = 2 := le_antisymm h2 hd
      obtain ⟨K, hK0, hPK⟩ := hP
      refine ⟨1 + 2 * K, by linarith, fun L hL i hi =>
        ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 2)⟩⟩
      have hr0 : (0 : ℝ) ≤ (supNorm i : ℝ) := Nat.cast_nonneg _
      have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
      have hbd : ∀ z : Site 2, supNorm z = L + 1 →
          LatticeProb.potentialKernel z ≤ 2 / Real.pi * Real.log ((L : ℝ) + 2) + K := by
        intro z hz
        have h := (abs_le.1 (hPK z)).2
        have e : (1 : ℝ) + (supNorm z : ℝ) = (L : ℝ) + 2 := by
          rw [hz, Nat.cast_add, Nat.cast_one]
          ring
        rw [e] at h
        linarith
      have hmp := hM L _ hbd i hi
      have hai := (abs_le.1 (hPK i)).1
      rw [hK 2 (by norm_num)]
      have h1r : (0 : ℝ) < 1 + (supNorm i : ℝ) := by linarith
      have hLpos : (0 : ℝ) < L := by linarith
      have hlogL2 : Real.log ((L : ℝ) + 2) ≤ Real.log 2 + Real.log L := by
        rw [← Real.log_mul (by norm_num) hLpos.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      have hdiv : Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))
          = Real.log L - Real.log (1 + (supNorm i : ℝ)) :=
        Real.log_div hLpos.ne' h1r.ne'
      have hm0 : 0 ≤ max (Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))) 0 := le_max_right _ _
      have hm1 : Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))
          ≤ max (Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))) 0 := le_max_left _ _
      set m := max (Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))) 0 with hm
      have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hX : Real.log ((L : ℝ) + 2) - Real.log (1 + (supNorm i : ℝ)) ≤ Real.log 2 + m := by
        linarith
      have hpi : 2 / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        linarith [Real.pi_gt_three]
      have hpi0 : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have hY : 2 / Real.pi * (Real.log ((L : ℝ) + 2) - Real.log (1 + (supNorm i : ℝ)))
          ≤ Real.log 2 + m :=
        calc _ ≤ 2 / Real.pi * (Real.log 2 + m) := mul_le_mul_of_nonneg_left hX hpi0.le
          _ ≤ 1 * (Real.log 2 + m) := mul_le_mul_of_nonneg_right hpi (by linarith)
          _ = Real.log 2 + m := one_mul _
      have hKm : 0 ≤ 2 * K * m := by positivity
      push_cast
      linarith [hmp, hai, hY, hKm, hlog2]
  refine ⟨2 * (d : ℝ) * c, C, mul_pos hd0 hc, hC, fun L hL => ⟨hup L hL, fun i hi => ?_⟩⟩
  rw [hK d (by omega)]
  have h := mul_le_mul_of_nonneg_left (hlow L hL i hi) hd0.le
  calc 2 * (d : ℝ) * c * (L : ℝ) ^ ((2 : ℤ) - d)
      = 2 * (d : ℝ) * (c * (L : ℝ) ^ ((2 : ℤ) - d)) := by ring
    _ ≤ _ := h

end ArwStacks
