import StoredChips.Network
import StoredChips.S1

/-
Taken from `lean/arw-stacks/ArwStacks/S1d2.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`S1d2`: on `E_A` and the good events the potentials of the two terminal states are bounded. No
probability. The departures of the popped environment are the raw ones plus the popped counts, and
they are minus the potential of `η - t` up to the error. The other statements which are used are
hypotheses.
-/

open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- `S1d2`. -/
theorem S1d2_holds (ha : S1a)
    (hcomp : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), PopCompare Ht (gridNet d V))
    (hmono : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), LeastMonotone Ht (gridNet d V)) : S1d2 Ht := by
  intro d _ hd r hr z0 A hA ξ m k ε ω hε hε1 hmk hpotA hk hEv hgm hgp hpops hleast ω' tm tp v
  set net := gridNet d A with hnet
  set err : ℝ := ε * (r : ℝ) ^ 2 with herr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := pow_pos hr0 2
  have herr0 : 0 ≤ err := by positivity
  have herr1 : err < (r : ℝ) ^ 2 := by
    rw [herr]
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hdmk : 2 * (r : ℝ) ^ 2 ≤ d * ((m : ℝ) - k) := by linarith
  have hk' : 2 * d * (k : ℝ) ≤ 12 * d * err := by
    rw [herr]
    linarith
  -- the potential of `η - t`
  have hpot : ∀ (η : A → Ht) (M : ℤ) (i : A),
      ∑ j, greenMat d A i j * (bitReal (η j) - (src A ξ M j : ℝ))
        = diffPot A η ξ i + 2 * d * M := by
    intro η M i
    have h3 := (ha d A).2.2 i
    have hj : ∀ j, greenMat d A i j * (bitReal (η j) - (src A ξ M j : ℝ))
        = greenMat d A i j * (bitReal (η j) - bitReal (ξ j))
          + (M : ℝ) * (greenMat d A i j * (exits A j : ℝ)) := by
      intro j
      simp only [src, bitReal]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
    unfold diffPot pot Matrix.mulVec dotProduct
    ring
  -- the potential of `ξ - η`
  have hv : ∀ (t : A → ℤ) (i : A),
      pot d A (v t) i = -diffPot A (net.eta ω' t) ξ i := by
    intro t i
    unfold diffPot pot Matrix.mulVec dotProduct
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change greenMat d A i j * (bitReal (ξ j) - bitReal (net.eta ω' t j)) = _
    ring
  -- one source
  have hsource : ∀ (M : ℤ), (m : ℝ) - k ≤ (M : ℝ) → LocalGood A ω (src A ξ M) err → ∀ i : A,
      |(net.ysol ω' (src A ξ M) i : ℝ) - pot d A (v (src A ξ M)) i + 2 * d * M| ≤ err ∧
      (net.ysol ω' (src A ξ M) i : ℝ)
        = (net.ysol ω (src A ξ M) i : ℝ) + (net.kappa ω.1 i : ℝ) ∧
      (net.kappa ω.1 i : ℝ) ≤ err := by
    intro M hM hg i
    set t := src A ξ M with ht
    have hA' : ∀ i : A, |(net.ysol ω' t i : ℝ) - pot d A (v t) i + 2 * d * M| ≤ err := by
      intro i
      have h1 := (hg.2 i).1
      rw [← hnet] at h1
      rw [ht, hpot, ← ht] at h1
      rw [hv]
      have e : (net.ysol ω' t i : ℝ) - -diffPot A (net.eta ω' t) ξ i + 2 * d * M
          = (net.ysol ω' t i : ℝ) + (diffPot A (net.eta ω' t) ξ i + 2 * d * M) := by ring
      rw [e]
      exact h1
    have hy' : dep ω'.2 (net.zsol ω' t) ≤ 0 := by
      intro j
      have h1 := (abs_le.1 (hA' j)).2
      have h2 := (abs_le.1 (hpotA (net.eta ω' t) j)).1
      rw [hv] at h1
      have h3 : (d : ℝ) * ((m : ℝ) - k) ≤ d * M := mul_le_mul_of_nonneg_left hM (by positivity)
      have : (net.ysol ω' t j : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hc := (hcomp d A ω t _ _ hpops (hleast t).1.choose_spec (hleast t).2.choose_spec).1
    have hz : net.zsol ω t = (hleast t).1.choose := by
      unfold Net.zsol least
      rw [dite_eq_left (hleast t).1]
    have hz' : net.zsol ω' t = (hleast t).2.choose := by
      unfold Net.zsol least
      rw [dite_eq_left (hleast t).2]
    rw [hz'] at hy'
    obtain ⟨hy, -, -⟩ := hc hy'
    refine ⟨hA' i, ?_, hg.1 i⟩
    have h4 : net.ysol ω t i = net.ysol ω' t i - (net.kappa ω.1 i : ℤ) := by
      unfold Net.ysol
      rw [hz, hz']
      exact congrFun hy i
    rw [h4]
    push_cast
    ring
  have hMm : (m : ℝ) - k ≤ (((m : ℤ) + k : ℤ) : ℝ) := by
    push_cast
    linarith
  have hMp : (m : ℝ) - k ≤ (((m : ℤ) - k : ℤ) : ℝ) := by
    push_cast
    exact le_rfl
  have hm := hsource ((m : ℤ) + k) hMm hgm
  have hp := hsource ((m : ℤ) - k) hMp hgp
  -- monotonicity in the source
  have htmp : tm ≤ tp := by
    intro i
    change (hgt (ξ i) : ℤ) - ((m : ℤ) + k) * exits A i
      ≤ (hgt (ξ i) : ℤ) - ((m : ℤ) - k) * exits A i
    have : ((m : ℤ) - k) * exits A i ≤ ((m : ℤ) + k) * exits A i :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
    omega
  have hmon : ∀ i : A, net.ysol ω' tm i ≤ net.ysol ω' tp i := by
    have h1 : IsLeast {x | net.Super ω' tm x} (net.zsol ω' tm) := by
      have h := (hleast tm).2
      change ∃ w, IsLeast {x | net.Super ω' tm x} w at h
      unfold Net.zsol least
      rw [dite_eq_left h]
      exact h.choose_spec
    have h2 : IsLeast {x | net.Super ω' tp x} (net.zsol ω' tp) := by
      have h := (hleast tp).2
      change ∃ w, IsLeast {x | net.Super ω' tp x} w at h
      unfold Net.zsol least
      rw [dite_eq_left h]
      exact h.choose_spec
    exact ((hmono d A ω' tm tp _ _ htmp).1 h1 h2).2
  -- the pointwise bounds
  have hup : ∀ i : A, pot d A (v tm) i ≤ (12 * d + 5) * err := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hm i
    have h4 := hEv.1 i
    have h5 := (abs_le.1 h1).1
    change -err ≤ (net.ysol ω' tm i : ℝ) - pot d A (v tm) i + 2 * d * (((m : ℤ) + k : ℤ) : ℝ) at h5
    change (net.ysol ω' tm i : ℝ) = (net.ysol ω tm i : ℝ) + (net.kappa ω.1 i : ℝ) at h2
    change (net.ysol ω tm i : ℝ) ≤ -(2 * d * m) + 3 * err at h4
    push_cast at h5
    linarith
  have hlow : ∀ i : A, -pot d A (v tp) i ≤ (12 * d + 5) * err := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hp i
    have h4 := hEv.2 i
    have h5 := (abs_le.1 h1).2
    change (net.ysol ω' tp i : ℝ) - pot d A (v tp) i + 2 * d * (((m : ℤ) - k : ℤ) : ℝ) ≤ err at h5
    change (net.ysol ω' tp i : ℝ) = (net.ysol ω tp i : ℝ) + (net.kappa ω.1 i : ℝ) at h2
    change -(2 * d * m) - 3 * err ≤ (net.ysol ω tp i : ℝ) at h4
    push_cast at h5
    have h6 : (0 : ℝ) ≤ net.kappa ω.1 i := Nat.cast_nonneg _
    linarith
  have habs : ∀ i : A, |pot d A (v tm) i| ≤ (12 * d + 9) * err
      + ((net.ysol ω' tp i : ℝ) - (net.ysol ω' tm i : ℝ)) := by
    intro i
    obtain ⟨h1, -, -⟩ := hm i
    obtain ⟨-, h2, -⟩ := hp i
    have h4 := hEv.2 i
    have h5 := (abs_le.1 h1).2
    have h6 : (net.ysol ω' tm i : ℝ) ≤ (net.ysol ω' tp i : ℝ) := by exact_mod_cast hmon i
    change (net.ysol ω' tm i : ℝ) - pot d A (v tm) i + 2 * d * (((m : ℤ) + k : ℤ) : ℝ) ≤ err at h5
    change (net.ysol ω' tp i : ℝ) = (net.ysol ω tp i : ℝ) + (net.kappa ω.1 i : ℝ) at h2
    change -(2 * d * m) - 3 * err ≤ (net.ysol ω tp i : ℝ) at h4
    push_cast at h5
    have h7 : (0 : ℝ) ≤ net.kappa ω.1 i := Nat.cast_nonneg _
    have h8 : (0 : ℝ) ≤ 2 * d * k := by positivity
    have h9 : (0 : ℝ) ≤ d * err := mul_nonneg (by positivity) herr0
    have h10 := hup i
    rw [abs_le]
    constructor <;> linarith
  -- the sums
  have hcard : Fintype.card A = r ^ d := by
    rw [Fintype.card_coe, hA]
    simp [ArwDensity.shift, ArwDensity.cube]
  have hsum : ∑ _i : A, (12 * (d : ℝ) + 5) * err / (r : ℝ) ^ (d + 2) = (12 * d + 5) * ε := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, herr]
    push_cast
    rw [pow_add]
    field_simp
  have hsum9 : ∑ _i : A, (12 * (d : ℝ) + 9) * err / (r : ℝ) ^ (d + 2) = (12 * d + 9) * ε := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, herr]
    push_cast
    rw [pow_add]
    field_simp
  have hD : (0 : ℝ) < (r : ℝ) ^ (d + 2) := pow_pos hr0 _
  refine ⟨?_, ?_, ?_⟩
  · unfold dPos
    rw [← hsum, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => max_le (hup i) ?_) hD.le
    exact mul_nonneg (by positivity) herr0
  · unfold dNeg
    rw [← hsum, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => max_le (hlow i) ?_) hD.le
    exact mul_nonneg (by positivity) herr0
  · unfold dAbs
    rw [← hsum9, ← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => habs i) hD.le

end HeightStacks
