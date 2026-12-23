/-
The parallel dynamics with the corner data stop, by the decrease of a weighted number of
chips.
-/
module

public import DimRed.Later.SelfSimBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

/-- With nonnegative data the heights stay nonnegative on the cube. -/
theorem sandp_nonneg_of (N : ℕ) (s₀ : Site d → ℤ) (h0 : ∀ y, 0 ≤ s₀ y) (t : ℕ) (x : Site d)
    (hx : inCube d N x) : 0 ≤ sandp d N s₀ t x := by
  induction t with
  | zero => rw [sandp_zero]; exact h0 x
  | succ n ih =>
    have hδ : ∀ y, 0 ≤ odo d N s₀ (n + 1) y - odo d N s₀ n y ∧
        odo d N s₀ (n + 1) y - odo d N s₀ n y ≤ 1 := fun y => odo_succ_sub_bounds d N s₀ n y
    have hnb := (nbrSum_bounds _ hδ x).1
    have hstep := sandp_succ d N s₀ n x
    have hfire : (odo d N s₀ (n + 1) x - odo d N s₀ n x) * (2 * (d : ℤ)) ≤ sandp d N s₀ n x := by
      have h := odo_succ_eq d N s₀ n x hx
      split_ifs at h with h2
      · rw [h]; simpa using h2
      · rw [h]; simpa using ih
    simp only [lap] at hstep
    nlinarith

/-- Moving a sum against a neighbour across a finite set, when one factor vanishes outside
and the other is nonnegative just outside. -/
theorem sum_shift_le (V : Finset (Site d)) (w δ : Site d → ℤ) (e : Site d)
    (hδ0 : ∀ p, p ∉ V → δ p = 0) (hδ : ∀ p, 0 ≤ δ p) (hw : ∀ q ∈ V, q - e ∉ V → 0 ≤ w (q - e)) :
    ∑ p ∈ V, w p * δ (p + e) ≤ ∑ q ∈ V, δ q * w (q - e) := by
  have h1 : ∑ p ∈ V, w p * δ (p + e) = ∑ p ∈ V.filter (fun p => p + e ∈ V), w p * δ (p + e) := by
    refine (Finset.sum_filter_of_ne fun p _ hne => ?_).symm
    by_contra h
    exact hne (by rw [hδ0 _ h, mul_zero])
  have h2 : ∑ p ∈ V.filter (fun p => p + e ∈ V), w p * δ (p + e)
      = ∑ q ∈ V.filter (fun q => q - e ∈ V), δ q * w (q - e) := by
    refine Finset.sum_nbij' (fun p => p + e) (fun q => q - e) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.2, by rw [add_sub_cancel_right]; exact hp.1⟩
    · intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.2, by rw [sub_add_cancel]; exact hq.1⟩
    · intro p _; exact add_sub_cancel_right p e
    · intro q _; exact sub_add_cancel q e
    · intro p _; rw [add_sub_cancel_right, mul_comm]
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq hq' => ?_
  refine mul_nonneg (hδ q) (hw q hq fun h => hq' ?_)
  exact Finset.mem_filter.mpr ⟨hq, h⟩

/-- At a stationary time the terminal odometer is the odometer of that time. -/
theorem termOdo_eq_of_stable (N : ℕ) (s₀ : Site d → ℤ) (T : ℕ)
    (h : odo d N s₀ (T + 1) = odo d N s₀ T) : termOdo d N s₀ = odo d N s₀ T := by
  funext p
  unfold termOdo
  rw [odoInf_eq_of_stable d N s₀ T h p, ENat.toNat_natCast]
  exact Int.toNat_of_nonneg (odo_nonneg d N s₀ T p)

theorem cornerStabilizes_holds : CornerStabilizes := by
  intro L b hL
  set N := 2 * L - 1 with hN
  have hlo : loCoord N = 2 - (L : ℤ) := by
    unfold loCoord
    have : N / 2 = L - 1 := by omega
    rw [this]; omega
  have hhi : hiCoord N = (L : ℤ) := by
    unfold hiCoord sideHalf
    have : (N + 1) / 2 = L := by omega
    rw [this]
  set V : Finset (Site 2) := Fintype.piFinset fun _ => Finset.Icc (loCoord N) (hiCoord N) with hV
  have hmem : ∀ p : Site 2, p ∈ V ↔ inCube 2 N p := by
    intro p
    simp only [hV, Fintype.mem_piFinset, Finset.mem_Icc]
    rfl
  set s₀ := cornerData b with hs₀
  have h0 : ∀ y, 0 ≤ s₀ y := by
    intro y
    simp only [hs₀, cornerData]
    split_ifs <;> positivity
  set w : Site 2 → ℤ := fun p => 2 * (L : ℤ) ^ 2 - (p 0 - 1) ^ 2 - (p 1 - 1) ^ 2 with hw
  -- the weight is nonnegative up to the outer neighbours
  have hwpos : ∀ p : Site 2, (∀ i, |p i - 1| ≤ (L : ℤ)) → 0 ≤ w p := by
    intro p hp
    have h1 := abs_le.mp (hp 0)
    have h2 := abs_le.mp (hp 1)
    have e1 : (p 0 - 1) ^ 2 ≤ (L : ℤ) ^ 2 := sq_le_sq' h1.1 h1.2
    have e2 : (p 1 - 1) ^ 2 ≤ (L : ℤ) ^ 2 := sq_le_sq' h2.1 h2.2
    simp only [hw]
    linarith
  have hnear : ∀ q ∈ V, ∀ i : Fin 2, 0 ≤ w (q - unit i) ∧ 0 ≤ w (q + unit i) := by
    intro q hq i
    have hc := (hmem q).1 hq
    have hb : ∀ k, |q k - 1| ≤ (L : ℤ) - 1 := by
      intro k
      have := hc k
      rw [hlo, hhi] at this
      exact abs_le.mpr ⟨by omega, by omega⟩
    constructor <;> refine hwpos _ fun k => ?_
    · have h := abs_le.mp (hb k)
      by_cases hk : k = i
      · subst hk
        exact abs_le.mpr (by simp [unit]; omega)
      · exact abs_le.mpr (by simp [unit, hk]; omega)
    · have h := abs_le.mp (hb k)
      by_cases hk : k = i
      · subst hk
        exact abs_le.mpr (by simp [unit]; omega)
      · exact abs_le.mpr (by simp [unit, hk]; omega)
  have hwlap : ∀ p : Site 2, nbrSum w p = 4 * w p - 4 := by
    intro p
    unfold nbrSum
    rw [Fin.sum_univ_two]
    simp [hw, unit]
    ring
  set Φ : ℕ → ℤ := fun t => ∑ p ∈ V, w p * sandp 2 N s₀ t p with hΦ
  have hΦ0 : ∀ t, 0 ≤ Φ t := by
    intro t
    refine Finset.sum_nonneg fun p hp => mul_nonneg ?_ (sandp_nonneg_of N s₀ h0 t p ((hmem p).1 hp))
    have hc := (hmem p).1 hp
    refine hwpos p fun k => ?_
    have := hc k
    rw [hlo, hhi] at this
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hdrop : ∀ t, Φ (t + 1) ≤ Φ t - 4 * ∑ p ∈ V, (odo 2 N s₀ (t + 1) p - odo 2 N s₀ t p) := by
    intro t
    set δ : Site 2 → ℤ := fun p => odo 2 N s₀ (t + 1) p - odo 2 N s₀ t p with hδ
    have hδ1 : ∀ p, 0 ≤ δ p := fun p => (odo_succ_sub_bounds 2 N s₀ t p).1
    have hδ0 : ∀ p, p ∉ V → δ p = 0 := by
      intro p hp
      have hc : ¬ inCube 2 N p := fun h => hp ((hmem p).2 h)
      simp only [hδ, odo_eq_zero_outside 2 N s₀ _ p hc, sub_self]
    have hstep : Φ (t + 1) = Φ t + ∑ p ∈ V, w p * nbrSum δ p - 4 * ∑ p ∈ V, w p * δ p := by
      simp only [hΦ]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sandp_succ 2 N s₀ t p]
      simp only [lap, hδ]
      push_cast
      ring
    have hsym : ∑ p ∈ V, w p * nbrSum δ p ≤ ∑ p ∈ V, δ p * nbrSum w p := by
      have e1 : ∑ p ∈ V, w p * nbrSum δ p
          = ∑ i : Fin 2, (∑ p ∈ V, w p * δ (p + unit i) + ∑ p ∈ V, w p * δ (p + -unit i)) := by
        simp only [nbrSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← sub_eq_add_neg, mul_add]
      have e2 : ∑ p ∈ V, δ p * nbrSum w p
          = ∑ i : Fin 2, (∑ p ∈ V, δ p * w (p - unit i) + ∑ p ∈ V, δ p * w (p - -unit i)) := by
        simp only [nbrSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [sub_neg_eq_add, mul_add, add_comm]
      rw [e1, e2]
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
      · exact sum_shift_le V w δ (unit i) hδ0 hδ1 fun q hq _ => (hnear q hq i).1
      · refine sum_shift_le V w δ (-unit i) hδ0 hδ1 fun q hq _ => ?_
        rw [sub_neg_eq_add]
        exact (hnear q hq i).2
    have hval : ∑ p ∈ V, δ p * nbrSum w p = 4 * ∑ p ∈ V, w p * δ p - 4 * ∑ p ∈ V, δ p := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hwlap]
      ring
    have : ∑ p ∈ V, (odo 2 N s₀ (t + 1) p - odo 2 N s₀ t p) = ∑ p ∈ V, δ p := rfl
    rw [this]
    linarith
  have hstop : ∃ T : ℕ, odo 2 N s₀ (T + 1) = odo 2 N s₀ T := by
    by_contra h
    rw [not_exists] at h
    have hone : ∀ t, 1 ≤ ∑ p ∈ V, (odo 2 N s₀ (t + 1) p - odo 2 N s₀ t p) := by
      intro t
      obtain ⟨p, hp⟩ := Function.ne_iff.mp (h t)
      have hc : inCube 2 N p := by
        by_contra hc
        exact hp (by
          rw [odo_eq_zero_outside 2 N s₀ _ p hc, odo_eq_zero_outside 2 N s₀ _ p hc])
      have h1 := (odo_succ_sub_bounds 2 N s₀ t p).1
      refine le_trans (show (1 : ℤ) ≤ odo 2 N s₀ (t + 1) p - odo 2 N s₀ t p by omega) ?_
      exact Finset.single_le_sum
        (f := fun p => odo 2 N s₀ (t + 1) p - odo 2 N s₀ t p)
        (fun q _ => (odo_succ_sub_bounds 2 N s₀ t q).1) ((hmem p).2 hc)
    have hlin : ∀ t : ℕ, Φ t ≤ Φ 0 - 4 * (t : ℤ) := by
      intro t
      induction t with
      | zero => simp
      | succ n ih =>
        have h1 := hdrop n
        have h2 := hone n
        push_cast
        omega
    have h1 := hlin ((Φ 0).toNat + 1)
    have h2 := hΦ0 ((Φ 0).toNat + 1)
    have h3 := hΦ0 0
    push_cast [Int.toNat_of_nonneg h3] at h1
    omega
  obtain ⟨T, hT⟩ := hstop
  refine ⟨T, fun t ht => ?_, fun p hp => ⟨sandp_nonneg_of N s₀ h0 T p hp, ?_⟩⟩
  · have := odo_const_of_stable 2 N s₀ T hT (t - T)
    rwa [Nat.add_sub_cancel' ht] at this
  · have := sandp_lt_of_wait N s₀ T p hp (congrFun hT p)
    omega

end DimRed.Later
