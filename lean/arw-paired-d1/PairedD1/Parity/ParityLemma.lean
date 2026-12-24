/-
The parity law of `t` walks is dominated, up to a power of the length of the interval, by that of
one or two walks, the number having the parity of `t`.

Through the branching process both laws are sums, over the same extinction times, of the
probabilities of prescribed parities; these are compared term by term.
-/
import PairedD1.Parity.Departures
import PairedD1.Parity.ParityUpper

open MeasureTheory
open scoped ENNReal NNReal
namespace ArwPaired
open Parity

/-- The parities of the states that are fixed by the parity `a` of the start and by `e`. -/
private def statePar (a : ZMod 2) (r : ℕ) (e : Fin r → ZMod 2) : ℕ → ZMod 2
  | 0 => a
  | j + 1 => (if h : j < r then e ⟨j, h⟩ else 0) - statePar a r e j

private lemma parity_iff (r : ℕ) (e : Fin r → ZMod 2) (X : Fin (r + 1) → ℕ) (a : ZMod 2)
    (h0 : (X 0 : ZMod 2) = a) :
    (∀ j : Fin r, ((X j.castSucc + X j.succ : ℕ) : ZMod 2) = e j) ↔
      ∀ j : Fin (r + 1), (X j : ZMod 2) = statePar a r e j := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => simpa [statePar] using h0
    | succ i ih =>
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, statePar, dite_eq_left i.2, Fin.eta, ← h i, Nat.cast_add, ← ih]
      ring
  · intro h j
    rw [Nat.cast_add, h j.castSucc, h j.succ, Fin.val_castSucc, Fin.val_succ, statePar,
      dite_eq_left j.2, Fin.eta]
    ring

/-- A path of positive weight that hits `0` stays there. -/
private lemma zero_from (r u : ℕ) (hu : u ≠ 0) (X : Fin (r + 1) → ℕ) (h0 : X 0 = u)
    (hr : X (Fin.last r) = 0) (hw : pathWeight r X ≠ 0) :
    ∃ s, 1 ≤ s ∧ s ≤ r ∧ ∀ j : Fin (r + 1), X j = 0 ↔ s ≤ (j : ℕ) := by
  classical
  have hstep : ∀ j : Fin r, X j.castSucc = 0 → X j.succ = 0 := by
    intro j h
    by_contra hne
    exact hw (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, offspring_zero, ite_eq_right hne]))
  have hex : ∃ n, ∃ h : n < r + 1, X ⟨n, h⟩ = 0 := ⟨r, by omega, hr⟩
  obtain ⟨hlt, hs0⟩ := Nat.find_spec hex
  have hup : ∀ n, Nat.find hex ≤ n → ∀ h : n < r + 1, X ⟨n, h⟩ = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hs0
    | succ n _ ih => exact fun h => hstep ⟨n, by omega⟩ (ih (by omega))
  refine ⟨Nat.find hex, ?_, by omega, fun j => ⟨fun h => Nat.find_min' hex ⟨j.2, h⟩,
    fun h => hup j h j.2⟩⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · have e : (⟨Nat.find hex, hlt⟩ : Fin (r + 1)) = 0 := Fin.ext h
    rw [e, h0] at hs0
    exact absurd hs0 hu
  · exact h

/-- A path of length `s` followed by zeros. -/
private def padZero (r s : ℕ) (Y : Fin (s + 1) → ℕ) : Fin (r + 1) → ℕ :=
  fun j => if h : (j : ℕ) < s + 1 then Y ⟨j, h⟩ else 0

private lemma weight_padZero (s d : ℕ) (Y : Fin (s + 1) → ℕ) (hY : Y (Fin.last s) = 0) :
    pathWeight (s + d) (padZero (s + d) s Y) = pathWeight s Y := by
  unfold pathWeight
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin s,
      offspring (padZero (s + d) s Y (Fin.castAdd d i).castSucc)
        (padZero (s + d) s Y (Fin.castAdd d i).succ) = offspring (Y i.castSucc) (Y i.succ) := by
    intro i
    have hi := i.2
    unfold padZero
    rw [dite_eq_left (by simp only [Fin.val_castSucc, Fin.val_castAdd]; omega),
      dite_eq_left (by simp only [Fin.val_succ, Fin.val_castAdd]; omega)]
    rfl
  have h0 : ∀ j : Fin (s + d + 1), s ≤ (j : ℕ) → padZero (s + d) s Y j = 0 := by
    intro j hj
    unfold padZero
    split_ifs with h
    · have e : (⟨j, h⟩ : Fin (s + 1)) = Fin.last s := by
        rw [Fin.ext_iff, Fin.val_last]
        show (j : ℕ) = s
        omega
      rw [e, hY]
    · rfl
  have h2 : ∀ i : Fin d,
      offspring (padZero (s + d) s Y (Fin.natAdd s i).castSucc)
        (padZero (s + d) s Y (Fin.natAdd s i).succ) = 1 := by
    intro i
    rw [h0 _ (by simp only [Fin.val_castSucc, Fin.val_natAdd]; omega),
      h0 _ (by simp only [Fin.val_succ, Fin.val_natAdd]; omega), offspring_zero, ite_eq_left rfl]
  simp only [h1, h2, Finset.prod_const_one, mul_one]

/-- The parity law as a sum over the extinction times. -/
private lemma parityLaw_eq_sum (hwb : WalkBranching) (r u : ℕ) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (e : Fin r → ZMod 2) (a : ZMod 2) (ha : (u : ZMod 2) = a)
    [∀ s, Decidable (∀ j, s ≤ j → j ≤ r → statePar a r e j = 0)] :
    parityLaw r u e = ∑ s ∈ Finset.Icc 1 r,
      if (∀ j, s ≤ j → j ≤ r → statePar a r e j = 0) then
        prescribedMass u s (statePar a r e) else 0 := by
  classical
  have hstep : ∀ s ∈ Finset.Icc 1 r, (∑' X : Fin (r + 1) → ℕ,
        if X 0 = u ∧ (∀ j : Fin (r + 1), (X j : ZMod 2) = statePar a r e j) ∧
            (∀ j : Fin (r + 1), X j = 0 ↔ s ≤ (j : ℕ))
          then (pathWeight r X : ℝ≥0∞) else 0)
      = if (∀ j, s ≤ j → j ≤ r → statePar a r e j = 0) then
          prescribedMass u s (statePar a r e) else 0 := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.1 hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsr
    set f := statePar a (s + d) e with hf
    have hf0 : f 0 = a := by rw [hf, statePar]
    have hinj : Function.Injective (padZero (s + d) s) := by
      intro Y Z h
      funext i
      have hi := i.2
      have := congrFun h ⟨i, by omega⟩
      simpa [padZero, hi] using this
    have hv : ∀ (Y : Fin (s + 1) → ℕ) (j : Fin (s + d + 1)) (hj : (j : ℕ) < s + 1),
        padZero (s + d) s Y j = Y ⟨j, hj⟩ := fun Y j hj => dite_eq_left hj
    have hbig : ∀ (Y : Fin (s + 1) → ℕ) (j : Fin (s + d + 1)), s < (j : ℕ) →
        padZero (s + d) s Y j = 0 := fun Y j hj => dite_eq_right (by omega)
    have key : ∀ Y : Fin (s + 1) → ℕ,
        (padZero (s + d) s Y 0 = u ∧
          (∀ j : Fin (s + d + 1), (padZero (s + d) s Y j : ZMod 2) = f j) ∧
          (∀ j : Fin (s + d + 1), padZero (s + d) s Y j = 0 ↔ s ≤ (j : ℕ))) ↔
        (ExtinctAt u s Y ∧ HasParities s f Y) ∧ (∀ j, s ≤ j → j ≤ s + d → f j = 0) := by
      intro Y
      have h00 : padZero (s + d) s Y 0 = Y 0 := hv Y 0 (by simp)
      unfold ExtinctAt HasParities
      constructor
      · rintro ⟨h0, hp, hz⟩
        refine ⟨⟨⟨h00.symm.trans h0, fun i => ?_⟩, fun i _ _ => ?_⟩, fun n hn hnr => ?_⟩
        · have hi := i.2
          have h := hz ⟨i, by omega⟩
          rw [hv Y ⟨i, by omega⟩ hi] at h
          rw [h, Fin.ext_iff, Fin.val_last]
          show s ≤ (i : ℕ) ↔ (i : ℕ) = s
          omega
        · have hi := i.2
          have h := hp ⟨i, by omega⟩
          rwa [hv Y ⟨i, by omega⟩ hi] at h
        · have h1 := hp ⟨n, by omega⟩
          have h2 : padZero (s + d) s Y ⟨n, by omega⟩ = 0 := (hz _).2 hn
          rw [h2, Nat.cast_zero] at h1
          exact h1.symm
      · rintro ⟨⟨⟨h0, hz⟩, hp⟩, hQ⟩
        have hlast : Y (Fin.last s) = 0 := (hz _).2 rfl
        refine ⟨h00.trans h0, fun j => ?_, fun j => ?_⟩
        · rcases lt_or_ge (j : ℕ) s with hj | hj
          · rw [hv Y j (by omega)]
            rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
            · have e0 : (⟨j, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext h
              rw [e0, h0, h, hf0]
              exact ha
            · exact hp ⟨j, by omega⟩ h hj
          · have h2 : padZero (s + d) s Y j = 0 := by
              rcases hj.lt_or_eq with h | h
              · exact hbig Y j h
              · rw [hv Y j (by omega)]
                have e1 : (⟨j, by omega⟩ : Fin (s + 1)) = Fin.last s := by
                  rw [Fin.ext_iff, Fin.val_last]
                  exact h.symm
                rw [e1, hlast]
            rw [h2, Nat.cast_zero, hQ j hj (by omega)]
        · rcases lt_or_ge (j : ℕ) (s + 1) with hj | hj
          · rw [hv Y j hj, hz, Fin.ext_iff, Fin.val_last]
            show (j : ℕ) = s ↔ s ≤ (j : ℕ)
            omega
          · rw [hbig Y j (by omega)]
            exact iff_of_true rfl (by omega)
    rw [← hinj.tsum_eq]
    · split_ifs with hQ
      · unfold prescribedMass
        refine tsum_congr fun Y => ?_
        by_cases h : ExtinctAt u s Y ∧ HasParities s f Y
        · rw [ite_eq_left ((key Y).2 ⟨h, hQ⟩), ite_eq_left h,
            weight_padZero s d Y ((h.1.2 _).2 rfl)]
        · rw [ite_eq_right (fun h' => h ((key Y).1 h').1), ite_eq_right h]
      · exact ENNReal.tsum_eq_zero.2 fun Y => ite_eq_right fun h' => hQ ((key Y).1 h').2
    · intro X hX
      rw [Function.mem_support] at hX
      have h : X 0 = u ∧ (∀ j : Fin (s + d + 1), (X j : ZMod 2) = f j) ∧
          (∀ j : Fin (s + d + 1), X j = 0 ↔ s ≤ (j : ℕ)) := by
        by_contra h
        exact hX (ite_eq_right h)
      refine ⟨fun i => X ⟨i, by omega⟩, funext fun j => ?_⟩
      unfold padZero
      split_ifs with hj
      · rfl
      · exact ((h.2.2 j).2 (by omega)).symm
  rw [hwb r u hr hu e, ← Finset.sum_congr rfl hstep,
    ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun X => ?_
  by_cases hw : pathWeight r X = 0
  · simp [hw]
  by_cases h : X 0 = u ∧ X (Fin.last r) = 0 ∧
      ∀ j : Fin r, ((X j.castSucc + X j.succ : ℕ) : ZMod 2) = e j
  · rw [ite_eq_left h]
    obtain ⟨h0, hl, hp⟩ := h
    have hp' := (parity_iff r e X a (by rw [h0, ha])).1 hp
    obtain ⟨s, hs1, hsr, hz⟩ := zero_from r u (by omega) X h0 hl hw
    rw [Finset.sum_eq_single s, ite_eq_left ⟨h0, hp', hz⟩]
    · intro s' hs' hne
      refine ite_eq_right fun h' => hne ?_
      have hs'r := (Finset.mem_Icc.1 hs').2
      have h1 : s' ≤ s := (h'.2.2 ⟨s, by omega⟩).1 ((hz _).2 le_rfl)
      have h2 : s ≤ s' := (hz ⟨s', by omega⟩).1 ((h'.2.2 _).2 le_rfl)
      omega
    · intro hns
      exact absurd (Finset.mem_Icc.2 ⟨hs1, hsr⟩) hns
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro s hs
    refine ite_eq_right fun h' => h ?_
    obtain ⟨h0, hp', hz⟩ := h'
    exact ⟨h0, (hz _).2 (Finset.mem_Icc.1 hs).2, (parity_iff r e X a (by rw [h0, ha])).2 hp'⟩

/-- Lemma on parities. -/
theorem ParityLemmaPiece_holds : WalkBranching → ParityUpper → ParityLower → ParityDomination := by
  classical
  intro hwb hup ⟨c, C, hc, hC, hlow⟩
  refine ⟨max C c⁻¹, lt_max_of_lt_left hC, fun r t hr ht e => ?_⟩
  set k := if Even t then 2 else 1 with hk
  have hk12 : k = 1 ∨ k = 2 := by
    rw [hk]
    split_ifs <;> simp
  have hk1 : 1 ≤ k := by omega
  have hpar : (k : ZMod 2) = (t : ZMod 2) := by
    rw [hk, ← ZMod.natCast_mod t 2]
    split_ifs with h
    · rw [Nat.even_iff.1 h]
      decide
    · rw [Nat.odd_iff.1 (Nat.not_even_iff_odd.1 h)]
  rw [parityLaw_eq_sum hwb r t hr ht e _ rfl, parityLaw_eq_sum hwb r k hr hk1 e _ hpar,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.1 hs
  split_ifs
  swap
  · exact zero_le
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set f := statePar (t : ZMod 2) r e
  refine (hup t s ht hs1 f).trans (le_trans ?_ (mul_le_mul' le_rfl (hlow k hk12 s hs1 f)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ max C c⁻¹ * (r : ℝ) ^ max C c⁻¹ * (c * (s : ℝ) ^ (-C)) := by
    have e1 : c⁻¹ * (s : ℝ) ^ C * (c * (s : ℝ) ^ (-C)) = 1 := by
      have : (s : ℝ) ^ C ≠ 0 := (Real.rpow_pos_of_pos hs0 C).ne'
      rw [Real.rpow_neg hs0.le]
      field_simp
    have e2 : (s : ℝ) ^ C ≤ (r : ℝ) ^ max C c⁻¹ :=
      (Real.rpow_le_rpow hs0.le (by exact_mod_cast hsr) hC.le).trans
        (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _))
    calc (1 : ℝ) = c⁻¹ * (s : ℝ) ^ C * (c * (s : ℝ) ^ (-C)) := e1.symm
      _ ≤ max C c⁻¹ * (r : ℝ) ^ max C c⁻¹ * (c * (s : ℝ) ^ (-C)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _) e2 (by positivity) (le_trans hC.le (le_max_left _ _)))
            (by positivity)
  calc (2 : ℝ) ^ (1 - (s : ℤ)) = 1 * (2 : ℝ) ^ (1 - (s : ℤ)) := (one_mul _).symm
    _ ≤ max C c⁻¹ * (r : ℝ) ^ max C c⁻¹ * (c * (s : ℝ) ^ (-C)) * (2 : ℝ) ^ (1 - (s : ℤ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = max C c⁻¹ * (r : ℝ) ^ max C c⁻¹ * (c * (s : ℝ) ^ (-C) * (2 : ℝ) ^ (1 - (s : ℤ))) := by
        ring

end ArwPaired
