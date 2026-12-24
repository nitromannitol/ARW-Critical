/-
Confinement (`spread.tex`, l.402-404). If some instruction is used outside `B_{2R}`, then either
the stabilization of `B_{3R}` makes more than `θ (R/10)^2` jumps somewhere, or there is a long
empty path with small odometer.
-/
import Spread.Pieces
import ArwDensity.Means
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

private lemma mem_box' {d n : ℕ} {x : Site d} :
    x ∈ box d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [box, Fintype.mem_piFinset]

private lemma isCube_box (d n : ℕ) : IsCube (box d n) := by
  refine ⟨fun _ => -(n : ℤ), 2 * n + 1, by omega, ?_⟩
  ext x
  simp only [ArwDensity.shift, Finset.mem_map_equiv, mem_box', cube, Fintype.mem_piFinset,
    Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  have : (Equiv.addRight (fun _ : Fin d => -(n : ℤ))).symm x i = x i + n := by simp
  rw [this]
  omega

private lemma adj_coord {d : ℕ} {w x : Site d} (h : Adj w x) (i : Fin d) :
    (w i - x i).natAbs ≤ 1 := by
  have h1 : ∑ k, (w k - x k).natAbs = 1 := h
  exact h1 ▸ Finset.single_le_sum (f := fun k => (w k - x k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- A power of `aR + b` is absorbed by half of an exponential in `R`. -/
private lemma poly_exp (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ,
      ((6 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * R) ≤ C * Real.exp (-(κ / 2) * R) := by
  refine ⟨d.factorial * (12 / κ) ^ d * Real.exp (κ / 12), by positivity, fun R => ?_⟩
  set X : ℝ := κ / 12 * (6 * R + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 := Real.pow_div_factorial_le_exp X hX0 d
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : ((6 * R + 1 : ℕ) : ℝ) ^ d = (12 / κ) ^ d * X ^ d := by
    rw [← mul_pow]; congr 1; rw [hX]; push_cast; field_simp
  have h3 : Real.exp X * Real.exp (-κ * R)
      = Real.exp (κ / 12) * Real.exp (-(κ / 2) * R) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hX]; ring
  calc ((6 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * R)
      ≤ (12 / κ) ^ d * (Real.exp X * d.factorial) * Real.exp (-κ * R) := by
        rw [h2]; gcongr
    _ = d.factorial * (12 / κ) ^ d * (Real.exp X * Real.exp (-κ * R)) := by ring
    _ = _ := by rw [h3]; ring

/-- `ConfinementAssembly` at one dimension and rate, from `p:empty_path` there. -/
theorem confinement_at (d : ℕ) [NeZero d] (lam : ℝ) (empty : EmptyPathFor (arwModel d lam))
    (mono : JumpsMono) (stable : StableVolume) (back : PathBack) (segment : Segment)
    (hd : 1 ≤ d) (hlam : 0 < lam) (tail : BoxTailAt d lam) : Confinement d lam := by
  intro p hp
  obtain ⟨θ, hθ, c2, hc2, H0, hH0, C2, hE⟩ := empty
  obtain ⟨C1, c1, hc1, hT⟩ := tail p hp
  set μ := stackMeasure d lam p with hμ
  have : IsProbabilityMeasure μ := stackProb_holds d lam p (by omega) hlam
  -- the two rates
  set κ1 : ℝ := c1 * Real.sqrt θ / 10 with hκ1
  set κ2 : ℝ := c2 / 2 with hκ2
  have hκ1p : 0 < κ1 := by have := Real.sqrt_pos.2 hθ; positivity
  have hκ2p : 0 < κ2 := by positivity
  set κ : ℝ := min κ1 κ2 with hκ
  have hκp : 0 < κ := lt_min hκ1p hκ2p
  obtain ⟨P, hP0, hP⟩ := poly_exp d hκp
  set A1 : ℝ := max C1 0 * Real.exp (c1 * (Real.sqrt θ + 1)) with hA1
  set A2 : ℝ := max C2 0 * Real.exp (c2 * 2) with hA2
  have hA10 : 0 ≤ A1 := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hA20 : 0 ≤ A2 := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  -- from `R1` on the geometry and the lengths are in range
  set R1 : ℕ := max (max 8 (10 * H0)) (10 * (⌈1 / Real.sqrt θ⌉₊ + 1)) with hR1
  set C : ℝ := max ((A1 + A2) * P) (Real.exp (κ / 2 * R1)) with hC
  refine ⟨C, κ / 2, by positivity, fun R hR => ?_⟩
  rcases lt_or_ge R R1 with hsmall | hbig
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    have h1 : Real.exp (κ / 2 * R) ≤ C :=
      (Real.exp_le_exp.2 (by
        have : (R : ℝ) ≤ R1 := by exact_mod_cast hsmall.le
        gcongr)).trans (le_max_right _ _)
    calc (1 : ℝ) = Real.exp (κ / 2 * R) * Real.exp (-(κ / 2) * R) := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      _ ≤ C * Real.exp (-(κ / 2) * R) := by gcongr
  have hR8 : 8 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
  have hRH : 10 * H0 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  have hRθ : 10 * (⌈1 / Real.sqrt θ⌉₊ + 1) ≤ R := le_trans (le_max_right _ _) hbig
  set H : ℕ := R / 10 with hH
  set a : ℕ := (5 * R + 3) / 4 with ha
  set b : ℕ := 7 * R / 4 with hb
  set l : ℕ := b - a with hl
  set R0 : ℕ := ⌊Real.sqrt θ * H⌋₊ with hR0
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hHθ : 1 ≤ Real.sqrt θ * H := by
    have h1 : ⌈1 / Real.sqrt θ⌉₊ ≤ H := by omega
    have h2 : 1 / Real.sqrt θ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hsθ] at h2
    linarith
  have hR01 : 1 ≤ R0 := Nat.le_floor (by exact_mod_cast hHθ)
  -- the two bad events
  let E1 : Set (Stacks d) := ⋃ y ∈ box d (3 * R),
    {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d (box d (3 * R)) ω y}
  let E2 : Set (Stacks d) := ⋃ x0 ∈ box d a,
    Prod.snd ⁻¹' {ins | LongEmptyPath (arwModel d lam) θ H l x0 ins}
  have hsub : {ω : Stacks d | ∃ x ∉ box d (2 * R), odometer d (cutInput d R ω) x ≠ 0}
      ⊆ E1 ∪ E2 := by
    intro ω hω
    by_contra hbad
    rw [Set.mem_union, not_or] at hbad
    obtain ⟨h1, h2⟩ := hbad
    set ω' := cutInput d R ω with hω'
    have hzero : ∀ y, y ∉ box d R → ω'.1 y = 0 := fun y hy => ite_eq_right hy
    have hsmallJ : ∀ y ∈ box d (3 * R),
        jumpsV d (box d (3 * R)) ω' y ≤ (⌊θ * (H : ℝ) ^ 2⌋₊ : ℕ∞) := by
      intro y hy
      have hω1 : jumpsV d (box d (3 * R)) ω' y ≤ jumpsV d (box d (3 * R)) ω y := by
        refine (mono d _ _ ω'.1 ω.1 ω.2 subset_rfl (fun z _ => ?_) y).2
        simp only [hω', cutInput]
        split <;> simp
      refine hω1.trans ?_
      have h3 : ¬ ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d (box d (3 * R)) ω y := fun h =>
        h1 (Set.mem_iUnion₂.2 ⟨y, hy, h⟩)
      have h4 : R0 ^ 2 ≤ ⌊θ * (H : ℝ) ^ 2⌋₊ := by
        refine Nat.le_floor ?_
        have h5 : (R0 : ℝ) ≤ Real.sqrt θ * H := Nat.floor_le (by positivity)
        have h6 := pow_le_pow_left₀ (Nat.cast_nonneg R0) h5 2
        rw [mul_pow, Real.sq_sqrt hθ.le] at h6
        exact_mod_cast h6
      exact (not_le.1 h3).le.trans (by exact_mod_cast h4)
    -- an instruction is used in `B_{3R} \ B_{2R}`
    have hshell : ∃ x ∈ box d (3 * R), x ∉ box d (2 * R) ∧ odoV d (box d (3 * R)) ω' x ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨x, hx, hodo⟩ := hω
      exact hodo (stable d ω' R hR hzero hno x hx)
    obtain ⟨x, -, hx2, hodo⟩ := hshell
    have hxR : x ∉ box d R := fun h => hx2 (mem_box'.2 fun i => by
      have := mem_box'.1 h i; push_cast; omega)
    obtain ⟨Γ, z, w, hchain, hhead, hlast, hz, hadj, hjump⟩ :=
      back d (box d (3 * R)) ω' x (hzero x hxR) hodo
    have hzR : z ∈ box d (a - 1) := by
      have hzR' : z ∈ box d R := by
        by_contra h; exact hz (hzero z h)
      refine mem_box'.2 fun i => ?_
      have := mem_box'.1 hzR' i
      omega
    have hwb : w ∉ box d (b - 1) := by
      intro h
      refine hx2 (mem_box'.2 fun i => ?_)
      have := mem_box'.1 h i
      have := adj_coord hadj i
      push_cast
      omega
    obtain ⟨Δ, x0, xe, hΔ, hΔh, hΔl, hΔm, hx0, i, hfar⟩ :=
      segment d Γ z w a b (by omega) (by omega) hchain hhead hlast hzR hwb
    refine h2 (Set.mem_iUnion₂.2 ⟨x0, hx0, ?_⟩)
    have hnear : ∀ y ∈ nearPath H Δ, y ∈ box d (3 * R) ∧ y ∉ box d R := by
      rintro y ⟨v, hv, hyv⟩
      obtain ⟨-, hvb, hva⟩ := hΔm v hv
      simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hyv
      constructor
      · refine mem_box'.2 fun j => ?_
        have := mem_box'.1 hvb j
        have := hyv j
        push_cast
        omega
      · rw [mem_box'] at hva ⊢
        push Not at hva ⊢
        obtain ⟨j, hj⟩ := hva
        refine ⟨j, fun hj' => ?_⟩
        have := hyv j
        by_cases hneg : -((a - 1 : ℕ) : ℤ) ≤ v j
        · have := hj hneg; omega
        · omega
    have hodoIn : ∀ y, odoIn (arwModel d lam) ↑(box d (3 * R)) ω'.1 ω'.2 y
        = jumpsV d (box d (3 * R)) ω' y := by
      intro y
      refine le_antisymm (iSup₂_le fun Q hQ => ?_) ?_
      · exact (mono d Q _ ω'.1 ω'.1 ω'.2 (by exact_mod_cast hQ) (fun _ _ => le_rfl) y).2
      · exact le_iSup₂_of_le (box d (3 * R)) subset_rfl le_rfl
    change LongEmptyPath (arwModel d lam) θ H l x0 ω'.2
    refine ⟨↑(box d (3 * R)), ω'.1, Δ, xe, hΔ, hΔh, hΔl, ⟨i, hfar⟩, fun v hv => ?_,
      fun y hy => ?_, fun y hy => ?_⟩
    · rw [hodoIn]
      exact hjump v (hΔm v hv).1
    · exact ⟨(hnear y hy).1, hzero y (hnear y hy).2⟩
    · rw [hodoIn]
      exact hsmallJ y (hnear y hy).1
  -- the two bounds
  have hbox : ∀ n : ℕ, n ≤ 3 * R → ((box d n).card : ℝ) ≤ ((6 * R + 1 : ℕ) : ℝ) ^ d := by
    intro n hn
    rw [card_box]
    push_cast
    have : (n : ℝ) ≤ 3 * R := by exact_mod_cast hn
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hsum : ∀ (n : ℕ), n ≤ 3 * R → ∀ (S : Site d → Set (Stacks d)) (B : ℝ), 0 ≤ B →
      (∀ y, μ (S y) ≤ ENNReal.ofReal B) →
      μ (⋃ y ∈ box d n, S y) ≤ ENNReal.ofReal (((6 * R + 1 : ℕ) : ℝ) ^ d * B) := by
    intro n hn S B hB hS
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun y _ => hS y).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbox n hn) hB)
  have hb1 : ∀ y, μ {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d (box d (3 * R)) ω y}
      ≤ ENNReal.ofReal (A1 * Real.exp (-κ * R)) := by
    intro y
    refine (hT _ (isCube_box d _) y R0 hR01).trans (ENNReal.ofReal_le_ofReal ?_)
    have hR0low : Real.sqrt θ * ((R : ℝ) / 10 - 1) - 1 ≤ R0 := by
      have h1 : Real.sqrt θ * H - 1 ≤ R0 := by
        have := Nat.lt_floor_add_one (Real.sqrt θ * H)
        rw [← hR0] at this
        linarith
      have h2 : (R : ℝ) / 10 - 1 ≤ H := by
        have h3 : R ≤ 10 * H + 10 := by omega
        have h4 : (R : ℝ) ≤ 10 * H + 10 := by exact_mod_cast h3
        linarith
      have := mul_le_mul_of_nonneg_left h2 hsθ.le
      linarith
    have hexp : -c1 * R0 ≤ c1 * (Real.sqrt θ + 1) + -κ * R := by
      have h1 := mul_le_mul_of_nonneg_left hR0low hc1.le
      have h2 : κ * R ≤ κ1 * R := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      have h3 : c1 * (Real.sqrt θ * ((R : ℝ) / 10 - 1) - 1)
          = κ1 * R - c1 * (Real.sqrt θ + 1) := by rw [hκ1]; ring
      linarith
    calc C1 * Real.exp (-c1 * R0)
        ≤ max C1 0 * Real.exp (c1 * (Real.sqrt θ + 1) + -κ * R) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
            (le_max_right _ _)
      _ = A1 * Real.exp (-κ * R) := by rw [Real.exp_add, hA1, mul_assoc]
  have hb2 : ∀ x0 : Site d,
      μ (Prod.snd ⁻¹' {ins | LongEmptyPath (arwModel d lam) θ H l x0 ins})
        ≤ ENNReal.ofReal (A2 * Real.exp (-κ * R)) := by
    intro x0
    have hlR : R ≤ 2 * l + 4 := by omega
    have hsnd : ∀ S : Set (Site d → ℕ → Instr d),
        μ (Prod.snd ⁻¹' S) ≤ (arwModel d lam).μ S := by
      intro S
      have := isProbabilityMeasure_instrLaw d lam (by omega) hlam
      have h : Prod.snd ⁻¹' S = (Set.univ : Set (Site d → ℕ)) ×ˢ S := by ext; simp
      rw [h, hμ, stackMeasure, Measure.prod_prod, measure_univ, one_mul]
      exact le_rfl
    refine (hsnd _).trans ((hE H (by omega) l (by omega) x0).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have hexp : -c2 * l ≤ c2 * 2 + -κ * R := by
      have h1 : (R : ℝ) ≤ 2 * l + 4 := by exact_mod_cast hlR
      have h2 : κ * R ≤ κ2 * R := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h1 hκ2p.le
      have h4 : κ2 * (2 * l + 4) = c2 * l + c2 * 2 := by rw [hκ2]; ring
      linarith
    calc C2 * Real.exp (-c2 * l)
        ≤ max C2 0 * Real.exp (c2 * 2 + -κ * R) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
            (le_max_right _ _)
      _ = A2 * Real.exp (-κ * R) := by rw [Real.exp_add, hA2, mul_assoc]
  have h1 := hsum (3 * R) le_rfl _ _ (mul_nonneg hA10 (Real.exp_pos _).le) hb1
  have h2 := hsum a (by omega) _ _ (mul_nonneg hA20 (Real.exp_pos _).le) hb2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((6 * R + 1 : ℕ) : ℝ) ^ d * (A1 * Real.exp (-κ * R))
        + ((6 * R + 1 : ℕ) : ℝ) ^ d * (A2 * Real.exp (-κ * R))
      = (A1 + A2) * (((6 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * R)) := by ring
    _ ≤ (A1 + A2) * (P * Real.exp (-(κ / 2) * R)) :=
        mul_le_mul_of_nonneg_left (hP R) (add_nonneg hA10 hA20)
    _ ≤ C * Real.exp (-(κ / 2) * R) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem ConfinementAssembly_holds : ConfinementAssembly :=
  fun empty _ mono _ stable back segment d lam hd hlam tail =>
    have : NeZero d := ⟨by omega⟩
    confinement_at d lam (empty d hd lam hlam) mono stable back segment hd hlam tail

end ArwSpread
