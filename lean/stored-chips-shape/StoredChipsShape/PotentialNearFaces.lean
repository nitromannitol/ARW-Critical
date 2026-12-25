import StoredChipsShape.Claims
import ArwStacks.NetExt
import ArwPoint.DiscreteMax

/-!
Potentials of bounded fields near the faces of a cube (S l.293). In one coordinate the product of
the distances to the two faces is a barrier: its lattice average is smaller than its value by a
constant. The maximum principle bounds the potential by it. So the scaled potentials are small near
the faces.
-/

open MeasureTheory Filter
open scoped Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### The barrier -/

/-- `d` times the product of the distances to the two faces in the coordinate `i`. -/
private noncomputable def wall (z : Site d) (n : ℕ) (i : Fin d) (y : Site d) : ℝ :=
  d * (((y i - z i + 1 : ℤ) : ℝ) * ((z i + n - y i : ℤ) : ℝ))

private lemma wall_avg [NeZero d] (z : Site d) (n : ℕ) (i : Fin d) (y : Site d) :
    nbrAvg (wall z n i) y = wall z n i y - 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h : ∀ j : Fin d, wall z n i (nbr y (j, true)) + wall z n i (nbr y (j, false))
      = 2 * wall z n i y + if j = i then -(2 * (d : ℝ)) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [wall, nbr, Function.update_self, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      ring
    · simp only [wall, nbr, Function.update_of_ne (Ne.symm hj), hj, ite_false]
      ring
  unfold nbrAvg
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  field_simp
  ring

private lemma nbr_near (y : Site d) (e : Fin d × Bool) (i : Fin d) :
    y i - 1 ≤ nbr y e i ∧ nbr y e i ≤ y i + 1 := by
  obtain ⟨j, s⟩ := e
  by_cases hj : i = j
  · subst hj
    simp only [nbr, Function.update_self]
    split_ifs <;> omega
  · simp only [nbr, Function.update_of_ne hj]
    omega

/-- A function that is `0` off `V` and exceeds its lattice average by at most `M` lies below `M`
times the barrier. -/
private lemma le_wall [NeZero d] {n : ℕ} {z : Site d} {V : Finset (Site d)}
    (hV : V ⊆ shift d z (cube d n)) (g : Site d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x ∉ V, g x = 0) (h : ∀ x ∈ V, g x - nbrAvg g x ≤ M) (i : Fin d) {x : Site d}
    (hx : x ∈ V) : g x ≤ M * wall z n i x := by
  have e : ∀ y, nbrAvg (fun u => g u - M * wall z n i u) y
      = nbrAvg g y - M * nbrAvg (wall z n i) y := fun y => by
    simp only [nbrAvg, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  have h1 : g x - M * wall z n i x ≤ 0 := by
    refine ArwPoint.DiscreteMax_holds d V (fun u => g u - M * wall z n i u) 0 (fun y hy => ?_)
      (fun y hy p hp => ?_) x hx
    · rw [e, wall_avg]
      linarith [h y hy]
    · have h2 := NetExt.mem_V.1 (hV hy) i
      have h3 := nbr_near y p i
      have h4 : 0 ≤ wall z n i (nbr y p) := by
        refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ ?_)
        · exact_mod_cast (by omega : 0 ≤ nbr y p i - z i + 1)
        · exact_mod_cast (by omega : 0 ≤ z i + n - nbr y p i)
      change g (nbr y p) - M * wall z n i (nbr y p) ≤ 0
      rw [h0 _ hp]
      linarith [mul_nonneg hM h4]
  linarith

private lemma wall_le {n : ℕ} {z x : Site d} (hx : x ∈ shift d z (cube d n)) (i : Fin d) :
    wall z n i x ≤ d * (n * ((min (x i - z i + 1) (z i + n - x i) : ℤ) : ℝ)) := by
  have h := NetExt.mem_V.1 hx i
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 : (x i - z i + 1) * (z i + n - x i) ≤ n * min (x i - z i + 1) (z i + n - x i) := by
    rcases le_total (x i - z i + 1) (z i + n - x i) with h2 | h2
    · rw [min_eq_left h2, mul_comm (n : ℤ)]
      exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    · rw [min_eq_right h2]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  exact_mod_cast h1

/-- The first clause of `PotentialCompactness`, with the constant `d`. -/
lemma potCube_boundary_le [NeZero d] {n : ℕ} {z : Site d} {V : Finset (Site d)}
    (hV : V ⊆ shift d z (cube d n)) (f : Site d → ℝ) {M : ℝ} (hf : ∀ x ∈ V, |f x| ≤ M)
    {x : Site d} (hx : x ∈ V) (i : Fin d) :
    |gpot V f x| ≤ d * M * n * ((min (x i - z i + 1) (z i + n - x i) : ℤ) : ℝ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf x hx)
  have h0 : ∀ y ∉ V, gpot V f y = 0 := fun y hy => dite_eq_right hy
  have hl : ∀ y ∈ V, gpot V f y - nbrAvg (gpot V f) y = f y := fun y hy =>
    NetExt.ext0_lap V (fun j => f j) y hy
  have h1 : gpot V f x ≤ M * wall z n i x :=
    le_wall hV _ hM h0 (fun y hy => (hl y hy).trans_le (abs_le.1 (hf y hy)).2) i hx
  have h2 : -gpot V f x ≤ M * wall z n i x := by
    refine le_wall hV (fun y => -gpot V f y) hM (fun y hy => by rw [h0 y hy, neg_zero])
      (fun y hy => ?_) i hx
    have e : nbrAvg (fun y => -gpot V f y) y = -nbrAvg (gpot V f) y := by
      simp only [nbrAvg, Finset.sum_neg_distrib, neg_div]
    rw [e]
    linarith [hl y hy, (abs_le.1 (hf y hy)).1]
  have h3 := mul_le_mul_of_nonneg_left (wall_le (hV hx) i) hM
  refine (abs_le.2 ⟨by linarith, h1⟩).trans (h3.trans_eq ?_)
  ring

/-! ### The scaled potentials near the faces -/

/-- The bound at a point of `ℝ^d` whose scaled distance from a face is at most `t`. -/
lemma potCube_scaled_face [NeZero d] {L : ℝ} (hL : 0 < L) {n : ℕ} {z : Site d} (f : Site d → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ shift d z (cube d n), |f x| ≤ M) (x : Pt d) (i : Fin d)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : L * x i - z i + 1 ≤ t * L ∨ z i + n - L * x i + 1 ≤ t * L) :
    |scaledPot L (shift d z (cube d n)) f x| ≤ d * M * (n / L) * t := by
  unfold scaledPot
  by_cases hy : cellOf L x ∈ shift d z (cube d n)
  · have h1 := potCube_boundary_le Finset.Subset.rfl f hf hy i
    have h2 : ((min (cellOf L x i - z i + 1) (z i + n - cellOf L x i) : ℤ) : ℝ) ≤ t * L := by
      have h3 : (cellOf L x i : ℝ) ≤ L * x i := Int.floor_le _
      have h4 : L * x i < cellOf L x i + 1 := Int.lt_floor_add_one _
      rw [Int.cast_min]
      push_cast
      rcases ht with ht | ht
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    rw [abs_div, abs_of_pos (pow_pos hL 2), div_le_iff₀ (pow_pos hL 2)]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    field_simp
  · have h1 : gpot (shift d z (cube d n)) f (cellOf L x) = 0 := dite_eq_right hy
    rw [h1, zero_div, abs_zero]
    positivity

/-- For large `k` the corners and the sides are close to those of the limit cube. -/
lemma potCube_scales {L : ℕ → ℝ} {n : ℕ → ℕ} {z : ℕ → Site d} {a : Fin d → ℝ} {ℓ : ℝ}
    (h : ScaledCubes L n z a ℓ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, 0 < L k ∧ 1 ≤ η * L k ∧ (∀ i, |(z k i : ℝ) - a i * L k| ≤ η * L k) ∧
      |(n k : ℝ) - ℓ * L k| ≤ η * L k := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ {u : ℕ → ℝ} {c : ℝ}, Tendsto (fun k => u k / L k) atTop (𝓝 c) →
      ∀ᶠ k in atTop, 0 < L k → |u k - c * L k| ≤ η * L k := by
    intro u c hu
    filter_upwards [Metric.tendsto_nhds.1 hu η hη] with k hk hLk
    rw [Real.dist_eq] at hk
    have e : u k - c * L k = (u k / L k - c) * L k := by
      rw [sub_mul, div_mul_cancel₀ _ hLk.ne']
    rw [e, abs_mul, abs_of_pos hLk]
    exact mul_le_mul_of_nonneg_right hk.le hLk.le
  filter_upwards [h1.eventually_gt_atTop 0, h1.eventually_ge_atTop (1 / η),
    eventually_all.2 fun i => key (h2 i), key h3] with k a1 a2 a3 a4
  refine ⟨a1, ?_, fun i => a3 i a1, a4 a1⟩
  rw [div_le_iff₀ hη] at a2
  linarith

/-- Near the faces of the limit cube, and outside it, the scaled potentials are uniformly small. -/
lemma potCube_near_face [NeZero d] {L : ℕ → ℝ} {n : ℕ → ℕ} {z : ℕ → Site d} {a : Fin d → ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ScaledCubes L n z a ℓ) {f : ℕ → Site d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ k in atTop, ∀ (x : Pt d) (i : Fin d),
      (x i ≤ a i + s ∨ a i + ℓ - s ≤ x i) →
        |scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) x| < ε := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = d * M * (ℓ + 1) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ε / (4 * (D + 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hsD : s * (4 * (D + 1)) = ε := by
    rw [hs]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨s, hs0, ?_⟩
  filter_upwards [potCube_scales h (lt_min hs0 one_pos)] with k hk x i hx
  obtain ⟨hL, h1, hz, hn⟩ := hk
  have hη1 : min s 1 * L k ≤ s * L k := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
  have hη2 : min s 1 * L k ≤ 1 * L k := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
  have hz' := abs_le.1 (hz i)
  have hn' := abs_le.1 hn
  have hnL : (n k : ℝ) / L k ≤ ℓ + 1 := by
    rw [div_le_iff₀ hL]
    linarith
  have h2 : |scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) x|
      ≤ d * M * (n k / L k) * (4 * s) := by
    refine potCube_scaled_face hL (f k) hM (hf k) x i (by positivity) ?_
    rcases hx with hx | hx
    · left
      linarith [mul_le_mul_of_nonneg_left hx hL.le]
    · right
      linarith [mul_le_mul_of_nonneg_left hx hL.le]
  have h3 : d * M * (n k / L k) * (4 * s) ≤ D * (4 * s) := by
    rw [hD]
    gcongr
  linarith

end HeightStacks.Shape
