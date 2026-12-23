import OdometerGrowth.SlopeLemma
import RandomSandpile.Proofs.Sec7.Compactness
import RandomSandpile.Proofs.Sec7.OneDimToppling

/-!
# A high value of the open odometer gives many slopes

The open odometer `v` of `η` cut off to `n W` vanishes outside a box of side of order `n`, so by
the slope lemma every small slope touches `v` from above at a site where `v` is at least half the
given value. At a touching site outside `n W` the discrete Laplacian of `v` vanishes, so the slope
is an integer vector; these slopes have no volume.
-/

noncomputable section

open MeasureTheory Metric
open scoped Pointwise ENNReal

namespace OdometerGrowth

variable {d : ℕ}

private theorem finite_boxZ (r : ℝ) : (boxZ r : Set (Site d)).Finite := by
  refine (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-⌈r⌉) ⌈r⌉).subset fun y hy i => ?_
  have h := abs_le.mp ((hy i).trans (Int.le_ceil r))
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem abs_le_of_mem_dClosure_boxZ {r : ℝ} {y : Site d} (hy : y ∈ dClosure (boxZ r))
    (i : Fin d) : |(y i : ℝ)| ≤ r + 1 := by
  rcases hy with hy | ⟨-, x, hx, j, h | h⟩
  · linarith [hy i]
  all_goals
    have h1 := abs_le.mp (hx i)
    have h2 := congrFun h i
    have h3 : 0 ≤ (unit j : Site d) i ∧ (unit j : Site d) i ≤ 1 := by
      rw [unit, Pi.single_apply]
      split <;> omega
    have h4 : (0 : ℝ) ≤ ((unit j : Site d) i : ℝ) := by exact_mod_cast h3.1
    have h5 : ((unit j : Site d) i : ℝ) ≤ 1 := by exact_mod_cast h3.2
    have h6 := congrArg (fun z : ℤ => (z : ℝ)) h2
    simp only [Pi.add_apply, Int.cast_add] at h6
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

private theorem norm_le_of_coord {w : Rd d} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |w i| ≤ b) :
    ‖w‖ ≤ d * b := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg (w i)).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg (w i)) ?_ 2
  refine (Finset.sum_le_sum fun i _ => (h i : ‖w i‖ ≤ b)).trans ?_
  simp

private theorem toE_add_unit_sub (z : Site d) (i : Fin d) :
    toE (z + unit i) - toE z = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp [toE, unit]
  · simp [toE, unit, h]

private theorem toE_sub_unit_sub (z : Site d) (i : Fin d) :
    toE (z - unit i) - toE z = -EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp [toE, unit]
  · simp [toE, unit, h]

/-- A slope which touches an integer function from above at a site where the discrete Laplacian is
nonnegative is an integer vector. -/
private theorem mem_range_toE_of_lap_nonneg {D : Set (Site d)} {v : Site d → ℤ} {z : Site d}
    (hz : z ∈ D) (hlap : 0 ≤ lap v z) {p : Rd d}
    (hp : p ∈ supGrad (fun y => (v y : ℝ)) z D) : p ∈ Set.range (toE (d := d)) := by
  have hnb : ∀ (i : Fin d), z + unit i ∈ dClosure D ∧ z - unit i ∈ dClosure D := by
    intro i
    constructor
    · by_cases h : z + unit i ∈ D
      · exact Or.inl h
      · exact Or.inr ⟨h, z, hz, i, Or.inr rfl⟩
    · by_cases h : z - unit i ∈ D
      · exact Or.inl h
      · exact Or.inr ⟨h, z, hz, i, Or.inl (sub_add_cancel z (unit i)).symm⟩
  have hplus : ∀ i, (v (z + unit i) : ℝ) ≤ v z + p i := by
    intro i
    have h := hp _ (hnb i).1
    rw [toE_add_unit_sub, EuclideanSpace.inner_single_right] at h
    simpa using h
  have hminus : ∀ i, (v (z - unit i) : ℝ) ≤ v z - p i := by
    intro i
    have h := hp _ (hnb i).2
    rw [toE_sub_unit_sub, inner_neg_right, EuclideanSpace.inner_single_right] at h
    simpa [sub_eq_add_neg] using h
  set t : Fin d → ℝ := fun i => (v (z + unit i) : ℝ) + v (z - unit i) - 2 * v z with ht
  have htle : ∀ i ∈ Finset.univ, t i ≤ 0 := fun i _ => by
    simp only [ht]; linarith [hplus i, hminus i]
  have hsum : ∑ i, t i = (lap v z : ℝ) := by
    simp only [ht, lap, Int.cast_sub, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h0 : ∑ i, t i = 0 :=
    le_antisymm (Finset.sum_nonpos htle) (hsum ▸ by exact_mod_cast hlap)
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos htle).mp h0
  refine ⟨fun i => v (z + unit i) - v z, ?_⟩
  ext i
  have h := hzero i (Finset.mem_univ i)
  simp only [ht] at h
  show (((v (z + unit i) - v z : ℤ)) : ℝ) = p i
  push_cast
  linarith [hplus i, hminus i]

/-- A high value of the open odometer gives many slopes. -/
theorem manyHighContacts : ManyHighContacts := by
  intro d hd M W hW
  obtain ⟨C, R₀, hbd⟩ := RandomSandpile.freeOdometerUpperBound_of_oneDim
    RandomSandpile.oneDimToppling d hd W hW M
  obtain ⟨r, hr⟩ := hW.subset_closedBall 0
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set K : ℝ := max (2 * (R₀ : ℝ) + 1) |r| with hK
  have hK1 : 2 * (R₀ : ℝ) + 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK1
  set c : ℝ := (volume (ball (0 : Rd d) 1)).toReal with hc
  have hc0 : 0 < c :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hm0 : 0 < min 1 c := lt_min one_pos hc0
  have hden : (0 : ℝ) < 4 * d * (K + 1) := by
    have : (0 : ℝ) < d := by linarith
    positivity
  refine ⟨K, min 1 c / (4 * d * (K + 1)), hK0, div_pos hm0 hden, ?_⟩
  intro η hη n hn
  have hηM : ∀ x, η x ≤ M := fun x => (le_abs_self _).trans (hη x)
  obtain ⟨hne, -, hvan⟩ := hbd η hηM n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsub : discretize W n ⊆ boxZ (K * n) := by
    intro x hx i
    obtain ⟨w, hw, hwx⟩ := Set.mem_smul_set.mp hx
    have hw' : ‖w‖ ≤ |r| := (mem_closedBall_zero_iff.mp (hr hw)).trans (le_abs_self r)
    have h1 : ‖toE x i‖ ≤ ‖toE x‖ := PiLp.norm_apply_le _ i
    have h2 : ‖toE x‖ ≤ n * |r| := by
      rw [← hwx, norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left hw' hn0.le
    calc |(x i : ℝ)| = ‖toE x i‖ := rfl
      _ ≤ n * |r| := h1.trans h2
      _ ≤ K * n := by
          rw [mul_comm K]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hn0.le
  refine ⟨hsub, fun x₀ hx₀ => ?_⟩
  set v : Site d → ℤ := vOpen η (discretize W n) with hv
  set D : Set (Site d) := boxZ (K * n) with hD
  have hout : ∀ y, y ∉ D → v y = 0 := by
    intro y hy
    obtain ⟨i, hi⟩ := not_forall.mp hy
    refine hvan y ⟨i, ?_⟩
    have h1 : (R₀ : ℝ) * ((n : ℝ) + 1) ≤ K * n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hK1 hn0.le)
      nlinarith [(Nat.cast_nonneg R₀ : (0 : ℝ) ≤ R₀)]
    have h2 : (R₀ : ℝ) * ((n : ℝ) + 1) ≤ |(y i : ℝ)| := h1.trans (not_le.mp hi).le
    exact_mod_cast h2
  have hx₀D : x₀ ∈ D := by
    by_contra h
    exact hx₀.ne' (hout x₀ h)
  set δ : ℝ := (v x₀ : ℝ) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact_mod_cast hx₀
  set R : ℝ := 2 * d * (K + 1) * n with hR
  have hR0 : 0 < R := by
    have : (0 : ℝ) < d := by linarith
    positivity
  have hdiam : ∀ y ∈ dClosure D, ∀ z ∈ dClosure D, ‖toE y - toE z‖ ≤ R := by
    intro y hy z hz
    have hb : (0 : ℝ) ≤ 2 * (K + 1) * n := by positivity
    refine (norm_le_of_coord hb fun i => ?_).trans (le_of_eq (by rw [hR]; ring))
    have h1 := abs_le.mp (abs_le_of_mem_dClosure_boxZ hy i)
    have h2 := abs_le.mp (abs_le_of_mem_dClosure_boxZ hz i)
    show |(y i : ℝ) - (z i : ℝ)| ≤ 2 * (K + 1) * n
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hbdry : ∀ y ∈ bdry D, (v y : ℝ) ≤ (v x₀ : ℝ) - δ := by
    intro y hy
    rw [hout y hy.1, hδ]
    simp
  set ρ : ℝ := δ / (2 * R) with hρ
  have hρ0 : 0 < ρ := by positivity
  set G : Set (Rd d) := ⋃ x ∈ {x | x ∈ discretize W n ∧ v x₀ ≤ 2 * v x},
    supGrad (fun y => (v y : ℝ)) x D with hG
  have hcover : ball (0 : Rd d) ρ ⊆ G ∪ Set.range (toE (d := d)) := by
    intro p hp
    rw [mem_ball_zero_iff] at hp
    have hpR : ‖p‖ * R < δ / 2 := by
      have h := mul_lt_mul_of_pos_right hp hR0
      have he : ρ * R = δ / 2 := by rw [hρ]; field_simp
      rwa [he] at h
    have hp' : ‖p‖ < δ / R := by
      rw [lt_div_iff₀ hR0]; linarith
    obtain ⟨z, hz, hfz, hpz⟩ := slopeLemma d D (finite_boxZ _) (fun y => (v y : ℝ)) δ R hδ0 hR0
      hdiam x₀ hx₀D hbdry p hp'
    have hfz' : (v x₀ : ℝ) - ‖p‖ * R ≤ (v z : ℝ) := hfz
    have hhalf : v x₀ ≤ 2 * v z := by
      have : (v x₀ : ℝ) ≤ 2 * (v z : ℝ) := by
        rw [hδ] at hpR; linarith
      exact_mod_cast this
    by_cases hzW : z ∈ discretize W n
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, ⟨hzW, hhalf⟩, hpz⟩)
    · refine Or.inr (mem_range_toE_of_lap_nonneg hz ?_ hpz)
      rcases RandomSandpile.neg_le_lap_freeOdometer hne z with h | h
      · have h0 : (discretize W n).indicator η z = 0 := Set.indicator_of_notMem hzW η
        have h' : -(discretize W n).indicator η z ≤ lap v z := h
        rwa [h0, neg_zero] at h'
      · have h' : v z = 0 := h
        omega
  have hnull : volume (Set.range (toE (d := d))) = 0 := (Set.countable_range _).measure_zero _
  have hball : volume (ball (0 : Rd d) ρ) ≤ volume G := by
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
  refine le_trans ?_ hball
  have h1 : volume (ball (0 : Rd d) 1) = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [Measure.addHaar_ball_of_pos volume (0 : Rd d) hρ0, finrank_euclideanSpace_fin, h1,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : min 1 c / (4 * d * (K + 1)) * δ / n = min 1 c * ρ := by
    have : (0 : ℝ) < d := by linarith
    rw [hρ, hR]; field_simp; ring
  rw [he, mul_pow, mul_comm (ρ ^ d)]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_of_le_one hm0.le (min_le_left _ _) (by omega)).trans (min_le_right _ _))
    (by positivity)

end OdometerGrowth

#print axioms OdometerGrowth.manyHighContacts
