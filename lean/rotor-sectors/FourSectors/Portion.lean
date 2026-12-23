import FourSectors.StatementsRate

/-!
A connected portion of the set of excess visits on which the two exit currents can be compared along a path: it crosses
a slab in the direction of the vector, and there is an order of the unit steps of the vector for which all the partial
shifts stay in the aggregate.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace PortionAux

/-! ### Elementary facts on the lattice -/

theorem norm_toC (x : Z2) : ‖toC x‖ = zdNorm x := WeakEst.norm_toC x

theorem zdNorm_nonneg (x : Z2) : 0 ≤ zdNorm x := Real.sqrt_nonneg _

theorem zdNorm_sq (x : Z2) : zdNorm x ^ 2 = (zdot x x : ℝ) := by
  rw [zdNorm, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [zdot]
  push_cast
  ring

theorem toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem zdNorm_sub_le (x y : Z2) : zdNorm (x - y) ≤ zdNorm x + zdNorm y := by
  rw [← norm_toC, ← norm_toC, ← norm_toC, toC_sub]
  exact norm_sub_le _ _

theorem le_zdNorm_sub (x y : Z2) : zdNorm x - zdNorm y ≤ zdNorm (x - y) := by
  rw [← norm_toC, ← norm_toC, ← norm_toC, toC_sub]
  exact norm_sub_norm_le _ _

theorem inner_toC (x y : Z2) : Inner.inner ℝ (toC x) (toC y) = (zdot x y : ℝ) := by
  simp [Complex.inner, toC, zdot, Complex.mul_re]
  ring

theorem abs_coord_le (x : Z2) (i : Fin 2) : |(x i : ℝ)| ≤ zdNorm x := by
  refine abs_le_of_sq_le_sq ?_ (zdNorm_nonneg x)
  rw [zdNorm_sq]
  simp only [zdot]
  push_cast
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    nlinarith [sq_nonneg (x 1 : ℝ)]
  · simp only [Fin.mk_one, Fin.isValue]
    nlinarith [sq_nonneg (x 0 : ℝ)]

def det (v x : Z2) : ℤ := v 0 * x 1 - v 1 * x 0

theorem dot_det (v x w : Z2) :
    (zdot v v : ℝ) * zdot x w = (zdot x v : ℝ) * zdot v w + (det v x : ℝ) * det v w := by
  simp only [zdot, det]
  push_cast
  ring

/-- A step changes the coordinates along and across a vector by at most one. -/
theorem step_coords (v x : Z2) (hv : 0 < zdNorm v) (d : Fin 4) :
    |along v (x + step d) - along v x| ≤ 1 ∧ |across v (x + step d) - across v x| ≤ 1 := by
  have h0 := abs_coord_le v 0
  have h1 := abs_coord_le v 1
  have key : ∀ m : ℤ, |(m : ℝ)| ≤ zdNorm v → |(m : ℝ) / zdNorm v| ≤ 1 := by
    intro m hm
    rw [abs_div, abs_of_pos hv, div_le_one hv]
    exact hm
  have e1 : along v (x + step d) - along v x = (zdot (step d) v : ℝ) / zdNorm v := by
    unfold along
    rw [div_sub_div_same]
    congr 1
    simp only [zdot, Pi.add_apply]
    push_cast
    ring
  have e2 : across v (x + step d) - across v x = (det v (step d) : ℝ) / zdNorm v := by
    unfold across det
    rw [div_sub_div_same]
    congr 1
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [e1, e2]
  constructor
  · refine key _ ?_
    fin_cases d <;> simp [zdot, step, h0, h1]
  · refine key _ ?_
    fin_cases d <;> simp [det, step, h0, h1]

theorem along_sq_add (v x : Z2) (hv : 0 < zdNorm v) : along v x ^ 2 + across v x ^ 2 = zdNorm x ^ 2 := by
  have h := dot_det v x x
  have zc : zdot v x = zdot x v := by
    simp only [zdot]
    ring
  rw [← zdNorm_sq, ← zdNorm_sq, zc] at h
  have e : across v x = (det v x : ℝ) / zdNorm v := rfl
  rw [e, along, div_pow, div_pow, ← add_div, div_eq_iff (by positivity)]
  linear_combination -h

/-! ### The turned axes -/

theorem axis_coords (k : Fin 4) (a b a' b' : ℤ) :
    zdot (a • axis k 0 + b • axis k 1) (a' • axis k 0 + b' • axis k 1) = a * a' + b * b' ∧
    det (a • axis k 0 + b • axis k 1) (a' • axis k 0 + b' • axis k 1) = a * b' - b * a' := by
  have e0 : axis k 0 = step k := rfl
  have e1 : axis k 1 = step (k + 1) := rfl
  rw [e0, e1]
  have i0 : (0 : Fin 4) + 1 = 1 := by decide
  have i1 : (1 : Fin 4) + 1 = 2 := by decide
  have i2 : (2 : Fin 4) + 1 = 3 := by decide
  have i3 : (3 : Fin 4) + 1 = 0 := by decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [i0, i1, i2, i3]
    constructor <;> simp [zdot, det, step] <;> ring

/-! ### The radial profile -/

theorem prof_drop {r s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ r) :
    (s₂ - s₁) * (r - s₂) ≤ prof r s₁ - prof r s₂ := by
  have hs2 : 0 < s₂ := h1.trans_le h12
  have hr : 0 < r := hs2.trans_le h2
  unfold prof
  rw [if_pos (h12.trans h2), if_pos h2]
  have hlog : (s₂ - s₁) / s₂ ≤ Real.log (r / s₁) - Real.log (r / s₂) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < s₂ / s₁ by positivity)
    rw [inv_div] at h
    have e : (s₂ - s₁) / s₂ = 1 - s₁ / s₂ := by field_simp
    rw [Real.log_div hr.ne' h1.ne', Real.log_div hr.ne' hs2.ne']
    rw [Real.log_div hs2.ne' h1.ne'] at h
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ r ^ 2 / 2 by positivity)
  have h4 : (s₂ - s₁) * (r - s₂) ≤ r ^ 2 / 2 * ((s₂ - s₁) / s₂) - (s₂ ^ 2 - s₁ ^ 2) / 4 := by
    have e : r ^ 2 / 2 * ((s₂ - s₁) / s₂) - (s₂ ^ 2 - s₁ ^ 2) / 4
        = (s₂ - s₁) * ((2 * r ^ 2 - s₂ * (s₂ + s₁)) / (4 * s₂)) := by
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have h5 : s₂ * (s₂ + s₁) ≤ s₂ * (s₂ + s₂) := mul_le_mul_of_nonneg_left (by linarith) hs2.le
    nlinarith [sq_nonneg (r - 2 * s₂), mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ r by linarith)]
  nlinarith [h3, h4]

/-! ### The order of the steps -/

noncomputable def order (a b : ℕ) (sig : ℝ) : List (Fin 2) :=
  if sig = 1 then List.replicate b 1 ++ List.replicate a 0 else List.replicate a 0 ++ List.replicate b 1

theorem count_order (a b : ℕ) (sig : ℝ) : (order a b sig).count 0 = a ∧ (order a b sig).count 1 = b := by
  unfold order
  split_ifs <;> simp [List.count_replicate]

theorem length_order (a b : ℕ) (sig : ℝ) : (order a b sig).length = a + b := by
  unfold order
  split_ifs <;> simp [add_comm]

/-- The partial shifts of the ordered word, with the sign of their component across the vector. -/
theorem prefix_order (k : Fin 4) (a b m : ℕ) (sig : ℝ) (hsig : sig = 1 ∨ sig = -1) (hm : m < a + b) :
    ∃ a' b' : ℕ, a' ≤ a ∧ b' ≤ b ∧ a' + b' = m ∧
      (((order a b sig).take m).map (axis k)).sum = (a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1 ∧
      ((a = 0 ∨ b = 0) → (a : ℤ) * b' - b * a' = 0) ∧
      (0 < a → 0 < b → 0 < m → 1 ≤ sig * (((a : ℤ) * b' - b * a' : ℤ) : ℝ)) := by
  rcases hsig with h | h
  · have hab : min (m - b) a + min m b = m := by omega
    refine ⟨min (m - b) a, min m b, min_le_right _ _, min_le_right _ _, hab, ?_, ?_, ?_⟩
    · simp [order, h, List.take_append, List.take_replicate, Nat.cast_min, add_comm]
      simp only [← Nat.cast_min, Int.cast_natCast]
    · rintro (h0 | h0)
      · have : min (m - b) a = 0 := by omega
        rw [this, h0]
        simp
      · have : min m b = 0 := by omega
        rw [this, h0]
        simp
    · intro ha hb hm0
      have hint : (1 : ℤ) ≤ (a : ℤ) * (min m b : ℕ) - b * (min (m - b) a : ℕ) := by
        rcases le_or_gt m b with hmb | hmb
        · have x1 : min m b = m := by omega
          have x2 : min (m - b) a = 0 := by omega
          rw [x1, x2, Nat.cast_zero, mul_zero, sub_zero]
          exact_mod_cast Nat.mul_pos ha hm0
        · have x1 : min m b = b := by omega
          have x2 : min (m - b) a = m - b := by omega
          rw [x1, x2, Nat.cast_sub hmb.le]
          have e : (a : ℤ) * b - b * ((m : ℤ) - b) = b * ((a : ℤ) + b - m) := by ring
          rw [e]
          have y : (1 : ℤ) ≤ (a : ℤ) + b - m := by omega
          have z : (1 : ℤ) ≤ (b : ℤ) := by omega
          exact one_le_mul_of_one_le_of_one_le z y
      rw [h, one_mul]
      exact_mod_cast hint
  · have hab : min m a + min (m - a) b = m := by omega
    have hne : sig ≠ 1 := by rw [h]; norm_num
    refine ⟨min m a, min (m - a) b, min_le_right _ _, min_le_right _ _, hab, ?_, ?_, ?_⟩
    · simp [order, hne, List.take_append, List.take_replicate, Nat.cast_min]
      simp only [← Nat.cast_min, Int.cast_natCast]
    · rintro (h0 | h0)
      · have : min m a = 0 := by omega
        rw [this, h0]
        simp
      · have : min (m - a) b = 0 := by omega
        rw [this, h0]
        simp
    · intro ha hb hm0
      have hint : (a : ℤ) * (min (m - a) b : ℕ) - b * (min m a : ℕ) ≤ -1 := by
        rcases le_or_gt m a with hma | hma
        · have x1 : min m a = m := by omega
          have x2 : min (m - a) b = 0 := by omega
          rw [x1, x2, Nat.cast_zero, mul_zero, zero_sub]
          have y : (1 : ℤ) ≤ (b : ℤ) * m := by exact_mod_cast Nat.mul_pos hb hm0
          omega
        · have x1 : min m a = a := by omega
          have x2 : min (m - a) b = m - a := by omega
          rw [x1, x2, Nat.cast_sub hma.le]
          have e : (a : ℤ) * ((m : ℤ) - a) - b * a = -(a * ((a : ℤ) + b - m)) := by ring
          rw [e]
          have y : (1 : ℤ) ≤ (a : ℤ) + b - m := by omega
          have z : (1 : ℤ) ≤ (a : ℤ) := by omega
          have := one_le_mul_of_one_le_of_one_le z y
          omega
      have h2 : (((a : ℤ) * (min (m - a) b : ℕ) - b * (min m a : ℕ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hint
      rw [h, neg_one_mul]
      linarith

end PortionAux

open PortionAux

set_option maxHeartbeats 1600000 in
theorem crossingPortion_of (hF : FineGradient) (hS : ShapeLog) (hC : CutLemma) : CrossingPortion := by
  classical
  intro k a b hab hIH v hv
  obtain ⟨CF, rF, hCF, hF⟩ := hF
  obtain ⟨CS, rS, hCS, hrS1, hS⟩ := hS
  -- the vector
  have hvv : (zdot v v : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [hv, (axis_coords k a b a b).1]
    push_cast
    ring
  have hV2 : zdNorm v ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by rw [zdNorm_sq, hvv]
  have hV1 : 1 ≤ zdNorm v := by
    have h : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      have : 1 ≤ a ^ 2 + b ^ 2 := by
        rcases Nat.eq_zero_or_pos a with h | h
        · have : 0 < b ^ 2 := pow_pos (by omega) 2
          omega
        · have : 0 < a ^ 2 := pow_pos h 2
          omega
      exact_mod_cast this
    rw [← hV2] at h
    exact (one_le_sq_iff₀ (zdNorm_nonneg v)).1 h
  have hV0 : 0 < zdNorm v := by linarith
  set V := zdNorm v with hVdef
  -- constants of the shorter vectors
  set P : Finset (ℕ × ℕ) := (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter
    (fun p => 1 ≤ p.1 + p.2 ∧ p.1 + p.2 < a + b) with hPdef
  have hex : ∀ p : ℕ × ℕ, ∃ C r₀ : ℝ, 0 ≤ C ∧ (p ∈ P → ∀ G : Agg, r₀ ≤ G.r → ∀ x : Z2, G.r / 2 ≤ zdNorm x →
      x ∈ Dset G ((p.1 : ℤ) • axis k 0 + (p.2 : ℤ) • axis k 1) →
      Inner.inner ℝ (toC x) (toC ((p.1 : ℤ) • axis k 0 + (p.2 : ℤ) • axis k 1)) / zdNorm x
        ≤ C * Real.sqrt (Real.log G.r / G.r)) := by
    intro p
    by_cases hp : p ∈ P
    · rw [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      obtain ⟨C, r₀, hC0, h⟩ := hIH p.1 p.2 (by omega) (by omega) hp.2.2 hp.2.1
      exact ⟨C, r₀, hC0.le, fun _ => h⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hp⟩
  choose CD rD hCD0 hD using hex
  set Cm := ∑ p ∈ P, CD p with hCm
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun p _ => hCD0 p
  set rm := ∑ p ∈ P, |rD p| with hrm
  have hrm0 : 0 ≤ rm := Finset.sum_nonneg fun p _ => abs_nonneg _
  set C1 := 3 * (CF * (1 + V) + 1) + CS with hC1
  have hC10 : 0 < C1 := by
    have : 0 ≤ CF * (1 + V) := mul_nonneg hCF.le (by linarith)
    linarith
  set lam := 4 * Cm ^ 2 + 17 with hlam
  set K := 16384 + 16 * C1 ^ 2 + 2 * CS + 16 * V ^ 2 * Cm ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ r, R ≤ r → K * Real.log r ≤ r := by
    have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < K⁻¹ by positivity)
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 h
    refine ⟨max R 1, fun r hr => ?_⟩
    have h1 : 1 ≤ r := (le_max_right _ _).trans hr
    have h2 := hR r ((le_max_left _ _).trans hr)
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul] at h3
  refine ⟨lam, C1, max (max rF rS) (max (max R rm) (64 * V ^ 2 + 8 * V + 16)), hC10, ?_⟩
  intro G hG x0 hx0 hx0r hlamx T hT
  set r := G.r with hr
  have hrF : rF ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hG)
  have hrS : rS ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hG)
  have hrR : R ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hG))
  have hrrm : rm ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hG))
  have hrV : 64 * V ^ 2 + 8 * V + 16 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hG)
  have hV20 : 0 ≤ V ^ 2 := sq_nonneg _
  have hr16 : 16 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set H := Real.log r with hH
  have hH1 : 1 ≤ H := by
    rw [hH, Real.le_log_iff_exp_le hr0]
    have := Real.exp_one_lt_d9
    linarith
  have hH0 : 0 < H := by linarith
  have hKH : K * H ≤ r := hR r hrR
  have hsmall : ∀ c : ℝ, c ≤ K → c * H ≤ r := fun c hc => (mul_le_mul_of_nonneg_right hc hH0.le).trans hKH
  have p1 : 0 ≤ 16 * C1 ^ 2 := by positivity
  have p2 : 0 ≤ 16 * V ^ 2 * Cm ^ 2 := by positivity
  have k1 : 16384 * H ≤ r := hsmall _ (by rw [hK]; linarith)
  have k2 : 16 * C1 ^ 2 * H ≤ r := hsmall _ (by rw [hK]; linarith)
  have k3 : 2 * CS * H ≤ r := hsmall _ (by rw [hK]; linarith)
  have k4 : (16 * V ^ 2 * Cm ^ 2 + 1) * H ≤ r := hsmall _ (by rw [hK]; linarith)
  -- occupied sites
  have hDA : ∀ (w x : Z2), x ∈ Dset G w → x ∈ G.A := by
    intro w x hx
    have h : 0 < visits G x := lt_of_le_of_lt (Nat.zero_le _) hx
    unfold visits at h
    by_cases hA : x ∈ G.A
    · exact hA
    · rw [Set.indicator_of_notMem hA, add_zero] at h
      exact absurd (Deviation.mem_of_pos G x h) hA
  have hAr : ∀ x ∈ G.A, zdNorm x < r + CS * H := fun x hx => (hS G hrS).2 hx
  have hA2 : ∀ x ∈ G.A, zdNorm x ≤ 2 * r := by
    intro x hx
    have := hAr x hx
    have : 0 ≤ CS * H := mul_nonneg hCS.le hH0.le
    linarith
  -- the height of the slab
  have hsq : 0 ≤ Real.sqrt (r * H) := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt (r * H) ^ 2 = r * H := Real.sq_sqrt (mul_nonneg hr0.le hH0.le)
  set t0 := along v x0 with ht0
  have hlam17 : 17 ≤ lam := by
    have := sq_nonneg Cm
    rw [hlam]
    linarith
  have ht00 : 0 ≤ t0 := le_trans (mul_nonneg (by linarith) hsq) hlamx
  have hT0 : 0 ≤ T := hT ▸ Real.sqrt_nonneg _
  have hT2 : T ^ 2 = t0 * Real.sqrt (r * H) := by
    rw [hT, Real.sq_sqrt (mul_nonneg ht00 hsq)]
  have hTlow : lam * (r * H) ≤ T ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hlamx hsq
    have e : lam * (r * H) = lam * Real.sqrt (r * H) * Real.sqrt (r * H) := by
      rw [mul_assoc, ← sq, hsq2]
    rw [hT2, e]
    exact h
  have hrH : r ≤ r * H := le_mul_of_one_le_right hr0.le hH1
  have hTr : r ≤ T ^ 2 := by
    refine hrH.trans (le_trans ?_ hTlow)
    exact le_mul_of_one_le_left (mul_nonneg hr0.le hH0.le) (by linarith)
  have hT4 : 4 ≤ T := by
    have h : (4 : ℝ) ^ 2 ≤ T ^ 2 := le_trans (by norm_num; linarith) hTr
    exact le_of_sq_le_sq h hT0
  have hTV : V ≤ T := by
    refine le_of_sq_le_sq (le_trans ?_ hTr) hT0
    linarith
  have h4T : 4 * T < t0 := by
    have hrHpos : 0 < Real.sqrt (r * H) := Real.sqrt_pos.2 (mul_pos hr0 hH0)
    have h17 : 17 * Real.sqrt (r * H) ≤ t0 := le_trans (mul_le_mul_of_nonneg_right hlam17 hsq) hlamx
    have h : (4 * T) ^ 2 < t0 ^ 2 := by
      have e : (4 * T) ^ 2 = 16 * T ^ 2 := by ring
      rw [e, hT2, sq t0, ← mul_assoc, mul_comm 16 t0, mul_assoc]
      exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    exact lt_of_pow_lt_pow_left₀ 2 ht00 h
  have hx0A := hDA v x0 hx0
  have ht0r : t0 ≤ 2 * r := by
    have h := along_sq_add v x0 hV0
    have h2 : t0 ^ 2 ≤ zdNorm x0 ^ 2 := by
      rw [← h]
      have := sq_nonneg (across v x0)
      linarith
    exact (le_of_sq_le_sq h2 (zdNorm_nonneg _)).trans (hA2 x0 hx0A)
  have hTr8 : T ≤ r / 8 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have h1 : 128 * Real.sqrt (r * H) ≤ r := by
      refine le_of_sq_le_sq ?_ hr0.le
      have e : (128 * Real.sqrt (r * H)) ^ 2 = r * (16384 * H) := by
        rw [mul_pow, hsq2]
        ring
      rw [e, sq r]
      exact mul_le_mul_of_nonneg_left k1 hr0.le
    have h2 : T ^ 2 ≤ 2 * r * Real.sqrt (r * H) := hT2 ▸ mul_le_mul_of_nonneg_right ht0r hsq
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r / 64 by linarith)
    have e1 : (r / 8) ^ 2 = r / 64 * r := by ring
    have e2 : r / 64 * (128 * Real.sqrt (r * H)) = 2 * r * Real.sqrt (r * H) := by ring
    linarith
  have hM : C1 * r * H / T ≤ r / 4 := by
    have h1 : 4 * C1 * H ≤ T := by
      refine le_of_sq_le_sq ?_ hT0
      have e : (4 * C1 * H) ^ 2 = 16 * C1 ^ 2 * H * H := by ring
      have h2 := mul_le_mul_of_nonneg_right k2 hH0.le
      have h3 : r * H ≤ T ^ 2 :=
        le_trans (le_mul_of_one_le_left (mul_nonneg hr0.le hH0.le) (by linarith)) hTlow
      linarith
    rw [div_le_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r / 4 by linarith)
    have e : r / 4 * (4 * C1 * H) = C1 * r * H := by ring
    linarith
  -- excess visits force a small depth
  have depth : ∀ x ∈ Dset G v, r / 2 ≤ zdNorm x → T ≤ along v x → r - zdNorm x ≤ C1 * r * H / T := by
    intro x hx hxr hxT
    by_contra hcon
    rw [not_le] at hcon
    have hh : 0 < r - zdNorm x :=
      lt_of_le_of_lt (div_nonneg (mul_nonneg (mul_nonneg hC10.le hr0.le) hH0.le) hT0) hcon
    have hxv1 : zdNorm x - V ≤ zdNorm (x - v) := le_zdNorm_sub x v
    have hxv2 : zdNorm (x - v) ≤ zdNorm x + V := zdNorm_sub_le x v
    have hVr : V ≤ r / 8 := by linarith
    have hdot : (zdot x v : ℝ) = along v x * V := by
      unfold along
      rw [← hVdef, div_mul_cancel₀ _ hV0.ne']
    have hsqd : zdNorm x ^ 2 - zdNorm (x - v) ^ 2 = 2 * (along v x * V) - V ^ 2 := by
      have h : zdNorm (x - v) ^ 2 = zdNorm x ^ 2 - 2 * (zdot x v : ℝ) + V ^ 2 := by
        rw [hVdef, zdNorm_sq, zdNorm_sq, zdNorm_sq]
        simp only [zdot, Pi.sub_apply]
        push_cast
        ring
      rw [h, hdot]
      ring
    have h1 : T * V ≤ along v x * V := mul_le_mul_of_nonneg_right hxT hV0.le
    have h2 : V ^ 2 ≤ T * V := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hTV hV0.le
    have h3 : T ≤ T * V := le_mul_of_one_le_right hT0 hV1
    have hdiff : T ≤ (zdNorm x - zdNorm (x - v)) * (zdNorm x + zdNorm (x - v)) := by
      have e : (zdNorm x - zdNorm (x - v)) * (zdNorm x + zdNorm (x - v))
          = zdNorm x ^ 2 - zdNorm (x - v) ^ 2 := by ring
      rw [e, hsqd]
      linarith
    have hsum0 : 0 < zdNorm x + zdNorm (x - v) := by
      have := zdNorm_nonneg (x - v)
      linarith
    have hd0 : 0 < zdNorm x - zdNorm (x - v) :=
      (pos_iff_pos_of_mul_pos (lt_of_lt_of_le (by linarith : (0:ℝ) < T) hdiff)).2 hsum0
    have hsum3 : zdNorm x + zdNorm (x - v) ≤ 3 * r := by linarith
    have hd : T ≤ (zdNorm x - zdNorm (x - v)) * (3 * r) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hsum3 hd0.le)
    have hs1 : 0 < zdNorm (x - v) := by linarith
    have hdrop := prof_drop (r := r) hs1 (by linarith : zdNorm (x - v) ≤ zdNorm x) (by linarith)
    have hbig : C1 * H / 3 ≤ (zdNorm x - zdNorm (x - v)) * (r - zdNorm x) := by
      have h4 : C1 * r * H < (r - zdNorm x) * T := (div_lt_iff₀ (by linarith)).1 hcon
      have h5 := mul_le_mul_of_nonneg_left hd hh.le
      have h6 : C1 * H * r ≤ ((zdNorm x - zdNorm (x - v)) * (r - zdNorm x)) * 3 * r := by
        have e1 : C1 * H * r = C1 * r * H := by ring
        have e2 : (r - zdNorm x) * ((zdNorm x - zdNorm (x - v)) * (3 * r))
            = ((zdNorm x - zdNorm (x - v)) * (r - zdNorm x)) * 3 * r := by ring
        linarith
      have h7 := le_of_mul_le_mul_right h6 hr0
      linarith
    have hfine := (hF G hrF).1 (x - v) x (by rw [← hr]; linarith) (by rw [← hr]; linarith)
      (by rw [← hr]; linarith) (by rw [← hr]; linarith)
    have hnv : zdNorm (x - v - x) = V := by
      have e : x - v - x = -v := by abel
      rw [e, ← norm_toC]
      have e' : toC (-v) = -toC v := by
        apply Complex.ext <;> simp [toC]
      rw [e', norm_neg, norm_toC]
    rw [hnv, ← hr, ← hH] at hfine
    have hfine' := (abs_le.1 hfine).1
    have hU : 1 ≤ G.U (x - v) - G.U x := by
      have h8 : CF * (1 + V * H) ≤ CF * (1 + V) * H := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hCF.le
        have e : (1 + V) * H = H + V * H := by ring
        linarith
      have h9 : (CF * (1 + V) + 1) * H ≤ C1 * H / 3 := by
        have : 0 ≤ CS * H := mul_nonneg hCS.le hH0.le
        have e : C1 * H / 3 = (CF * (1 + V) + 1) * H + CS * H / 3 := by
          rw [hC1]
          ring
        linarith
      have e : (CF * (1 + V) + 1) * H = CF * (1 + V) * H + H := by ring
      linarith
    have hvis : visits G x ≤ visits G (x - v) := by
      have a1 : G.v x + 4 ≤ G.v (x - v) := by
        unfold Agg.U at hU
        have : (G.v x : ℝ) + 4 ≤ (G.v (x - v) : ℝ) := by linarith
        exact_mod_cast this
      have a2 : visits G x ≤ G.v x + 1 := by
        unfold visits
        by_cases h : x ∈ G.A
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]
          omega
      have a3 : G.v (x - v) ≤ visits G (x - v) := by
        unfold visits
        omega
      omega
    exact absurd hx (not_lt.2 hvis)
  -- the slab
  set S : Set Z2 := {x | x ∈ Dset G v ∧ T ≤ along v x ∧ along v x ≤ 4 * T ∧ r / 2 ≤ zdNorm x} with hSdef
  have far : ∀ x ∈ Dset G v, r / 2 ≤ zdNorm x → T ≤ along v x → 3 * r / 4 ≤ zdNorm x := by
    intro x hx hxr hxT
    have := depth x hx hxr hxT
    linarith
  have hstepn : ∀ (x : Z2) (d : Fin 4), zdNorm x - 1 ≤ zdNorm (x + step d) := by
    intro x d
    have h := le_zdNorm_sub x (-step d)
    have e : x - -step d = x + step d := by abel
    have e' : zdNorm (-step d) = 1 := by
      rw [zdNorm, Fin.sum_univ_two]
      fin_cases d <;> simp [step]
    rwa [e, e'] at h
  set Adj : Z2 → Z2 → Prop := fun x y => y ∈ S ∧ ∃ d, y = x + step d with hAdj
  set Good : Prop := ∃ s z, s ∈ S ∧ 4 * T - 1 ≤ along v s ∧ Relation.ReflTransGen Adj s z ∧ along v z ≤ T + 1
    with hGood
  have walk : ∀ x, Relation.ReflTransGen (fun a b => b ∈ Dset G v ∧ ∃ d, b = a + step d) x 0 →
      x ∈ Dset G v → r / 2 ≤ zdNorm x → T ≤ along v x →
      Good ∨ (along v x ≤ 4 * T ∧ ∃ z, Relation.ReflTransGen Adj x z ∧ along v z ≤ T + 1) := by
    intro x h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ h0 _
      have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
      linarith
    | @head x y hxy _ ih =>
      intro hxD hxr hxT
      obtain ⟨hyD, d, hy⟩ := hxy
      have h34 := far x hxD hxr hxT
      have hyr : r / 2 ≤ zdNorm y := by
        have := hstepn x d
        rw [← hy] at this
        linarith
      have ht := abs_le.1 (step_coords v x (hVdef ▸ hV0) d).1
      rw [← hy] at ht
      rcases lt_or_ge (along v y) T with hyT | hyT
      · right
        exact ⟨by linarith [ht.1], x, Relation.ReflTransGen.refl, by linarith [ht.1]⟩
      rcases ih hyD hyr hyT with hg | ⟨hy4, z, hz, hzT⟩
      · exact Or.inl hg
      have hyS : y ∈ S := ⟨hyD, hyT, hy4, hyr⟩
      rcases le_or_gt (along v x) (4 * T) with hx4 | hx4
      · right
        exact ⟨hx4, z, Relation.ReflTransGen.head ⟨hyS, d, hy⟩ hz, hzT⟩
      · left
        exact ⟨y, z, hyS, by linarith [ht.1], hz, hzT⟩
  have hgood : Good := by
    have h := walk x0 ((hC G v).2 x0 hx0) hx0 hx0r (by linarith)
    rcases h with h | h
    · exact h
    · linarith [h.1]
  obtain ⟨s, z, hsS, hs4, hsz, hzT⟩ := hgood
  -- the component
  have hSfin : S.Finite := by
    refine (Harmonic.square 0 ⌈2 * r⌉₊).finite_toSet.subset fun x hx => ?_
    rw [Finset.mem_coe, Harmonic.mem_square]
    intro i
    have h1 := (abs_coord_le x i).trans ((hA2 x (hDA v x hx.1)).trans (Nat.le_ceil _))
    rw [Pi.zero_apply, sub_zero]
    exact_mod_cast h1
  have hreach : ∀ y, Relation.ReflTransGen Adj s y → y ∈ S := by
    intro y h
    induction h with
    | refl => exact hsS
    | tail _ h _ => exact h.1
  have hCfin : {y | Relation.ReflTransGen Adj s y}.Finite := hSfin.subset fun y hy => hreach y hy
  set C := hCfin.toFinset with hCdef
  have memC : ∀ y, y ∈ C ↔ Relation.ReflTransGen Adj s y := fun y => by
    rw [hCdef, Set.Finite.mem_toFinset]
    rfl
  -- the side
  set sig : ℝ := if 0 ≤ across v s then 1 else -1 with hsigdef
  have hsig : sig = 1 ∨ sig = -1 := by
    rw [hsigdef]
    split_ifs <;> simp
  have habs : ∀ y ∈ S, r / 2 ≤ |across v y| := by
    intro y hy
    have h34 := far y hy.1 hy.2.2.2 hy.2.1
    have h := along_sq_add v y (hVdef ▸ hV0)
    have h1 : along v y ^ 2 ≤ (r / 2) ^ 2 :=
      pow_le_pow_left₀ (le_trans hT0 hy.2.1) (by linarith [hy.2.2.1]) 2
    have h2 : (3 * r / 4) ^ 2 ≤ zdNorm y ^ 2 := pow_le_pow_left₀ (by linarith) h34 2
    have h3 : (r / 2) ^ 2 ≤ |across v y| ^ 2 := by
      rw [sq_abs]
      have e1 : (3 * r / 4) ^ 2 = 9 / 16 * r ^ 2 := by ring
      have e2 : (r / 2) ^ 2 = 1 / 4 * r ^ 2 := by ring
      have := sq_nonneg r
      linarith
    exact le_of_sq_le_sq h3 (abs_nonneg _)
  have habssig : ∀ y, |sig * across v y| = |across v y| := by
    intro y
    rcases hsig with h | h <;> simp [h]
  have hside : ∀ y, Relation.ReflTransGen Adj s y → r / 2 ≤ sig * across v y := by
    intro y h
    induction h with
    | refl =>
      have h := habs s hsS
      rw [hsigdef]
      split_ifs with h0
      · rwa [abs_of_nonneg h0, ← one_mul (across v s)] at h
      · rw [abs_of_neg (not_le.1 h0)] at h
        linarith
    | @tail y y' hy hyy ih =>
      obtain ⟨hy'S, d, hd⟩ := hyy
      have h1 := (step_coords v y (hVdef ▸ hV0) d).2
      rw [← hd] at h1
      have h2 : |sig * across v y' - sig * across v y| ≤ 1 := by
        rw [← mul_sub, abs_mul]
        have : |sig| = 1 := by rcases hsig with h | h <;> simp [h]
        rw [this, one_mul]
        exact h1
      have h3 := habs y' hy'S
      rw [← habssig] at h3
      rcases le_abs.1 h3 with h4 | h4
      · exact h4
      · have := (abs_le.1 h2).1
        linarith
  -- the partial shifts
  have hpref : ∀ x ∈ S, r / 2 ≤ sig * across v x → Prefixes G k (order a b sig) x := by
    intro x hxS hxs m hm
    rw [length_order] at hm
    obtain ⟨a', b', ha', hb', hsum, hw, hax, hnax⟩ := prefix_order k a b m sig hsig hm
    rw [hw]
    set w := (a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1 with hwdef
    have h34 := far x hxS.1 hxS.2.2.2 hxS.2.1
    have hxA := hDA v x hxS.1
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have ha0 : a' = 0 := by omega
      have hb0 : b' = 0 := by omega
      have : w = 0 := by simp [hwdef, ha0, hb0]
      rw [this, sub_zero]
      refine ⟨hxA, fun h => ?_⟩
      have : zdNorm x = 0 := by
        rw [h]
        simp [zdNorm]
      linarith
    have hwv : (zdot v w : ℝ) = (a : ℝ) * a' + (b : ℝ) * b' := by
      rw [hv, hwdef, (axis_coords k a b a' b').1]
      push_cast
      ring
    have hwdet : det v w = (a : ℤ) * b' - b * a' := by
      rw [hv, hwdef, (axis_coords k a b a' b').2]
    have hwnorm : zdNorm w ≤ V := by
      have h : zdNorm w ^ 2 = (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
        rw [zdNorm_sq, hwdef, (axis_coords k a' b' a' b').1]
        push_cast
        ring
      refine le_of_sq_le_sq ?_ hV0.le
      rw [h, hV2]
      exact add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha') 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb') 2)
    have hmemP : (a', b') ∈ P := by
      rw [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    have hCDm : CD (a', b') ≤ Cm := Finset.single_le_sum (fun p _ => hCD0 p) hmemP
    have hrDm : rD (a', b') ≤ r :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |rD p|) (fun p _ => abs_nonneg _) hmemP).trans hrrm)
    have hxpos : 0 < zdNorm x := by linarith
    have hx2 := hA2 x hxA
    have hbound : Cm * Real.sqrt (H / r) < (zdot x w : ℝ) / zdNorm x := by
      have hq0 : 0 ≤ H / r := div_nonneg hH0.le hr0.le
      have hq2 : Real.sqrt (H / r) ^ 2 = H / r := Real.sq_sqrt hq0
      have hdd := dot_det v x w
      rw [hvv, ← hV2] at hdd
      have hdot : (zdot x v : ℝ) = along v x * V := by
        unfold along
        rw [← hVdef, div_mul_cancel₀ _ hV0.ne']
      rcases Nat.eq_zero_or_pos a with ha0 | ha0
      swap
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      swap
      · -- both letters occur
        have hn := hnax ha0 hb0 hm0
        rw [← hwdet] at hn
        have hacr : (det v x : ℝ) = across v x * V := by
          have e : across v x = (det v x : ℝ) / zdNorm v := rfl
          rw [e, ← hVdef, div_mul_cancel₀ _ hV0.ne']
        have hsig2 : sig * sig = 1 := by rcases hsig with h | h <;> simp [h]
        have h1 : r / 2 ≤ across v x * (det v w : ℝ) := by
          have h2 : (r / 2) * 1 ≤ (sig * across v x) * (sig * (det v w : ℝ)) :=
            mul_le_mul hxs hn zero_le_one (le_trans (by linarith) hxs)
          have e : (sig * across v x) * (sig * (det v w : ℝ)) = (sig * sig) * (across v x * (det v w : ℝ)) := by
            ring
          rw [e, hsig2, one_mul] at h2
          linarith
        have h3 : 0 ≤ (zdot x v : ℝ) * zdot v w := by
          refine mul_nonneg ?_ ?_
          · rw [hdot]
            exact mul_nonneg (le_trans hT0 hxS.2.1) hV0.le
          · rw [hwv]
            positivity
        have h4 : r / 2 ≤ V * zdot x w := by
          have h5 : (r / 2) * V ≤ (det v x : ℝ) * det v w := by
            rw [hacr]
            have := mul_le_mul_of_nonneg_right h1 hV0.le
            have e : across v x * (det v w : ℝ) * V = across v x * V * (det v w : ℝ) := by ring
            linarith
          have h6 : (r / 2) * V ≤ V * zdot x w * V := by
            have e : V ^ 2 * (zdot x w : ℝ) = V * zdot x w * V := by ring
            linarith
          exact le_of_mul_le_mul_right h6 hV0
        have h7 : 1 / (4 * V) ≤ (zdot x w : ℝ) / zdNorm x := by
          rw [div_le_div_iff₀ (by positivity) hxpos, one_mul]
          have e : (zdot x w : ℝ) * (4 * V) = 4 * (V * zdot x w) := by ring
          linarith
        refine lt_of_lt_of_le ?_ h7
        rw [lt_div_iff₀ (by positivity)]
        refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
        have e : (Cm * Real.sqrt (H / r) * (4 * V)) ^ 2 = (16 * V ^ 2 * Cm ^ 2) * H / r := by
          rw [mul_pow, mul_pow, hq2]
          ring
        rw [e, one_pow, div_lt_one hr0]
        have e' : (16 * V ^ 2 * Cm ^ 2 + 1) * H = 16 * V ^ 2 * Cm ^ 2 * H + H := by ring
        linarith
      all_goals
        -- one letter only
        have h0 : det v w = 0 := by
          rw [hwdet]
          exact hax (by omega)
        have hVw : V ≤ (zdot v w : ℝ) := by
          have hVeq : V = (a : ℝ) + b := by
            have h : V ^ 2 = ((a : ℝ) + b) ^ 2 := by
              rw [hV2]
              first
                | (rw [ha0]; simp)
                | (rw [hb0]; simp)
            exact (sq_eq_sq₀ hV0.le (by positivity)).1 h
          rw [hwv, hVeq]
          first
            | (have hb1 : b' = m := by omega
               have h1 : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast (show 1 ≤ b' by omega)
               rw [ha0, Nat.cast_zero, zero_mul, zero_add, zero_add]
               exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
            | (have h1 : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (show 1 ≤ a' by omega)
               rw [hb0, Nat.cast_zero, zero_mul, add_zero, add_zero]
               exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
        have h1 : T ≤ (zdot x w : ℝ) := by
          rw [h0, Int.cast_zero, mul_zero, add_zero, hdot] at hdd
          have h2 : along v x * V * V ≤ along v x * V * (zdot v w : ℝ) :=
            mul_le_mul_of_nonneg_left hVw (mul_nonneg (le_trans hT0 hxS.2.1) hV0.le)
          have h3 : along v x * V ^ 2 ≤ (zdot x w : ℝ) * V ^ 2 := by
            have e1 : along v x * V * V = along v x * V ^ 2 := by ring
            have e2 : V ^ 2 * (zdot x w : ℝ) = (zdot x w : ℝ) * V ^ 2 := by ring
            linarith
          exact hxS.2.1.trans (le_of_mul_le_mul_right h3 (by positivity))
        have h7 : T / (2 * r) ≤ (zdot x w : ℝ) / zdNorm x :=
          div_le_div₀ (le_trans hT0 h1) h1 hxpos hx2
        refine lt_of_lt_of_le ?_ h7
        rw [lt_div_iff₀ (by positivity)]
        refine lt_of_pow_lt_pow_left₀ 2 hT0 ?_
        have e : (Cm * Real.sqrt (H / r) * (2 * r)) ^ 2 = (4 * Cm ^ 2) * (r * H) := by
          rw [mul_pow, mul_pow, hq2]
          field_simp
          ring
        rw [e]
        refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (mul_pos hr0 hH0)) hTlow
        rw [hlam]
        linarith
    have hnot : x ∉ Dset G w := by
      intro hxw
      have h := hD (a', b') hmemP G (hr ▸ hrDm) x (by rw [← hr]; linarith) hxw
      rw [← hwdef, inner_toC, ← hr, ← hH] at h
      have := h.trans (mul_le_mul_of_nonneg_right hCDm (Real.sqrt_nonneg _))
      linarith
    have hvis : visits G x ≤ visits G (x - w) := not_lt.1 hnot
    have hxvis : 0 < visits G x := lt_of_le_of_lt (Nat.zero_le _) hxS.1
    refine ⟨?_, fun h => ?_⟩
    · have hpos : 0 < visits G (x - w) := hxvis.trans_le hvis
      unfold visits at hpos
      by_cases hA : x - w ∈ G.A
      · exact hA
      · rw [Set.indicator_of_notMem hA, add_zero] at hpos
        exact absurd (Deviation.mem_of_pos G _ hpos) hA
    · have : x = w := sub_eq_zero.1 h
      rw [this] at h34
      linarith
  -- conclusion
  have back : ∀ y, Relation.ReflTransGen Adj s y →
      Relation.ReflTransGen (fun a b => b ∈ C ∧ ∃ d, b = a + step d) s y ∧
      Relation.ReflTransGen (fun a b => b ∈ C ∧ ∃ d, b = a + step d) y s := by
    intro y h
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | @tail y y' hy hyy ih =>
      obtain ⟨hy'S, d, hd⟩ := hyy
      have hyC : y ∈ C := (memC y).2 hy
      have hy'C : y' ∈ C := (memC y').2 (hy.tail ⟨hy'S, d, hd⟩)
      refine ⟨ih.1.tail ⟨hy'C, d, hd⟩, Relation.ReflTransGen.head ⟨hyC, d + 2, ?_⟩ ih.2⟩
      have e : step (d + 2) = -step d := by
        fin_cases d <;> funext i <;> fin_cases i <;> simp [step]
      rw [hd, e]
      abel
  have hcount := count_order a b sig
  refine ⟨C, sig, order a b sig, hsig, hcount.1, hcount.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hreach y ((memC y).1 hy)).1
  · intro x hx y hy
    exact (back x ((memC x).1 hx)).2.trans (back y ((memC y).1 hy)).1
  · intro x hx
    have h := (memC x).1 hx
    have hxS := hreach x h
    refine ⟨hxS.2.1, hxS.2.2.1, ?_, depth x hxS.1 hxS.2.2.2 hxS.2.1, hside x h, hpref x hxS (hside x h)⟩
    have h1 := hAr x (hDA v x hxS.1)
    have h2 : CS * H ≤ C1 * H := by
      refine mul_le_mul_of_nonneg_right ?_ hH0.le
      have : 0 ≤ CF * (1 + V) := mul_nonneg hCF.le (by linarith)
      linarith
    linarith
  · exact ⟨s, (memC s).2 Relation.ReflTransGen.refl, hs4⟩
  · exact ⟨z, (memC z).2 hsz, hzT⟩
  · intro x hx d hxd hT1 hT2' hD'
    have h := (memC x).1 hx
    have hxS := hreach x h
    have h34 := far x hxS.1 hxS.2.2.2 hxS.2.1
    have hyS : x + step d ∈ S := by
      refine ⟨hD', hT1, hT2', ?_⟩
      have := hstepn x d
      linarith
    exact hxd ((memC _).2 (h.tail ⟨hyS, d, rfl⟩))

end AlignedRotor.FourSectors
