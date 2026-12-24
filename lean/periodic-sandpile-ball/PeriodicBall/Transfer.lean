import PeriodicBall.Root

/-!
# Row 15: a source at an ordinary vertex

The odometer `u` of `D n` chips at an ordinary vertex of the cell zero is compared with the
odometers `V₊` and `V₋` of the inputs `n δ₀ ± (D + 1) 1_{E_ℓ}` on the cells. The functions of row 4
turn the one input into the other, and the minimum principle of row 19 with the test function
`φ = |x|² - 1_hub` controls the signs on `E_ℓ`. The result is `V₋ ≤ u ≤ V₊` outside `E_ℓ` and `u > 0`
on `E_ℓ`. Consecutive multiples of `D` give every large mass.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

noncomputable section

variable {d : ℕ}

/-! ### The test function -/

/-- `|x|²` as an integer. -/
private def sqCell (x : Cell d) : ℤ := ∑ i, x i ^ 2

/-- `φ(v) = |x|² - 1_hub(v)`. -/
private def phi (v : Vertex d) : ℤ := sqCell v.1 - if v.2 = .H then 1 else 0

private theorem cast_sqCell (x : Cell d) : (sqCell x : ℝ) = ‖cellPoint x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sqCell, cellPoint]

private theorem sqCell_nonneg (x : Cell d) : 0 ≤ sqCell x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem sqCell_step (x : Cell d) (s : Dir d) :
    sqCell (x + step s) - sqCell x = 1 + 2 * (if s.2 then -1 else 1) * x s.1 := by
  obtain ⟨j, b⟩ := s
  have e : (step (j, b) : Cell d) j = if b then -1 else 1 := by simp [step]
  unfold sqCell
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [Pi.add_apply, e]
    cases b
    · simp only [Bool.false_eq_true, reduceIte]
      ring
    · simp only [reduceIte]
      ring
  · intro i _ hi
    simp [step, hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem sum_sqCell_step (x : Cell d) :
    ∑ s : Dir d, (sqCell (x + step s) - sqCell x) = 2 * d := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (?_ : _ = (2 : ℤ))) ?_
  · rw [Fintype.sum_bool, sqCell_step, sqCell_step]
    simp only [Bool.false_eq_true, reduceIte]
    ring
  · simp [mul_comm]

private theorem step_inj {s t : Dir d} (h : step s = step t) : s = t := by
  obtain ⟨j, b⟩ := s
  obtain ⟨j', b'⟩ := t
  have h1 := congrFun h j
  by_cases hj : j = j'
  · subst hj
    cases b <;> cases b' <;> first | rfl | (exfalso; simp [step] at h1)
  · exfalso
    cases b <;> cases b' <;> simp [step, hj] at h1

private theorem step_ne_zero (s : Dir d) : step s ≠ 0 := by
  obtain ⟨j, b⟩ := s
  cases b <;> simp [step]

private theorem norm_cellPoint_step (s : Dir d) : ‖cellPoint (step s)‖ = 1 := by
  have h : cellPoint (step s) = EuclideanSpace.single s.1 (if s.2 then (-1 : ℝ) else 1) := by
    ext j
    by_cases hj : j = s.1
    · subst hj
      cases hb : s.2 <;> simp [cellPoint, step, hb]
    · simp [cellPoint, step, hj]
  rw [h, PiLp.norm_single]
  split <;> simp

private theorem norm_step_le (x : Cell d) (s : Dir d) :
    ‖cellPoint (x + step s)‖ ≤ ‖cellPoint x‖ + 1 := by
  have h : cellPoint (x + step s) = cellPoint x + cellPoint (step s) := by
    ext j
    simp [cellPoint]
  rw [h, ← norm_cellPoint_step s]
  exact norm_add_le _ _

private theorem finite_cells (ℓ : ℕ) : {x : Cell d | ‖cellPoint x‖ ≤ ℓ}.Finite := by
  refine (Set.finite_Icc (fun _ => -(ℓ : ℤ)) (fun _ => (ℓ : ℤ))).subset fun x hx => ?_
  have h : ∀ i, |x i| ≤ (ℓ : ℤ) := by
    intro i
    have h1 : ‖(cellPoint x) i‖ ≤ ‖cellPoint x‖ := PiLp.norm_apply_le _ i
    have h2 : (|x i| : ℝ) ≤ ℓ := by
      simpa [cellPoint] using h1.trans hx
    exact_mod_cast h2
  exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩

/-! ### The Laplacian of the graph -/

private theorem lapG_eq {Γ : DetectorGraphs d}
    (hfin : ∀ v : Vertex d, ((graph Γ).neighborSet v).Finite) (f : Vertex d → ℤ) (v : Vertex d) :
    lapG Γ f v = ∑ w ∈ (hfin v).toFinset, (f w - f v) := by
  unfold lapG deg
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin v), Set.ncard_eq_toFinset_card _ (hfin v),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

private theorem lapG_add {Γ : DetectorGraphs d}
    (hfin : ∀ v : Vertex d, ((graph Γ).neighborSet v).Finite) (f g : Vertex d → ℤ) (v : Vertex d) :
    lapG Γ (f + g) v = lapG Γ f v + lapG Γ g v := by
  rw [lapG_eq hfin, lapG_eq hfin, lapG_eq hfin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Pi.add_apply]
  ring

private theorem lapG_const {Γ : DetectorGraphs d}
    (hfin : ∀ v : Vertex d, ((graph Γ).neighborSet v).Finite) (c : ℤ) (v : Vertex d) :
    lapG Γ (fun _ => c) v = 0 := by
  rw [lapG_eq hfin]
  simp

private theorem lapG_sub_mul {Γ : DetectorGraphs d}
    (hfin : ∀ v : Vertex d, ((graph Γ).neighborSet v).Finite) (f g : Vertex d → ℤ) (M : ℤ)
    (v : Vertex d) : lapG Γ (fun w => f w - M * g w) v = lapG Γ f v - M * lapG Γ g v := by
  rw [lapG_eq hfin, lapG_eq hfin, lapG_eq hfin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

private theorem chips_eq (Γ : DetectorGraphs d) (σ u : Vertex d → ℤ) (v : Vertex d) :
    chips Γ σ u v = σ v + lapG Γ u v := by
  unfold chips lapG
  ring

private theorem deg_le (h7 : Row07) (hd : 2 ≤ d) (Γ : DetectorGraphs d) (v : Vertex d) :
    deg Γ v ≤ bigD d := by
  obtain ⟨-, -, hdH, hdA, hdB, -⟩ := h7.1 d hd Γ
  have hK : bigK d + 2 * (2 * d) + 1 ≤ bigD d := by
    unfold bigK bigD
    nlinarith [Nat.mul_le_mul hd hd, Nat.zero_le (d ^ 2 * d)]
  obtain ⟨x, k⟩ := v
  cases k with
  | H => exact (hdH x).le
  | A i a =>
    rw [hdA]
    have hi : idx i < 2 * d := by
      have := i.1.isLt
      unfold idx
      split <;> omega
    omega
  | B i a j =>
    rw [hdB]
    exact hK

/-- `L φ ≥ 1` everywhere; the text has `2 d - 1` at ordinary vertices and `D` at hubs. -/
private theorem one_le_lapG_phi (h7 : Row07) (hd : 2 ≤ d) (Γ : DetectorGraphs d) (v : Vertex d) :
    1 ≤ lapG Γ phi v := by
  obtain ⟨-, hfin, hdH, -⟩ := h7.1 d hd Γ
  obtain ⟨hnear, hhub, hout⟩ := h7.2 d hd Γ
  have hmem : ∀ v w, w ∈ (hfin v).toFinset ↔ (graph Γ).Adj v w := fun v w => by simp
  rw [lapG_eq hfin]
  obtain ⟨x, k⟩ := v
  by_cases hk : k = .H
  · subst hk
    have h1 : ∀ w ∈ (hfin (x, .H)).toFinset, phi w - phi (x, .H) = 1 := by
      intro w hw
      obtain ⟨h1, h2⟩ := (hhub x w).1 ((hmem _ _).1 hw)
      simp [phi, h1, h2]
    have h2 : (hfin (x, .H)).toFinset.card = bigD d := by
      rw [← Set.ncard_eq_toFinset_card _ (hfin (x, .H))]
      exact hdH x
    have h3 : 0 < bigD d := by unfold bigD; positivity
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, h2]
    exact_mod_cast h3
  · have hadj : (graph Γ).Adj (x, k) (x, .H) := ((hhub x (x, k)).2 ⟨rfl, hk⟩).symm
    have h1 : ∑ w ∈ (hfin (x, k)).toFinset with w.1 = x, (phi w - phi (x, k)) = -1 := by
      rw [Finset.sum_eq_single (x, .H)]
      · simp [phi, hk]
      · rintro ⟨y, k'⟩ hw hne
        obtain rfl : y = x := (Finset.mem_filter.1 hw).2
        have hk' : k' ≠ .H := fun h => hne (by rw [h])
        simp [phi, hk, hk']
      · intro h
        refine absurd ?_ h
        rw [Finset.mem_filter]
        exact ⟨(hmem (x, k) (x, .H)).2 hadj, rfl⟩
    have hg : ∀ s : Dir d, ∃ w, ((graph Γ).Adj (x, k) w ∧ w.1 = x + step s) ∧
        ∀ y, ((graph Γ).Adj (x, k) y ∧ y.1 = x + step s) → y = w := fun s => hout (x, k) hk s
    choose g hg hgu using hg
    have h2 : ∑ s : Dir d, (sqCell (x + step s) - sqCell x) =
        ∑ w ∈ (hfin (x, k)).toFinset with ¬ w.1 = x, (phi w - phi (x, k)) := by
      refine Finset.sum_bij (fun s _ => g s) (fun s _ => ?_) (fun s _ t _ h => ?_)
        (fun w hw => ?_) (fun s _ => ?_)
      · refine Finset.mem_filter.2 ⟨(hmem _ _).2 (hg s).1, fun h => step_ne_zero s ?_⟩
        have := (hg s).2.symm.trans h
        simpa using this
      · refine step_inj (add_left_cancel (a := x) ?_)
        rw [← (hg s).2, ← (hg t).2]
        exact congrArg Prod.fst h
      · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        have hw1' := (hmem _ _).1 hw1
        rcases hnear _ _ hw1' with e | ⟨s, e⟩
        · exact absurd e hw2
        · exact ⟨s, Finset.mem_univ _, (hgu s w ⟨hw1', e⟩).symm⟩
      · have hne : (g s).2 ≠ .H := by
          intro h
          have h3 : (graph Γ).Adj ((g s).1, .H) (x, k) := by
            rw [← h]
            exact (hg s).1.symm
          have h4 : x = (g s).1 := ((hhub _ _).1 h3).1
          refine step_ne_zero s ?_
          have := h4.trans (hg s).2
          simpa using this.symm
        simp [phi, hne, hk, (hg s).2]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : Vertex d => w.1 = x), h1, ← h2,
      sum_sqCell_step]
    have : (2 : ℤ) ≤ d := by exact_mod_cast hd
    linarith

/-- The bound (eq:min): the minimum on `E_ℓ` from the values on the next shell. -/
private theorem min_ball (h7 : Row07) (h19 : Row19) (hd : 2 ≤ d) (Γ : DetectorGraphs d) {ℓ : ℕ}
    {M m : ℤ} (hM : 0 ≤ M) {W : Vertex d → ℤ}
    (hL : ∀ v : Vertex d, ‖cellPoint v.1‖ ≤ ℓ → lapG Γ W v ≤ M)
    (hm : ∀ v : Vertex d, (ℓ : ℝ) < ‖cellPoint v.1‖ → ‖cellPoint v.1‖ ≤ ℓ + 1 → m ≤ W v)
    (v : Vertex d) (hv : ‖cellPoint v.1‖ ≤ ℓ) : m - M * (((ℓ : ℤ) + 1) ^ 2 + 1) ≤ W v := by
  have hfin := (h7.1 d hd Γ).2.1
  have hA : {v : Vertex d | ‖cellPoint v.1‖ ≤ ℓ}.Finite :=
    ((finite_cells (d := d) ℓ).prod (Set.finite_univ (α := Kind d))).subset
      fun w hw => ⟨hw, Set.mem_univ _⟩
  obtain ⟨y, ⟨hy, v', hv', hadj⟩, hle⟩ := h19 d hd Γ _ hA ⟨v, hv⟩ (fun w => W w - M * phi w)
    (fun w hw => by
      rw [lapG_sub_mul hfin]
      have h1 := hL w hw
      have h2 := mul_le_mul_of_nonneg_left (one_le_lapG_phi h7 hd Γ w) hM
      linarith) v hv
  have hy1 : (ℓ : ℝ) < ‖cellPoint y.1‖ := not_le.1 hy
  have hy2 : ‖cellPoint y.1‖ ≤ ℓ + 1 := by
    have hv'' : ‖cellPoint v'.1‖ ≤ ℓ := hv'
    rcases (h7.2 d hd Γ).1 _ _ hadj with e | ⟨s, e⟩
    · rw [e]
      linarith
    · rw [e]
      linarith [norm_step_le v'.1 s]
  have h1 := hm y hy1 hy2
  have h2 : phi y ≤ ((ℓ : ℤ) + 1) ^ 2 := by
    have h3 : (sqCell y.1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 2 := by
      rw [cast_sqCell]
      exact pow_le_pow_left₀ (norm_nonneg _) hy2 2
    have h4 : sqCell y.1 ≤ ((ℓ : ℤ) + 1) ^ 2 := by exact_mod_cast h3
    unfold phi
    split <;> linarith
  have h5 : -1 ≤ phi v := by
    have := sqCell_nonneg v.1
    unfold phi
    split <;> linarith
  have h6 := mul_le_mul_of_nonneg_left h2 hM
  have h7' := mul_le_mul_of_nonneg_left h5 hM
  linarith

/-! ### Radii -/

private theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' MeasureTheory.measure_ball_lt_top.ne

private theorem bigK_pos (hd : 2 ≤ d) : (0 : ℝ) < bigK d := by
  have : 0 < bigK d := by unfold bigK; positivity
  exact_mod_cast this

private theorem bigD_pos (hd : 2 ≤ d) : 0 < bigD d := by unfold bigD; positivity

private theorem rn_nonneg (hd : 2 ≤ d) (n : ℕ) : 0 ≤ rn d n := by
  have := unitBallVolume_pos d
  have := bigK_pos hd
  unfold rn
  positivity

private theorem rn_eq (hd : 2 ≤ d) (n : ℕ) :
    rn d n = rn d 1 * (n : ℝ) ^ (1 / (d : ℝ)) := by
  have := unitBallVolume_pos d
  have := bigK_pos hd
  unfold rn
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  push_cast
  ring

private theorem rn_one_pos (hd : 2 ≤ d) : 0 < rn d 1 := by
  have := unitBallVolume_pos d
  have := bigK_pos hd
  unfold rn
  refine Real.rpow_pos_of_pos ?_ _
  rw [Nat.cast_one]
  positivity

private theorem rn_succ_le (hd : 2 ≤ d) (n : ℕ) : rn d (n + 1) ≤ rn d n + rn d 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h := Real.rpow_add_le_add_rpow (Nat.cast_nonneg n) zero_le_one
    (by positivity : 0 ≤ 1 / (d : ℝ)) ((div_le_one (by linarith)).2 h1)
  rw [Real.one_rpow] at h
  rw [rn_eq hd (n + 1), rn_eq hd n]
  have h2 := mul_le_mul_of_nonneg_left h (rn_one_pos hd).le
  push_cast
  linarith

private theorem cellRad_mul (hd : 2 ≤ d) (n : ℕ) : cellRad d (bigD d * n) = rn d n := by
  have h1 := unitBallVolume_pos d
  have h2 := bigK_pos hd
  have h3 : (0 : ℝ) < bigD d := by exact_mod_cast bigD_pos hd
  unfold cellRad rn
  congr 1
  push_cast
  field_simp

private theorem cellRad_mono {N N' : ℕ} (h : N ≤ N') : cellRad d N ≤ cellRad d N' := by
  have h1 := unitBallVolume_pos d
  have h2 : (N : ℝ) ≤ N' := by exact_mod_cast h
  unfold cellRad
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  gcongr

/-- `log n` is small against the radius: `ℓ + 1 ≤ R / 3` and `2 C_ℓ + 1 ≤ c R²` for large `n`. -/
private theorem exists_large (hd : 2 ≤ d) (A : ℝ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ ℓ : ℕ, (ℓ : ℝ) ≤ A * Real.log n →
      (ℓ : ℝ) + 1 ≤ rn d n / 3 ∧ 2 * (M * (((ℓ : ℝ) + 1) ^ 2 + 1)) + 1 ≤ c * rn d n ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp : 0 < 1 / (d : ℝ) := by positivity
  have hκ := rn_one_pos hd
  have hM' : 0 < 4 * M + 1 := by linarith
  have hA : 0 < |A| + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (1 / 3) (c / (4 * M + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 3 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ c / (4 * M + 1) := by rw [hε]; exact min_le_right _ _
  have hlog := (isLittleO_log_rpow_atTop hp).def
    (by positivity : 0 < ε * rn d 1 / (|A| + 1))
  obtain ⟨n₁, h₁⟩ := Filter.eventually_atTop.1 hlog.natCast_atTop
  refine ⟨max 3 n₁, fun n hn ℓ hℓ => ?_⟩
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_three]
  have h := h₁ n (le_trans (le_max_right _ _) hn)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h
  have hr : 0 ≤ rn d n := rn_nonneg hd n
  have hL : (ℓ : ℝ) + 1 ≤ ε * rn d n := by
    have h4 : A * Real.log n ≤ |A| * Real.log n :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h hA.le
    have h6 : (|A| + 1) * (ε * rn d 1 / (|A| + 1) * (n : ℝ) ^ (1 / (d : ℝ))) = ε * rn d n := by
      rw [rn_eq hd n]
      field_simp
    linarith
  have hL1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hε1 hr
    linarith
  · have h4 : ((ℓ : ℝ) + 1) ^ 2 ≤ (ε * rn d n) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
    have h5 : (ε * rn d n) ^ 2 ≤ c / (4 * M + 1) * rn d n ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) hM'.le
    have h7 : (4 * M + 1) * (c / (4 * M + 1) * rn d n ^ 2) = c * rn d n ^ 2 := by field_simp
    have h8 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 2 := one_le_pow₀ hL1
    have h9 := mul_le_mul_of_nonneg_left h8 hM
    linarith

/-! ### The inputs -/

private theorem encode_nonneg {F : Cell d → ℤ} (hF : ∀ x, 0 ≤ F x) (v : Vertex d) :
    0 ≤ encode 0 F v := by
  obtain ⟨x, k⟩ := v
  have h1 : 0 ≤ full F x := Int.ediv_nonneg (hF x) (by positivity)
  have h2 : ∀ i : Dir d, 0 ≤ sent (F x) i := fun i => by
    have h3 : 0 ≤ bitR (F x) i := by unfold bitR; split <;> norm_num
    exact add_nonneg h1 h3
  cases k with
  | H => simpa [encode] using h1
  | A i l => exact h2 i
  | B i l j => exact h2 i

private theorem encode_eq_zero {F : Cell d → ℤ} {x : Cell d} (hF : F x = 0) (k : Kind d) :
    encode 0 F (x, k) = 0 := by
  cases k <;> simp [encode, full, sent, bitR, hF]

private theorem finite_input (n ℓ : ℕ) (c : ℤ) :
    (Function.support (point n + onBall ℓ c : Cell d → ℤ)).Finite := by
  refine (finite_cells (d := d) ℓ).subset fun x hx => ?_
  by_contra h
  have h1 : ¬ ‖cellPoint x‖ ≤ ℓ := h
  have h0 : x ≠ 0 := by
    intro h0
    refine h1 ?_
    have h2 : cellPoint (0 : Cell d) = 0 := by
      ext j
      simp [cellPoint]
    rw [h0, h2, norm_zero]
    exact Nat.cast_nonneg ℓ
  exact hx (by simp [point, onBall, h1, h0])

private theorem source_nonneg (s : Vertex d) (N : ℕ) (v : Vertex d) : 0 ≤ source s N v := by
  unfold source
  by_cases h : v = s
  · subst h
    simp
  · simp [h]

private theorem source_mono (s : Vertex d) {N N' : ℕ} (h : N ≤ N') (v : Vertex d) :
    source s N v ≤ source s N' v := by
  unfold source
  by_cases hv : v = s
  · subst hv
    simpa using h
  · simp [hv]

/-- The input with the mass removed on `E_ℓ` is at least `-(D + 1)`. -/
private theorem le_input (n ℓ : ℕ) (v : Vertex d) :
    -((bigD d : ℤ) + 1) ≤ cellInput (point n + onBall ℓ (-((bigD d : ℤ) + 1))) v := by
  have h1 : 0 ≤ (point n : Cell d → ℤ) v.1 := by
    unfold point
    by_cases h : v.1 = 0 <;> simp [h]
  have h2 : (0 : ℤ) ≤ bigD d := Nat.cast_nonneg _
  unfold cellInput
  split
  · linarith
  · simp only [Pi.add_apply, onBall]
    split <;> linarith

/-! ### The multiples of `D` -/

/-- The stabilizer and the bounds for `D n` chips at an ordinary vertex, `n` large. -/
private theorem multiples (h4 : Row04) (h5 : Row05) (h7 : Row07) (h8 : Row08) (h9 : Row09)
    (h10 : Row10) (h11 : Row11) (h19 : Row19) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₁ : ℕ, ∀ (Γ : DetectorGraphs d) (κ : Kind d), κ ≠ .H → ∀ n ≥ n₁,
      (∃ w : Vertex d → ℤ, (Function.support w).Finite ∧ (∀ v, 0 ≤ w v) ∧
        Stable Γ (source (0, κ) (bigD d * n)) w) ∧
      ∀ u : Vertex d → ℤ, Pile Γ (source (0, κ) (bigD d * n)) u → ∀ (x : Cell d) (k' : Kind d),
        (‖cellPoint x‖ < rn d n - C * Real.log (2 + rn d n) → 0 < u (x, k')) ∧
        (0 < u (x, k') → ‖cellPoint x‖ ≤ rn d n + C * Real.log (2 + rn d n)) := by
  obtain ⟨A, n₄, H4⟩ := h4 d hd
  obtain ⟨c, C, n₅, hc, H5⟩ := h5 d hd A
  obtain ⟨n₆, H6⟩ := exists_large hd A hc (M := 2 * (bigD d : ℝ) + 1) (by positivity)
  refine ⟨max C 0, le_max_right _ _, max n₄ (max n₅ n₆), fun Γ κ hκ n hn => ?_⟩
  have hn₄ : n₄ ≤ n := le_trans (le_max_left _ _) hn
  have hn₅ : n₅ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₆ : n₆ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨ℓ, hℓ, hℓA, hmove⟩ := H4 Γ n hn₄
  obtain ⟨fp, fm, h0, hfp, hfm⟩ := hmove κ hκ
  obtain ⟨hr3, hr2⟩ := H6 n hn₆ ℓ hℓA
  have hfin := (h7.1 d hd Γ).2.1
  have hD0 : (0 : ℤ) ≤ bigD d := Nat.cast_nonneg _
  have hdeg : ∀ v : Vertex d, (deg Γ v : ℤ) ≤ bigD d := fun v => by
    exact_mod_cast deg_le h7 hd Γ v
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = 2 * bigD d + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = M * (((ℓ : ℤ) + 1) ^ 2 + 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- the odometers of the two inputs on the cells
  obtain ⟨F₁, hF₁⟩ := ((h8 d hd).2.1 _ (finite_input n ℓ ((bigD d : ℤ) + 1))).1
  obtain ⟨F₂, hF₂⟩ := ((h8 d hd).2.1 _ (finite_input n ℓ (-((bigD d : ℤ) + 1)))).1
  have R₁ := H5 n hn₅ ℓ hℓ hℓA 1 (by norm_num) F₁ (by rw [one_mul]; exact hF₁)
  have R₂ := H5 n hn₅ ℓ hℓ hℓA (-1) (by norm_num) F₂ (by rw [neg_one_mul]; exact hF₂)
  have F₁0 := (h8 d hd).1 _ _ hF₁.run
  obtain ⟨V₁, hV₁⟩ : ∃ V, V = encode 0 F₁ := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ V, V = encode 0 F₂ := ⟨_, rfl⟩
  have V₁0 : ∀ v, 0 ≤ V₁ v := fun v => by rw [hV₁]; exact encode_nonneg F₁0 v
  have S₁ : Stable Γ (cellInput (point n + onBall ℓ ((bigD d : ℤ) + 1))) V₁ := by
    rw [hV₁]
    exact (h9 d hd Γ _ F₁).2.2.2.2 hF₁
  have G₂ : Legal Γ (cellInput (point n + onBall ℓ (-((bigD d : ℤ) + 1)))) V₂ := by
    rw [hV₂]
    exact (h10 d hd Γ).1 _ _ hF₂.run
  have hcast : ((2 * B + 1 : ℤ) : ℝ) ≤ c * rn d n ^ 2 := by
    rw [hB, hM]
    push_cast
    linarith
  have shell : ∀ F : Cell d → ℤ, (∀ (x : Cell d) (k' : Kind d), ‖cellPoint x‖ ≤ rn d n / 3 →
      c * rn d n ^ 2 ≤ (encode 0 F (x, k') : ℝ)) →
      ∀ v : Vertex d, ‖cellPoint v.1‖ ≤ ℓ + 1 → 2 * B + 1 ≤ encode 0 F v := by
    intro F hF v hv
    have h := hcast.trans (hF v.1 v.2 (hv.trans hr3))
    exact_mod_cast h
  have b₁ : ∀ v : Vertex d, ‖cellPoint v.1‖ ≤ ℓ + 1 → 2 * B + 1 ≤ V₁ v := by
    rw [hV₁]
    exact shell F₁ fun x k' => (R₁ x k').1
  have b₂ : ∀ v : Vertex d, ‖cellPoint v.1‖ ≤ ℓ + 1 → 2 * B + 1 ≤ V₂ v := by
    rw [hV₂]
    exact shell F₂ fun x k' => (R₂ x k').1
  -- the stabilizer `W = V₊ + f₊`
  have hWs : Stable Γ (source (0, κ) (bigD d * n)) (V₁ + fp) := by
    intro v
    have h1 := S₁ v
    have h2 := hfp v
    rw [chips_eq] at h1 ⊢
    rw [lapG_add hfin]
    linarith
  have hWout : ∀ v : Vertex d, (ℓ : ℝ) < ‖cellPoint v.1‖ → (V₁ + fp) v = V₁ v := fun v hv => by
    rw [Pi.add_apply, (h0 v hv).1, add_zero]
  have hW0 : ∀ v, 0 ≤ (V₁ + fp) v := by
    intro v
    by_cases hv : ‖cellPoint v.1‖ ≤ ℓ
    · have h := min_ball h7 h19 hd Γ (ℓ := ℓ) (M := M) (m := 2 * B + 1) hM0 (W := V₁ + fp)
        (fun w _ => by
          have h1 := hWs w
          rw [chips_eq] at h1
          linarith [hdeg w, source_nonneg (0, κ) (bigD d * n) w])
        (fun w hw hw' => by
          rw [hWout w hw]
          exact b₁ w hw') v hv
      rw [← hB] at h
      linarith
    · rw [hWout v (not_le.1 hv)]
      exact V₁0 v
  refine ⟨⟨V₁ + fp, ?_, hW0, hWs⟩, fun u hu x k' => ?_⟩
  · refine Set.Finite.subset (Set.Finite.union ?_ ?_) (Function.support_add V₁ fp)
    · have h1 := (((h8 d hd).2.1 _ (finite_input n ℓ ((bigD d : ℤ) + 1))).2 F₁ hF₁.run).2.1
      refine (h1.prod (Set.finite_univ (α := Kind d))).subset fun v hv => ⟨?_, Set.mem_univ _⟩
      by_contra h
      have h2 : F₁ v.1 = 0 := le_antisymm (not_lt.1 h) (F₁0 v.1)
      exact hv (by rw [hV₁]; exact encode_eq_zero h2 v.2)
    · refine ((finite_cells (d := d) ℓ).prod (Set.finite_univ (α := Kind d))).subset
        fun v hv => ⟨?_, Set.mem_univ _⟩
      by_contra h
      exact hv (h0 v (not_le.1 h)).1
  -- the comparison of `u` with the two odometers
  have u0 := (h11 d hd Γ).1 _ _ hu.legal
  have uW := (h11 d hd Γ).2.1 _ _ _ hu.legal hW0 hWs
  have hW's : ∀ v, cellInput (point n + onBall ℓ (-((bigD d : ℤ) + 1))) v + lapG Γ (u + fm) v <
      (deg Γ v : ℤ) := by
    intro v
    have h1 := hu.stable v
    have h2 := hfm v
    rw [chips_eq] at h1
    rw [lapG_add hfin]
    linarith
  have hW'L : ∀ v, lapG Γ (u + fm) v ≤ M := by
    intro v
    linarith [hW's v, hdeg v, le_input n ℓ v]
  have hW'out : ∀ v : Vertex d, (ℓ : ℝ) < ‖cellPoint v.1‖ → (u + fm) v = u v := fun v hv => by
    rw [Pi.add_apply, (h0 v hv).2, add_zero]
  have first : ∀ v, V₂ v ≤ (u + fm) v + B := by
    refine (h11 d hd Γ).2.1 _ _ ((u + fm) + fun _ => B) G₂ (fun v => ?_) (fun v => ?_)
    · rw [Pi.add_apply]
      by_cases hv : ‖cellPoint v.1‖ ≤ ℓ
      · have h := min_ball h7 h19 hd Γ (ℓ := ℓ) (M := M) (m := 0) hM0 (W := u + fm)
          (fun w _ => hW'L w) (fun w hw _ => by rw [hW'out w hw]; exact u0 w) v hv
        rw [← hB] at h
        linarith
      · rw [hW'out v (not_le.1 hv)]
        linarith [u0 v]
    · rw [chips_eq, lapG_add hfin, lapG_const hfin, add_zero]
      exact hW's v
  have ushell : ∀ v : Vertex d, (ℓ : ℝ) < ‖cellPoint v.1‖ → ‖cellPoint v.1‖ ≤ ℓ + 1 →
      B + 1 ≤ u v := by
    intro v hv hv'
    have h1 := first v
    rw [hW'out v hv] at h1
    linarith [b₂ v hv']
  have hW'0 : ∀ v, 0 ≤ (u + fm) v := by
    intro v
    by_cases hv : ‖cellPoint v.1‖ ≤ ℓ
    · have h := min_ball h7 h19 hd Γ (ℓ := ℓ) (M := M) (m := B + 1) hM0 (W := u + fm)
        (fun w _ => hW'L w) (fun w hw hw' => by rw [hW'out w hw]; exact ushell w hw hw') v hv
      rw [← hB] at h
      linarith
    · rw [hW'out v (not_le.1 hv)]
      exact u0 v
  have second : ∀ v, V₂ v ≤ (u + fm) v :=
    (h11 d hd Γ).2.1 _ _ _ G₂ hW'0 fun v => by rw [chips_eq]; exact hW's v
  have inside : ∀ v : Vertex d, ‖cellPoint v.1‖ ≤ ℓ → 0 < u v := by
    intro v hv
    have h := min_ball h7 h19 hd Γ (ℓ := ℓ) (M := M) (m := B + 1) hM0 (W := u)
      (fun w _ => by
        have h1 := hu.stable w
        rw [chips_eq] at h1
        linarith [hdeg w, source_nonneg (0, κ) (bigD d * n) w]) ushell v hv
    rw [← hB] at h
    linarith
  -- the two bounds
  have hr := rn_nonneg hd n
  have hlog : 0 ≤ Real.log (2 + rn d n) := Real.log_nonneg (by linarith)
  have hC := mul_le_mul_of_nonneg_right (le_max_left C 0) hlog
  have hC0 := mul_nonneg (le_max_right C 0) hlog
  by_cases hx : ‖cellPoint x‖ ≤ ℓ
  · exact ⟨fun _ => inside (x, k') hx, fun _ => by linarith⟩
  · have hx' := not_le.1 hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := (R₂ x k').2.1 (by linarith)
      have h2 := second (x, k')
      rw [hW'out (x, k') hx', hV₂] at h2
      linarith
    · by_contra h1
      have h2 := (R₁ x k').2.2 (by linarith [not_le.1 h1])
      have h3 := uW (x, k')
      rw [hWout (x, k') hx', hV₁, h2] at h3
      linarith

/-! ### Row 15 -/

/-- **Row 15 from rows 4, 5, 7, 8, 9, 10, 11 and 19.** -/
theorem row15_of (h4 : Row04) (h5 : Row05) (h7 : Row07) (h8 : Row08) (h9 : Row09) (h10 : Row10)
    (h11 : Row11) (h19 : Row19) : Row15 := by
  intro d hd
  obtain ⟨C, hC, n₁, H⟩ := multiples h4 h5 h7 h8 h9 h10 h11 h19 hd
  have hD := bigD_pos hd
  have hρ := rn_one_pos hd
  refine ⟨C + 2 * (rn d 1 * (1 + C)), bigD d * (n₁ + 1), Nat.mul_pos hD (Nat.succ_pos _),
    fun Γ => ⟨fun κ hκ n hn => (H Γ κ hκ n ?_).1, fun κ hκ N hN u hu x k' => ?_⟩⟩
  · exact le_trans (Nat.le_succ n₁) (le_trans (Nat.le_mul_of_pos_left _ hD) hn)
  obtain ⟨n, hn⟩ : ∃ n, n = N / bigD d := ⟨_, rfl⟩
  have hn₁ : n₁ ≤ n := by
    rw [hn, Nat.le_div_iff_mul_le hD, mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ n₁)) hN
  have hlo : bigD d * n ≤ N := by rw [hn]; exact Nat.mul_div_le _ _
  have hhi : N ≤ bigD d * (n + 1) := by rw [hn]; exact (Nat.lt_mul_div_succ N hD).le
  obtain ⟨⟨w₁, hw₁, hw₁0, hw₁s⟩, K₁⟩ := H Γ κ hκ n hn₁
  obtain ⟨⟨w₂, hw₂, hw₂0, hw₂s⟩, K₂⟩ := H Γ κ hκ (n + 1) (le_trans hn₁ (Nat.le_succ n))
  obtain ⟨u₁, hu₁, -⟩ := (h11 d hd Γ).2.2.1 _ _ hw₁ hw₁0 hw₁s
  obtain ⟨u₂, hu₂, -⟩ := (h11 d hd Γ).2.2.1 _ _ hw₂ hw₂0 hw₂s
  have m₁ := (h11 d hd Γ).2.2.2.2 _ _ _ _ (source_mono (0, κ) hlo) hu₁ hu (x, k')
  have m₂ := (h11 d hd Γ).2.2.2.2 _ _ _ _ (source_mono (0, κ) hhi) hu hu₂ (x, k')
  have r₁ : rn d n ≤ cellRad d N := by rw [← cellRad_mul hd]; exact cellRad_mono hlo
  have r₂ : cellRad d N ≤ rn d (n + 1) := by rw [← cellRad_mul hd]; exact cellRad_mono hhi
  have r₃ := rn_succ_le hd n
  have r₀ := rn_nonneg hd n
  have l₁ : Real.log (2 + rn d n) ≤ Real.log (2 + cellRad d N) :=
    Real.log_le_log (by linarith) (by linarith)
  have l₂ : Real.log (2 + rn d (n + 1)) ≤ Real.log (2 + cellRad d N) + rn d 1 := by
    have h1 : 2 + rn d (n + 1) ≤ (2 + cellRad d N) * (1 + rn d 1) := by
      have := mul_nonneg (r₀.trans r₁) hρ.le
      linarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by linarith) (by linarith)] at h2
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + rn d 1)]
  have l₃ : 1 / 2 ≤ Real.log (2 + cellRad d N) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 + cellRad d N)
    linarith [Real.log_two_gt_d9]
  have c₁ := mul_le_mul_of_nonneg_left l₁ hC
  have c₂ := mul_le_mul_of_nonneg_left l₂ hC
  have c₃ := mul_le_mul_of_nonneg_left l₃ (by positivity : 0 ≤ 2 * (rn d 1 * (1 + C)))
  have c₄ := mul_nonneg hρ.le hC
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact lt_of_lt_of_le ((K₁ u₁ hu₁ x k').1 (by linarith)) m₁
  · have := (K₂ u₂ hu₂ x k').2 (lt_of_lt_of_le hx m₂)
    linarith

end

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row15_of
