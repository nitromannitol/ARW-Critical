import PeriodicBall.Root

/-!
# Row 4: redistribution of the chips in the source cell

With `P f = f + L f / D` a function that vanishes at the hubs and has cell sums zero keeps both
properties: the edges inside a cell cancel in the sum over the cell, and an ordinary vertex has one
outer neighbour in each direction. At the ordinary vertices `P` is the substochastic operator `P_*`
of the text, so the supremum falls by the factor `1 - 1 / D` in each step. With `w` the difference
of the two inputs and `f` the sum of `P ^ t w / D` over `t < ℓ`, the Laplacian of `f` is
`P ^ ℓ w - w`. Rounding `f` and `-f` down changes the Laplacian by at most the degree.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

noncomputable section

variable {d : ℕ}

/-- The Laplacian of a real function for finite sets of neighbours. -/
private def lapR (N : Vertex d → Finset (Vertex d)) (f : Vertex d → ℝ) (v : Vertex d) : ℝ :=
  ∑ w ∈ N v, (f w - f v)

/-- What the proof uses of the graph. -/
private structure Nbr (N : Vertex d → Finset (Vertex d)) (D : ℕ) : Prop where
  symm : ∀ v w, w ∈ N v ↔ v ∈ N w
  near : ∀ v w, w ∈ N v → w.1 = v.1 ∨ ∃ s : Dir d, w.1 = v.1 + step s
  hub : ∀ (x : Cell d) (w : Vertex d), w ∈ N (x, .H) ↔ w.1 = x ∧ w.2 ≠ .H
  out : ∀ v : Vertex d, v.2 ≠ .H → ∀ s : Dir d, ∃! w, w ∈ N v ∧ w.1 = v.1 + step s
  card : ∀ v, (N v).card ≤ D

/-! ### Cells -/

private theorem step_opp (s : Dir d) : step (opp s) = -step s := by
  obtain ⟨j, b⟩ := s
  cases b <;> simp [step, opp, ← Pi.single_neg]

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

private theorem cellPoint_add (x y : Cell d) : cellPoint (x + y) = cellPoint x + cellPoint y := by
  ext j
  simp [cellPoint]

private theorem norm_le_of_near {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D)
    {v w : Vertex d} (h : w ∈ N v) : ‖cellPoint v.1‖ ≤ ‖cellPoint w.1‖ + 1 := by
  rcases hN.near v w h with e | ⟨s, e⟩
  · rw [e]
    linarith
  · have h1 := norm_sub_le (cellPoint v.1 + cellPoint (step s)) (cellPoint (step s))
    rw [add_sub_cancel_right, norm_cellPoint_step] at h1
    rw [e, cellPoint_add]
    exact h1

private theorem cell_eq_zero_or (x : Cell d) : x = 0 ∨ 0 < ‖cellPoint x‖ := by
  by_cases h : cellPoint x = 0
  · left
    funext j
    have := congrFun (congrArg WithLp.ofLp h) j
    simpa [cellPoint] using this
  · exact Or.inr (norm_pos_iff.2 h)

/-! ### The sum over a cell -/

/-- The sum over the neighbours, cell by cell. -/
private theorem sum_nbr {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D) (x : Cell d)
    (k : Kind d) (φ : Vertex d → ℝ) :
    ∑ w ∈ N (x, k), φ w =
      ∑ y ∈ insert x (Finset.univ.image fun s : Dir d => x + step s),
        ∑ k' : Kind d, if (y, k') ∈ N (x, k) then φ (y, k') else 0 := by
  rw [← Finset.sum_product
    (f := fun w : Vertex d => if w ∈ N (x, k) then φ w else 0), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and, and_true]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rcases hN.near _ _ h with e | ⟨s, e⟩
  · exact Or.inl e
  · exact Or.inr ⟨s, e.symm⟩

/-- One neighbour in each direction. -/
private theorem sum_out {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D) (x y : Cell d)
    (s : Dir d) (hy : y = x + step s) (k : Kind d) (hk : k ≠ .H) (c : ℝ) :
    (∑ k' : Kind d, if (y, k') ∈ N (x, k) then c else 0) = c := by
  obtain ⟨⟨y', k₀⟩, ⟨h1, h2⟩, h3⟩ := hN.out (x, k) hk s
  obtain rfl : y' = y := h2.trans hy.symm
  rw [Finset.sum_eq_single k₀, if_pos h1]
  · intro k' _ hne
    refine if_neg fun h => hne ?_
    exact congrArg Prod.snd (h3 (y', k') ⟨h, h2⟩)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Laplacian keeps cell sums zero. -/
private theorem sum_lapR {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D)
    {f : Vertex d → ℝ} (hH : ∀ x, f (x, .H) = 0) (hs : ∀ x, ∑ k, f (x, k) = 0) (x : Cell d) :
    ∑ k, lapR N f (x, k) = 0 := by
  unfold lapR
  rw [Finset.sum_congr rfl fun k _ => sum_nbr hN x k fun w => f w - f (x, k), Finset.sum_comm]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Finset.mem_insert, Finset.mem_image] at hy
  rcases hy with rfl | ⟨s, -, hy⟩
  · -- the edges inside the cell
    have h : (∑ k, ∑ k', if (y, k') ∈ N (y, k) then f (y, k') - f (y, k) else 0) =
        -∑ k, ∑ k', if (y, k') ∈ N (y, k) then f (y, k') - f (y, k) else 0 := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases hm : (y, k') ∈ N (y, k)
      · rw [if_pos hm, if_pos ((hN.symm _ _).1 hm)]
        ring
      · rw [if_neg hm, if_neg fun h => hm ((hN.symm _ _).1 h), neg_zero]
    linarith
  · -- the edges to one neighbouring cell
    have hy' : x = y + step (opp s) := by
      rw [← hy, step_opp, add_neg_cancel_right]
    have h1 : (∑ k, ∑ k', if (y, k') ∈ N (x, k) then f (y, k') else 0) = 0 := by
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun k' _ => ?_) (hs y)
      by_cases hk : k' = .H
      · subst hk
        simp [hH]
      · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
          (sum_out hN y x (opp s) hy' k' hk (f (y, k')))
        simp only [hN.symm (x, k) (y, k')]
    have h2 : (∑ k, ∑ k', if (y, k') ∈ N (x, k) then f (x, k) else 0) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hs x)
      by_cases hk : k = .H
      · subst hk
        simp [hH]
      · exact sum_out hN x y s hy.symm k hk _
    have h3 : (∑ k, ∑ k', if (y, k') ∈ N (x, k) then f (y, k') - f (x, k) else 0) =
        (∑ k, ∑ k', if (y, k') ∈ N (x, k) then f (y, k') else 0) -
          ∑ k, ∑ k', if (y, k') ∈ N (x, k) then f (x, k) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      split <;> simp
    rw [h3, h1, h2, sub_zero]

/-- The Laplacian vanishes at the hubs. -/
private theorem lapR_hub {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D)
    {f : Vertex d → ℝ} (hH : ∀ x, f (x, .H) = 0) (hs : ∀ x, ∑ k, f (x, k) = 0) (x : Cell d) :
    lapR N f (x, .H) = 0 := by
  have hset : N (x, .H) = (Finset.univ.erase Kind.H).image fun k => ((x, k) : Vertex d) := by
    ext ⟨y, k⟩
    rw [hN.hub]
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hk⟩
      exact ⟨k, hk, rfl, rfl⟩
    · rintro ⟨k', hk, rfl, rfl⟩
      exact ⟨rfl, hk⟩
  unfold lapR
  rw [hset, Finset.sum_image fun a _ b _ h => congrArg Prod.snd h]
  simp only [hH, sub_zero]
  exact (Finset.sum_erase Finset.univ (f := fun k => f (x, k)) (hH x)).trans (hs x)

/-! ### One step -/

/-- The supremum falls by the factor `1 - 1 / D`. -/
private theorem abs_step_le {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D) (hD : 0 < D)
    {f : Vertex d → ℝ} (hH : ∀ x, f (x, .H) = 0) (hs : ∀ x, ∑ k, f (x, k) = 0) {M : ℝ}
    (hM : ∀ v, |f v| ≤ M) (v : Vertex d) :
    |f v + lapR N f v / D| ≤ (1 - 1 / D) * M := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM v)
  have hθ : 0 ≤ 1 - 1 / (D : ℝ) := by
    rw [sub_nonneg, div_le_one hD']
    exact hD1
  obtain ⟨x, k⟩ := v
  by_cases hk : k = .H
  · subst hk
    rw [hH, lapR_hub hN hH hs, zero_div, add_zero, abs_zero]
    exact mul_nonneg hθ hM0
  have hm : ((x, .H) : Vertex d) ∈ N (x, k) := (hN.symm _ _).2 ((hN.hub _ _).2 ⟨rfl, hk⟩)
  have hc : ((N (x, k)).card : ℝ) ≤ D := by exact_mod_cast hN.card _
  have hsum : |∑ w ∈ N (x, k), f w| ≤ ((N (x, k)).card - 1) * M := by
    rw [← Finset.sum_erase _ (hH x)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun w _ => hM w).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hm,
      Nat.cast_sub (Finset.card_pos.2 ⟨_, hm⟩), Nat.cast_one]
  have e : f (x, k) + lapR N f (x, k) / D =
      ((D - (N (x, k)).card) * f (x, k) + ∑ w ∈ N (x, k), f w) / D := by
    unfold lapR
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hD', div_le_iff₀ hD']
  calc |(D - (N (x, k)).card) * f (x, k) + ∑ w ∈ N (x, k), f w|
      ≤ |(D - (N (x, k)).card) * f (x, k)| + |∑ w ∈ N (x, k), f w| := abs_add_le _ _
    _ ≤ (D - (N (x, k)).card) * M + ((N (x, k)).card - 1) * M := by
        refine add_le_add ?_ hsum
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hc)]
        exact mul_le_mul_of_nonneg_left (hM _) (sub_nonneg.2 hc)
    _ = (1 - 1 / D) * M * D := by
        field_simp
        ring

/-- The Laplacian vanishes where the function vanishes on the cell and on the neighbours. -/
private theorem lapR_eq_zero {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D)
    {f : Vertex d → ℝ} {r : ℝ} (hf : ∀ v, r < ‖cellPoint v.1‖ + 1 → f v = 0) {v : Vertex d}
    (hv : r < ‖cellPoint v.1‖) : lapR N f v = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [hf w (hv.trans_le (norm_le_of_near hN hw)), hf v (by linarith), sub_zero]

/-- The telescoping sum after `ℓ` steps, with its remainder `q`. -/
private theorem exists_solution {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D)
    (hD : 0 < D) {w : Vertex d → ℝ} (hH : ∀ x, w (x, .H) = 0) (hs : ∀ x, ∑ k, w (x, k) = 0)
    (h0 : ∀ v, 0 < ‖cellPoint v.1‖ → w v = 0) {M : ℝ} (hM : ∀ v, |w v| ≤ M) (ℓ : ℕ) :
    ∃ f q : Vertex d → ℝ, (∀ x, f (x, .H) = 0) ∧ (∀ x, q (x, .H) = 0) ∧
      (∀ x, ∑ k, q (x, k) = 0) ∧ (∀ v, (ℓ : ℝ) < ‖cellPoint v.1‖ + 1 → f v = 0) ∧
      (∀ v, (ℓ : ℝ) < ‖cellPoint v.1‖ → q v = 0) ∧
      (∀ v, |q v| ≤ (1 - 1 / D) ^ ℓ * M) ∧ ∀ v, lapR N f v = q v - w v := by
  induction ℓ with
  | zero =>
    refine ⟨0, w, fun _ => rfl, hH, hs, fun _ _ => rfl, fun v hv => h0 v (by simpa using hv),
      fun v => by simpa using hM v, fun v => by simp [lapR]⟩
  | succ ℓ ih =>
    obtain ⟨f, q, fH, qH, qs, f0, q0, qM, hL⟩ := ih
    refine ⟨fun v => f v + q v / D, fun v => q v + lapR N q v / D, fun x => ?_, fun x => ?_,
      fun x => ?_, fun v hv => ?_, fun v hv => ?_, fun v => ?_, fun v => ?_⟩
    · simp only [fH, qH, zero_div, add_zero]
    · simp only [qH, lapR_hub hN qH qs, zero_div, add_zero]
    · simp only [Finset.sum_add_distrib, ← Finset.sum_div, qs, sum_lapR hN qH qs, zero_div,
        add_zero]
    · push_cast at hv
      simp only [f0 v (by linarith), q0 v (by linarith), zero_div, add_zero]
    · push_cast at hv
      have h : lapR N q v = 0 :=
        lapR_eq_zero hN (r := (ℓ : ℝ) + 1) (fun u hu => q0 u (by linarith)) hv
      simp only [q0 v (by linarith), h, zero_div, add_zero]
    · refine (abs_step_le hN hD qH qs qM v).trans_eq ?_
      ring
    · have h : lapR N (fun v => f v + q v / D) v = lapR N f v + lapR N q v / D := by
        unfold lapR
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      rw [h, hL]
      ring

/-! ### Rounding -/

/-- Rounding down: at an ordinary vertex of `E_ℓ` the Laplacian grows by at most the degree, at a
hub it does not grow, and outside `E_ℓ` it is zero. -/
private theorem lapR_floor_le {N : Vertex d → Finset (Vertex d)} {D : ℕ} (hN : Nbr N D)
    {g w : Vertex d → ℝ} {ℓ : ℕ} (gH : ∀ x, g (x, .H) = 0) (wH : ∀ x, w (x, .H) = 0)
    (g0 : ∀ v, (ℓ : ℝ) < ‖cellPoint v.1‖ + 1 → g v = 0)
    (w0 : ∀ v, 0 < ‖cellPoint v.1‖ → w v = 0) (hLH : ∀ x, lapR N g (x, .H) ≤ 0)
    (hL : ∀ v, lapR N g v ≤ 1 - w v) (v : Vertex d) :
    lapR N (fun u => (⌊g u⌋ : ℝ)) v ≤
      -w v + if v.2 = .H then 0 else if ‖cellPoint v.1‖ ≤ ℓ then (D : ℝ) + 1 else 0 := by
  by_cases hv : v.2 = .H
  · obtain ⟨x, k⟩ := v
    obtain rfl : k = .H := hv
    rw [if_pos rfl, wH, neg_zero, add_zero]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) (hLH x)
    simp only [gH, Int.floor_zero, Int.cast_zero, sub_zero]
    exact Int.floor_le _
  rw [if_neg hv]
  by_cases hx : ‖cellPoint v.1‖ ≤ ℓ
  · rw [if_pos hx]
    have hc : ((N v).card : ℝ) ≤ D := by exact_mod_cast hN.card v
    have h : lapR N (fun u => (⌊g u⌋ : ℝ)) v ≤ lapR N g v + (N v).card := by
      unfold lapR
      rw [← nsmul_one (N v).card, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have h1 := Int.floor_le (g u)
      have h2 := Int.lt_floor_add_one (g v)
      linarith
    linarith [hL v]
  · rw [not_le] at hx
    have h : lapR N (fun u => (⌊g u⌋ : ℝ)) v = 0 :=
      lapR_eq_zero hN (r := (ℓ : ℝ)) (fun u hu => by simp [g0 u hu]) hx
    rw [h, if_neg (not_le.2 hx), w0 v (lt_of_le_of_lt (Nat.cast_nonneg ℓ) hx)]
    simp

/-! ### The number of steps -/

/-- `ℓ = ⌈D log (D n)⌉` steps are enough, and `ℓ = O(log n)`. -/
private theorem exists_steps {D n : ℕ} (hD : 0 < D) (h3 : 3 ≤ n) (hn : D ≤ n) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ (2 * D + 1) * Real.log n ∧
      (1 - 1 / (D : ℝ)) ^ ℓ * (D * n) ≤ 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn' : (D : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_three]
  have hle : Real.log D ≤ Real.log n := Real.log_le_log hD' hn'
  have hge : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hmul : Real.log (D * n) = Real.log D + Real.log n := Real.log_mul hD'.ne' hn0.ne'
  have hpos : 0 < D * Real.log (D * n) := mul_pos hD' (by linarith)
  refine ⟨⌈D * Real.log (D * n)⌉₊, Nat.ceil_pos.2 hpos, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one hpos.le).le
    have h2 : D * Real.log (D * n) ≤ D * (2 * Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith) hD'.le
    linarith
  · have hθ : 0 ≤ 1 - 1 / (D : ℝ) := by
      rw [sub_nonneg, div_le_one hD']
      exact hD1
    have hexp : 1 - 1 / (D : ℝ) ≤ Real.exp (-(1 / D)) := by
      linarith [Real.add_one_le_exp (-(1 / (D : ℝ)))]
    have hceil := Nat.le_ceil (D * Real.log (D * n))
    have hprod : (0 : ℝ) < D * n := mul_pos hD' hn0
    calc (1 - 1 / (D : ℝ)) ^ ⌈D * Real.log (D * n)⌉₊ * (D * n)
        ≤ Real.exp (-(1 / D)) ^ ⌈D * Real.log (D * n)⌉₊ * (D * n) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ hexp _) hprod.le
      _ ≤ Real.exp (-Real.log (D * n)) * (D * n) := by
          refine mul_le_mul_of_nonneg_right ?_ hprod.le
          rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_one_div,
            le_div_iff₀ hD', mul_comm]
          exact hceil
      _ = 1 := by
          rw [Real.exp_neg, Real.exp_log hprod, inv_mul_cancel₀ hprod.ne']

/-! ### Row 4 -/

/-- The finite sets of neighbours, from row 7. -/
private theorem exists_nbr (h7 : Row07) (hd : 2 ≤ d) (Γ : DetectorGraphs d) :
    ∃ N : Vertex d → Finset (Vertex d), Nbr N (bigD d) ∧
      ∀ (f : Vertex d → ℤ) (v : Vertex d), (lapG Γ f v : ℝ) = lapR N (fun u => (f u : ℝ)) v := by
  obtain ⟨-, hfin, hdH, hdA, hdB, -⟩ := h7.1 d hd Γ
  obtain ⟨hnear, hhub, hout⟩ := h7.2 d hd Γ
  have hmem : ∀ v w, w ∈ (hfin v).toFinset ↔ (graph Γ).Adj v w := fun v w => by simp
  have hcard : ∀ v, deg Γ v = (hfin v).toFinset.card := fun v =>
    Set.ncard_eq_toFinset_card _ (hfin v)
  refine ⟨fun v => (hfin v).toFinset, ⟨fun v w => ?_, fun v w h => ?_, fun x w => ?_,
    fun v hv s => ?_, fun v => ?_⟩, fun f v => ?_⟩
  · rw [hmem, hmem]
    exact (graph Γ).adj_comm v w
  · exact hnear v w ((hmem v w).1 h)
  · rw [hmem]
    exact hhub x w
  · simpa only [hmem] using hout v hv s
  · have hK : bigK d + 2 * (2 * d) + 1 ≤ bigD d := by
      unfold bigK bigD
      nlinarith [Nat.mul_le_mul hd hd, Nat.zero_le (d ^ 2 * d)]
    rw [← hcard]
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
  · unfold lapG lapR
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin v), hcard, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    push_cast
    rfl

/-- **Row 4 from row 7.** -/
theorem row04_of (h7 : Row07) : Row04 := by
  intro d hd
  have hD : 0 < bigD d := by unfold bigD; positivity
  refine ⟨2 * bigD d + 1, max 3 (bigD d), fun Γ n hn => ?_⟩
  obtain ⟨ℓ, hℓ, hℓA, hℓn⟩ := exists_steps hD (le_trans (le_max_left _ _) hn)
    (le_trans (le_max_right _ _) hn)
  refine ⟨ℓ, hℓ, hℓA, fun κ hκ => ?_⟩
  obtain ⟨N, hN, hlap⟩ := exists_nbr h7 hd Γ
  have hcardK : Fintype.card (Kind d) = bigD d + 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, h⟩ := h7.1 d hd Γ
    exact h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD1 : (1 : ℝ) ≤ bigD d := by exact_mod_cast hD
  have hnD : (n : ℝ) ≤ bigD d * n := le_mul_of_one_le_left hn0 hD1
  -- the two inputs, and their difference `w`
  have hσ : ∀ (x : Cell d) (k : Kind d), ((source (0, κ) (bigD d * n) (x, k) : ℤ) : ℝ) =
      if x = 0 then (if k = κ then (bigD d * n : ℝ) else 0) else 0 := by
    intro x k
    by_cases hx : x = 0 <;> by_cases hk : k = κ <;> simp [source, hx, hk]
  have hα : ∀ (x : Cell d) (k : Kind d), ((cellInput (point n) (x, k) : ℤ) : ℝ) =
      if x = 0 then (if k = .H then 0 else (n : ℝ)) else 0 := by
    intro x k
    by_cases hx : x = 0 <;> by_cases hk : k = .H <;>
      simp [cellInput, point, hx, hk]
  obtain ⟨w, hw⟩ : ∃ w : Vertex d → ℝ, ∀ v, w v =
      ((source (0, κ) (bigD d * n) v : ℤ) : ℝ) - ((cellInput (point n) v : ℤ) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have wH : ∀ x, w (x, .H) = 0 := by
    intro x
    rw [hw, hσ, hα]
    simp [Ne.symm hκ]
  have w0 : ∀ v : Vertex d, 0 < ‖cellPoint v.1‖ → w v = 0 := by
    rintro ⟨x, k⟩ hx
    have hx0 : x ≠ 0 := by
      intro h
      have h0 : cellPoint (0 : Cell d) = 0 := by
        ext j
        simp [cellPoint]
      change 0 < ‖cellPoint x‖ at hx
      rw [h, h0, norm_zero] at hx
      exact lt_irrefl _ hx
    rw [hw, hσ, hα, if_neg hx0, if_neg hx0, sub_zero]
  have ws : ∀ x, ∑ k, w (x, k) = 0 := by
    intro x
    simp only [hw, hσ, hα]
    by_cases hx : x = 0
    · have h : ∀ k : Kind d, (if k = .H then 0 else (n : ℝ)) = n - if k = .H then (n : ℝ) else 0 :=
        fun k => by split <;> simp
      simp only [hx, if_true, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const, Finset.card_univ, hcardK, nsmul_eq_mul]
      push_cast
      ring
    · simp [hx]
  have wM : ∀ v, |w v| ≤ bigD d * n := by
    rintro ⟨x, k⟩
    rw [hw, hσ, hα, abs_le]
    split_ifs <;> constructor <;> linarith
  obtain ⟨f, q, fH, qH, -, f0, -, qM, hL⟩ := exists_solution hN hD wH ws w0 wM ℓ
  have q1 : ∀ v, |q v| ≤ 1 := fun v => (qM v).trans hℓn
  have hneg : ∀ v, lapR N (fun u => -f u) v = -lapR N f v := by
    intro v
    unfold lapR
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have R₁ := lapR_floor_le hN (g := f) (w := w) (ℓ := ℓ) fH wH f0 w0
    (fun x => by rw [hL, qH, wH, sub_zero])
    (fun v => by rw [hL]; linarith [(abs_le.1 (q1 v)).2])
  have R₂ := lapR_floor_le hN (g := fun u => -f u) (w := fun u => -w u) (ℓ := ℓ)
    (fun x => by simp [fH]) (fun x => by simp [wH]) (fun v hv => by simp [f0 v hv])
    (fun v hv => by simp [w0 v hv])
    (fun x => by rw [hneg, hL, qH, wH, sub_zero, neg_zero])
    (fun v => by rw [hneg, hL]; linarith [(abs_le.1 (q1 v)).1])
  -- the input with the extra mass on `E_ℓ`
  have hadd : ∀ (c : ℤ) (v : Vertex d), ((cellInput (point n + onBall ℓ c) v : ℤ) : ℝ) =
      ((cellInput (point n) v : ℤ) : ℝ) +
        if v.2 = .H then 0 else if ‖cellPoint v.1‖ ≤ ℓ then (c : ℝ) else 0 := by
    intro c v
    by_cases hv : v.2 = .H <;> by_cases hx : ‖cellPoint v.1‖ ≤ ℓ <;>
      simp [cellInput, onBall, hv, hx]
  refine ⟨fun v => ⌊f v⌋, fun v => ⌊-f v⌋, fun v hv => ?_, fun v => ?_, fun v => ?_⟩
  · have h := f0 v (by linarith)
    simp [h]
  · have h := R₁ v
    rw [hw] at h
    have goal : ((source (0, κ) (bigD d * n) v : ℤ) : ℝ) + (lapG Γ (fun v => ⌊f v⌋) v : ℝ) ≤
        ((cellInput (point n + onBall ℓ ((bigD d : ℤ) + 1)) v : ℤ) : ℝ) := by
      rw [hlap, hadd]
      push_cast
      linarith
    exact_mod_cast goal
  · have h := R₂ v
    simp only [hw] at h
    have goal : ((cellInput (point n + onBall ℓ (-((bigD d : ℤ) + 1))) v : ℤ) : ℝ) +
        (lapG Γ (fun v => ⌊-f v⌋) v : ℝ) ≤ ((source (0, κ) (bigD d * n) v : ℤ) : ℝ) := by
      rw [hlap, hadd]
      push_cast
      split_ifs at h ⊢ <;> linarith
    exact_mod_cast goal

end

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row04_of
