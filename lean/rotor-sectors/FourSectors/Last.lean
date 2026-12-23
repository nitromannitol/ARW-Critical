import FourSectors.Entry

/-! # The four sectors from the intermediate statements

For a site far from the origin, in a sector with a fixed margin, a first entry from another direction can be moved
inwards by the chain of repetitions, to a site with one visit at a depth at which every site has many visits. -/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace LastProofs

/-- All the shifts used in the four sectors. -/
def allShifts : Finset Z2 := Finset.univ.biUnion fun σ => (shifts σ).toFinset

lemma mem_allShifts {σ : Fin 4} {w : Z2} (h : w ∈ shifts σ) : w ∈ allShifts := by
  simp only [allShifts, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨σ, h⟩

lemma allShifts_spec : ∀ w ∈ allShifts, w ≠ 0 ∧ w 0 * w 0 + w 1 * w 1 ≤ 9 := by decide

lemma rep_spec : ∀ σ : Fin 4, σ ≠ 3 → rep σ ∈ shifts σ ∧ rep σ 0 * rep σ 0 + rep σ 1 * rep σ 1 ≤ 4 := by decide

/-! ### The sectors -/

lemma le_sin {e a : ℝ} (he : 0 ≤ e) (h1 : e ≤ a) (h2 : a ≤ Real.pi - e) : Real.sin e ≤ Real.sin a := by
  have := Real.pi_pos
  rcases le_total a (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub a]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma northFacts {e θ : ℝ} (he0 : 0 ≤ e) (_ : e ≤ Real.pi / 8) (h1 : Real.pi / 2 + e < θ)
    (h2 : θ < 3 * Real.pi / 4 - e) :
    Real.sin e ≤ -Real.cos θ ∧ Real.sin e ≤ Real.sin θ ∧ Real.sin e ≤ Real.cos θ + Real.sin θ := by
  have hpi := Real.pi_pos
  refine ⟨?_, le_sin he0 (by linarith) (by linarith), ?_⟩
  · rw [← Real.sin_sub_pi_div_two]
    exact le_sin he0 (by linarith) (by linarith)
  · have h34 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    have h : Real.sin (3 * Real.pi / 4 - θ) = Real.sqrt 2 / 2 * (Real.cos θ + Real.sin θ) := by
      rw [Real.sin_sub, h34, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    have h' : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.sin (3 * Real.pi / 4 - θ) := by
      rw [h, ← mul_assoc, mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
      ring
    have h3 := le_sin (a := 3 * Real.pi / 4 - θ) he0 (by linarith) (by linarith)
    have h0 : 0 ≤ Real.sin e := Real.sin_nonneg_of_nonneg_of_le_pi he0 (by linarith)
    have h1s : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    rw [h']
    exact h3.trans (le_mul_of_one_le_left (h0.trans h3) h1s)

lemma westFacts {e θ : ℝ} (he0 : 0 ≤ e) (_ : e ≤ Real.pi / 8) (hθ : |θ| ≤ Real.pi)
    (h : 3 * Real.pi / 4 + e < |θ|) :
    Real.sin e ≤ -Real.cos θ ∧ Real.sin e ≤ -Real.cos θ - |Real.sin θ| := by
  have hpi := Real.pi_pos
  set ψ : ℝ := Real.pi - |θ| with hψ
  have hc : -Real.cos θ = Real.cos ψ := by rw [hψ, Real.cos_pi_sub, Real.cos_abs]
  have hs : |Real.sin θ| = Real.sin ψ := by
    rw [hψ, Real.sin_pi_sub, Real.abs_sin_eq_sin_abs_of_abs_le_pi hθ]
  rw [hc, hs]
  constructor
  · rw [← Real.sin_pi_div_two_sub]
    exact le_sin he0 (by linarith) (by linarith [abs_nonneg θ])
  · have h1 : Real.sin (Real.pi / 4 - ψ) = Real.sqrt 2 / 2 * (Real.cos ψ - Real.sin ψ) := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    have h2 : Real.cos ψ - Real.sin ψ = Real.sqrt 2 * Real.sin (Real.pi / 4 - ψ) := by
      rw [h1, ← mul_assoc, mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
      ring
    have h3 := le_sin (a := Real.pi / 4 - ψ) he0 (by linarith) (by linarith)
    have h0 : 0 ≤ Real.sin e := Real.sin_nonneg_of_nonneg_of_le_pi he0 (by linarith)
    have h1s : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    rw [h2]
    exact h3.trans (le_mul_of_one_le_left (h0.trans h3) h1s)

/-- In a sector with margin `e`, every shift of the sector has projection at least `sin e` on the direction. -/
lemma table {e θ : ℝ} (he0 : 0 ≤ e) (he : e ≤ Real.pi / 8) (hθ : |θ| ≤ Real.pi) (σ : Fin 4)
    (h : InSector e θ σ) : ∀ w ∈ shifts σ, Real.sin e ≤ (w 0 : ℝ) * Real.cos θ + (w 1 : ℝ) * Real.sin θ := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.sin e := Real.sin_nonneg_of_nonneg_of_le_pi he0 (by linarith)
  intro w hw
  match σ, h, hw with
  | 0, h, hw =>
    have h' : |θ| < Real.pi / 2 - e := h
    have hw' : w ∈ [![(1 : ℤ), 0]] := hw
    simp only [List.mem_singleton] at hw'
    subst hw'
    have : Real.sin e ≤ Real.cos θ := by
      rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
      exact le_sin he0 (by linarith) (by linarith [abs_nonneg θ])
    simpa using this
  | 1, h, hw =>
    have h' : Real.pi / 2 + e < θ ∧ θ < 3 * Real.pi / 4 - e := h
    have hw' : w ∈ [![(-1 : ℤ), 0], ![0, 1], ![1, 1]] := hw
    obtain ⟨a, b, c⟩ := northFacts he0 he h'.1 h'.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · simpa using a
    · simpa using b
    · simpa using c
  | 2, h, hw =>
    have h' : 3 * Real.pi / 4 + e < |θ| := h
    have hw' : w ∈ [![(-1 : ℤ), 0], ![-1, -1], ![-1, 1], ![-2, -1]] := hw
    obtain ⟨a, b⟩ := westFacts he0 he hθ h'
    have h1 := le_abs_self (Real.sin θ)
    have h2 := neg_le_abs (Real.sin θ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one,
      Int.cast_zero, Int.cast_ofNat]
    all_goals linarith
  | 3, h, hw =>
    have h' : -(3 * Real.pi / 4) + e < θ ∧ θ < -(Real.pi / 2) - e := h
    have hw' : w ∈ [![(-1 : ℤ), 0], ![0, -1], ![1, -1]] := hw
    obtain ⟨a, b, c⟩ := northFacts (θ := -θ) he0 he (by linarith [h'.2]) (by linarith [h'.1])
    rw [Real.cos_neg] at a c
    rw [Real.sin_neg] at b c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · simpa using a
    · simpa using b
    · simpa using c

/-! ### The plane -/

private lemma toC_sub (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

lemma toC_nsmul (N : ℕ) (a : Z2) : toC ((N : ℤ) • a) = (N : ℝ) • toC a := by
  apply Complex.ext <;> simp [toC]

private lemma inner_toC (a b : Z2) : Inner.inner ℝ (toC a) (toC b) = (a 0 : ℝ) * b 0 + (a 1 : ℝ) * b 1 := by
  simp [Complex.inner, toC]
  ring

lemma norm_toC_le {w : Z2} {k : ℕ} (h : w 0 * w 0 + w 1 * w 1 ≤ (k : ℤ) * k) : ‖toC w‖ ≤ k := by
  have h1 : ‖toC w‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toC, sq]
    exact_mod_cast h
  exact (abs_le_of_sq_le_sq' h1 (Nat.cast_nonneg k)).2

lemma dot_ge {e : ℝ} {z : Z2} {σ : Fin 4} (he0 : 0 ≤ e) (he : e ≤ Real.pi / 8) (h : InSector e (angle z) σ)
    {w : Z2} (hw : w ∈ shifts σ) : ‖toC z‖ * Real.sin e ≤ Inner.inner ℝ (toC z) (toC w) := by
  have h1 := table he0 he (Complex.abs_arg_le_pi (toC z)) σ h w hw
  have hc : ‖toC z‖ * Real.cos (angle z) = (z 0 : ℝ) := by
    rw [angle, Complex.norm_mul_cos_arg]
    simp [toC]
  have hs : ‖toC z‖ * Real.sin (angle z) = (z 1 : ℝ) := by
    rw [angle, Complex.norm_mul_sin_arg]
    simp [toC]
  rw [inner_toC, ← hc, ← hs]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg (toC z))).trans_eq ?_
  unfold angle
  ring

/-! ### Large radii -/

lemma large (R1 r2 r3 K s Cs : ℝ) (hs : 0 < s) (hCs : 0 < Cs) : ∀ᶠ r : ℝ in atTop,
    100 ≤ r ∧ R1 ≤ r ∧ r2 + 1 ≤ r ∧ r3 ≤ r ∧ K ≤ (ell r : ℝ) ∧ (ell r : ℝ) ^ 4 ≤ s * r / 100
      ∧ Cs * Real.log r + 2 ≤ r / 4 := by
  have h16 := (Real.isLittleO_pow_log_id_atTop (n := 16)).bound (c := s / (100 * 2 ^ 16)) (by positivity)
  have h1 := Real.isLittleO_log_id_atTop.bound (c := 1 / (8 * Cs)) (by positivity)
  filter_upwards [h16, h1, eventually_ge_atTop (100 : ℝ), eventually_ge_atTop R1, eventually_ge_atTop (r2 + 1),
    eventually_ge_atTop r3, Real.tendsto_log_atTop.eventually_ge_atTop (max K 1)] with r h16 h1 h100 hR h2 h3 hlog
  have hl1 : 1 ≤ Real.log r := (le_max_right _ _).trans hlog
  have hl0 : 0 ≤ Real.log r := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hceil : Real.log r ≤ (⌈Real.log r⌉₊ : ℝ) := Nat.le_ceil _
  have hceil' : (⌈Real.log r⌉₊ : ℝ) ≤ 2 * Real.log r := by
    have := (Nat.ceil_lt_add_one hl0).le
    linarith
  refine ⟨h100, hR, h2, h3, ?_, ?_, ?_⟩
  · have : (⌈Real.log r⌉₊ : ℝ) ≤ (ell r : ℝ) := by
      unfold ell
      exact_mod_cast Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) ⌈Real.log r⌉₊
    exact ((le_max_left _ _).trans hlog).trans (hceil.trans this)
  · rw [Real.norm_of_nonneg (pow_nonneg hl0 _), id, Real.norm_of_nonneg hr0] at h16
    have : (ell r : ℝ) ^ 4 = (⌈Real.log r⌉₊ : ℝ) ^ 16 := by
      unfold ell
      push_cast
      ring
    rw [this]
    calc (⌈Real.log r⌉₊ : ℝ) ^ 16 ≤ (2 * Real.log r) ^ 16 := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil' 16
      _ = 2 ^ 16 * Real.log r ^ 16 := mul_pow _ _ _
      _ ≤ 2 ^ 16 * (s / (100 * 2 ^ 16) * r) := mul_le_mul_of_nonneg_left h16 (by positivity)
      _ = s * r / 100 := by ring
  · rw [Real.norm_of_nonneg hl0, id, Real.norm_of_nonneg hr0] at h1
    have h4 : Cs * Real.log r ≤ Cs * (1 / (8 * Cs) * r) := mul_le_mul_of_nonneg_left h1 hCs.le
    have h5 : Cs * (1 / (8 * Cs) * r) = r / 8 := by field_simp
    linarith

lemma occ_finite (n : ℕ) : (EntryProofs.occ n).Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · refine Set.finite_empty.subset fun x hx => ?_
    exact absurd (show (0 : ℤ) = 1 from hx) (by norm_num)
  · exact Deviation.finite_A (EntryProofs.agg n h)

end LastProofs

set_option maxHeartbeats 1000000 in
-- one long assembly with many linear estimates
open LastProofs EntryProofs StepProofs in
/-- **The four sectors** from the intermediate statements. -/
theorem last_of (hE : Entry) (hS : ShapeLog) (hZ : SizeBound) (hD : DirectionAll) (hC : ColourChain) :
    Theorem1 := by
  intro ε hε
  have hpi := Real.pi_pos
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε (Real.pi / 8) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε (by positivity)
  have he8 : e ≤ Real.pi / 8 := by rw [he]; exact min_le_right _ _
  have hle : e ≤ ε := by rw [he]; exact min_le_left _ _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin e := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sin_pos_of_pos_of_lt_pi he0 (by linarith)
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.sin_le_one _
  obtain ⟨Cs, r2, hCs, hr2, hshape⟩ := hS
  obtain ⟨c, C5, r3, hc, -, hsize⟩ := hZ
  have hdir : ∀ w ∈ allShifts, ∃ r₀ : ℝ, ∀ G : Agg, r₀ ≤ G.r → ∀ x : Z2, G.r / 2 ≤ zdNorm x →
      s / 2 * zdNorm x ≤ Inner.inner ℝ (toC x) (toC w) → visits G x ≤ visits G (x - w) :=
    fun w hw => hD w (allShifts_spec w hw).1 (s / 2) (by positivity)
  choose r1 hr1 using hdir
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, R1 = ∑ w ∈ allShifts.attach, |r1 w.1 w.2| := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 + 2 * (Cs + 2) / s + 1 / c := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ := eventually_atTop.1 (large R1 r2 r3 K s Cs hs0 hCs)
  -- the finitely many small aggregates
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = ⌈Real.pi * rs ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  have hfin : (⋃ n ∈ Finset.range N0, EntryProofs.occ n).Finite :=
    (Finset.range N0).finite_toSet.biUnion fun n _ => occ_finite n
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ x ∈ hfin.toFinset, zdNorm x := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨M + 1, fun z hz σ hσ => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
    linarith
  obtain ⟨⟨d, hd, -⟩, hbirth⟩ := hE z hz0
  by_cases hds : d = σ
  · exact hds ▸ hd
  exfalso
  obtain ⟨G, H, hn, hG, hH⟩ := hbirth d hd
  have hzA : z ∈ G.A := hG.2.1
  have hσ' : InSector e (angle z) σ := by
    match σ, hσ with
    | 0, h =>
      have h' : |angle z| < Real.pi / 2 - ε := h
      show |angle z| < Real.pi / 2 - e
      linarith
    | 1, h =>
      have h' : Real.pi / 2 + ε < angle z ∧ angle z < 3 * Real.pi / 4 - ε := h
      show Real.pi / 2 + e < angle z ∧ angle z < 3 * Real.pi / 4 - e
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    | 2, h =>
      have h' : 3 * Real.pi / 4 + ε < |angle z| := h
      show 3 * Real.pi / 4 + e < |angle z|
      linarith
    | 3, h =>
      have h' : -(3 * Real.pi / 4) + ε < angle z ∧ angle z < -(Real.pi / 2) - ε := h
      show -(3 * Real.pi / 4) + e < angle z ∧ angle z < -(Real.pi / 2) - e
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hr : rs ≤ G.r := by
    by_contra h
    push Not at h
    have hr0 : 0 ≤ G.r := Real.sqrt_nonneg _
    have h1 : (G.n : ℝ) / Real.pi < rs ^ 2 := by
      have : G.r ^ 2 = (G.n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
      rw [← this]
      exact pow_lt_pow_left₀ h hr0 two_ne_zero
    have h2 : G.n < N0 := by
      have h3 : (G.n : ℝ) < Real.pi * rs ^ 2 := by
        rw [div_lt_iff₀ hpi] at h1
        linarith
      have h4 := h3.trans_le (Nat.le_ceil _)
      have : G.n < ⌈Real.pi * rs ^ 2⌉₊ := by exact_mod_cast h4
      omega
    have h5 : z ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 h2)) ?_
      rw [← (G.isAgg.unique (occ_spec G.n).2).1]
      exact hzA
    have : zdNorm z ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (f := zdNorm) (fun _ _ => Real.sqrt_nonneg _) h5
    linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = G.r := ⟨_, rfl⟩
  obtain ⟨h100, hR, h2, h3, hKL, h4, hlog⟩ := hrs r (hrdef ▸ hr)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ell r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L ^ 2 := ⟨_, rfl⟩
  rw [← hL] at hKL h4
  -- the radius of the previous aggregate
  have hHr1 : r - 1 ≤ H.r := by
    have h1 : (G.n : ℝ) / Real.pi ≤ (H.n : ℝ) / Real.pi + 1 := by
      have : (G.n : ℝ) = H.n + 1 := by exact_mod_cast hn.symm
      rw [this, add_div]
      have : (1 : ℝ) / Real.pi ≤ 1 := by
        rw [div_le_one hpi]
        linarith [Real.pi_gt_three]
      linarith
    have h5 : r ≤ H.r + 1 := by
      rw [hrdef]
      refine Real.sqrt_le_iff.2 ⟨by linarith [show 0 ≤ H.r from Real.sqrt_nonneg _], h1.trans ?_⟩
      have : H.r ^ 2 = (H.n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
      nlinarith [show 0 ≤ H.r from Real.sqrt_nonneg _]
    linarith
  have hHr2 : H.r ≤ r := by
    rw [hrdef]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : H.n ≤ G.n)) hpi.le)
  have hzhi : zdNorm z < r + Cs * Real.log r := by
    rw [hrdef]
    exact (hshape G (by rw [← hrdef]; linarith)).2 hzA
  have hzlo : r - 1 - Cs * Real.log r ≤ zdNorm z := by
    have h5 : H.r - Cs * Real.log H.r ≤ zdNorm z := by
      by_contra h
      push Not at h
      exact hH ((hshape H (by linarith)).1 h)
    have h6 : Real.log H.r ≤ Real.log r := Real.log_le_log (by linarith) hHr2
    have h7 := mul_le_mul_of_nonneg_left h6 hCs.le
    linarith
  -- sizes of `L` and `N`
  have hc' : (0 : ℝ) < 1 / c := by positivity
  have hq : (0 : ℝ) ≤ 2 * (Cs + 2) / s := by positivity
  have hL10 : (10 : ℝ) ≤ L := le_trans (by rw [hK]; linarith) hKL
  have hNL : (N : ℝ) = (L : ℝ) ^ 2 := by rw [hN, Nat.cast_pow]
  have hN100 : (100 : ℝ) ≤ N := by
    rw [hNL]
    nlinarith
  have hN10 : 10 ≤ N := by exact_mod_cast (by linarith : (10 : ℝ) ≤ N)
  have hN2 : (N : ℝ) ^ 2 ≤ s * r / 100 := by
    rw [hNL, ← pow_mul]
    exact h4
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hsr : s * r ≤ r := mul_le_of_le_one_left (by linarith) hs1
  have hz34 : 3 * r / 4 ≤ zdNorm z := by linarith
  have hbig : (Cs + 2) * L ≤ N * s / 2 := by
    have h5 : Cs + 2 ≤ K * s / 2 := by
      have : 2 * (Cs + 2) / s ≤ K := by
        rw [hK]
        linarith
      rw [div_le_iff₀ hs0] at this
      linarith
    have h6 : K * L ≤ (N : ℝ) := by
      rw [hNL, sq]
      exact mul_le_mul_of_nonneg_right hKL (Nat.cast_nonneg _)
    have h7 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) L)
    have h8 := mul_le_mul_of_nonneg_right h6 hs0.le
    linarith
  have hlogL : Real.log r ≤ L := by
    rw [hL]
    refine (Nat.le_ceil _).trans ?_
    unfold ell
    exact_mod_cast Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) ⌈Real.log r⌉₊
  have hz3N : 3 * (N : ℝ) + 5 < zdNorm z := by linarith
  have hmono : Mono G σ z N := by
    intro y hy w hw
    have hw' := mem_allShifts hw
    have hrw : r1 w hw' ≤ G.r := by
      rw [← hrdef]
      refine (le_abs_self _).trans (le_trans ?_ hR)
      rw [hR1]
      exact Finset.single_le_sum (f := fun w : allShifts => |r1 w.1 w.2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_attach _ ⟨w, hw'⟩)
    have hyz : ‖toC y - toC z‖ ≤ 3 * N := by rw [← toC_sub, norm_toC_eq_zdNorm]; exact hy
    have hylo : zdNorm z - 3 * N ≤ zdNorm y := by
      rw [← norm_toC_eq_zdNorm y, ← norm_toC_eq_zdNorm z]
      have := norm_sub_norm_le (toC z) (toC y)
      rw [norm_sub_rev] at this
      linarith
    have hyhi : zdNorm y ≤ zdNorm z + 3 * N := by
      rw [← norm_toC_eq_zdNorm y, ← norm_toC_eq_zdNorm z]
      have := norm_sub_norm_le (toC y) (toC z)
      linarith
    refine hr1 w hw' G hrw y (by rw [← hrdef]; linarith) ?_
    have hdz := dot_ge he0.le he8 hσ' hw
    have hw3 : ‖toC w‖ ≤ (3 : ℕ) := norm_toC_le (by simpa using (allShifts_spec w hw').2)
    have herr : |Inner.inner ℝ (toC y - toC z) (toC w)| ≤ 3 * N * 3 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hyz (by exact_mod_cast hw3) (norm_nonneg _) (by positivity))
    rw [inner_sub_left] at herr
    rw [norm_toC_eq_zdNorm, ← hs] at hdz
    have h5 := (abs_le.1 herr).1
    have h6 : s / 2 * zdNorm y ≤ s / 2 * (zdNorm z + 3 * N) := mul_le_mul_of_nonneg_left hyhi (by positivity)
    have h7 : s * (3 * r / 4) ≤ s * zdNorm z := mul_le_mul_of_nonneg_left hz34 hs0.le
    have h8 : s * (N : ℝ) ≤ N := mul_le_of_le_one_left (Nat.cast_nonneg _) hs1
    have h9 : 0 ≤ s * r := mul_nonneg hs0.le (by linarith)
    linarith
  obtain ⟨hσ3, hsingle⟩ := hC G σ d z N hds hN10 hz3N hmono hG
  -- the shifted site
  obtain ⟨hrep, hrep4⟩ := rep_spec σ hσ3
  obtain ⟨z', hz'⟩ : ∃ z' : Z2, z' = z - (N : ℤ) • rep σ := ⟨_, rfl⟩
  rw [← hz'] at hsingle
  have hrep2 : ‖toC (rep σ)‖ ≤ (2 : ℕ) := norm_toC_le (by simpa using hrep4)
  have hrepsq : ‖toC (rep σ)‖ ^ 2 ≤ 2 := by
    have h5 : ∀ τ : Fin 4, rep τ 0 * rep τ 0 + rep τ 1 * rep τ 1 ≤ 2 := by decide
    rw [← real_inner_self_eq_norm_sq, inner_toC]
    exact_mod_cast h5 σ
  have htz' : toC z' = toC z - (N : ℝ) • toC (rep σ) := by rw [hz', toC_sub, toC_nsmul]
  have hz'lo : zdNorm z - 2 * N ≤ zdNorm z' := by
    rw [← norm_toC_eq_zdNorm z', ← norm_toC_eq_zdNorm z, htz']
    have h5 := norm_sub_norm_le (toC z) (toC z - (N : ℝ) • toC (rep σ))
    rw [sub_sub_cancel, norm_smul, Real.norm_natCast] at h5
    have h6 := mul_le_mul_of_nonneg_left hrep2 (Nat.cast_nonneg (α := ℝ) N)
    push_cast at h6
    linarith
  have hz'hi : zdNorm z' ≤ zdNorm z - N * s + 1 := by
    have h5 : 0 ≤ zdNorm z - N * s + 1 := by
      have : (N : ℝ) * s ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) hs1
      linarith
    have h6 : ‖toC z'‖ ^ 2 ≤ (zdNorm z - N * s + 1) ^ 2 := by
      have hdz := dot_ge he0.le he8 hσ' hrep
      rw [← hs] at hdz
      rw [htz', norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_natCast, mul_pow, ← norm_toC_eq_zdNorm z]
      have h7 := mul_le_mul_of_nonneg_left hdz (Nat.cast_nonneg (α := ℝ) N)
      have h8 := mul_le_mul_of_nonneg_left hrepsq (sq_nonneg (N : ℝ))
      have h9 : (N : ℝ) * s ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) hs1
      have h10 : (N : ℝ) ^ 2 + N ≤ ‖toC z‖ := by
        rw [norm_toC_eq_zdNorm]
        linarith
      have h11 : (‖toC z‖ - N * s + 1) ^ 2
          = ‖toC z‖ ^ 2 - 2 * (N * (‖toC z‖ * s)) + 2 * ‖toC z‖ + (N * s) ^ 2 - 2 * (N * s) + 1 := by ring
      rw [h11]
      linarith [sq_nonneg ((N : ℝ) * s)]
    rw [← norm_toC_eq_zdNorm z']
    exact (abs_le_of_sq_le_sq' h6 h5).2
  have hL1 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hCsL : Cs * Real.log r ≤ Cs * L := mul_le_mul_of_nonneg_left hlogL hCs.le
  have hCL : 0 ≤ Cs * (L : ℝ) := mul_nonneg hCs.le hL1
  have hdepth : (N : ℝ) * s / 2 ≤ r - zdNorm z' := by linarith
  have hdepthL : (L : ℝ) ≤ r - zdNorm z' := by linarith
  have hsz := hsize G (by rw [← hrdef]; exact h3) z' (by rw [← hrdef]; linarith) (by rw [← hrdef]; linarith)
  have hlow := (hsz.2 (by rw [← hrdef, ← hL]; exact hdepthL)).1
  have hvis : visits G z' = 1 := by
    unfold visits
    rw [hsingle.2.2.1, Set.indicator_of_mem hsingle.2.1]
  rw [hvis, Nat.cast_one, ← hrdef] at hlow
  have hdK : K ≤ r - zdNorm z' := by linarith
  have hK10 : (10 : ℝ) ≤ K := by
    rw [hK]
    linarith
  have hcK : 1 ≤ c * K := by
    have h5 : 1 / c ≤ K := by
      rw [hK]
      linarith
    rw [div_le_iff₀ hc] at h5
    linarith
  have h5 : c * K ^ 2 ≤ c * (r - zdNorm z') ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hdK 2) hc.le
  have h6 : K ≤ c * K ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcK (by linarith : 0 ≤ K)
    linarith [show c * K * K = c * K ^ 2 by ring]
  linarith

end AlignedRotor.FourSectors
