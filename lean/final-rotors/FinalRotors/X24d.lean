/-
Symmetry in final rotors, o(n): four lines around the square, two lifted cycles of each of the two
perpendicular families.

A face reached from the square without crossing the lines stays, for each line, on the side of the line where
the square is, or close to it; the two lines of a family lie on opposite sides of the square.
-/
import FinalRotors.X24a
import FinalRotors.X24c

namespace FinalRotors

namespace X24d

open AlignedRotor AlignedRotor.Circuit Complex

/-- Some translate by `q` of a given site is within `|q|` of another. -/
theorem translate (q y : Z2) (hq : toC q ≠ 0) : ∃ w, ‖toC (y - mulG q w)‖ ≤ ‖toC q‖ := by
  set t : ℂ := toC y / toC q with ht
  refine ⟨![round t.re, round t.im], ?_⟩
  have e : toC (y - mulG q ![round t.re, round t.im]) = toC q * (t - toC ![round t.re, round t.im]) := by
    have h1 : toC (y - mulG q ![round t.re, round t.im])
        = toC y - toC (mulG q ![round t.re, round t.im]) := by
      apply Complex.ext <;> simp [toC]
    rw [h1, X24a.toC_mulG, mul_sub, ht, mul_div_cancel₀ _ hq]
  rw [e, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h0 := abs_sub_round t.re
  have h1 := abs_sub_round t.im
  have r : (t - toC ![round t.re, round t.im]).re = t.re - round t.re := by simp [toC]
  have i : (t - toC ![round t.re, round t.im]).im = t.im - round t.im := by simp [toC]
  rw [r, i]
  linarith

theorem abs_coord (y x : Z2) (i : Fin 2) : |(y i : ℝ) - x i| ≤ ‖toC (y - x)‖ := by
  fin_cases i
  · have := Complex.abs_re_le_norm (toC (y - x))
    simpa [toC] using this
  · have := Complex.abs_im_le_norm (toC (y - x))
    simpa [toC] using this

theorem norm_le_of_coord (y x : Z2) (B : ℝ) (h : ∀ i, |(y i : ℝ) - x i| ≤ B) : ‖toC (y - x)‖ ≤ 2 * B := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h0 := h 0
  have h1 := h 1
  have r : (toC (y - x)).re = (y 0 : ℝ) - x 0 := by simp [toC]
  have i : (toC (y - x)).im = (y 1 : ℝ) - x 1 := by simp [toC]
  rw [r, i]
  linarith

/-- The coordinate across the family `j` of the step from `x` to `g`, in units of length. -/
noncomputable def across (q x : Z2) (j : Fin 2) (g : Z2) : ℝ :=
  if j = 0 then -(toC (g - x) * (starRingEnd ℂ) (toC q)).im / ‖toC q‖
  else (toC (g - x) * (starRingEnd ℂ) (toC q)).re / ‖toC q‖

theorem abs_across_le (q x : Z2) (hq : 0 < ‖toC q‖) (j : Fin 2) (g : Z2) :
    |across q x j g| ≤ ‖toC (g - x)‖ := by
  have h : ‖toC (g - x) * (starRingEnd ℂ) (toC q)‖ = ‖toC (g - x)‖ * ‖toC q‖ := by
    rw [norm_mul, Complex.norm_conj]
  unfold across
  split_ifs
  · rw [abs_div, abs_neg, abs_norm, div_le_iff₀ hq, ← h]
    exact Complex.abs_im_le_norm _
  · rw [abs_div, abs_norm, div_le_iff₀ hq, ← h]
    exact Complex.abs_re_le_norm _

/-- The two coordinates bound the distance. -/
theorem norm_le_across (q x : Z2) (hq : 0 < ‖toC q‖) (g : Z2) (B : ℝ) (h : ∀ j, |across q x j g| ≤ B) :
    ‖toC (g - x)‖ ≤ 2 * B := by
  have h0 := h 0
  have h1 := h 1
  unfold across at h0 h1
  rw [if_pos rfl, abs_div, abs_neg, abs_norm, div_le_iff₀ hq] at h0
  rw [if_neg (by decide), abs_div, abs_norm, div_le_iff₀ hq] at h1
  have h2 := Complex.norm_le_abs_re_add_abs_im (toC (g - x) * (starRingEnd ℂ) (toC q))
  rw [norm_mul, Complex.norm_conj] at h2
  refine le_of_mul_le_mul_right ?_ hq
  linarith

/-- Which side of the line the square is on. -/
def side (j : Fin 2) (b : Bool) : ℤ := if j = 0 then (if b then 1 else -1) else (if b then -1 else 1)

/-- The translate that puts the line at `k` periods from the square. -/
def shift (k : ℤ) (j : Fin 2) (b : Bool) : Z2 :=
  if j = 0 then ![0, if b then k else -k] else ![if b then k else -k, 0]

theorem norm_shift (k : ℕ) (j : Fin 2) (b : Bool) : ‖toC (shift k j b)‖ = k := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  fin_cases j <;> cases b <;> simp [shift, toC, sq]

/-- The distance from the line, when the line starts near the translate `shift` of `x`. -/
theorem off_line (L : LatticeLine) (q x y : Z2) (hq : 0 < ‖toC q‖) (k : ℕ) (j : Fin 2) (b : Bool)
    (hp : L.p = mulG q (-unitStep j)) (hX : x - L.X 0 = y - mulG q (shift k j b)) (hy : ‖toC y‖ ≤ ‖toC q‖) :
    ∃ e : ℝ, |e| ≤ ‖toC q‖ ∧ ∀ g, L.off g = e + side j b * k * ‖toC q‖ + across q x j g := by
  have hr : ‖toC q‖ ≠ 0 := hq.ne'
  have hsq : ‖toC q‖ ^ 2 = (toC q).re * (toC q).re + (toC q).im * (toC q).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hpn : ‖toC L.p‖ = ‖toC q‖ := by
    have u : ‖toC (-unitStep j)‖ = 1 := by
      have h : toC (-unitStep j) = if j = 0 then -1 else -I := by
        fin_cases j <;> apply Complex.ext <;> simp [toC, unitStep]
      rw [h]
      split_ifs <;> simp
    rw [hp, X24a.toC_mulG, norm_mul, u, mul_one]
  have split : ∀ g, toC (g - L.X 0) = toC (g - x) + toC y - toC q * toC (shift k j b) := by
    intro g
    have h : g - L.X 0 = (g - x) + (x - L.X 0) := by abel
    have h2 : ∀ a c d : Z2, toC (a + (c - d)) = toC a + toC c - toC d := by
      intro a c d
      apply Complex.ext <;> simp [toC] <;> ring
    rw [h, hX, h2, X24a.toC_mulG]
  have pj : toC L.p = if j = 0 then -toC q else -(toC q * I) := by
    have h : toC (-unitStep j) = if j = 0 then -1 else -I := by
      fin_cases j <;> apply Complex.ext <;> simp [toC, unitStep]
    rw [hp, X24a.toC_mulG, h]
    split_ifs <;> ring
  have sj : toC (shift k j b) = if j = 0 then (side j b : ℂ) * k * I else -((side j b : ℂ) * k) := by
    fin_cases j <;> cases b <;> apply Complex.ext <;> simp [toC, shift, side]
  refine ⟨across q x j (x + y), ?_, fun g => ?_⟩
  · refine (abs_across_le q x hq j _).trans ?_
    rwa [add_sub_cancel_left]
  · unfold LatticeLine.off across
    rw [hpn, split, pj, sj, add_sub_cancel_left]
    by_cases hj : j = 0
    · simp only [if_pos hj]
      field_simp
      rw [hsq]
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.neg_re, Complex.neg_im, map_neg, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.natCast_re,
        Complex.natCast_im]
      ring
    · simp only [if_neg hj]
      field_simp
      rw [hsq]
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.neg_re, Complex.neg_im, map_neg, map_mul, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.natCast_re,
        Complex.natCast_im]
      ring

theorem main : fourLines := by
  intro C
  set C0 : ℝ := max C 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  set k : ℕ := ⌈C0⌉₊ + 8 with hk
  have hk8 : C0 + 8 ≤ k := by
    have := Nat.le_ceil C0
    rw [hk]; push_cast; linarith
  set K : ℝ := 2 * (k + C0 + 3) + 1 with hK
  set N : ℕ := ⌈2 * K + k + C0 + 2⌉₊ + 1 with hN
  set K' : ℝ := max K (C0 + N + k + 2) with hK'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  refine ⟨K, K', by rw [hK]; linarith, le_max_left _ _, fun q x hq5 c hc => ?_⟩
  set r : ℝ := ‖toC q‖ with hr
  have hr0 : 0 < r := by linarith
  have hq0 : toC q ≠ 0 := norm_pos_iff.1 hr0
  have hqne : q ≠ 0 := fun h => hq0 (X24a.toC_eq_zero.2 h)
  have hu : ∀ j : Fin 2, -unitStep j ≠ (0 : Z2) := by decide
  have hw : ∀ j : Fin 2, ∃ w, ‖toC (x - (c j).x 0 - mulG q w)‖ ≤ r := fun j => translate q _ hq0
  choose w hw using hw
  have hshort : ∀ j, ShortCycle C0 (c j) := fun j n l hl =>
    (hc j n l hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hline : ∀ (j : Fin 2) (b : Bool), ∃ L : LatticeLine, L.p = mulG q (-unitStep j) ∧
      L.X 0 = (c j).x 0 + mulG q (w j + shift k j b) ∧ L.Near (C0 * r + ‖toC (mulG q (-unitStep j))‖) ∧
      ∀ m : ℤ, ∃ (n : ℕ) (z' : Z2), L.X (m + 1) = (c j).x (n + 1) + mulG q z' ∧ L.D m = (c j).d n ∧
        L.D (m + 1) = (c j).d (n + 1) := fun j b =>
    cycleLine_holds q _ (c j) (w j + shift k j b) C0 hqne (hu j) (hshort j)
  choose L hLp hLX hLnear hLcyc using hline
  set M : ℝ := (C0 + 1) * r with hM
  have hunorm : ∀ j : Fin 2, ‖toC (mulG q (-unitStep j))‖ = r := by
    intro j
    have h : toC (-unitStep j) = if j = 0 then -1 else -I := by
      fin_cases j <;> apply Complex.ext <;> simp [toC, unitStep]
    rw [X24a.toC_mulG, h, norm_mul, ← hr]
    split_ifs <;> simp
  have hnear : ∀ j b, (L j b).Near M := by
    intro j b n
    refine (hLnear j b n).trans (le_of_eq ?_)
    rw [hunorm, hM]; ring
  -- where the lines start
  have start : ∀ j b, x - (L j b).X 0 = (x - (c j).x 0 - mulG q (w j)) - mulG q (shift k j b) := by
    intro j b
    rw [hLX, X24a.mulG_add]
    abel
  have off : ∀ j b, ∃ e : ℝ, |e| ≤ r ∧ ∀ g, (L j b).off g = e + side j b * k * r + across q x j g :=
    fun j b => off_line (L j b) q x _ hr0 k j b (hLp j b) (start j b) (hw j)
  have opp : ∀ j : Fin 2, ∃ bp bm : Bool, side j bp = 1 ∧ side j bm = -1 := by
    intro j
    fin_cases j
    · exact ⟨true, false, rfl, rfl⟩
    · exact ⟨false, true, rfl, rfl⟩
  have coords : ∀ g B, (∀ j, |across q x j g| ≤ B) → 2 * B ≤ (K - 1) * r → ‖toC (g - x)‖ ≤ (K - 1) * r :=
    fun g B h hB => (norm_le_across q x hr0 g B h).trans hB
  have hB : 2 * ((k + C0 + 3) * r) ≤ (K - 1) * r := le_of_eq (by rw [hK]; ring)
  have hKr : K * r = (K - 1) * r + r := by ring
  refine ⟨L, hLcyc, ?_, ?_, ?_, ?_⟩
  · intro b b'
    rw [hLp, hLp]
    have h0 : det2 (mulG q (-unitStep 0)) (mulG q (-unitStep 1)) = q 0 * q 0 + q 1 * q 1 := by
      simp [det2, mulG, unitStep]
    rw [h0]
    intro h
    apply hqne
    have h1 := mul_self_nonneg (q 0)
    have h2 := mul_self_nonneg (q 1)
    have e0 : q 0 = 0 := mul_self_eq_zero.1 (by omega)
    have e1 : q 1 = 0 := mul_self_eq_zero.1 (by omega)
    funext i
    fin_cases i
    · exact e0
    · exact e1
  · rintro g ⟨f, ⟨y, hy, d, rfl⟩, hreach⟩ i
    have hfx : ‖toC (Loop.face y d - x)‖ ≤ 3 * r := by
      have h1 : ‖toC (y - x)‖ ≤ 2 * r := norm_le_of_coord y x r fun i => by
        have := hy i
        rwa [one_mul] at this
      have h2 := X24c.norm_corner y d
      have h3 : toC (Loop.face y d - x) = toC (Loop.face y d - y) + toC (y - x) := by
        apply Complex.ext <;> simp [toC]
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      linarith
    have key : ∀ j b, ∀ M' : ℝ, M' = M →
        (side j b = 1 → -(M' + 2) ≤ (L j b).off g) ∧ (side j b = -1 → (L j b).off g ≤ M' + 2) := by
      intro j b M' hM'
      subst hM'
      obtain ⟨s, hs, hfar⟩ := lineSides_holds (L j b)
      -- the side does not change on the faces reached from the square
      have inv : s (Loop.face y d) = s g := by
        clear hfar
        induction hreach with
        | refl => rfl
        | tail _ step ih =>
          obtain ⟨z, e, hno, h | h⟩ := step
          · rw [ih, h.1, h.2]
            exact (hs z e).2 (hno j b)
          · rw [ih, h.1, h.2]
            exact ((hs z e).2 (hno j b)).symm
      obtain ⟨e, he, hoff⟩ := off j b
      have h1 := abs_le.1 he
      have h2 := abs_le.1 ((abs_across_le q x hr0 j (Loop.face y d)).trans hfx)
      have big : M + 2 < k * r - 4 * r := by
        have h3 : (C0 + 8) * r ≤ k * r := mul_le_mul_of_nonneg_right hk8 hr0.le
        rw [hM]
        linarith
      refine ⟨fun hs1 => ?_, fun hs1 => ?_⟩
      · by_contra hcon
        rw [not_le] at hcon
        refine hfar M (hnear j b) (Loop.face y d) g ?_ hcon inv
        rw [hoff, hs1]
        push_cast
        linarith [h1.1, h2.1]
      · by_contra hcon
        rw [not_le] at hcon
        refine hfar M (hnear j b) g (Loop.face y d) hcon ?_ inv.symm
        rw [hoff, hs1]
        push_cast
        linarith [h1.2, h2.2]
    have hac : ∀ j, |across q x j g| ≤ (k + C0 + 3) * r := by
      intro j
      obtain ⟨bp, bm, hbp, hbm⟩ := opp j
      have h1 := (key j bp M rfl).1 hbp
      have h2 := (key j bm M rfl).2 hbm
      obtain ⟨e, he, hoff⟩ := off j bp
      obtain ⟨e', he', hoff'⟩ := off j bm
      rw [hoff, hbp] at h1
      rw [hoff', hbm] at h2
      push_cast at h1 h2
      have h3 := abs_le.1 he
      have h4 := abs_le.1 he'
      rw [abs_le]
      rw [hM] at h1 h2
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have := coords g _ hac hB
    refine (abs_coord g x i).trans (this.trans ?_)
    have h5 : (K - 1) * r = K * r - r := by ring
    linarith
  · intro b b' n m hXX i
    have hac : ∀ j, |across q x j ((L 0 b).X n)| ≤ (k + C0 + 3) * r := by
      have one : ∀ j b (n : ℤ), |across q x j ((L j b).X n)| ≤ (k + C0 + 3) * r := by
        intro j b n
        obtain ⟨e, he, hoff⟩ := off j b
        have h1 := abs_le.1 (X24b.abs_off_le (L j b) (hnear j b) n)
        rw [hoff] at h1
        have h2 := abs_le.1 he
        rw [hM] at h1
        have h3 : (side j b : ℝ) = 1 ∨ (side j b : ℝ) = -1 := by
          fin_cases j <;> cases b <;> simp [side]
        have hkr : 0 ≤ (k : ℝ) * r := mul_nonneg hk0 hr0.le
        rw [abs_le]
        rcases h3 with h3 | h3 <;> rw [h3] at h1 <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hkr]
      intro j
      fin_cases j
      · exact one 0 b n
      · show |across q x 1 ((L 0 b).X n)| ≤ _
        rw [hXX]
        exact one 1 b' m
    have := coords _ _ hac hB
    refine (abs_coord _ x i).trans (this.trans ?_)
    show _ ≤ K * r
    rw [hKr]
    linarith
  · intro j b
    set a : ℤ := ((L j b).len : ℤ) with ha
    have ha0 : (0 : ℝ) < (a : ℝ) := by
      rw [ha]; exact_mod_cast (L j b).pos
    -- the position along the line
    have hx0 : ‖toC (x - (L j b).X 0)‖ ≤ (k + 1) * r := by
      have h1 : toC (x - (L j b).X 0)
          = toC (x - (c j).x 0 - mulG q (w j)) - toC q * toC (shift k j b) := by
        rw [start, ← X24a.toC_mulG]
        apply Complex.ext <;> simp [toC]
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_shift, ← hr]
      have h2 := hw j
      linarith
    have hpn : ‖toC (L j b).p‖ = r := by rw [hLp, hunorm]
    have param : ∀ n : ℤ, ‖(((n : ℝ) / (L j b).len : ℝ) : ℂ) * toC (L j b).p‖
        = |(n : ℝ) / (a : ℝ)| * r := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpn, ha, Int.cast_natCast]
    refine ⟨-(N * a), N * a, fun n h1 h2 i => ?_, fun n hn => ?_⟩
    · have ht : |(n : ℝ) / (a : ℝ)| ≤ N := by
        rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0, abs_le]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have h3 := hnear j b n
      have h4 : ‖toC ((L j b).X n - (L j b).X 0)‖ ≤ M + N * r := by
        refine (norm_le_norm_sub_add _ ((((n : ℝ) / (L j b).len : ℝ) : ℂ) * toC (L j b).p)).trans ?_
        refine add_le_add h3 ?_
        rw [param]
        exact mul_le_mul_of_nonneg_right ht hr0.le
      have h5 : ‖toC ((L j b).X n - x)‖ ≤ (C0 + N + k + 2) * r := by
        have h6 : toC ((L j b).X n - x) = toC ((L j b).X n - (L j b).X 0) - toC (x - (L j b).X 0) := by
          apply Complex.ext <;> simp [toC]
        rw [h6]
        refine (norm_sub_le _ _).trans ?_
        rw [hM] at h4
        linarith
      refine (abs_coord _ x i).trans (h5.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le
    · have h1 : ‖toC ((L j b).X n - x)‖ ≤ 2 * (K * r) := norm_le_of_coord _ x _ hn
      have h3 := hnear j b n
      have h4 : |(n : ℝ) / (a : ℝ)| * r ≤ (2 * K + k + C0 + 2) * r := by
        rw [← param]
        have h5 : ‖(((n : ℝ) / (L j b).len : ℝ) : ℂ) * toC (L j b).p‖
            ≤ ‖toC ((L j b).X n - (L j b).X 0)‖ + M := by
          refine (norm_le_norm_add_norm_sub' _ (toC ((L j b).X n - (L j b).X 0))).trans ?_
          rw [norm_sub_rev]
          exact add_le_add le_rfl h3
        have h6 : toC ((L j b).X n - (L j b).X 0) = toC ((L j b).X n - x) + toC (x - (L j b).X 0) := by
          apply Complex.ext <;> simp [toC]
        have h7 := norm_add_le (toC ((L j b).X n - x)) (toC (x - (L j b).X 0))
        rw [← h6] at h7
        rw [hM] at h5
        linarith
      have ht : |(n : ℝ) / (a : ℝ)| < N := by
        have h5 := le_of_mul_le_mul_right h4 hr0
        have h6 := Nat.le_ceil (2 * K + k + C0 + 2)
        have h7 : (N : ℝ) = (⌈2 * K + k + C0 + 2⌉₊ : ℝ) + 1 := by rw [hN]; push_cast; ring
        linarith
      rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0, abs_lt] at ht
      exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩

end X24d

theorem fourLines_holds : fourLines := X24d.main

end FinalRotors

#print axioms FinalRotors.fourLines_holds
