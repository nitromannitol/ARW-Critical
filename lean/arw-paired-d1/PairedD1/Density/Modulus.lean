/-
The modulus of continuity of the odometer (paired.tex l.342): `Modulus`.

On a subinterval `[a, b]` of a window on which no particle enters, the odometer differs from the
linear function with its two end values by at most the potential of its Laplacian.  The Laplacian
is the sum of `ν₀ - p` (test of l.329, at most twice the potential on `[-AR, AR]`), a bounded term
`p + q - η`, and the divergence of the direction errors (test of l.325 and Cauchy-Schwarz).
-/
import PairedD1.Density.LimitStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-! ### The Green function of an interval -/

/-- The linear function on `[a - 1, b + 1]` with the end values of `u`. -/
noncomputable def hinterp (a b : ℤ) (u : ℤ → ℝ) (x : ℤ) : ℝ :=
  u (a - 1) + (u (b + 1) - u (a - 1)) * ((x - a + 1 : ℤ) : ℝ) / ((b - a + 2 : ℤ) : ℝ)

/-- `u x - (u (x - 1) + u (x + 1)) / 2`. -/
noncomputable def lapI (u : ℤ → ℝ) (x : ℤ) : ℝ := u x - (u (x - 1) + u (x + 1)) / 2

lemma greenI_eq {a b x z : ℤ} (hx : a - 1 ≤ x) (hx' : x ≤ b + 1) (hz : a - 1 ≤ z) (hz' : z ≤ b + 1)
    (_h : (a ≤ x ∧ x ≤ b) ∨ (a ≤ z ∧ z ≤ b)) :
    greenI a b x z = 2 * ((min x z - a + 1 : ℤ) : ℝ) * ((b - max x z + 1 : ℤ) : ℝ)
      / ((b - a + 2 : ℤ) : ℝ) := by
  unfold greenI
  split_ifs with hc
  · rfl
  · simp only [Finset.mem_Icc] at hc
    have : min x z - a + 1 = 0 ∨ b - max x z + 1 = 0 := by omega
    rcases this with h0 | h0 <;> rw [h0] <;> simp

lemma greenI_nonneg (a b x z : ℤ) : 0 ≤ greenI a b x z := by
  unfold greenI
  split_ifs with hc
  · simp only [Finset.mem_Icc] at hc
    have h1 : (0 : ℝ) ≤ ((min x z - a + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ min x z - a + 1)
    have h2 : (0 : ℝ) ≤ ((b - max x z + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b - max x z + 1)
    have h3 : (0 : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b - a + 2)
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two h1) h2) h3
  · exact le_rfl

lemma greenI_outside_left {a b x : ℤ} (hx : x < a ∨ b < x) (z : ℤ) : greenI a b x z = 0 := by
  unfold greenI
  rw [ite_eq_right]
  simp only [Finset.mem_Icc]
  omega

lemma greenI_outside_right {a b z : ℤ} (hz : z < a ∨ b < z) (x : ℤ) : greenI a b x z = 0 := by
  unfold greenI
  rw [ite_eq_right]
  simp only [Finset.mem_Icc]
  omega

lemma lapI_greenI {a b x z : ℤ} (hx : a ≤ x) (hx' : x ≤ b) (hz : a ≤ z) (hz' : z ≤ b) :
    lapI (fun t => greenI a b t z) x = if x = z then 1 else 0 := by
  have hN : (b : ℝ) - a + 2 ≠ 0 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast le_trans hx hx'
    exact ne_of_gt (by linarith)
  unfold lapI
  dsimp only
  rw [greenI_eq (x := x) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx, hx'⟩),
    greenI_eq (x := x - 1) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hz, hz'⟩),
    greenI_eq (x := x + 1) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hz, hz'⟩)]
  rcases lt_trichotomy x z with h | h | h
  · rw [ite_eq_right h.ne, min_eq_left h.le, max_eq_right h.le,
      min_eq_left (by omega : x - 1 ≤ z), max_eq_right (by omega : x - 1 ≤ z),
      min_eq_left (by omega : x + 1 ≤ z), max_eq_right (by omega : x + 1 ≤ z)]
    push_cast
    field_simp
    ring
  · obtain rfl : z = x := h.symm
    rw [ite_eq_left rfl, min_self, max_self,
      min_eq_left (by omega : z - 1 ≤ z), max_eq_right (by omega : z - 1 ≤ z),
      min_eq_right (by omega : z ≤ z + 1), max_eq_left (by omega : z ≤ z + 1)]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h.ne', min_eq_right h.le, max_eq_left h.le,
      min_eq_right (by omega : z ≤ x - 1), max_eq_left (by omega : z ≤ x - 1),
      min_eq_right (by omega : z ≤ x + 1), max_eq_left (by omega : z ≤ x + 1)]
    push_cast
    field_simp
    ring

lemma lapI_sum (s : Finset ℤ) (F : ℤ → ℤ → ℝ) (g : ℤ → ℝ) (t : ℤ) :
    lapI (fun r => ∑ z ∈ s, F r z * g z) t = ∑ z ∈ s, lapI (fun r => F r z) t * g z := by
  unfold lapI
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The Laplacian of a potential is its charge. -/
lemma lapI_potential {a b t : ℤ} (ht : a ≤ t) (ht' : t ≤ b) (g : ℤ → ℝ) :
    lapI (fun r => ∑ z ∈ Finset.Icc a b, greenI a b r z * g z) t = g t := by
  rw [lapI_sum (Finset.Icc a b) (fun r z => greenI a b r z) g t, Finset.sum_eq_single t]
  · rw [lapI_greenI ht ht' ht ht', ite_eq_left rfl, one_mul]
  · intro z hz hzt
    rw [Finset.mem_Icc] at hz
    rw [lapI_greenI ht ht' hz.1 hz.2, ite_eq_right hzt.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨ht, ht'⟩) h

lemma harm_zero {a b : ℤ} (hab : a ≤ b + 1) (v : ℤ → ℝ) (h0 : v (a - 1) = 0) (h1 : v (b + 1) = 0)
    (h : ∀ x, a ≤ x → x ≤ b → lapI v x = 0) : ∀ x, a - 1 ≤ x → x ≤ b + 1 → v x = 0 := by
  have key : ∀ n : ℕ, (n : ℤ) ≤ b - a + 2 → v (a - 1 + n) = n * v a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      match n, ih, hn with
      | 0, _, _ => simp [h0]
      | 1, _, _ => simp
      | m + 2, ih, hn =>
        have e1 := ih m (by omega) (by omega)
        have e2 := ih (m + 1) (by omega) (by omega)
        have e3 := h (a + m) (by omega) (by omega)
        unfold lapI at e3
        have e4 : a + (m : ℤ) - 1 = a - 1 + (m : ℤ) := by ring
        have e5 : a + (m : ℤ) = a - 1 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have e6 : a + (m : ℤ) + 1 = a - 1 + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [e6, e4, e5, e1, e2] at e3
        push_cast at e3 ⊢
        linarith
  have ha : v a = 0 := by
    have := key (b - a + 2).toNat (by omega)
    rw [show a - 1 + ((b - a + 2).toNat : ℤ) = b + 1 by omega, h1] at this
    have hpos : (0 : ℝ) < ((b - a + 2).toNat : ℝ) := by
      exact_mod_cast (by omega : 0 < (b - a + 2).toNat)
    exact (mul_eq_zero.1 this.symm).resolve_left hpos.ne'
  intro x hx hx'
  have := key (x - a + 1).toNat (by omega)
  rwa [show a - 1 + ((x - a + 1).toNat : ℤ) = x by omega, ha, mul_zero] at this

/-- Every function is its linear part plus the potential of its Laplacian. -/
lemma green_repr {a b : ℤ} (hab : a ≤ b + 1) (u : ℤ → ℝ) {x : ℤ} (hx : a - 1 ≤ x)
    (hx' : x ≤ b + 1) :
    u x = hinterp a b u x + ∑ z ∈ Finset.Icc a b, greenI a b x z * lapI u z := by
  obtain ⟨v, hv⟩ : ∃ v : ℤ → ℝ, v = fun t => u t - hinterp a b u t
      - ∑ z ∈ Finset.Icc a b, greenI a b t z * lapI u z := ⟨_, rfl⟩
  have h0 : v x = 0 := by
    refine harm_zero hab v ?_ ?_ ?_ x hx hx'
    · have hs : ∑ z ∈ Finset.Icc a b, greenI a b (a - 1) z * lapI u z = 0 :=
        Finset.sum_eq_zero fun z _ => by rw [greenI_outside_left (by omega), zero_mul]
      have e : (a - 1 - a + 1 : ℤ) = 0 := by ring
      simp only [hv, hs, hinterp, e]
      simp
    · have hs : ∑ z ∈ Finset.Icc a b, greenI a b (b + 1) z * lapI u z = 0 :=
        Finset.sum_eq_zero fun z _ => by rw [greenI_outside_left (by omega), zero_mul]
      have e : (b + 1 - a + 1 : ℤ) = b - a + 2 := by ring
      have hN : ((b - a + 2 : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : (b - a + 2 : ℤ) ≠ 0)
      simp only [hv, hs, hinterp, e]
      rw [mul_div_assoc, div_self hN]
      ring
    · intro t ht ht'
      have e1 : lapI (hinterp a b u) t = 0 := by
        unfold lapI hinterp
        push_cast
        ring
      have split : lapI v t = lapI u t - lapI (hinterp a b u) t
          - lapI (fun r => ∑ z ∈ Finset.Icc a b, greenI a b r z * lapI u z) t := by
        rw [hv]
        unfold lapI
        ring
      rw [split, e1, lapI_potential ht ht' (lapI u)]
      ring
  rw [hv] at h0
  dsimp only at h0
  linarith

lemma sum_greenI {a b x : ℤ} (hab : a ≤ b + 1) (hx : a - 1 ≤ x) (hx' : x ≤ b + 1) :
    ∑ z ∈ Finset.Icc a b, greenI a b x z = ((x - a + 1 : ℤ) : ℝ) * ((b + 1 - x : ℤ) : ℝ) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ → ℝ, u = fun t => ((t - a + 1 : ℤ) : ℝ) * ((b + 1 - t : ℤ) : ℝ) :=
    ⟨_, rfl⟩
  have h := green_repr hab u hx hx'
  have h1 : ∀ z, lapI u z = 1 := fun z => by
    simp only [lapI, hu]
    push_cast
    ring
  have h2 : hinterp a b u x = 0 := by
    have ha : u (a - 1) = 0 := by simp only [hu]; push_cast; ring
    have hb : u (b + 1) = 0 := by simp only [hu]; push_cast; ring
    simp [hinterp, ha, hb]
  simp only [h1, h2, mul_one, zero_add] at h
  rw [← h, hu]

lemma abs_greenI_step {a b x : ℤ} (hab : a ≤ b) (z : ℤ) :
    |greenI a b x (z + 1) - greenI a b x z| ≤ 2 := by
  by_cases hx : x < a ∨ b < x
  · rw [greenI_outside_left hx, greenI_outside_left hx]
    simp
  have hN : (0 : ℝ) < ((b - a + 2 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < b - a + 2)
  by_cases hz : a - 1 ≤ z ∧ z ≤ b
  swap
  · rw [greenI_outside_right (z := z + 1) (by omega), greenI_outside_right (z := z) (by omega)]
    simp
  rw [greenI_eq (z := z + 1) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega⟩),
    greenI_eq (z := z) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩),
    div_sub_div_same, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  rcases lt_or_ge z x with h | h
  · rw [min_eq_right (by omega : z + 1 ≤ x), max_eq_left (by omega : z + 1 ≤ x),
      min_eq_right h.le, max_eq_left h.le]
    have h1 : (0 : ℝ) ≤ (b : ℝ) - x + 1 := by
      have : (x : ℝ) ≤ b := by exact_mod_cast (by omega : x ≤ b)
      linarith
    have h2 : (a : ℝ) ≤ x := by exact_mod_cast (by omega : a ≤ x)
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · rw [min_eq_left (by omega : x ≤ z + 1), max_eq_right (by omega : x ≤ z + 1),
      min_eq_left h, max_eq_right h]
    have h1 : (0 : ℝ) ≤ (x : ℝ) - a + 1 := by
      have : (a : ℝ) ≤ x := by exact_mod_cast (by omega : a ≤ x)
      linarith
    have h2 : (x : ℝ) ≤ b := by exact_mod_cast (by omega : x ≤ b)
    rw [abs_le]
    push_cast
    constructor <;> nlinarith

/-- Summation by parts for the divergence. -/
lemma sum_green_shift (a b : ℤ) (G e : ℤ → ℝ) (hG : ∀ t, t < a ∨ b < t → G t = 0) :
    ∑ z ∈ Finset.Icc a b, G z * (e (z - 1) - e (z + 1))
      = ∑ y ∈ Finset.Icc (a - 1) (b + 1), e y * (G (y + 1) - G (y - 1)) := by
  have key : ∀ c : ℤ, -1 ≤ c → c ≤ 1 →
      ∑ y ∈ Finset.Icc (a - 1) (b + 1), e y * G (y + c)
        = ∑ z ∈ Finset.Icc a b, G z * e (z - c) := by
    intro c hc hc'
    have h1 : ∑ y ∈ Finset.Icc (a - 1) (b + 1), e y * G (y + c)
        = ∑ z ∈ Finset.Icc (a - 1 + c) (b + 1 + c), G z * e (z - c) := by
      rw [← Finset.map_add_right_Icc, Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [mul_comm]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun z _ hz => ?_
    rw [Finset.mem_Icc] at hz
    rw [hG z (by omega), zero_mul]
  have h1 := key 1 (by norm_num) le_rfl
  have h2 := key (-1) le_rfl (by norm_num)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h2
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]

lemma abs_hinterp_le {a b x : ℤ} (hab : a ≤ b + 1) (hx : a - 1 ≤ x) (hx' : x ≤ b + 1) (v : ℤ → ℝ)
    {C : ℝ} (h1 : |v (a - 1)| ≤ C) (h2 : |v (b + 1)| ≤ C) : |hinterp a b v x| ≤ C := by
  have hN : (0 : ℝ) < ((b - a + 2 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < b - a + 2)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((x - a + 1 : ℤ) : ℝ) / ((b - a + 2 : ℤ) : ℝ) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ x - a + 1)) hN.le
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one hN]
    exact_mod_cast (by omega : x - a + 1 ≤ b - a + 2)
  have e : hinterp a b v x = (1 - t) * v (a - 1) + t * v (b + 1) := by
    rw [hinterp, ht]
    ring
  obtain ⟨l1, r1⟩ := abs_le.1 h1
  obtain ⟨l2, r2⟩ := abs_le.1 h2
  have A1 := mul_le_mul_of_nonneg_left r1 (sub_nonneg.2 t1)
  have A2 := mul_le_mul_of_nonneg_left r2 t0
  have A3 := mul_le_mul_of_nonneg_left l1 (sub_nonneg.2 t1)
  have A4 := mul_le_mul_of_nonneg_left l2 t0
  rw [e, abs_le]
  constructor <;> linarith

/-! ### The estimate on one subinterval (l.342) -/

lemma odo_sub_hinterp {p : ℝ≥0} {A M R : ℕ} {K ε : ℝ} {ω : SStacks 1} {w : Win}
    (hbal : ∀ k, w.lo ≤ k → k ≤ w.hi → w.occ ω k ≤ 1 ∧
      (w.odo ω k : ℝ) - ((w.odo ω (k - 1) : ℝ) + (w.odo ω (k + 1) : ℝ)) / 2
        = ((w.data ω).1 (pt k) : ℝ) - (w.occ ω k : ℝ)
          + (dirErr ω (k - 1) (w.odo ω (k - 1)) - dirErr ω (k + 1) (w.odo ω (k + 1))))
    (hu : ∀ k, w.odo ω k ≤ M * R ^ 2)
    (hsq : SquaresOK K A M R ω) (hpot : PotOK p ε A R ω)
    {a b : ℤ} {n0 : ℝ} (ha : w.lo ≤ a) (hab : a ≤ b) (hb : b ≤ w.hi)
    (hL : a = w.lo → w.inL = 0) (hR : b = w.hi → w.inR = 0)
    (hc : -((A : ℤ) * R) ≤ a - 1) (hd : b + 1 ≤ (A : ℤ) * R)
    (hn : ((b - a + 2 : ℤ) : ℝ) ≤ n0) {x : ℤ} (hx : a - 1 ≤ x) (hx' : x ≤ b + 1) :
    |(w.odo ω x : ℝ) - hinterp a b (fun t => (w.odo ω t : ℝ)) x|
      ≤ 2 * (ε * (R : ℝ) ^ 2) + ((p : ℝ) + 3) * n0 ^ 2 / 4
        + 4 * Real.sqrt ((n0 + 1) * (K * (R : ℝ) ^ 3)) := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℤ → ℝ, u = fun t => (w.odo ω t : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, g = fun z => (ω.1 (pt z) : ℝ) - (p : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℝ, e = fun y => dirErr ω y (w.odo ω y) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ → ℝ, c = fun z => lapI u z - g z - (e (z - 1) - e (z + 1)) :=
    ⟨_, rfl⟩
  have hrep := green_repr (by omega : a ≤ b + 1) u hx hx'
  have hgoal : (w.odo ω x : ℝ) - hinterp a b (fun t => (w.odo ω t : ℝ)) x
      = ∑ z ∈ Finset.Icc a b, greenI a b x z * lapI u z := by
    rw [← hu_def, show (w.odo ω x : ℝ) = u x by rw [hu_def]]
    linarith
  have hsplit : ∑ z ∈ Finset.Icc a b, greenI a b x z * lapI u z
      = (∑ z ∈ Finset.Icc a b, greenI a b x z * g z)
        + (∑ z ∈ Finset.Icc a b, greenI a b x z * c z)
        + ∑ z ∈ Finset.Icc a b, greenI a b x z * (e (z - 1) - e (z + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hcdef]
    ring
  have hc3 : ∀ z ∈ Finset.Icc a b, |c z| ≤ (p : ℝ) + 3 := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    obtain ⟨hocc, hbz⟩ := hbal z (by omega) (by omega)
    have h1 : (if pt z = pt w.lo then w.inL else 0) = 0 := by
      split_ifs with h
      · have := pt_injective h
        exact hL (by omega)
      · rfl
    have h2 : (if pt z = pt w.hi then w.inR else 0) = 0 := by
      split_ifs with h
      · have := pt_injective h
        exact hR (by omega)
      · rfl
    have hdata : (w.data ω).1 (pt z)
        = ω.1 (pt z) + (if pt z ∈ lineIcc w.qlo (w.qlo + w.qlen - 1) then 2 else 0) := by
      simp only [Win.data, addTwo, h1, h2, add_zero]
    have hcz : c z = (p : ℝ)
        + ((if pt z ∈ lineIcc w.qlo (w.qlo + w.qlen - 1) then 2 else 0 : ℕ) : ℝ)
        - (w.occ ω z : ℝ) := by
      have hl : lapI u z = ((w.data ω).1 (pt z) : ℝ) - (w.occ ω z : ℝ)
          + (e (z - 1) - e (z + 1)) := by
        rw [hu_def, he]
        exact hbz
      rw [hcdef]
      dsimp only
      rw [hl, hdata, hg, Nat.cast_add]
      ring
    have ho : (w.occ ω z : ℝ) ≤ 1 := by exact_mod_cast hocc
    have ho' : (0 : ℝ) ≤ (w.occ ω z : ℝ) := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ p := p.coe_nonneg
    rw [hcz, abs_le]
    split_ifs <;> push_cast <;> constructor <;> linarith
  have hA : |∑ z ∈ Finset.Icc a b, greenI a b x z * g z| ≤ 2 * (ε * (R : ℝ) ^ 2) := by
    obtain ⟨V, hV⟩ : ∃ V : ℤ → ℝ, V = fun t => ∑ z ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R),
        greenI (-((A : ℤ) * R)) ((A : ℤ) * R) t z * g z := ⟨_, rfl⟩
    have hVb : ∀ t, |V t| ≤ ε * (R : ℝ) ^ 2 := fun t => by
      rw [hV, hg]
      exact hpot t
    have hlapV : ∀ z ∈ Finset.Icc a b, lapI V z = g z := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      rw [hV]
      exact lapI_potential (by omega) (by omega) g
    have hrepV := green_repr (by omega : a ≤ b + 1) V hx hx'
    have e1 : ∑ z ∈ Finset.Icc a b, greenI a b x z * g z = V x - hinterp a b V x := by
      rw [Finset.sum_congr rfl fun z hz =>
        show greenI a b x z * g z = greenI a b x z * lapI V z by rw [hlapV z hz]]
      linarith
    rw [e1]
    have h3 := abs_hinterp_le (by omega : a ≤ b + 1) hx hx' V (hVb _) (hVb _)
    have h4 := hVb x
    exact (abs_sub _ _).trans (by linarith)
  have hB : |∑ z ∈ Finset.Icc a b, greenI a b x z * c z| ≤ ((p : ℝ) + 3) * n0 ^ 2 / 4 := by
    have hp : (0 : ℝ) ≤ (p : ℝ) + 3 := by
      have := p.coe_nonneg
      linarith
    have h1 : |∑ z ∈ Finset.Icc a b, greenI a b x z * c z|
        ≤ (∑ z ∈ Finset.Icc a b, greenI a b x z) * ((p : ℝ) + 3) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [abs_mul, abs_of_nonneg (greenI_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (hc3 z hz) (greenI_nonneg _ _ _ _)
    rw [sum_greenI (by omega : a ≤ b + 1) hx hx'] at h1
    have h2 : ((x - a + 1 : ℤ) : ℝ) * ((b + 1 - x : ℤ) : ℝ) ≤ n0 ^ 2 / 4 := by
      have s0 : (0 : ℝ) ≤ ((x - a + 1 : ℤ) : ℝ) + ((b + 1 - x : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ (x - a + 1) + (b + 1 - x))
      have s1 : ((x - a + 1 : ℤ) : ℝ) + ((b + 1 - x : ℤ) : ℝ) ≤ n0 := by
        refine le_trans (le_of_eq ?_) hn
        push_cast
        ring
      have s2 := pow_le_pow_left₀ s0 s1 2
      nlinarith [sq_nonneg (((x - a + 1 : ℤ) : ℝ) - ((b + 1 - x : ℤ) : ℝ))]
    refine h1.trans ((mul_le_mul_of_nonneg_right h2 hp).trans (le_of_eq ?_))
    ring
  have hC : |∑ z ∈ Finset.Icc a b, greenI a b x z * (e (z - 1) - e (z + 1))|
      ≤ 4 * Real.sqrt ((n0 + 1) * (K * (R : ℝ) ^ 3)) := by
    rw [sum_green_shift a b (fun z => greenI a b x z) e
      (fun t ht => greenI_outside_right ht x)]
    have hstep : ∀ y, |greenI a b x (y + 1) - greenI a b x (y - 1)| ≤ 4 := by
      intro y
      have h1 := abs_greenI_step (x := x) hab y
      have h2 := abs_greenI_step (x := x) hab (y - 1)
      rw [sub_add_cancel] at h2
      have h3 := abs_sub_le (greenI a b x (y + 1)) (greenI a b x y) (greenI a b x (y - 1))
      linarith
    have h1 : |∑ y ∈ Finset.Icc (a - 1) (b + 1),
          e y * (greenI a b x (y + 1) - greenI a b x (y - 1))|
        ≤ ∑ y ∈ Finset.Icc (a - 1) (b + 1), |e y| * 4 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hstep y) (abs_nonneg _)
    refine h1.trans ?_
    have hmax : ∀ y, |e y| ≤ maxErr ω y (M * R ^ 2) := fun y => by
      rw [he]
      exact Finset.le_sup' (fun l => |dirErr ω y l|)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hu y)))
    have hsum : ∑ y ∈ Finset.Icc (a - 1) (b + 1), (|e y| * 4) ^ 2
        ≤ 16 * (K * (R : ℝ) ^ 3) := by
      have h2 : ∑ y ∈ Finset.Icc (a - 1) (b + 1), (|e y| * 4) ^ 2
          ≤ ∑ y ∈ Finset.Icc (a - 1) (b + 1), 16 * maxErr ω y (M * R ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have := pow_le_pow_left₀ (abs_nonneg _) (hmax y) 2
        nlinarith
      refine h2.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsq) (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hc hd)
        fun y _ _ => sq_nonneg _
    have hcard : ((Finset.Icc (a - 1) (b + 1)).card : ℝ) ≤ n0 + 1 := by
      have h2 : (((Finset.Icc (a - 1) (b + 1)).card : ℕ) : ℤ) = (b - a + 2) + 1 := by
        rw [Int.card_Icc]
        omega
      have h3 : ((Finset.Icc (a - 1) (b + 1)).card : ℝ) = ((b - a + 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast h2
      linarith
    have hn1 : (0 : ℝ) ≤ n0 + 1 := le_trans (Nat.cast_nonneg _) hcard
    have hS : (∑ y ∈ Finset.Icc (a - 1) (b + 1), |e y| * 4) ^ 2
        ≤ 16 * ((n0 + 1) * (K * (R : ℝ) ^ 3)) := by
      refine (sq_sum_le_card_mul_sum_sq).trans ?_
      refine (mul_le_mul hcard hsum (Finset.sum_nonneg fun y _ => sq_nonneg _) hn1).trans
        (le_of_eq ?_)
      ring
    refine (Real.le_sqrt_of_sq_le hS).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hgoal, hsplit]
  exact (abs_add_three _ _ _).trans (by linarith)

/-! ### The modulus of continuity -/

set_option maxHeartbeats 1000000 in
theorem Modulus_holds : Modulus := by
  intro hBal hF hO p A M hA hM K s hsq hpot κ hκ η hη
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = max K 0 + 1 := ⟨_, rfl⟩
  have K'pos : 0 < K' := by
    rw [hK']
    linarith [le_max_right K 0]
  have KK' : K ≤ K' := by
    rw [hK']
    linarith [le_max_left K 0]
  have hp3 : (0 : ℝ) < (p : ℝ) + 3 := by
    have := p.coe_nonneg
    linarith
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℝ, a0 = min (min (min (κ / 4) 1) (η / (3 * ((p : ℝ) + 3))))
      (η ^ 2 / (4608 * K')) := ⟨_, rfl⟩
  have a0pos : 0 < a0 := by
    rw [ha0]
    refine lt_min (lt_min (lt_min (by positivity) one_pos) (by positivity)) (by positivity)
  have a0κ : a0 ≤ κ / 4 := by
    rw [ha0]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have a01 : a0 ≤ 1 := by
    rw [ha0]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have a0p : a0 ≤ η / (3 * ((p : ℝ) + 3)) := by
    rw [ha0]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have a0K : a0 ≤ η ^ 2 / (4608 * K') := by
    rw [ha0]
    exact min_le_right _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η * a0 / (4 * M)) (a0 / 4) := ⟨_, rfl⟩
  have δpos : 0 < δ := by
    rw [hδ]
    exact lt_min (by positivity) (by positivity)
  refine ⟨δ, δpos, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 24 by positivity)
  have hRlarge : ∀ᶠ j in atTop, max (2 / a0) (8 / κ) ≤ (s.R j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp s.R_top).eventually_ge_atTop _
  filter_upwards [hsq, hpot n, hRlarge] with j hsqj hpotj hRj
  suffices H : ∀ y z : ℤ, y ≤ z → -(((A : ℝ) - κ) * s.R j) ≤ y → (z : ℝ) ≤ ((A : ℝ) - κ) * s.R j →
      (z : ℝ) - y ≤ δ * s.R j → |(s.u j y : ℝ) - s.u j z| ≤ η * (s.R j : ℝ) ^ 2 by
    intro y z hy hz hyz
    rw [abs_le] at hy hz
    rcases le_total y z with h | h
    · exact H y z h hy.1 hz.2 (by rw [abs_sub_comm] at hyz; exact (le_abs_self _).trans hyz)
    · rw [abs_sub_comm]
      exact H z y h hz.1 hy.2 ((le_abs_self _).trans hyz)
  intro y z hyz hy hz hdist
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = s.R j := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Win, w = s.w j := ⟨_, rfl⟩
  obtain ⟨ω, hωdef⟩ : ∃ ω : SStacks 1, ω = s.ω j := ⟨_, rfl⟩
  have hsu : ∀ k, s.u j k = w.odo ω k := fun k => by rw [hwdef, hωdef]; rfl
  rw [← hRdef] at hRj hy hz hdist
  rw [← hRdef, ← hωdef] at hsqj hpotj
  rw [hsu, hsu, ← hRdef]
  have hbdd : w.Bounded ω (M * R ^ 2) := by
    rw [hwdef, hωdef, hRdef]
    exact s.bdd j
  have hok : w.Ok (radius A R) (M * R ^ 2) := by
    rw [hwdef, hRdef]
    exact s.ok j
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hRdef]
    exact_mod_cast s.R_pos j
  have hR2 : 2 ≤ a0 * R := by
    have := (div_le_iff₀ a0pos).1 ((le_max_left _ _).trans hRj)
    linarith
  have hR8 : 8 ≤ κ * R := by
    have := (div_le_iff₀ hκ).1 ((le_max_right _ _).trans hRj)
    linarith
  have hfin : ∀ v, sOdoV 1 w.sites (w.data ω) v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hbdd v)
  have hbal := hBal hF hO w ω hfin
  have hu : ∀ k, w.odo ω k ≤ M * R ^ 2 := fun k => ENat.toNat_le_of_le_natCast (hbdd (pt k))
  have hzero : ∀ k, k < w.lo ∨ w.hi < k → w.odo ω k = 0 := by
    intro k hk
    have hout : pt k ∉ w.sites := by
      simp only [Win.sites, lineIcc, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      intro t ht htk
      have := pt_injective htk
      omega
    unfold Win.odo
    rw [hF.outside _ _ _ hout]
    rfl
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊a0 * R⌋₊ := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by
    rw [hNdef]
    exact Nat.le_floor (by exact_mod_cast hR2)
  have hNle : (N : ℝ) ≤ a0 * R := by
    rw [hNdef]
    exact Nat.floor_le (by positivity)
  have hNge : a0 * R / 2 ≤ N := by
    have := Nat.lt_floor_add_one (a0 * R)
    rw [← hNdef] at this
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * (1 / ((n : ℝ) + 1) * (R : ℝ) ^ 2)
      + ((p : ℝ) + 3) * (N : ℝ) ^ 2 / 4 + 4 * Real.sqrt (((N : ℝ) + 1) * (K' * (R : ℝ) ^ 3)) :=
    ⟨_, rfl⟩
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR1
  have h2E : 2 * E ≤ η * (R : ℝ) ^ 2 / 2 := by
    have T1 : 1 / ((n : ℝ) + 1) * (R : ℝ) ^ 2 ≤ η / 24 * (R : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)
    have T2 : ((p : ℝ) + 3) * (N : ℝ) ^ 2 ≤ η / 3 * (R : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ^ 2 ≤ a0 * (R : ℝ) ^ 2 := by
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNle 2
        have h3 : a0 * a0 ≤ a0 * 1 := mul_le_mul_of_nonneg_left a01 a0pos.le
        nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (R : ℝ))]
      have h4 : a0 * (3 * ((p : ℝ) + 3)) ≤ η := (le_div_iff₀ (by positivity)).1 a0p
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (R : ℝ))
      have h6 := mul_le_mul_of_nonneg_left h1 hp3.le
      linarith
    have T3 : Real.sqrt (((N : ℝ) + 1) * (K' * (R : ℝ) ^ 3)) ≤ η * (R : ℝ) ^ 2 / 48 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : (N : ℝ) + 1 ≤ 2 * (a0 * R) := by linarith
      have h2 : a0 * (4608 * K') ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 a0K
      have h3 := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ K' * (R : ℝ) ^ 3 by positivity)
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (R : ℝ) ^ 4 by positivity)
      nlinarith
    rw [hE]
    linarith
  have hsqj' : SquaresOK K' A M R ω :=
    le_trans hsqj (mul_le_mul_of_nonneg_right KK' (by positivity))
  obtain ⟨hlo, hlo0, hhi0, hhi, _, _, hinL, hinR, _⟩ := hok
  unfold radius at hlo hhi hinL hinR
  have hEpos : 0 ≤ E := by
    rw [hE]
    positivity
  by_cases hz1 : z < w.lo
  · rw [hzero y (Or.inl (lt_of_le_of_lt hyz hz1)), hzero z (Or.inl hz1)]
    simp only [sub_self, abs_zero]
    positivity
  by_cases hy1 : w.hi < y
  · rw [hzero y (Or.inr hy1), hzero z (Or.inr (lt_of_lt_of_le hy1 hyz))]
    simp only [sub_self, abs_zero]
    positivity
  obtain ⟨y', hy'⟩ : ∃ y' : ℤ, y' = max y (w.lo - 1) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : ℤ, z' = min z (w.hi + 1) := ⟨_, rfl⟩
  have huy : w.odo ω y = w.odo ω y' := by
    by_cases h : y < w.lo
    · rw [hzero y (Or.inl h), hzero y' (Or.inl (by omega))]
    · rw [show y' = y by omega]
  have huz : w.odo ω z = w.odo ω z' := by
    by_cases h : w.hi < z
    · rw [hzero z (Or.inr h), hzero z' (Or.inr (by omega))]
    · rw [show z' = z by omega]
  rw [huy, huz]
  have hdR : (z : ℝ) - y ≤ a0 * R / 4 := by
    have h1 : δ * R ≤ a0 / 4 * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR0.le
      rw [hδ]
      exact min_le_right _ _
    linarith
  have hdN : z - y ≤ (N : ℤ) - 1 := by
    have h1 : (z : ℝ) - y ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    exact_mod_cast h1
  have hNκ : (N : ℝ) + 1 ≤ κ * R - 1 := by
    have h1 := mul_le_mul_of_nonneg_right a0κ hR0.le
    linarith
  have hlow : w.lo = -((A : ℤ) * R - 1) → w.lo + N + 1 ≤ y := by
    intro h
    have h1 : (w.lo : ℝ) = -((A : ℝ) * R - 1) := by exact_mod_cast h
    have h2 : (w.lo : ℝ) + N + 1 ≤ y := by linarith
    exact_mod_cast h2
  have hhigh : w.hi = (A : ℤ) * R - 1 → z + N + 1 ≤ w.hi := by
    intro h
    have h1 : (w.hi : ℝ) = (A : ℝ) * R - 1 := by exact_mod_cast h
    have h2 : (z : ℝ) + N + 1 ≤ w.hi := by linarith
    exact_mod_cast h2
  have hN2' : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have core := fun (a b : ℤ) (ha : w.lo ≤ a) (hab : a ≤ b) (hb : b ≤ w.hi)
      (hL : a = w.lo → w.inL = 0) (hR' : b = w.hi → w.inR = 0)
      (hn0 : ((b - a + 2 : ℤ) : ℝ) ≤ (N : ℝ)) (x : ℤ) (hx : a - 1 ≤ x) (hx' : x ≤ b + 1) =>
    show |(w.odo ω x : ℝ) - hinterp a b (fun t => (w.odo ω t : ℝ)) x| ≤ E by
      rw [hE]
      exact odo_sub_hinterp hbal hu hsqj' hpotj ha hab hb hL hR' (by omega) (by omega) hn0 hx hx'
  by_cases hlong : w.lo + N - 2 ≤ w.hi
  · obtain ⟨α, hα⟩ : ∃ α : ℤ, α = max w.lo (min y' (w.hi - N + 2)) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = α + N - 2 := ⟨_, rfl⟩
    have f1 : w.lo ≤ α := by omega
    have f2 : α ≤ β := by omega
    have f3 : β ≤ w.hi := by omega
    have f4 : α - 1 ≤ y' := by omega
    have f5 : y' ≤ z' := by omega
    have f6 : z' ≤ β + 1 := by omega
    have hL : α = w.lo → w.inL = 0 := by
      intro h
      refine hinL ?_
      rcases lt_or_eq_of_le hlo with h' | h'
      · exact h'
      · have := hlow h'.symm
        omega
    have hR' : β = w.hi → w.inR = 0 := by
      intro h
      refine hinR ?_
      rcases lt_or_eq_of_le hhi with h' | h'
      · exact h'
      · have := hhigh h'
        omega
    have hn0 : ((β - α + 2 : ℤ) : ℝ) = (N : ℝ) := by
      rw [show β - α + 2 = (N : ℤ) by omega]
      rfl
    have Y := core α β f1 f2 f3 hL hR' hn0.le y' f4 (by omega)
    have Z := core α β f1 f2 f3 hL hR' hn0.le z' (by omega) f6
    have hH : |hinterp α β (fun t => (w.odo ω t : ℝ)) y'
        - hinterp α β (fun t => (w.odo ω t : ℝ)) z'| ≤ η * (R : ℝ) ^ 2 / 2 := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have e1 : hinterp α β (fun t => (w.odo ω t : ℝ)) y'
            - hinterp α β (fun t => (w.odo ω t : ℝ)) z'
          = ((w.odo ω (β + 1) : ℝ) - w.odo ω (α - 1)) * ((y' : ℝ) - z') / N := by
        unfold hinterp
        rw [hn0]
        push_cast
        ring
      have e2 : |(w.odo ω (β + 1) : ℝ) - w.odo ω (α - 1)| ≤ (M : ℝ) * (R : ℝ) ^ 2 := by
        have h1 : (w.odo ω (β + 1) : ℝ) ≤ (M : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hu (β + 1)
        have h2 : (w.odo ω (α - 1) : ℝ) ≤ (M : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hu (α - 1)
        have h3 : (0 : ℝ) ≤ (w.odo ω (β + 1) : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (w.odo ω (α - 1) : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      have e3 : |(y' : ℝ) - z'| ≤ δ * R := by
        have h1 : (y' : ℝ) ≤ z' := by exact_mod_cast f5
        have h2 : (z' : ℝ) - y' ≤ (z : ℝ) - y := by
          exact_mod_cast (by omega : z' - y' ≤ z - y)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      rw [e1, abs_div, abs_mul, abs_of_pos hNpos, div_le_iff₀ hNpos]
      refine (mul_le_mul e2 e3 (abs_nonneg _) (by positivity)).trans ?_
      have h1 : δ * (4 * M) ≤ η * a0 := by
        refine (le_div_iff₀ (by positivity)).1 ?_
        rw [hδ]
        exact min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (R : ℝ) ^ 3 by positivity)
      have h3 := mul_le_mul_of_nonneg_left hNge (show (0 : ℝ) ≤ η * (R : ℝ) ^ 2 / 2 by positivity)
      linarith
    rw [abs_le] at Y Z hH ⊢
    obtain ⟨Y1, Y2⟩ := Y
    obtain ⟨Z1, Z2⟩ := Z
    obtain ⟨H1, H2⟩ := hH
    constructor <;> linarith
  · have hL : w.lo = w.lo → w.inL = 0 := by
      intro _
      refine hinL ?_
      rcases lt_or_eq_of_le hlo with h' | h'
      · exact h'
      · have := hlow h'.symm
        omega
    have hR' : w.hi = w.hi → w.inR = 0 := by
      intro _
      refine hinR ?_
      rcases lt_or_eq_of_le hhi with h' | h'
      · exact h'
      · have := hhigh h'
        omega
    have hn0 : ((w.hi - w.lo + 2 : ℤ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : w.hi - w.lo + 2 ≤ (N : ℤ))
    have Y := core w.lo w.hi le_rfl (by omega) le_rfl hL hR' hn0 y' (by omega) (by omega)
    have Z := core w.lo w.hi le_rfl (by omega) le_rfl hL hR' hn0 z' (by omega) (by omega)
    have h0 : ∀ x, hinterp w.lo w.hi (fun t => (w.odo ω t : ℝ)) x = 0 := by
      intro x
      simp [hinterp, hzero (w.lo - 1) (Or.inl (by omega)), hzero (w.hi + 1) (Or.inr (by omega))]
    rw [h0, sub_zero, abs_le] at Y Z
    obtain ⟨Y1, Y2⟩ := Y
    obtain ⟨Z1, Z2⟩ := Z
    have hRsq : (0 : ℝ) ≤ η * (R : ℝ) ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith

end ArwPaired
