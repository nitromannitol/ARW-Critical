module

public import DimRed.Later.Pieces

@[expose] public section

/-! The quintic cut-off: its range and two derivatives. -/

namespace DimRed.Later

open Filter Set
open scoped Topology

/-- A function of `clamp t` to `[0,1]` is differentiable if the derivative vanishes at both ends. -/
lemma hasDerivAt_comp_clamp (p d : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (d t) t)
    (h0 : d 0 = 0) (h1 : d 1 = 0) (t : ℝ) :
    HasDerivAt (fun x => p (max 0 (min 1 x))) (d (max 0 (min 1 t))) t := by
  have low : ∀ x : ℝ, x ≤ 0 → max 0 (min 1 x) = 0 := fun x hx =>
    max_eq_left (le_trans (min_le_right _ _) hx)
  have high : ∀ x : ℝ, 1 ≤ x → max 0 (min 1 x) = 1 := fun x hx => by
    rw [min_eq_left hx, max_eq_right zero_le_one]
  have mid : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → max 0 (min 1 x) = x := fun x hx hx' => by
    rw [min_eq_right hx', max_eq_right hx]
  rcases lt_trichotomy t 0 with h | h | h
  · rw [low t h.le, h0]
    refine (hasDerivAt_const t (p 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [low x (le_of_lt hx)]
  · subst h
    rw [low 0 le_rfl, h0]
    have hL : HasDerivWithinAt (fun x => p (max 0 (min 1 x))) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (p 0)).congr
        (fun x hx => by rw [low x hx]) (by rw [low 0 le_rfl])
    have hR : HasDerivWithinAt (fun x => p (max 0 (min 1 x))) 0 (Ici 0) 0 := by
      have := (hp 0).hasDerivWithinAt (s := Ici 0)
      rw [h0] at this
      refine this.congr_of_eventuallyEq ?_ (by rw [low 0 le_rfl])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with x hx hx'
      rw [mid x hx (le_of_lt hx')]
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  rcases lt_trichotomy t 1 with h' | h' | h'
  · rw [mid t h.le h'.le]
    refine (hp t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with x hx
    rw [mid x hx.1.le hx.2.le]
  · subst h'
    rw [high 1 le_rfl, h1]
    have hL : HasDerivWithinAt (fun x => p (max 0 (min 1 x))) 0 (Iic 1) 1 := by
      have := (hp 1).hasDerivWithinAt (s := Iic 1)
      rw [h1] at this
      refine this.congr_of_eventuallyEq ?_ (by rw [high 1 le_rfl])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with x hx hx'
      rw [mid x (le_of_lt hx') hx]
    have hR : HasDerivWithinAt (fun x => p (max 0 (min 1 x))) 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (p 1)).congr
        (fun x hx => by rw [high x hx]) (by rw [high 1 le_rfl])
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [high t h'.le, h1]
    refine (hasDerivAt_const t (p 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with x hx
    rw [high x (le_of_lt hx)]

theorem cutoffFacts_holds : CutoffFacts := by
  refine ⟨60, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have clamp : ∀ x : ℝ, 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have range : ∀ r, 0 ≤ chi L r ∧ chi L r ≤ 1 := by
    intro r
    obtain ⟨a, b⟩ := clamp ((r - L) / L)
    simp only [chi]
    set τ : ℝ := max 0 (min 1 ((r - L) / L))
    have e1 : 1 - (10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5)
        = (1 - τ) ^ 3 * (6 * τ ^ 2 + 3 * τ + 1) := by
      ring
    have e2 : 10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5 = τ ^ 3 * (6 * (τ - 5 / 4) ^ 2 + 5 / 8) := by
      ring
    have h1 : (0 : ℝ) ≤ 1 - τ := by linarith
    have p1 : 0 ≤ (1 - τ) ^ 3 * (6 * τ ^ 2 + 3 * τ + 1) :=
      mul_nonneg (pow_nonneg h1 3) (by positivity)
    have p2 : 0 ≤ τ ^ 3 * (6 * (τ - 5 / 4) ^ 2 + 5 / 8) :=
      mul_nonneg (pow_nonneg a 3) (by positivity)
    constructor <;> linarith
  refine ⟨range, ?_, ?_, ?_⟩
  · intro r hr
    have : (r - L) / (L : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le
    simp only [chi]
    rw [max_eq_left (le_trans (min_le_right _ _) this)]
    ring
  · intro r hr
    have : (1 : ℝ) ≤ (r - L) / (L : ℝ) := by rw [le_div_iff₀ hL0]; linarith
    simp only [chi]
    rw [min_eq_left this, max_eq_right zero_le_one]
    ring
  set p : ℝ → ℝ := fun t => 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) with hpdef
  set d : ℝ → ℝ := fun t => -(30 * t ^ 2 * (1 - t) ^ 2) with hddef
  set e : ℝ → ℝ := fun t => -(60 * t * (1 - t) * (1 - 2 * t)) with hedef
  have hp : ∀ t, HasDerivAt p (d t) t := by
    intro t
    have := ((((hasDerivAt_pow 3 t).const_mul 10).sub ((hasDerivAt_pow 4 t).const_mul 15)).add
      ((hasDerivAt_pow 5 t).const_mul 6)).const_sub 1
    refine this.congr_deriv ?_
    simp only [hddef]; push_cast; ring
  have hd : ∀ t, HasDerivAt d (e t) t := by
    intro t
    have := ((((hasDerivAt_pow 2 t).const_mul 30).mul
      (((hasDerivAt_id t).const_sub 1).pow 2))).neg
    refine this.congr_deriv ?_
    simp only [hedef, id_eq, Pi.pow_apply]; push_cast; ring
  have hin : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r - L) / L) (1 / L) r := fun r =>
    ((hasDerivAt_id r).sub_const (L : ℝ)).div_const (L : ℝ)
  refine ⟨fun r => d (max 0 (min 1 ((r - L) / L))) * (1 / L),
    fun r => e (max 0 (min 1 ((r - L) / L))) * (1 / L) * (1 / L), ?_, ?_, ?_⟩
  · intro r
    have := (hasDerivAt_comp_clamp p d hp (by simp [hddef]) (by simp [hddef])
      ((r - L) / L)).comp r (hin r)
    exact this
  · intro r
    have := (hasDerivAt_comp_clamp d e hd (by simp [hedef]) (by simp [hedef])
      ((r - L) / L)).comp r (hin r)
    exact this.mul_const (1 / (L : ℝ))
  · intro r
    obtain ⟨a, b⟩ := clamp ((r - L) / L)
    set τ : ℝ := max 0 (min 1 ((r - L) / L))
    have h1 : (0 : ℝ) ≤ 1 - τ := by linarith
    have h1' : 1 - τ ≤ 1 := by linarith
    have hd' : |d τ| ≤ 30 := by
      have : τ * (1 - τ) ≤ 1 := by nlinarith
      have h0 : 0 ≤ τ * (1 - τ) := mul_nonneg a h1
      have : (τ * (1 - τ)) ^ 2 ≤ 1 := pow_le_one₀ h0 this
      simp only [hddef, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have he' : |e τ| ≤ 60 := by
      have h2 : |1 - 2 * τ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h3 : τ * (1 - τ) ≤ 1 := by nlinarith
      have h0 : 0 ≤ τ * (1 - τ) := mul_nonneg a h1
      have : |e τ| = 60 * (τ * (1 - τ)) * |1 - 2 * τ| := by
        simp only [hedef, abs_neg, abs_mul]
        rw [abs_of_nonneg a, abs_of_nonneg h1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)]
        ring
      rw [this]
      nlinarith [abs_nonneg (1 - 2 * τ), mul_le_mul h3 h2 (abs_nonneg _) zero_le_one]
    constructor
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
      calc |d τ| * (1 / L) ≤ 60 * (1 / L) := by gcongr; linarith
        _ = 60 / L := by ring
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
      calc |e τ| * (1 / L) * (1 / L) ≤ 60 * (1 / L) * (1 / L) := by gcongr
        _ = 60 / (L : ℝ) ^ 2 := by ring

end DimRed.Later
