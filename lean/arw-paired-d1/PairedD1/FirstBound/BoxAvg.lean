/-
Facts on blocks, shifts and box averages for `P1_VarRight` and `P1_VarLeft` (lines 626-690):
the block of a site, locality of the responses and of the shifted environment, the size of the
shift, and the loss on averaging over a translated box.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal

namespace ArwHyper

/-! ### The block of a site -/

/-- The index of the block `(s i, s (i+1)]` that holds the site `y`, for `y` in `(0, s K]`. -/
def Lib_BoxAvg_blk (s : ℕ → ℕ) (K : ℕ) (hK : 0 < K) (y : ℤ) : Fin K :=
  ⟨min ((Finset.range K).filter fun i => (s (i + 1) : ℤ) < y).card (K - 1), by omega⟩

theorem Lib_BoxAvg_mono {s : ℕ → ℕ} {K : ℕ} (h : ∀ i < K, s i < s (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ K) : s i ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega)).le

theorem Lib_BoxAvg_before {s : ℕ → ℕ} {K : ℕ} (hK : 0 < K) (h : ∀ i < K, s i < s (i + 1))
    (h0 : s 0 = 0) (i : Fin K) (y : ℤ) (hy : 0 < y) (hys : y ≤ (s i : ℤ)) :
    Lib_BoxAvg_blk s K hK y < i := by
  have hi : (i : ℕ) ≠ 0 := by
    intro e
    rw [e, h0] at hys
    omega
  have sub : ((Finset.range K).filter fun k => (s (k + 1) : ℤ) < y)
      ⊆ Finset.range (i - 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_range]
    by_contra hc
    have := Lib_BoxAvg_mono h (i := i) (j := k + 1) (by omega) (by omega)
    omega
  have := Finset.card_le_card sub
  rw [Finset.card_range] at this
  change min _ (K - 1) < (i : ℕ)
  omega

theorem Lib_BoxAvg_after {s : ℕ → ℕ} {K : ℕ} (hK : 0 < K) (h : ∀ i < K, s i < s (i + 1))
    (i : Fin K) (y : ℤ) (hy : (s (i + 1) : ℤ) < y) (hyn : y ≤ (s K : ℤ)) :
    i < Lib_BoxAvg_blk s K hK y := by
  have hi : (i : ℕ) + 1 < K := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h1 | h1
    · exact h1
    · rw [show (i : ℕ) + 1 = K from h1] at hy
      omega
  have sub : Finset.range (i + 1)
      ⊆ (Finset.range K).filter fun k => (s (k + 1) : ℤ) < y := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    have := Lib_BoxAvg_mono h (i := k + 1) (j := i + 1) (by omega) (by omega)
    exact ⟨by omega, by omega⟩
  have := Finset.card_le_card sub
  rw [Finset.card_range] at this
  change (i : ℕ) < min _ (K - 1)
  omega

/-! ### Good environments -/

/-- A good environment has least solutions for every source. -/
theorem Lib_BoxAvg_sol {ω : LineEnv} (g : GoodEnv ω) : SolEnv ω := by
  intro u m t
  set h : ℤ → ℤ := fun x =>
    if hx : (x - u - 1).toNat < m then t ⟨(x - u - 1).toNat, hx⟩ else 0 with hh
  have e : srcAt h u m 0 0 = t := by
    funext i
    have e1 : (u + 1 + (i.1 : ℤ) - u - 1).toNat = i.1 := by omega
    have e2 : h (u + 1 + i.1) = t i := by
      simp only [hh]
      rw [dite_eq_left (by rw [e1]; exact i.2)]
      exact congrArg t (Fin.ext e1)
    simp [srcAt, e2]
  have := g.2.2 h u m 0 0
  rwa [e] at this

theorem Lib_BoxAvg_good (𝓜 : Set Model) (hpin : PinnedAE 𝓜) (hsol : SolAE 𝓜) (lam : Model) (hlam : lam ∈ 𝓜) :
    ∀ᵐ ω ∂lawLeft lam, GoodEnv ω := by
  filter_upwards [hpin lam hlam, (hsol lam hlam).1] with ω h1 h2
  exact ⟨h1.1, h1.2, fun h u m a c => h2 u m _⟩

/-! ### Locality -/

theorem Lib_BoxAvg_resp_local (h : ℤ → ℤ) (ω ω' : LineEnv) (u : ℤ) (m : ℕ)
    (hω : ∀ y, u < y → y ≤ u + m → ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y) (a c : ℤ) :
    respS h ω u m a c = respS h ω' u m a c := by
  have e : outS h ω u m a c = outS h ω' u m a c := by
    unfold outS
    split_ifs with hm
    · have hr : restr u m ω = restr u m ω' := by
        unfold restr
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · exact (hω _ (by omega) (by have := i.2; omega)).1
        · exact (hω _ (by omega) (by have := i.2; omega)).2
      have h1 : ω.1 (u + 1) = ω'.1 (u + 1) := (hω _ (by omega) (by omega)).1
      have h2 : ω.1 (u + m) = ω'.1 (u + m) := (hω _ (by omega) le_rfl).1
      unfold ysolS
      rw [hr, h1, h2]
    · rfl
  unfold respS
  rw [e]

theorem Lib_BoxAvg_dlt_local (h h' : ℤ → ℤ) (u d j : ℤ) (ω ω' : LineEnv) (l : ℕ)
    (hω : ∀ y, u < y → y ≤ u + l → ω.1 y = ω'.1 y) :
    ∀ k ≤ l, dlt h h' u d j ω k = dlt h h' u d j ω' k := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    simp only [dlt]
    rw [ih (by omega), hω (u + k + 1) (by omega) (by omega)]

theorem Lib_BoxAvg_shift_local (h h' : ℤ → ℤ) (u : ℤ) (l : ℕ) (d j : ℤ) (ω ω' : LineEnv)
    (hω : ∀ y, u < y → y ≤ u + l → ω.1 y = ω'.1 y) (y : ℤ) (h1 : ω.1 y = ω'.1 y)
    (h2 : ω.2 y = ω'.2 y) :
    (shiftEnv h h' u l d j ω).1 y = (shiftEnv h h' u l d j ω').1 y ∧
      (shiftEnv h h' u l d j ω).2 y = (shiftEnv h h' u l d j ω').2 y := by
  have e : shiftAt h h' u l d j ω y = shiftAt h h' u l d j ω' y := by
    unfold shiftAt
    split_ifs with hy
    · rw [h1, Lib_BoxAvg_dlt_local h h' u d j ω ω' l hω _ (by omega)]
    · rfl
  constructor
  · funext k
    change ω.1 y (shiftAt h h' u l d j ω y + k) = ω'.1 y (shiftAt h h' u l d j ω' y + k)
    rw [e, h1]
  · funext k
    change ω.2 y (shiftAt h h' u l d j ω y + k) = ω'.2 y (shiftAt h h' u l d j ω' y + k)
    rw [e, h2]

/-! ### The path of the shift -/

theorem Lib_BoxAvg_flux (h : ℤ → ℤ) (u j : ℤ) (i : ℕ) : fluxAt h h u j i = j := by
  simp [fluxAt]

theorem Lib_BoxAvg_traj (h : ℤ → ℤ) (u d j : ℤ) (i : ℕ) : traj h h u d j i = d + i * j := by
  simp [traj, Lib_BoxAvg_flux]

/-- The error of `ShiftTail` is at most `(m+1) E` under the length condition. -/
theorem Lib_BoxAvg_size (C t : ℝ) (hC : 0 < C) (ht : 1 ≤ t) (n l m : ℕ) (hl : l ≤ n) (E : ℤ)
    (hE : 1 ≤ E)
    (hlen : C * ((n + 1) * Real.sqrt (30 * t * E) + n * t) ≤ ((m : ℝ) + 1) * E) :
    C * (Real.sqrt (l * t * (10 * ((n : ℝ) + 1) * E)) + l * t) ≤ ((m : ℝ) + 1) * E := by
  have hE' : (0 : ℝ) ≤ E := by exact_mod_cast (show (0 : ℤ) ≤ E by omega)
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hl' : (l : ℝ) ≤ n := by exact_mod_cast hl
  have h1 : Real.sqrt (l * t * (10 * ((n : ℝ) + 1) * E))
      ≤ (n + 1) * Real.sqrt (30 * t * E) := by
    have e : ((n : ℝ) + 1) * Real.sqrt (30 * t * E)
        = Real.sqrt ((n + 1) ^ 2 * (30 * t * E)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have h2 : (l : ℝ) ≤ n + 1 := by linarith
    have h3 : (0 : ℝ) ≤ t * E * (n + 1) := by positivity
    have h4 : (l : ℝ) * (t * E * (n + 1)) ≤ (n + 1) * (t * E * (n + 1)) :=
      mul_le_mul_of_nonneg_right h2 h3
    have h5 : (0 : ℝ) ≤ (n + 1) * (t * E * (n + 1)) := by positivity
    nlinarith
  have h6 : (l : ℝ) * t ≤ n * t := mul_le_mul_of_nonneg_right hl' ht0
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h6) hC.le).trans hlen

/-! ### Box averages -/

theorem Lib_BoxAvg_supDev_meas (hout : OutMeas) (h : ℤ → ℤ) (n D : ℕ) (h0 : ℝ × ℝ) :
    Measurable fun σ => supDev h σ n D h0 := by
  unfold supDev
  refine Measurable.iSup fun x => ?_
  have m : Measurable fun σ => respS h σ 0 n x.1.1 x.2.1 - h0 :=
    (hout h 0 n _ _).2.2.sub_const _
  exact (measurable_fst.comp m).abs.max (measurable_snd.comp m).abs

theorem Lib_BoxAvg_le_supDev (h : ℤ → ℤ) (σ : LineEnv) (n D : ℕ) (h0 : ℝ × ℝ) (a c : ℤ)
    (ha : |a| ≤ (D : ℤ)) (hc : |c| ≤ (D : ℤ)) :
    |(respS h σ 0 n a c).1 - h0.1| ≤ supDev h σ n D h0 ∧
      |(respS h σ 0 n a c).2 - h0.2| ≤ supDev h σ n D h0 := by
  have key : bigger (respS h σ 0 n a c - h0) ≤ supDev h σ n D h0 := by
    unfold supDev
    exact le_ciSup (f := fun x : Finset.Icc (-(D : ℤ)) D × Finset.Icc (-(D : ℤ)) D =>
        bigger (respS h σ 0 n x.1.1 x.2.1 - h0)) (Set.finite_range _).bddAbove
      (⟨a, Finset.mem_Icc.2 (abs_le.1 ha)⟩, ⟨c, Finset.mem_Icc.2 (abs_le.1 hc)⟩)
  exact ⟨(le_max_left _ _).trans key, (le_max_right _ _).trans key⟩

theorem Lib_BoxAvg_avg_abs (g : ℕ → ℕ → ℝ) (W : ℕ) (c S : ℝ)
    (hg : ∀ a ≤ W, ∀ b ≤ W, |g a b - c| ≤ S) :
    |(∑ a ∈ Finset.range (W + 1), ∑ b ∈ Finset.range (W + 1), g a b) / ((W : ℝ) + 1) ^ 2 - c|
      ≤ S := by
  have hW : (0 : ℝ) < ((W : ℝ) + 1) ^ 2 := by positivity
  have e : (∑ a ∈ Finset.range (W + 1), ∑ b ∈ Finset.range (W + 1), g a b)
        - c * ((W : ℝ) + 1) ^ 2
      = ∑ a ∈ Finset.range (W + 1), ∑ b ∈ Finset.range (W + 1), (g a b - c) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [div_sub' hW.ne', abs_div, abs_of_pos hW, div_le_iff₀ hW, mul_comm (_ ^ 2) c, e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ a ∈ Finset.range (W + 1),
      |∑ b ∈ Finset.range (W + 1), (g a b - c)| ≤ ((W : ℝ) + 1) * S := by
    intro a ha
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ S fun b hb => ?_).trans_eq ?_
    · exact hg a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) b
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
    · rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

private theorem Lib_BoxAvg_tel (g : ℕ → ℝ) (W : ℕ) (S : ℝ) :
    ∀ k : ℕ, (∀ j ≤ W + k, |g j| ≤ S) →
      |∑ c ∈ Finset.range (W + 1), g (c + k) - ∑ c ∈ Finset.range (W + 1), g c|
        ≤ 2 * k * S := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hg
    have h1 := ih fun j hj => hg j (by omega)
    have e : ∑ c ∈ Finset.range (W + 1), g (c + (k + 1))
          - ∑ c ∈ Finset.range (W + 1), g (c + k)
        = g (W + 1 + k) - g k := by
      rw [← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun c => g (c + k)) (W + 1)
      simp only [zero_add] at this
      rw [← this]
      exact Finset.sum_congr rfl fun c _ => by rw [show c + (k + 1) = c + 1 + k by omega]
    have h2 := abs_le.1 (hg (W + 1 + k) (by omega))
    have h3 := abs_le.1 (hg k (by omega))
    have h4 := abs_le.1 h1
    refine abs_le.2 ⟨?_, ?_⟩ <;> push_cast <;>
      linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Translating the box by `Δ` changes the sum of a bounded function by at most `2 |Δ| S`. -/
theorem Lib_BoxAvg_shiftsum (g : ℤ → ℝ) (W D : ℕ) (Δ : ℤ) (S : ℝ)
    (hD : (W : ℤ) + |Δ| ≤ D) (hg : ∀ c : ℤ, |c| ≤ (D : ℤ) → |g c| ≤ S) :
    ∑ c ∈ Finset.range (W + 1), g (c + Δ) - ∑ c ∈ Finset.range (W + 1), g c
      ≤ 2 * |(Δ : ℝ)| * S := by
  rcases le_total 0 Δ with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [abs_of_nonneg h] at hD
    have t := Lib_BoxAvg_tel (fun j => g j) W S k fun j hj =>
      hg j (by rw [abs_of_nonneg (by positivity)]; omega)
    have := (abs_le.1 t).2
    push_cast at this ⊢
    rwa [abs_of_nonneg (Nat.cast_nonneg k)]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have hΔ : Δ = -(k : ℤ) := by omega
    subst hΔ
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)] at hD
    have t := Lib_BoxAvg_tel (fun j => g ((j : ℤ) - k)) W S k fun j hj =>
      hg _ (abs_le.2 ⟨by omega, by omega⟩)
    have := (abs_le.1 t).1
    have e1 : ∀ c : ℕ, g (((c + k : ℕ) : ℤ) - k) = g c := fun c => by
      congr 1
      omega
    have e2 : ∀ c : ℕ, g ((c : ℤ) + -(k : ℤ)) = g ((c : ℤ) - k) := fun c => by
      rw [← sub_eq_add_neg]
    simp only [e1] at this
    simp only [e2]
    have e3 : |((-(k : ℤ) : ℤ) : ℝ)| = k := by
      push_cast
      rw [abs_neg, Nat.abs_cast]
    rw [e3]
    linarith

/-- The comparison of two box averages through a translation in the second input. -/
theorem Lib_BoxAvg_avg_shift (G G' : ℤ → ℤ → ℝ) (W D : ℕ) (Δ : ℤ) (x S c0 : ℝ)
    (hD : (W : ℤ) + |Δ| ≤ D)
    (hG : ∀ a b : ℕ, a ≤ W → b ≤ W → G a b - x ≤ G' a (b + Δ))
    (hS : ∀ a b : ℤ, |a| ≤ (D : ℤ) → |b| ≤ (D : ℤ) → |G' a b - c0| ≤ S) :
    (∑ a ∈ Finset.range (W + 1), ∑ b ∈ Finset.range (W + 1), G a b) / ((W : ℝ) + 1) ^ 2
      - (∑ a ∈ Finset.range (W + 1), ∑ b ∈ Finset.range (W + 1), G' a b) / ((W : ℝ) + 1) ^ 2
      ≤ x + 2 * |(Δ : ℝ)| * S / ((W : ℝ) + 1) := by
  have hW : (0 : ℝ) < (W : ℝ) + 1 := by positivity
  have row : ∀ a ∈ Finset.range (W + 1), ∑ b ∈ Finset.range (W + 1), G a b
      ≤ ∑ b ∈ Finset.range (W + 1), G' a b + (2 * |(Δ : ℝ)| * S + ((W : ℝ) + 1) * x) := by
    intro a ha
    have haW : a ≤ W := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h1 : ∑ b ∈ Finset.range (W + 1), G a b
        ≤ ∑ b ∈ Finset.range (W + 1), (G' a (b + Δ) + x) :=
      Finset.sum_le_sum fun b hb => by
        have := hG a b haW (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
        linarith
    have h2 := Lib_BoxAvg_shiftsum (fun b => G' a b - c0) W D Δ S hD fun b hb =>
      hS a b (by
        rw [abs_of_nonneg (Int.natCast_nonneg a)]
        have := abs_nonneg Δ
        omega) hb
    simp only [Finset.sum_sub_distrib] at h2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have all := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at all
  push_cast at all
  rw [div_sub_div_same, div_le_iff₀ (by positivity)]
  have e : (x + 2 * |(Δ : ℝ)| * S / ((W : ℝ) + 1)) * ((W : ℝ) + 1) ^ 2
      = ((W : ℝ) + 1) * (2 * |(Δ : ℝ)| * S + ((W : ℝ) + 1) * x) := by
    field_simp
    ring
  rw [e]
  linarith

/-- The constants of one step, against the constant of the statement. -/
theorem Lib_BoxAvg_num (E ρ M q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    2 * (10 * E) ^ 2 + 2 * (20 * ρ) ^ 2 * M ^ 2 + 4 * M ^ 2 * Real.sqrt (2 * q + 2 * x)
      ≤ 2000 * (E ^ 2 + ρ ^ 2 * M ^ 2 + Real.sqrt (q + x) * M ^ 2) := by
  have h1 : Real.sqrt (2 * q + 2 * x) ≤ 2 * Real.sqrt (q + x) := by
    have e : 2 * Real.sqrt (q + x) = Real.sqrt (2 ^ 2 * (q + x)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * M ^ 2 by positivity)
  have h3 : 0 ≤ Real.sqrt (q + x) * M ^ 2 := by positivity
  have h4 : 0 ≤ ρ ^ 2 * M ^ 2 := by positivity
  nlinarith [sq_nonneg E]

end ArwHyper
