import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import PairedD1.Paths.InTree

/-!
The macroscopic estimate over the bisection tree (`paths:eq:macro`, lines 1055-1063): boxes of
inputs of the size of the interval are moved to the origin by a change of origin, the box bound
is applied there, and one sums over boxes, intervals and depths.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- One interval `(0, m]`: all inputs of size `H * DN`. -/
lemma MacroPiece_origin {lam : Model} {b B Cb Cc Q0 : ℝ}
    (hbox : ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ θ t p₁ p₂ : ℝ, 1 ≤ t →
        |p₁| ≤ 4 * t * ((n + 1) * Q n) → |p₂| ≤ 4 * t * ((n + 1) * Q n) →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ 4 * t * ((n + 1) * Q n) ∧
            |(c : ℝ) - p₂| ≤ 4 * t * ((n + 1) * Q n) ∧
            Cb * (t + Real.log (2 + 4)) * Q n < resAt lam θ ω 0 n a c}
          ≤ ENNReal.ofReal (Real.exp (-t)))
    (hCc : 0 < Cc)
    (hco : ∀ (n : ℕ), 1 ≤ n → ∀ (θ : ℝ) (d j : ℤ),
      ∃ (T : LineEnv → LineEnv) (Δ : LineEnv → ℤ),
        MeasurePreserving T (lawLeft lam) (lawLeft lam) ∧ Measurable Δ ∧
        (∀ᵐ ω ∂lawLeft lam, ∀ a c : ℤ,
          resp lam θ ω 0 n (a + d - j) (c + Δ ω)
            = resp lam θ (T ω) 0 n a c + (-(j : ℝ), (j : ℝ))) ∧
        ∀ t : ℝ, 1 ≤ t →
          lawLeft lam {ω | Cc * (Real.sqrt (n * t * (|(d : ℝ)| + n * |(j : ℝ)|)) + n * t)
              < |(Δ ω : ℝ) - d - n * j|} ≤ ENNReal.ofReal (2 * Real.exp (-t)))
    (Q : ℕ → ℝ) (m : ℕ) (θ H s DN : ℝ) (R : ℕ) (hm : 1 ≤ m) (hH : 1 ≤ H) (hs : 1 ≤ s)
    (hQ : ScalesUpTo lam b B Q m) (hQ0 : Q0 ≤ Q 1) (hQm : 1 ≤ Q m)
    (hDm : ((m : ℝ) + 1) * Q m ≤ DN)
    (hR : 2 * H * DN / (((m : ℝ) + 1) * Q m) + 3 ≤ R)
    (herr1 : 2 * Cc * s ≤ Q m) (herr2 : 36 * Cc ^ 2 * H * s * DN ≤ m * Q m ^ 2) :
    lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ H * DN ∧ |(c : ℝ)| ≤ H * DN ∧
        (Cb * (s + Real.log 6) + 1) * Q m < resAt lam θ ω 0 m a c}
      ≤ ((2 * R + 1) ^ 2 : ℕ) * ENNReal.ofReal (3 * Real.exp (-s)) := by
  set D : ℝ := ((m : ℝ) + 1) * Q m with hD
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) * 1 ≤ ((m : ℝ) + 1) * Q m :=
      mul_le_mul (by linarith) hQm zero_le_one (by linarith)
    linarith
  have hD0 : (0 : ℝ) < D := by linarith
  set L : ℤ := ⌈D⌉ with hL
  set K : ℤ := ⌈Q m⌉ with hK
  have hLD : D ≤ (L : ℝ) := Int.le_ceil D
  have hL2 : (L : ℝ) ≤ 2 * D := by
    have := Int.ceil_lt_add_one D
    rw [← hL] at this
    linarith
  have hKQ : Q m ≤ (K : ℝ) := Int.le_ceil (Q m)
  have hK2 : (K : ℝ) ≤ 2 * Q m := by
    have := Int.ceil_lt_add_one (Q m)
    rw [← hK] at this
    linarith
  have hL0 : 0 < L := Int.ceil_pos.2 hD0
  have hK0 : 0 < K := Int.ceil_pos.2 (by linarith)
  have hLR0 : (0 : ℝ) < L := by exact_mod_cast hL0
  have hstep0 : (0 : ℤ) < ((m : ℤ) + 1) * K := mul_pos (by omega) hK0
  have hstepR : ((((m : ℤ) + 1) * K : ℤ) : ℝ) = ((m : ℝ) + 1) * K := by push_cast; ring
  have hstepD : D ≤ ((m : ℝ) + 1) * K := mul_le_mul_of_nonneg_left hKQ (by linarith)
  have hstep2 : ((m : ℝ) + 1) * K ≤ 2 * D := by
    have := mul_le_mul_of_nonneg_left hK2 (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)
    rw [hD]
    linarith
  have hch := fun p : ℤ × ℤ => hco m hm θ (L * p.1 + K * p.2) (K * p.2)
  choose T Δ hT hΔ hid htail using hch
  set Bx : Set LineEnv := {ω | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ 4 * s * D ∧ |(c : ℝ) - 0| ≤ 4 * s * D ∧
      Cb * (s + Real.log (2 + 4)) * Q m < resAt lam θ ω 0 m a c} with hBx
  have hBxle : lawLeft lam Bx ≤ ENNReal.ofReal (Real.exp (-s)) := by
    have h0 : |(0 : ℝ)| ≤ 4 * s * D := by
      rw [abs_zero]
      positivity
    exact hbox m Q hm hQ hQ0 θ s 0 0 hs h0 h0
  set E : ℤ × ℤ → Set LineEnv := fun p =>
    {ω | ¬ ∀ a c : ℤ, resp lam θ ω 0 m (a + (L * p.1 + K * p.2) - K * p.2) (c + Δ p ω)
          = resp lam θ (T p ω) 0 m a c + (-((K * p.2 : ℤ) : ℝ), ((K * p.2 : ℤ) : ℝ))}
      ∪ T p ⁻¹' Bx
      ∪ {ω | Cc * (Real.sqrt (m * s * (|((L * p.1 + K * p.2 : ℤ) : ℝ)|
              + m * |((K * p.2 : ℤ) : ℝ)|)) + m * s)
            < |(Δ p ω : ℝ) - ((L * p.1 + K * p.2 : ℤ) : ℝ) - m * ((K * p.2 : ℤ) : ℝ)|} with hE
  have hEle : ∀ p, lawLeft lam (E p) ≤ ENNReal.ofReal (3 * Real.exp (-s)) := by
    intro p
    have h1 := ae_iff.1 (hid p)
    have h2 : lawLeft lam (T p ⁻¹' Bx) ≤ ENNReal.ofReal (Real.exp (-s)) := by
      refine le_trans ?_ hBxle
      refine (Measure.le_map_apply (hT p).measurable.aemeasurable Bx).trans ?_
      rw [(hT p).map_eq]
    have h3 := htail p s hs
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
    rw [h1, zero_add]
    refine (add_le_add h2 h3).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set P : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R with hP
  have hcover : {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ H * DN ∧ |(c : ℝ)| ≤ H * DN ∧
        (Cb * (s + Real.log 6) + 1) * Q m < resAt lam θ ω 0 m a c} ⊆ ⋃ p ∈ P, E p := by
    rintro ω ⟨a', c', ha, hc, hlt⟩
    set i : ℤ := a' / L with hi
    set k : ℤ := (c' - L * i) / (((m : ℤ) + 1) * K) with hk
    have hrem1 : |((a' - L * i : ℤ) : ℝ)| ≤ (L : ℝ) := by
      have h1 : a' - L * i = a' % L := by
        have := Int.emod_add_mul_ediv a' L
        rw [← hi] at this
        omega
      have h2 := Int.emod_nonneg a' hL0.ne'
      have h3 := Int.emod_lt_of_pos a' hL0
      rw [h1, abs_of_nonneg (by exact_mod_cast h2)]
      exact_mod_cast h3.le
    have hrem2 : |((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ)| ≤ ((m : ℝ) + 1) * K := by
      have h1 : c' - L * i - ((m : ℤ) + 1) * K * k = (c' - L * i) % (((m : ℤ) + 1) * K) := by
        have := Int.emod_add_mul_ediv (c' - L * i) (((m : ℤ) + 1) * K)
        rw [← hk] at this
        omega
      have h2 := Int.emod_nonneg (c' - L * i) hstep0.ne'
      have h3 := Int.emod_lt_of_pos (c' - L * i) hstep0
      rw [h1, abs_of_nonneg (by exact_mod_cast h2), ← hstepR]
      exact_mod_cast h3.le
    have ha0 : |(L : ℝ) * i| ≤ H * DN + 2 * D := by
      have : (L : ℝ) * i = a' - ((a' - L * i : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add ha (hrem1.trans hL2))
    have hj : |((m : ℝ) + 1) * K * k| ≤ 2 * H * DN + 4 * D := by
      have : ((m : ℝ) + 1) * K * k
          = c' - (L : ℝ) * i - ((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ) := by
        push_cast; ring
      rw [this]
      have h1 := abs_sub (c' : ℝ) ((L : ℝ) * i)
      have h2 := abs_sub ((c' : ℝ) - (L : ℝ) * i)
        ((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ)
      linarith [hrem2.trans hstep2]
    have hHD : 0 ≤ H * DN := mul_nonneg (by linarith) (by linarith)
    have hiR : |(i : ℝ)| ≤ R := by
      have h1 : D * |(i : ℝ)| ≤ H * DN + 2 * D := by
        refine le_trans ?_ ha0
        rw [abs_mul, abs_of_pos hLR0]
        exact mul_le_mul_of_nonneg_right hLD (abs_nonneg _)
      have h2 : |(i : ℝ)| ≤ (H * DN + 2 * D) / D := by
        rw [le_div_iff₀ hD0, mul_comm]
        exact h1
      have h3 : (H * DN + 2 * D) / D ≤ 2 * H * DN / D + 3 := by
        rw [div_add' _ _ _ hD0.ne']
        exact div_le_div_of_nonneg_right (by linarith) hD0.le
      linarith
    have hkR : |(k : ℝ)| ≤ R := by
      have h1 : D * |(k : ℝ)| ≤ 2 * H * DN + 3 * D := by
        have h0 : |((m : ℝ) + 1) * K * k| = ((m : ℝ) + 1) * K * |(k : ℝ)| := by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hD0 hstepD)]
        have h4 : ((m : ℝ) + 1) * K * k
            = c' - (L : ℝ) * i - ((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ) := by
          push_cast; ring
        -- the sharper bound uses the step only once
        have h5 : |((m : ℝ) + 1) * K * k| ≤ 2 * H * DN + 2 * D + ((m : ℝ) + 1) * K := by
          rw [h4]
          have h6 := abs_sub (c' : ℝ) ((L : ℝ) * i)
          have h7 := abs_sub ((c' : ℝ) - (L : ℝ) * i)
            ((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ)
          linarith [hrem2]
        rcases eq_or_ne k 0 with h | h
        · rw [h]
          simp only [Int.cast_zero, abs_zero, mul_zero]
          linarith
        · have h8 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h
          have h9 : ((m : ℝ) + 1) * K * (|(k : ℝ)| - 1) ≤ 2 * H * DN + 2 * D := by
            rw [mul_sub, mul_one, ← h0]
            linarith
          have h10 := mul_le_mul_of_nonneg_right hstepD (sub_nonneg.2 h8)
          linarith
      have h2 : |(k : ℝ)| ≤ (2 * H * DN + 3 * D) / D := by
        rw [le_div_iff₀ hD0, mul_comm]
        exact h1
      have h3 : (2 * H * DN + 3 * D) / D = 2 * H * DN / D + 3 := by
        rw [div_add' _ _ _ hD0.ne']
      linarith
    have hmem : (i, k) ∈ P := by
      rw [hP, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have h1 : |i| ≤ (R : ℤ) := by exact_mod_cast hiR
      have h2 : |k| ≤ (R : ℤ) := by exact_mod_cast hkR
      exact ⟨abs_le.1 h1, abs_le.1 h2⟩
    refine mem_iUnion₂.2 ⟨(i, k), hmem, ?_⟩
    by_contra hbad
    simp only [hE, mem_union, mem_ofPred_eq, mem_preimage, not_or, not_not, not_lt] at hbad
    obtain ⟨⟨hident, hbx⟩, herr⟩ := hbad
    set d : ℤ := L * i + K * k with hd
    set j : ℤ := K * k with hjdef
    set e : ℝ := (Δ (i, k) ω : ℝ) - (d : ℝ) - m * (j : ℝ) with he
    have hX : |(d : ℝ)| + m * |(j : ℝ)| ≤ 9 * H * DN := by
      have h1 : |(d : ℝ)| ≤ |(L : ℝ) * i| + |(j : ℝ)| := by
        have : (d : ℝ) = (L : ℝ) * i + (j : ℝ) := by rw [hd, hjdef]; push_cast; ring
        rw [this]
        exact abs_add_le _ _
      have h2 : ((m : ℝ) + 1) * |(j : ℝ)| = |((m : ℝ) + 1) * K * k| := by
        rw [hjdef]
        push_cast
        rw [mul_assoc, abs_mul ((m : ℝ) + 1), abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1)]
      have h3 : D ≤ H * DN := hDm.trans (le_mul_of_one_le_left (by linarith) hH)
      linarith
    have hmQ : (m : ℝ) * s ≤ (m : ℝ) * Q m / (2 * Cc) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left herr1 (by linarith : (0 : ℝ) ≤ m)
      linarith
    have hsq : Real.sqrt (m * s * (|(d : ℝ)| + m * |(j : ℝ)|)) ≤ (m : ℝ) * Q m / (2 * Cc) := by
      rw [Real.sqrt_le_left (div_nonneg (by positivity) (by positivity)), div_pow,
        le_div_iff₀ (by positivity)]
      have h1 : m * s * (|(d : ℝ)| + m * |(j : ℝ)|) ≤ m * s * (9 * H * DN) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) (by linarith))
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (2 * Cc))
      have h3 := mul_le_mul_of_nonneg_left herr2 (by linarith : (0 : ℝ) ≤ m)
      linear_combination h2 + h3
    have heD : |e| ≤ D := by
      refine herr.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hsq hmQ) hCc.le
      have h2 : Cc * ((m : ℝ) * Q m / (2 * Cc) + (m : ℝ) * Q m / (2 * Cc)) = m * Q m := by
        field_simp
        ring
      rw [hD]
      linarith
    have heQ : |e / ((m : ℝ) + 1)| ≤ Q m := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1),
        div_le_iff₀ (by linarith), mul_comm]
      exact heD
    set a : ℤ := a' - L * i with hadef
    set c : ℤ := c' - Δ (i, k) ω with hcdef
    have haD : |(a : ℝ) - 0| ≤ 4 * s * D := by
      rw [sub_zero]
      have h1 : 2 * D ≤ 4 * s * D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
      exact (hrem1.trans hL2).trans h1
    have hcD : |(c : ℝ) - 0| ≤ 4 * s * D := by
      rw [sub_zero]
      have h1 : (c : ℝ) = ((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ) - e := by
        rw [hcdef, he, hd, hjdef]
        push_cast
        ring
      have h2 : 3 * D ≤ 4 * s * D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
      rw [h1]
      refine le_trans ?_ h2
      have h3 := abs_sub ((c' - L * i - ((m : ℤ) + 1) * K * k : ℤ) : ℝ) e
      linarith [hrem2.trans hstep2]
    have hres : resAt lam θ (T (i, k) ω) 0 m a c ≤ Cb * (s + Real.log (2 + 4)) * Q m := by
      by_contra h
      exact hbx ⟨a, c, haD, hcD, not_le.1 h⟩
    have hresp := hident a c
    have e1 : a + d - j = a' := by rw [hadef, hd, hjdef]; ring
    have e2 : c + Δ (i, k) ω = c' := by rw [hcdef]; ring
    change resp lam θ ω 0 m (a + d - j) (c + Δ (i, k) ω)
      = resp lam θ (T (i, k) ω) 0 m a c + (-(j : ℝ), (j : ℝ)) at hresp
    rw [e1, e2] at hresp
    have hac : ((a : ℝ) - c) / (m + 1)
        = ((a' : ℝ) - c') / (m + 1) + j + e / (m + 1) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have : (a : ℝ) - c = (a' : ℝ) - c' + j * (m + 1) + e := by
        rw [hadef, hcdef, he, hd, hjdef]
        push_cast
        ring
      rw [this, add_div, add_div, mul_div_cancel_right₀ _ hm1]
    have hca : ((c : ℝ) - a) / (m + 1)
        = ((c' : ℝ) - a') / (m + 1) - j - e / (m + 1) := by
      have h1 : ((c : ℝ) - a) / (m + 1) = -(((a : ℝ) - c) / (m + 1)) := by ring
      rw [h1, hac]
      ring
    have hfinal : resAt lam θ ω 0 m a' c'
        ≤ resAt lam θ (T (i, k) ω) 0 m a c + |e / ((m : ℝ) + 1)| := by
      have h1 : (resp lam θ ω 0 m a' c').1 - ((a' : ℝ) - c') / (m + 1)
          = ((resp lam θ (T (i, k) ω) 0 m a c).1 - ((a : ℝ) - c) / (m + 1))
            + e / (m + 1) := by
        rw [hresp, Prod.fst_add, hac]
        ring
      have h2 : (resp lam θ ω 0 m a' c').2 - ((c' : ℝ) - a') / (m + 1)
          = ((resp lam θ (T (i, k) ω) 0 m a c).2 - ((c : ℝ) - a) / (m + 1))
            - e / (m + 1) := by
        rw [hresp, Prod.snd_add, hca]
        ring
      unfold resAt bigger
      dsimp only
      rw [h1, h2]
      exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) le_rfl))
        ((abs_sub _ _).trans (add_le_add (le_max_right _ _) le_rfl))
    have h6 : Real.log (2 + 4) = Real.log 6 := by norm_num
    rw [h6] at hres
    linarith
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => hEle p).trans ?_
  rw [nsmul_eq_mul]
  have hcard : P.card = (2 * R + 1) ^ 2 := by
    rw [hP, Finset.card_product, Int.card_Icc, sq]
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [this]
  rw [hcard]

/-- Numerical bound for one depth. -/
lemma MacroPiece_sum (H t : ℝ) (hH : 1 ≤ H) (lev R : ℕ)
    (hR : (R : ℝ) ≤ 2 * H * 4 ^ (lev + 1) + 4) :
    (2 : ℝ) ^ lev * ((2 * R + 1) ^ 2
        * (3 * Real.exp (-(t + 5 * lev + 2 * Real.log (2 + H)))))
      ≤ 1875 * Real.exp (-t) * (1 / 2) ^ lev := by
  have h4 : (1 : ℝ) ≤ 4 ^ lev := one_le_pow₀ (by norm_num)
  have h1 : (2 * (R : ℝ) + 1) ≤ 25 * (2 + H) * 4 ^ lev := by
    have h2 : H * 1 ≤ H * 4 ^ lev := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h3 : (1 : ℝ) * 4 ^ lev ≤ H * 4 ^ lev :=
      mul_le_mul_of_nonneg_right hH (by positivity)
    rw [pow_succ] at hR
    nlinarith
  have he : Real.exp (-(t + 5 * lev + 2 * Real.log (2 + H)))
      = Real.exp (-t) * (Real.exp 5)⁻¹ ^ lev * ((2 + H) ^ 2)⁻¹ := by
    have h2 : Real.exp (2 * Real.log (2 + H)) = (2 + H) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
    have h3 : Real.exp (5 * lev) = Real.exp 5 ^ lev := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (5 * (lev : ℝ)),
      Real.exp_neg (2 * Real.log (2 + H)), h2, h3, inv_pow]
  have h5 : (64 : ℝ) ≤ Real.exp 5 := by
    have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h7 := pow_le_pow_left₀ (by norm_num) h6 5
    rw [← Real.exp_nat_mul] at h7
    norm_num at h7 ⊢
    linarith
  have h8 : (32 : ℝ) * (Real.exp 5)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h9 : ((32 : ℝ) * (Real.exp 5)⁻¹) ^ lev ≤ (1 / 2) ^ lev :=
    pow_le_pow_left₀ (by positivity) h8 lev
  have h10 := pow_le_pow_left₀ (by positivity) h1 2
  rw [he]
  calc (2 : ℝ) ^ lev * ((2 * R + 1) ^ 2
        * (3 * (Real.exp (-t) * (Real.exp 5)⁻¹ ^ lev * ((2 + H) ^ 2)⁻¹)))
      ≤ (2 : ℝ) ^ lev * ((25 * (2 + H) * 4 ^ lev) ^ 2
        * (3 * (Real.exp (-t) * (Real.exp 5)⁻¹ ^ lev * ((2 + H) ^ 2)⁻¹))) := by
        gcongr
    _ = 1875 * Real.exp (-t) * ((32 : ℝ) * (Real.exp 5)⁻¹) ^ lev := by
        have h11 : (2 + H) ^ 2 ≠ 0 := by positivity
        have h12 : (32 : ℝ) ^ lev = 2 ^ lev * (4 ^ lev) ^ 2 := by
          rw [sq, ← mul_pow, ← mul_pow]
          norm_num
        rw [mul_pow (32 : ℝ), h12]
        field_simp
        ring
    _ ≤ 1875 * Real.exp (-t) * (1 / 2) ^ lev := by gcongr

theorem MacroPiece_holds (𝓜 : Set Model) : MacroPiece 𝓜 := by
  intro hBox hCO hLS lam b B κ q S hS _hRate hB
  have hRate := _hRate
  have hlam := hS.lam_mem
  have hb := hS.b_pos
  have hB0 : 0 < B := lt_of_lt_of_le hb hS.b_le
  obtain ⟨Cb, hCb, hbox⟩ := hBox lam b B hlam hb hS.b_le hS.B_lt
  obtain ⟨Q0, hQ0⟩ := hbox 4 (by norm_num)
  obtain ⟨Cc, hCc, hco⟩ := hCO lam hlam
  refine ⟨max (5 * Cb + 1) 3750, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro l hl n' hn' H t hH ht θ ε hε
  set δ : ℝ := (3 / 10 - 2 * B / 5) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hhalf : 0 < 1 / 2 - δ := by rw [hδ]; linarith
  set c1 : ℝ := (min 1 (l / 2)) ^ B with hc1
  have hmin0 : 0 < min 1 (l / 2) := lt_min one_pos (by linarith)
  have hc10 : 0 < c1 := Real.rpow_pos_of_pos hmin0 _
  have hc11 : c1 ≤ 1 := Real.rpow_le_one hmin0.le (min_le_left _ _) hB0.le
  set c2 : ℝ := c1 / (2 * l) ^ (1 / 2 - δ) with hc2
  have hc20 : 0 < c2 := div_pos hc10 (Real.rpow_pos_of_pos (by linarith) _)
  set A : ℝ := max (2 * Cc) (72 * Cc ^ 2 * H) with hA
  set c0 : ℝ := t + 5 + 2 * Real.log (2 + H) with hc0
  -- the sizes `n' j`
  have hratio : ∀ᶠ j in atTop, l / 2 * S.n j ≤ n' j ∧ (n' j : ℝ) ≤ 2 * l * S.n j := by
    have h1 := hn'.eventually (Ioo_mem_nhds (by linarith : l / 2 < l) (by linarith : l < 2 * l))
    filter_upwards [h1, hS.n_top.eventually_ge_atTop 1] with j hj hj1
    have h2 : (0 : ℝ) < S.n j := by exact_mod_cast hj1
    exact ⟨((lt_div_iff₀ h2).1 hj.1).le, ((div_lt_iff₀ h2).1 hj.2).le⟩
  have hN : Tendsto (fun j => (n' j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (hratio.mono fun j hj => hj.1) ?_
    exact (tendsto_natCast_atTop_atTop.comp hS.n_top).const_mul_atTop (by linarith)
  have hlog : ∀ᶠ x : ℝ in atTop, A * (c0 + 10 * Real.log x) ≤ c2 * x ^ δ := by
    have h1 : (fun _ : ℝ => c0) =o[atTop] fun x : ℝ => x ^ δ :=
      Asymptotics.isLittleO_const_left.2
        (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hδ0)))
    have h2 := (h1.add ((isLittleO_log_rpow_atTop hδ0).const_mul_left 10)).const_mul_left A
    filter_upwards [h2.bound hc20, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [hratio, hN.eventually hlog, hN.eventually_ge_atTop 1,
    hS.n_top.eventually_ge_atTop 1, hS.low_top.eventually_ge_atTop Q0,
    hS.low_top.eventually_ge_atTop 1, hRate δ hδ0] with j hj hjlog hN1 hn1 hjQ0 hj1 hjrate
  set N : ℕ := n' j with hNdef
  set Q : ℕ → ℝ := S.Q j with hQdef
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hQpos : ∀ m, 1 ≤ m → 0 < Q m := fun m hm => hS.pos j m hm
  have hmono : ∀ k m : ℕ, 1 ≤ k → k ≤ m → Q k ≤ Q m := by
    intro k m hk hkm
    have h1 := (hS.ratio j k m hk hkm).2
    have h2 : ((k : ℝ) / m) ^ b ≤ 1 :=
      Real.rpow_le_one (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast hkm) (Nat.cast_nonneg _)) hb.le
    have h3 := h1.trans h2
    rwa [div_le_one (hQpos m (hk.trans hkm))] at h3
  have hlow : ∀ k m : ℕ, 1 ≤ k → k ≤ m → Q m * ((k : ℝ) / m) ^ B ≤ Q k := by
    intro k m hk hkm
    have h1 := (hS.ratio j k m hk hkm).1
    rw [le_div_iff₀ (hQpos m (hk.trans hkm))] at h1
    linarith
  -- the scale at length `N`
  have hQN : c2 * (N : ℝ) ^ (1 / 2 - δ) ≤ Q N := by
    have hnS : (0 : ℝ) < S.n j := by exact_mod_cast hn1
    have h1 : c1 * Q (S.n j) ≤ Q N := by
      rcases le_total (S.n j) N with h | h
      · have h2 := hmono _ _ hn1 h
        have h3 := mul_le_mul_of_nonneg_right hc11 (hQpos _ hn1).le
        linarith
      · have h2 := hlow N _ hN1' h
        have h3 : c1 ≤ ((N : ℝ) / S.n j) ^ B := by
          refine Real.rpow_le_rpow hmin0.le ((min_le_right _ _).trans ?_) hB0.le
          rw [le_div_iff₀ hnS]
          exact hj.1
        have h4 := mul_le_mul_of_nonneg_right h3 (hQpos _ hn1).le
        linarith
    have h5 : (N : ℝ) ^ (1 / 2 - δ) / (2 * l) ^ (1 / 2 - δ) ≤ Q (S.n j) := by
      rw [← Real.div_rpow hNpos.le (by linarith)]
      refine le_trans (Real.rpow_le_rpow (by positivity) ?_ hhalf.le) hjrate.1
      rw [div_le_iff₀ (by linarith)]
      linarith [hj.2]
    have h6 := mul_le_mul_of_nonneg_left h5 hc10.le
    have h7 : c2 * (N : ℝ) ^ (1 / 2 - δ)
        = c1 * ((N : ℝ) ^ (1 / 2 - δ) / (2 * l) ^ (1 / 2 - δ)) := by
      rw [hc2]; ring
    linarith
  -- one node
  have hnode : ∀ lev u m : ℕ, InTree N lev u m → (N : ℝ) ^ (4 / 5 : ℝ) ≤ m →
      lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ H * bigD Q N ∧ |(c : ℝ)| ≤ H * bigD Q N ∧
          max (5 * Cb + 1) 3750 * Q m * (t + lev + Real.log (2 + H))
            < resAt lam (θ j) ω u m a c}
        ≤ ((2 * (⌊2 * H * 4 ^ (lev + 1) + 3⌋₊ + 1) + 1) ^ 2 : ℕ)
          * ENNReal.ofReal (3 * Real.exp (-(t + 5 * lev + 2 * Real.log (2 + H)))) := by
    intro lev u m htree hbig
    set s : ℝ := t + 5 * lev + 2 * Real.log (2 + H) with hs
    set R : ℕ := ⌊2 * H * 4 ^ (lev + 1) + 3⌋₊ + 1 with hRdef
    have hlogH : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
    have hlev0 : (0 : ℝ) ≤ lev := Nat.cast_nonneg _
    have hs1 : 1 ≤ s := by rw [hs]; linarith
    have hmN : m ≤ N := by
      have := Lib_InTree_add_le htree
      omega
    have hm1 : 1 ≤ m := by
      have h1 : (0 : ℝ) < (N : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hNpos _
      have h2 : (0 : ℝ) < m := lt_of_lt_of_le h1 hbig
      exact_mod_cast h2
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hQm : 1 ≤ Q m := hj1.trans (hmono 1 m le_rfl hm1)
    have hQm0 : 0 < Q m := by linarith
    have hsc : ScalesUpTo lam b B Q m :=
      ⟨fun k hk _ => hQpos k hk, fun k k' hk hkk _ => hS.ratio j k k' hk hkk,
        fun k hk _ θ' => hS.moment j k hk θ'⟩
    have hsle : s ≤ c0 + 10 * Real.log N := by
      have h1 := Lib_InTree_depth htree hN1'
      have h2 : (2 : ℝ) ^ lev ≤ 2 * N := by exact_mod_cast h1
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow, Real.log_mul two_ne_zero hNpos.ne'] at h3
      have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h6 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
      have h7 : (lev : ℝ) ≤ 1 + 2 * Real.log N := by
        rcases Nat.eq_zero_or_pos lev with h | h
        · rw [h, Nat.cast_zero]
          linarith
        · have h8 : (1 : ℝ) ≤ lev := by exact_mod_cast h
          have h9 := mul_le_mul_of_nonneg_left
            (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith) (sub_nonneg.2 h8)
          linarith
      rw [hs, hc0]
      linarith
    have hAs : A * s ≤ c2 * (N : ℝ) ^ δ := by
      refine le_trans (mul_le_mul_of_nonneg_left hsle ?_) hjlog
      exact le_trans (by positivity) (le_max_left _ _)
    have hmNr : (N : ℝ) ^ (-(1 / 5) : ℝ) ≤ (m : ℝ) / N := by
      rw [le_div_iff₀ hNpos]
      have h1 : (N : ℝ) ^ (-(1 / 5) : ℝ) * N = (N : ℝ) ^ (4 / 5 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]
        norm_num
      rw [h1]
      exact hbig
    have hpowB : (N : ℝ) ^ (-(B / 5)) ≤ ((m : ℝ) / N) ^ B := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hmNr hB0.le
      rw [← Real.rpow_mul hNpos.le] at h1
      have h2 : -(1 / 5) * B = -(B / 5) := by ring
      rwa [h2] at h1
    have hQmN : Q N * (N : ℝ) ^ (-(B / 5)) ≤ Q m :=
      (mul_le_mul_of_nonneg_left hpowB (hQpos N hN1').le).trans (hlow m N hm1 hmN)
    have herr1 : 2 * Cc * s ≤ Q m := by
      have h1 : 2 * Cc * s ≤ A * s :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have h2 : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 / 2 - δ + -(B / 5)) := by
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        rw [hδ]
        linarith
      rw [Real.rpow_add hNpos] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hc20.le
      have h4 := mul_le_mul_of_nonneg_right hQN (Real.rpow_nonneg hNpos.le (-(B / 5)))
      rw [mul_assoc] at h4
      linarith
    have hDm : ((m : ℝ) + 1) * Q m ≤ bigD Q N := by
      have h1 : (m : ℝ) ≤ N := by exact_mod_cast hmN
      exact mul_le_mul (by linarith) (hmono m N hm1 hmN) hQm0.le (by positivity)
    have herr2 : 36 * Cc ^ 2 * H * s * bigD Q N ≤ m * Q m ^ 2 := by
      have hQNpos := hQpos N hN1'
      have h1 : bigD Q N ≤ 2 * N * Q N :=
        mul_le_mul_of_nonneg_right (by linarith) hQNpos.le
      have h2 : 72 * Cc ^ 2 * H * s ≤ c2 * (N : ℝ) ^ δ :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hAs
      have h3 : 36 * Cc ^ 2 * H * s * bigD Q N ≤ (c2 * (N : ℝ) ^ δ) * (N * Q N) := by
        have h4 := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 36 * Cc ^ 2 * H * s by
            have : 0 ≤ H := by linarith
            have : 0 ≤ s := by linarith
            positivity)
        have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hNpos.le hQNpos.le)
        linear_combination h4 + h5
      have h6 : (Q N * (N : ℝ) ^ (-(B / 5))) ^ 2 ≤ Q m ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hQNpos.le (Real.rpow_nonneg hNpos.le _)) hQmN 2
      have h7 : (N : ℝ) ^ (4 / 5 : ℝ) * (Q N * (N : ℝ) ^ (-(B / 5))) ^ 2 ≤ m * Q m ^ 2 :=
        mul_le_mul hbig h6 (sq_nonneg _) (by positivity)
      have h8 : (N : ℝ) ^ δ * N
          = (N : ℝ) ^ (1 / 2 - δ) * ((N : ℝ) ^ (4 / 5 : ℝ) * ((N : ℝ) ^ (-(B / 5))) ^ 2) := by
        rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]
        congr 1
        rw [hδ]
        ring
      have h9 : (c2 * (N : ℝ) ^ δ) * (N * Q N)
          = (c2 * (N : ℝ) ^ (1 / 2 - δ)) * ((N : ℝ) ^ (4 / 5 : ℝ)
              * ((N : ℝ) ^ (-(B / 5))) ^ 2 * Q N) := by
        linear_combination (c2 * Q N) * h8
      have h10 := mul_le_mul_of_nonneg_right hQN
        (show 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) * ((N : ℝ) ^ (-(B / 5))) ^ 2 * Q N from
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) (sq_nonneg _)) hQNpos.le)
      linear_combination h3 + h10 + h7 + h9
    have hDN : bigD Q N ≤ 4 ^ (lev + 1) * (((m : ℝ) + 1) * Q m) := by
      have h1 : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) * 2 ^ lev := by
        exact_mod_cast Lib_InTree_lower htree
      have h2 : Q N ≤ Q m * 2 ^ (lev + 1) := by
        have h3 := hlow m N hm1 hmN
        have h4 : (m : ℝ) / N ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hmN) hNpos.le
        have h5 : (m : ℝ) / N ≤ ((m : ℝ) / N) ^ B := by
          have := Real.rpow_le_rpow_of_exponent_ge
            (show 0 < (m : ℝ) / N from div_pos (by linarith) hNpos) h4 hS.B_lt.le
          rwa [Real.rpow_one] at this
        have h6 : Q N * ((m : ℝ) / N) ≤ Q m :=
          (mul_le_mul_of_nonneg_left h5 (hQpos N hN1').le).trans h3
        rw [← mul_div_assoc, div_le_iff₀ hNpos] at h6
        have h7 : (N : ℝ) ≤ m * 2 ^ (lev + 1) := by
          have h8 : ((m : ℝ) + 1) * 2 ^ lev ≤ (2 * m) * 2 ^ lev :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          rw [pow_succ]
          linarith
        have h9 := mul_le_mul_of_nonneg_left h7 hQm0.le
        have h10 : Q N * m ≤ (Q m * 2 ^ (lev + 1)) * m := by linear_combination h6 + h9
        exact le_of_mul_le_mul_right h10 (by linarith)
      have h11 : bigD Q N ≤ (((m : ℝ) + 1) * 2 ^ lev) * (Q m * 2 ^ (lev + 1)) :=
        mul_le_mul h1 h2 (hQpos N hN1').le (by positivity)
      have h12 : (2 : ℝ) ^ lev * 2 ^ (lev + 1) ≤ 4 ^ (lev + 1) := by
        have : (4 : ℝ) ^ (lev + 1) = 2 ^ (lev + 1) * 2 ^ (lev + 1) := by
          rw [← mul_pow]; norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ _)) (by positivity)
      have h13 := mul_le_mul_of_nonneg_right h12
        (show 0 ≤ ((m : ℝ) + 1) * Q m from mul_nonneg (by positivity) hQm0.le)
      linear_combination h11 + h13
    have hR : 2 * H * bigD Q N / (((m : ℝ) + 1) * Q m) + 3 ≤ (R : ℝ) := by
      have h1 : 2 * H * bigD Q N / (((m : ℝ) + 1) * Q m) ≤ 2 * H * 4 ^ (lev + 1) := by
        rw [div_le_iff₀ (mul_pos (by positivity) hQm0)]
        have := mul_le_mul_of_nonneg_left hDN (show (0 : ℝ) ≤ 2 * H by linarith)
        linear_combination this
      have h2 := Nat.lt_floor_add_one (2 * H * 4 ^ (lev + 1) + 3 : ℝ)
      rw [hRdef]
      push_cast
      linarith
    -- move the node to the origin
    set θ' : ℝ := θ j + (u : ℤ) * lam.rho with hθ'
    have horig := MacroPiece_origin (lam := lam) (b := b) (B := B) (Cb := Cb) (Cc := Cc) (Q0 := Q0)
      hQ0 hCc hco Q m θ' H s (bigD Q N) R hm1 hH hs1 hsc hjQ0 hQm hDm hR herr1 herr2
    obtain ⟨_, hmp, hshift⟩ := hLS lam hlam
    have hsub : {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ H * bigD Q N ∧ |(c : ℝ)| ≤ H * bigD Q N ∧
          max (5 * Cb + 1) 3750 * Q m * (t + lev + Real.log (2 + H))
            < resAt lam (θ j) ω u m a c}
        ⊆ trans (u : ℤ) ⁻¹' {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ H * bigD Q N ∧
            |(c : ℝ)| ≤ H * bigD Q N ∧ (Cb * (s + Real.log 6) + 1) * Q m
              < resAt lam θ' ω 0 m a c} := by
      rintro ω ⟨a, c, ha, hc, hlt⟩
      refine ⟨a, c, ha, hc, lt_of_le_of_lt ?_ (lt_of_lt_of_le hlt (le_of_eq ?_))⟩
      · have h6 : Real.log 6 ≤ 2 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9
            linarith
          have h2 := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_nat_mul] at h2
          norm_num at h2
          linarith
        set w : ℝ := t + lev + Real.log (2 + H) with hw
        have hw1 : 1 ≤ w := by rw [hw]; linarith
        have h7 : s + Real.log 6 ≤ 5 * w := by rw [hs, hw]; linarith
        have h8 : Cb * (s + Real.log 6) + 1 ≤ max (5 * Cb + 1) 3750 * w := by
          have h9 := mul_le_mul_of_nonneg_left h7 hCb.le
          have h10 := mul_le_mul_of_nonneg_right (le_max_left (5 * Cb + 1) 3750)
            (show 0 ≤ w by linarith)
          linarith
        have h11 := mul_le_mul_of_nonneg_right h8 hQm0.le
        linear_combination h11
      · unfold resAt
        rw [hshift (θ j) ω u m a c]
    refine (measure_mono hsub).trans (le_trans ?_ horig)
    refine (Measure.le_map_apply (hmp u).measurable.aemeasurable _).trans ?_
    rw [(hmp u).map_eq]
  -- all nodes
  set F : ℕ → ℕ × ℕ → Set LineEnv := fun lev p =>
    {ω | InTree N lev p.1 p.2 ∧ (N : ℝ) ^ (4 / 5 : ℝ) ≤ p.2 ∧
      ∃ a c : ℤ, |(a : ℝ)| ≤ H * bigD Q N ∧ |(c : ℝ)| ≤ H * bigD Q N ∧
        max (5 * Cb + 1) 3750 * Q p.2 * (t + lev + Real.log (2 + H))
          < resAt lam (θ j) ω p.1 p.2 a c} with hF
  have hcover : {ω | ∃ lev u m : ℕ, InTree N lev u m ∧ (N : ℝ) ^ (4 / 5 : ℝ) ≤ m ∧
        ∃ a c : ℤ, |(a : ℝ)| ≤ H * bigD Q N ∧ |(c : ℝ)| ≤ H * bigD Q N ∧
          max (5 * Cb + 1) 3750 * Q m * (t + lev + Real.log (2 + H))
            < resAt lam (θ j) ω u m a c}
      ⊆ ⋃ lev : ℕ, ⋃ p ∈ Lib_InTree_nodes N lev, F lev p := by
    rintro ω ⟨lev, u, m, htree, hbig, hex⟩
    refine mem_iUnion.2 ⟨lev, mem_iUnion₂.2 ⟨(u, m), Lib_InTree_mem htree, ?_⟩⟩
    exact ⟨htree, hbig, hex⟩
  have hlev : ∀ lev : ℕ, lawLeft lam (⋃ p ∈ Lib_InTree_nodes N lev, F lev p)
      ≤ ENNReal.ofReal (1875 * Real.exp (-t) * (1 / 2) ^ lev) := by
    intro lev
    set R : ℕ := ⌊2 * H * 4 ^ (lev + 1) + 3⌋₊ + 1 with hRdef
    set x : ℝ := 3 * Real.exp (-(t + 5 * lev + 2 * Real.log (2 + H))) with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 : ∀ p ∈ Lib_InTree_nodes N lev,
        lawLeft lam (F lev p) ≤ ENNReal.ofReal ((2 * R + 1) ^ 2 * x) := by
      intro p _
      by_cases h : InTree N lev p.1 p.2 ∧ (N : ℝ) ^ (4 / 5 : ℝ) ≤ p.2
      · refine (measure_mono fun ω hω => hω.2.2).trans
          ((hnode lev p.1 p.2 h.1 h.2).trans (le_of_eq ?_))
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 2)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast [hRdef]
        ring
      · have : F lev p = ∅ := eq_empty_of_forall_notMem fun ω hω => h ⟨hω.1, hω.2.1⟩
        rw [this, measure_empty]
        exact zero_le
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ((Lib_InTree_nodes N lev).card : ℝ) ≤ 2 ^ lev := by
      exact_mod_cast Lib_InTree_card N lev
    have h3 : (R : ℝ) ≤ 2 * H * 4 ^ (lev + 1) + 4 := by
      have h4 := Nat.floor_le (show (0 : ℝ) ≤ 2 * H * 4 ^ (lev + 1) + 3 by
        have : 0 ≤ H := by linarith
        positivity)
      rw [hRdef]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg _) hx0)).trans ?_
    exact MacroPiece_sum H t hH lev R h3
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum hlev).trans ?_
  have hsum : Summable fun lev : ℕ => 1875 * Real.exp (-t) * (1 / 2 : ℝ) ^ lev :=
    summable_geometric_two.mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun lev => by positivity) hsum, tsum_mul_left,
    tsum_geometric_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_right (le_max_right (5 * Cb + 1) 3750) (Real.exp_pos (-t)).le
  linarith

end ArwHyper.Paths
