/-
The two correction terms of the spatial limit vanish in the little Hölder space: Markov's inequality
with a large moment at each node, and the bounds for the interpolation.
-/
import ArwInterface.SpatialModel
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-! ### Lipschitz functions in the little Hölder space -/

lemma isLittleHolder_of_lipschitz {γ Λ : ℝ} (hγ : γ < 1) (f : C(I, ℝ))
    (h : ∀ x y : I, |f x - f y| ≤ Λ * |(x : ℝ) - y|) : IsLittleHolder γ f := by
  unfold IsLittleHolder
  have hq : ∀ p : I × I,
      ‖holderQuot γ f p‖ ≤ max Λ 0 * |(p.1 : ℝ) - p.2| ^ (1 - γ) := by
    intro p
    unfold holderQuot
    rcases eq_or_lt_of_le (abs_nonneg ((p.1 : ℝ) - p.2)) with h0 | h0
    · have : p.1 = p.2 := Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 h0.symm))
      rw [this, sub_self, zero_div, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos h0 γ),
        div_le_iff₀ (Real.rpow_pos_of_pos h0 γ), mul_assoc, ← Real.rpow_add h0,
        sub_add_cancel, Real.rpow_one]
      exact (h _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hc : Continuous fun p : I × I => |(p.1 : ℝ) - p.2| := by fun_prop
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z.1 = z.2
  · have h0 : holderQuot γ f z = 0 := by
      unfold holderQuot
      rw [hz, sub_self, zero_div]
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm hq ?_
    have h1 : Continuous fun p : I × I => max Λ 0 * |(p.1 : ℝ) - p.2| ^ (1 - γ) :=
      continuous_const.mul (hc.rpow_const fun _ => Or.inr (sub_nonneg.2 hγ.le))
    have h2 := h1.tendsto z
    rwa [show max Λ 0 * |(z.1 : ℝ) - z.2| ^ (1 - γ) = 0 by
      rw [hz, sub_self, abs_zero, Real.zero_rpow (sub_pos.2 hγ).ne', mul_zero]] at h2
  · have hpos : 0 < |(z.1 : ℝ) - z.2| :=
      abs_pos.2 (sub_ne_zero.2 fun h' => hz (Subtype.ext h'))
    refine ContinuousAt.div (by fun_prop) ?_ (Real.rpow_pos_of_pos hpos γ).ne'
    exact hc.continuousAt.rpow_const (Or.inl hpos.ne')

lemma norm_toLittleHolder_le {γ B : ℝ} (f : C(I, ℝ)) (hf : IsLittleHolder γ f) (hB : 0 ≤ B)
    (hsup : ∀ x : I, |f x| ≤ B)
    (hh : ∀ x y : I, |f x - f y| ≤ B * |(x : ℝ) - y| ^ γ) : ‖toLittleHolder γ f‖ ≤ B := by
  unfold toLittleHolder
  rw [dite_eq_left hf]
  refine norm_prod_le_iff.2 ⟨(ContinuousMap.norm_le f hB).2 hsup,
    (ContinuousMap.norm_le _ hB).2 fun p => ?_⟩
  show ‖holderQuot γ f p‖ ≤ B
  unfold holderQuot
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) γ)]
  exact div_le_of_le_mul₀ (Real.rpow_nonneg (abs_nonneg _) γ) hB (hh _ _)

/-- A function that vanishes at `0` and is Lipschitz has little Hölder norm at most its
Lipschitz constant. -/
lemma norm_toLittleHolder_le_of_lipschitz {γ B : ℝ} (f : C(I, ℝ)) (hf : IsLittleHolder γ f)
    (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (h0 : f 0 = 0)
    (h : ∀ x y : I, |f x - f y| ≤ B * |(x : ℝ) - y|) : ‖toLittleHolder γ f‖ ≤ B := by
  refine norm_toLittleHolder_le _ hf hB (fun x => ?_) (fun x y => ?_)
  · have h1 := h x 0
    rw [h0, sub_zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg x.2.1] at h1
    exact h1.trans (mul_le_of_le_one_right hB x.2.2)
  · have h1 : |(x : ℝ) - y| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
    exact (h x y).trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (abs_nonneg _) h1 hγ1) hB)

lemma interp_lipschitz (hI : InterpBounds) (n : ℕ) (v : ℕ → ℝ) :
    ∃ Λ : ℝ, ∀ x y : I, |interp n v x - interp n v y| ≤ Λ * |(x : ℝ) - y| :=
  ⟨_, (hI n v (∑ i ∈ Finset.range (n + 1), |v (i + 1) - v i|)).2.1 fun _ hi =>
    Finset.single_le_sum (fun j _ => abs_nonneg (v (j + 1) - v j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩

/-! ### A union bound over at most `n + 1` variables -/

lemma tendsto_measure_of_moments {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) (T : ℕ → Finset ℕ)
    (hT : ∀ n, (T n).card ≤ n + 1) (g : ∀ n, ℕ → Ω n → ℝ) (a B : ℕ → ℝ) (p δ K : ℝ)
    (hp : 0 < p) (hδp : δ * p = 2) (hK : 0 ≤ K)
    (ha : ∀ n, 1 ≤ n → 0 < a n) (hB : ∀ n, 1 ≤ n → 0 ≤ B n)
    (hab : ∀ n : ℕ, 1 ≤ n → B n / a n ≤ K * (n : ℝ) ^ (-δ))
    (hg : ∀ n, 1 ≤ n → ∀ k ∈ T n,
      eLpNorm (g n k) (ENNReal.ofReal p) (P n) ≤ ENNReal.ofReal (B n))
    (hE : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P n, ω ∈ E n → ∃ k ∈ T n, a n ≤ |g n k ω|) :
    Tendsto (fun n => P n (E n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * K ^ p / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have han := ha n hn
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hone : ∀ k ∈ T n, P n {ω | a n ≤ |g n k ω|}
      ≤ ENNReal.ofReal (K ^ p / (n : ℝ) ^ 2) := by
    intro k hk
    have hset : {ω | a n ≤ |g n k ω|} = {ω | ENNReal.ofReal (a n) ≤ ‖g n k ω‖ₑ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
    rw [hset]
    refine (meas_ge_le_mul_pow_eLpNorm_enorm (P n) hq0 ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 han).ne' fun h => (ENNReal.ofReal_ne_top h).elim).trans ?_
    rw [ENNReal.toReal_ofReal hp.le]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow (hg n hn k hk) hp.le) _).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos han, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 han.le),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.2 han.le) (hB n hn)) hp.le,
      inv_mul_eq_div]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow (div_nonneg (hB n hn) han.le) (hab n hn) hp.le).trans_eq ?_
    rw [Real.mul_rpow hK (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le, neg_mul, hδp,
      Real.rpow_neg hn0.le, Real.rpow_two, div_eq_mul_inv]
  have hsub : P n (E n) ≤ P n (⋃ k ∈ T n, {ω | a n ≤ |g n k ω|}) := by
    refine measure_mono_ae ((hE n hn).mono fun ω h hω => ?_)
    obtain ⟨k, hk, h'⟩ := h hω
    exact Set.mem_biUnion hk h'
  refine hsub.trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast (T n).card,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : ((T n).card : ℝ) ≤ 2 * n := by
    have : (T n).card ≤ 2 * n := le_trans (hT n) (by omega)
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right hc
    (div_nonneg (Real.rpow_nonneg hK _) (sq_nonneg _))).trans_eq ?_
  field_simp

/-! ### The two corrections -/

private lemma pow_three_halves {n : ℕ} (hn : 1 ≤ n) {δ γ : ℝ} (h : δ = 1 / 2 - γ) :
    (n : ℝ) ^ γ * n / (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ (-δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (n : ℝ) ^ γ * n = (n : ℝ) ^ (γ + 1) by rw [Real.rpow_add hn0, Real.rpow_one],
    ← Real.rpow_sub hn0, h]
  ring_nf

theorem errorsVanish_of_interpBounds (hI : InterpBounds) : ErrorsVanish := by
  intro Φ β hβ hβ' hB hS hL γ hγ hγ'
  have hγ1 : γ < 1 := by linarith
  have hlh : ∀ (n : ℕ) (v : ℕ → ℝ), IsLittleHolder γ (interp n v) := fun n v => by
    obtain ⟨Λ, hΛ⟩ := interp_lipschitz hI n v
    exact isLittleHolder_of_lipschitz hγ1 _ hΛ
  refine ⟨⟨fun n ω => hlh n _, fun ε hε => ?_⟩, ⟨fun n ω => hlh n _, fun ε hε => ?_⟩⟩
  -- the signs
  · set δ : ℝ := 1 / 2 - γ with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hp : 2 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    obtain ⟨C, hC⟩ := hS.2 (2 / δ) hp
    set C' : ℝ := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set a : ℕ → ℝ := fun n => ε * (n : ℝ) ^ ((3 : ℝ) / 2) / (4 * ((n : ℝ) + 1) ^ γ) with hadef
    have hpow : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ γ := fun n => Real.rpow_pos_of_pos (by positivity) _
    have h32 : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := fun n hn =>
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have ha : ∀ n, 1 ≤ n → 0 < a n := fun n hn =>
      div_pos (mul_pos hε (h32 n hn)) (mul_pos (by norm_num) (hpow n))
    -- the moment of one node
    have hnode : ∀ n, ∀ i ∈ Finset.Icc 1 n,
        MemLp (fun ω => (Φ.M n i ω : ℝ)) (ENNReal.ofReal (2 / δ)) (Φ.P n) ∧
          eLpNorm (fun ω => (Φ.M n i ω : ℝ)) (ENNReal.ofReal (2 / δ)) (Φ.P n)
            ≤ ENNReal.ofReal (C' * ((n : ℝ) + 1)) := by
      intro n i hi
      have h := hC n (Pi.single i 1)
      have h1 : (fun ω => ∑ j ∈ Finset.Icc 1 n, (Pi.single i 1 : ℕ → ℝ) j * (Φ.M n j ω : ℝ))
          = fun ω => (Φ.M n i ω : ℝ) := by
        funext ω
        rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul],
          Pi.single_eq_same, one_mul]
      have h2 : (∑ j ∈ Finset.Icc 1 n, (Pi.single i 1 : ℕ → ℝ) j ^ 2 * m n j) = m n i := by
        rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by
          rw [Pi.single_eq_of_ne hj]; ring, Pi.single_eq_same, one_pow, one_mul]
      rw [h1, h2] at h
      refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have h3 : Real.sqrt (m n i) ≤ (n : ℝ) + 1 := by
        refine (Real.sqrt_le_left (by positivity)).2 ?_
        unfold m
        have h4 : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hi).2
        have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h3 hC0)
    refine tendsto_measure_of_moments Φ.P _ (fun n => Finset.Icc 1 n)
      (fun n => by rw [Nat.card_Icc]; omega) (fun n i ω => (Φ.M n i ω : ℝ)) a
      (fun n => C' * ((n : ℝ) + 1)) (2 / δ) δ (C' * 32 / ε) (div_pos two_pos hδ0)
      (by field_simp) (div_nonneg (mul_nonneg hC0 (by norm_num)) hε.le) ha
      (fun n _ => mul_nonneg hC0 (by positivity)) ?_ (fun n _ i hi => (hnode n i hi).2) ?_
    · intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : ((n : ℝ) + 1) ^ γ ≤ 2 * (n : ℝ) ^ γ := by
        refine (Real.rpow_le_rpow (by positivity) (by linarith : (n : ℝ) + 1 ≤ 2 * n) hγ.le).trans ?_
        rw [Real.mul_rpow zero_le_two hn0.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn0.le _)
        calc (2 : ℝ) ^ γ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ1.le
          _ = 2 := Real.rpow_one _
      have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ γ ≤ (2 * n) * (2 * (n : ℝ) ^ γ) :=
        mul_le_mul (by linarith) h1 (hpow n).le (by positivity)
      rw [← pow_three_halves hn hδ]
      have h3 := h32 n hn
      have h4 : C' * ((n : ℝ) + 1) / a n
          = C' * 4 / ε * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ γ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        simp only [hadef]
        field_simp
      rw [h4]
      have h5 : C' * 32 / ε * ((n : ℝ) ^ γ * n / (n : ℝ) ^ ((3 : ℝ) / 2))
          = C' * 4 / ε * (8 * ((n : ℝ) ^ γ * n)) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        ring
      rw [h5]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        (div_nonneg (mul_nonneg hC0 (by norm_num)) hε.le)) h3.le
      have h6 : 0 ≤ (n : ℝ) ^ γ * n := mul_nonneg (Real.rpow_nonneg hn0.le _) hn0.le
      nlinarith
    · intro n hn
      refine Filter.Eventually.of_forall fun ω hω => ?_
      by_contra hcon
      push Not at hcon
      have h3 := h32 n hn
      set κ : ℝ := a n / (n : ℝ) ^ ((3 : ℝ) / 2) with hκ
      have hκ0 : 0 ≤ κ := div_nonneg (ha n hn).le h3.le
      have hv : ∀ i ≤ n + 1, |(if i ∈ Finset.Icc 1 n then
          (Φ.M n i ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) else 0)| ≤ κ := by
        intro i _
        split_ifs with hi
        · rw [abs_div, abs_of_pos h3]
          exact div_le_div_of_nonneg_right (hcon i hi).le h3.le
        · rwa [abs_zero]
      have h1le : 1 ≤ ((n : ℝ) + 1) ^ γ :=
        Real.one_le_rpow (by have := Nat.cast_nonneg (α := ℝ) n; linarith) hγ.le
      set B : ℝ := 2 * ((n : ℝ) + 1) ^ γ * κ with hBdef
      have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two (hpow n).le) hκ0
      have hκB : κ ≤ B := le_mul_of_one_le_left hκ0 (by linarith)
      have hnorm : ‖toLittleHolder γ (mErr Φ n ω)‖ ≤ B := by
        refine norm_toLittleHolder_le _ (hlh n _) hB0 (fun x => ?_) (fun x y => ?_)
        · exact ((hI n _ κ).1 hv x).trans hκB
        · exact ((hI n _ κ).2.2 hv γ hγ hγ1.le x y).trans_eq (by rw [hBdef])
      have hBε : B = ε / 2 := by
        have := hpow n
        simp only [hBdef, hκ, hadef]
        field_simp
        ring
      have : ε ≤ ‖toLittleHolder γ (mErr Φ n ω)‖ := hω
      linarith
  -- the remainder
  · set δ : ℝ := 1 / 2 - β with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hp : 1 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    obtain ⟨C, hC⟩ := hL (2 / δ) hp
    set C' : ℝ := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set a : ℕ → ℝ := fun n => ε * (n : ℝ) ^ ((3 : ℝ) / 2) / (2 * ((n : ℝ) + 1)) with hadef
    have h32 : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := fun n hn =>
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have ha : ∀ n, 1 ≤ n → 0 < a n := fun n hn =>
      div_pos (mul_pos hε (h32 n hn)) (by positivity)
    have hslope : ∀ n k, k ≤ n →
        MemLp (Φ.D n k) (ENNReal.ofReal (2 / δ)) (Φ.P n) ∧
          eLpNorm (Φ.D n k) (ENNReal.ofReal (2 / δ)) (Φ.P n)
            ≤ ENNReal.ofReal (C' * (n : ℝ) ^ β) := by
      intro n k hk
      have h := (hC n).2.1 k hk
      exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))⟩
    have hmem : ∀ n k : ℕ, k ∈ Finset.range (n + 1) → k ≤ n := fun n k hk =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine tendsto_measure_of_moments Φ.P _ (fun n => Finset.range (n + 1))
      (fun n => (Finset.card_range _).le) (fun n k => Φ.D n k) a
      (fun n => C' * (n : ℝ) ^ β) (2 / δ) δ (C' * 4 / ε) (div_pos two_pos hδ0)
      (by field_simp) (div_nonneg (mul_nonneg hC0 (by norm_num)) hε.le) ha
      (fun n _ => mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
      (fun n _ k hk => (hslope n k (hmem n k hk)).2) ?_
    · intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 := h32 n hn
      rw [← pow_three_halves hn hδ]
      have h4 : C' * (n : ℝ) ^ β / a n
          = C' * 2 / ε * ((n : ℝ) ^ β * ((n : ℝ) + 1)) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        simp only [hadef]
        field_simp
      have h5 : C' * 4 / ε * ((n : ℝ) ^ β * n / (n : ℝ) ^ ((3 : ℝ) / 2))
          = C' * 2 / ε * ((n : ℝ) ^ β * (2 * n)) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        ring
      rw [h4, h5]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn0.le _))
        (div_nonneg (mul_nonneg hC0 (by norm_num)) hε.le)) h3.le
    · intro n hn
      obtain ⟨-, -, -, hae⟩ := hB n
      filter_upwards [hae] with ω h hω
      by_contra hcon
      push Not at hcon
      have h3 := h32 n hn
      set v : ℕ → ℝ := fun i =>
        if i ∈ Finset.Icc 1 n then Φ.R n i ω / (n : ℝ) ^ ((3 : ℝ) / 2) else 0 with hvdef
      -- the remainder vanishes at both ends
      have hu : ∀ i, i ∉ Finset.Icc 1 n → Φ.u n i ω = 0 := fun i hi => (h.1 i hi).1
      have hR0 : Φ.R n 0 ω = 0 := by
        have h0 : Φ.u n 0 ω = 0 := hu 0 (by simp)
        unfold Process.R Process.Y
        rw [h0, Finset.sum_eq_zero fun j _ => by rw [show G n 0 j = 0 by simp [G], zero_mul],
          Finset.sum_eq_zero fun j hj => ?_]
        · simp [m]
        · have hj1 := (Finset.mem_Icc.1 hj).1
          rw [show ArwInterface.a n 0 j = 0 from ?_, zero_mul]
          unfold ArwInterface.a
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp
      have hRn : Φ.R n (n + 1) ω = 0 := by
        have h0 : Φ.u n (n + 1) ω = 0 := hu (n + 1) (by simp)
        unfold Process.R Process.Y
        rw [h0, Finset.sum_eq_zero fun j hj => ?_, Finset.sum_eq_zero fun j hj => ?_]
        · simp [m]
        · have hj2 := (Finset.mem_Icc.1 hj).2
          have hj' : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans hj2 (Nat.le_succ n)
          rw [show ArwInterface.a n (n + 1) j = 0 from ?_, zero_mul]
          unfold ArwInterface.a
          rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.cast_add_one]
          field_simp
          ring
        · have hj' : (j : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast le_trans (Finset.mem_Icc.1 hj).2 (Nat.le_succ n)
          rw [show G n (n + 1) j = 0 from ?_, zero_mul]
          unfold G
          rw [Nat.cast_add_one, max_eq_left hj', sub_self, mul_zero, zero_div]
      have hv : ∀ i ≤ n + 1, v i = Φ.R n i ω / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        intro i hi
        simp only [hvdef]
        split_ifs with hi'
        · rfl
        · rw [Finset.mem_Icc] at hi'
          obtain rfl | rfl : i = 0 ∨ i = n + 1 := by omega
          · rw [hR0, zero_div]
          · rw [hRn, zero_div]
      set κ : ℝ := a n / (n : ℝ) ^ ((3 : ℝ) / 2) with hκ
      have hκ0 : 0 ≤ κ := div_nonneg (ha n hn).le h3.le
      have hinc : ∀ i ≤ n, |v (i + 1) - v i| ≤ κ := by
        intro i hi
        rw [hv (i + 1) (by omega), hv i (by omega), ← sub_div, abs_div, abs_of_pos h3]
        exact div_le_div_of_nonneg_right (hcon i (Finset.mem_range.2 (by omega))).le h3.le
      set B : ℝ := ((n : ℝ) + 1) * κ with hBdef
      have hB0 : 0 ≤ B := mul_nonneg (by positivity) hκ0
      have hlip : ∀ x y : I, |interp n v x - interp n v y| ≤ B * |(x : ℝ) - y| :=
        (hI n v κ).2.1 hinc
      have h00 : interp n v 0 = 0 := by
        show ∑ i ∈ Finset.range (n + 2),
          v i * max 0 (1 - |((n : ℝ) + 1) * ((0 : I) : ℝ) - i|) = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases i with _ | i
        · rw [show v 0 = 0 by simp [hvdef], zero_mul]
        · have : (1 : ℝ) - |((n : ℝ) + 1) * ((0 : I) : ℝ) - ((i + 1 : ℕ) : ℝ)| ≤ 0 := by
            rw [Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, Nat.abs_cast]
            push_cast
            have := Nat.cast_nonneg (α := ℝ) i
            linarith
          rw [max_eq_left this, mul_zero]
      have hnorm : ‖toLittleHolder γ (rErr Φ n ω)‖ ≤ B :=
        norm_toLittleHolder_le_of_lipschitz _ (hlh n _) hγ1.le hB0 h00 hlip
      have hBε : B = ε / 2 := by
        simp only [hBdef, hκ, hadef]
        field_simp
      have : ε ≤ ‖toLittleHolder γ (rErr Φ n ω)‖ := hω
      linarith

end ArwInterface
