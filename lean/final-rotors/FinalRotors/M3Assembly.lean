/-
The assembly of the first cost estimate. The expansion about the
weighted means is summed over the region, and the three products are paid by the two crossed
sums and the sum of the two tail sums.
-/
import FinalRotors.M3Both
import FinalRotors.M0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace M3Assembly

/-- A norm square of a nonzero Gaussian integer is at least one. -/
theorem one_le_NN {q : Z2} (h : 1 ≤ ‖toC q‖) : 1 ≤ NN q := by
  unfold NN
  rw [Complex.normSq_eq_norm_sq]
  exact one_le_pow₀ h

/-- The neighbours of a site of the square of side `L` are in the square of side `L + 2`. -/
theorem box_nbr {c : ℂ} {L : ℝ} {x : Z2} (hx : x ∈ boxAt c L) :
    x ∈ boxAt c (L + 2) ∧ ∀ d, x + step d ∈ boxAt c (L + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun d => ?_⟩
  have b : ∀ i : Fin 2, -1 ≤ ((step d i : ℤ) : ℝ) ∧ ((step d i : ℤ) : ℝ) ≤ 1 := by
    intro i
    have : -1 ≤ step d i ∧ step d i ≤ 1 := by
      revert i
      revert d
      decide
    exact_mod_cast this
  have b0 := b 0
  have b1 := b 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Int.cast_add]
  · linarith [b0.1]
  · linarith [b0.2]
  · linarith [b1.1]
  · linarith [b1.2]

/-- A finite sum of series of nonnegative terms, read in the extended reals. -/
theorem toReal_sum {α : Type*} (Ω : Finset Z2) (f : Z2 → α → ℝ) (hf : ∀ x ∈ Ω, ∀ a, 0 ≤ f x a)
    (hfin : (∑' x : (Ω : Set Z2), ∑' a, ENNReal.ofReal (f x.1 a)) ≠ ⊤) :
    (∑' x : (Ω : Set Z2), ∑' a, ENNReal.ofReal (f x.1 a)).toReal = ∑ x ∈ Ω, ∑' a, f x a := by
  have e : (∑' x : (Ω : Set Z2), ∑' a, ENNReal.ofReal (f x.1 a)) = ∑ x ∈ Ω, ∑' a, ENNReal.ofReal (f x a) :=
    Finset.tsum_subtype Ω fun x => ∑' a, ENNReal.ofReal (f x a)
  rw [e] at hfin ⊢
  rw [ENNReal.toReal_sum fun x hx => ENNReal.sum_ne_top.1 hfin x hx]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ENNReal.tsum_toReal_eq fun a => ENNReal.ofReal_ne_top]
  exact tsum_congr fun a => ENNReal.toReal_ofReal (hf x hx a)

/-- The sum `D` over a finite set, site by site. -/
theorem DsumOf_toReal {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 → Z2 → ℝ) (Ω : Finset Z2)
    (hnn : ∀ x ∈ Ω, ∀ a : Z2 × Z2,
      0 ≤ wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2)
    (hfin : DsumOf T Cst σ s one lam θ loss Ω ≠ ⊤) :
    (DsumOf T Cst σ s one lam θ loss Ω).toReal
      = ∑ x ∈ Ω, ∑' a : Z2 × Z2,
          wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2 :=
  toReal_sum Ω (fun x (a : Z2 × Z2) =>
    wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2) hnn hfin

/-- The sum `C` over a finite set, site by site. -/
theorem CsumOf_toReal {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 × Z2 → Z2 × Z2 → ℝ) (Ω : Finset Z2)
    (hnn : ∀ x ∈ Ω, ∀ ab : (Z2 × Z2) × (Z2 × Z2),
      0 ≤ wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2 * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
        * loss (zetaAt T lam θ x) x ab.1 ab.2 / 2)
    (hfin : CsumOf T Cst σ s one lam θ loss Ω ≠ ⊤) :
    (CsumOf T Cst σ s one lam θ loss Ω).toReal
      = ∑ x ∈ Ω, ∑' ab : (Z2 × Z2) × (Z2 × Z2),
          wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2 * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
            * loss (zetaAt T lam θ x) x ab.1 ab.2 / 2 :=
  toReal_sum Ω (fun x (ab : (Z2 × Z2) × (Z2 × Z2)) =>
    wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2 * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
      * loss (zetaAt T lam θ x) x ab.1 ab.2 / 2) hnn hfin

/-- The pointwise bound on `D - C - T` at one half-edge, after the expansion: the three products. -/
theorem three {E Ee F α αe G BE BP κ σ K2 : ℝ} (hBE0 : 0 ≤ BE) (hBP0 : 0 ≤ BP)
    (hBE : BE ≤ K2) (hBP : BP ≤ K2) (hκ0 : 0 ≤ κ) (hκ : κ ≤ σ ^ 2) (hσ : σ ^ 2 ≤ 1)
    (hY : |F - Ee| ≤ K2 * (σ ^ 2 * BE + κ)) (hZ : |G - αe| ≤ K2 * (σ ^ 2 * BP + κ)) :
    |(E - Ee) * (α - αe) / 2 - (E - F) * ((α - G) / 2)|
      ≤ K2 * σ ^ 2 * (|E - Ee| * BP) + K2 * σ ^ 2 * (|α - αe| * BE) + K2 ^ 2 * σ ^ 2 * (BE * BP)
        + K2 * κ * (|E - Ee| + |α - αe|) + K2 ^ 2 * (2 * K2 + 1) * σ ^ 2 * κ := by
  set e := E - Ee with he
  set a := α - αe with ha
  set Y := F - Ee with hY'
  set Z := G - αe with hZ'
  have hid : e * a / 2 - (E - F) * ((α - G) / 2) = (e * Z + Y * a - Y * Z) / 2 := by
    rw [he, ha, hY', hZ']; ring
  rw [hid]
  have hs0 : 0 ≤ σ ^ 2 := sq_nonneg _
  have h1 : |e * Z| ≤ |e| * (K2 * (σ ^ 2 * BP + κ)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
  have h2 : |Y * a| ≤ K2 * (σ ^ 2 * BE + κ) * |a| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hY (abs_nonneg _)
  have h3 : |Y * Z| ≤ K2 * (σ ^ 2 * BE + κ) * (K2 * (σ ^ 2 * BP + κ)) := by
    rw [abs_mul]; exact mul_le_mul hY hZ (abs_nonneg _) ((abs_nonneg _).trans hY)
  have h4 : (σ ^ 2 * BE + κ) * (σ ^ 2 * BP + κ) ≤ σ ^ 2 * (BE * BP) + (2 * K2 + 1) * σ ^ 2 * κ := by
    have p1 : σ ^ 2 * σ ^ 2 * (BE * BP) ≤ σ ^ 2 * (BE * BP) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs0 hσ) (mul_nonneg hBE0 hBP0)
    have p2 : σ ^ 2 * κ * (BE + BP) ≤ σ ^ 2 * κ * (2 * K2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs0 hκ0)
    have p3 : κ * κ ≤ σ ^ 2 * κ := mul_le_mul_of_nonneg_right hκ hκ0
    linear_combination p1 + p2 + p3
  have h5 : |Y * Z| ≤ K2 ^ 2 * (σ ^ 2 * (BE * BP) + (2 * K2 + 1) * σ ^ 2 * κ) := by
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg K2)
    linear_combination this
  have htri : |e * Z + Y * a - Y * Z| ≤ |e * Z| + |Y * a| + |Y * Z| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_div, abs_two]
  have hpos : 0 ≤ |e * Z| + |Y * a| + |Y * Z| := by positivity
  linear_combination (1 / 2 : ℝ) * htri + (1 / 2 : ℝ) * hpos + h1 + h2 + h5

end M3Assembly

open M3Assembly in
set_option maxHeartbeats 800000 in
theorem cost1Assembly_holds : cost1Assembly := by
  intro hv ht hc hb _hA hu _hl he hr c0 Cu C hc0
  refine ⟨0, fun Cst _ hCst => ?_⟩
  obtain ⟨K1, σ1, hσ1, h1⟩ := hv c0 Cu Cst hc0 hCst
  obtain ⟨K2, σ2, hσ2, h2⟩ := ht c0 Cu Cst C hc0 hCst
  obtain ⟨K3, σ3, hσ3, h3⟩ := hc c0 Cu Cst hc0 hCst
  obtain ⟨K4, σ4, hσ4, h4⟩ := hb c0 Cu hc0
  obtain ⟨CU, _, hu⟩ := hu
  set M1 := max K1 0 with hM1
  set M2 := max K2 0 with hM2
  set M3 := max K3 0 with hM3
  set M4 := max K4 0 with hM4
  have hM10 : 0 ≤ M1 := le_max_right _ _
  have hM20 : 0 ≤ M2 := le_max_right _ _
  have hM30 : 0 ≤ M3 := le_max_right _ _
  have hM40 : 0 ≤ M4 := le_max_right _ _
  set K : ℝ := M1 + 2 * M2 * M3 + M2 ^ 2 * M4 + M2 * M1 + 4 * (M2 ^ 2 * (2 * M2 + 1)) with hK
  set σ₀ : ℝ := min (min σ1 σ2) (min (min σ3 σ4) (min (1 / 2) (1 / (2 * (Cst + 1))))) with hσ₀
  have hσ₀pos : 0 < σ₀ :=
    lt_min (lt_min hσ1 hσ2) (lt_min (lt_min hσ3 hσ4) (lt_min (by norm_num) (by positivity)))
  refine ⟨K, σ₀, hσ₀pos, fun σ hσ hσ' => ?_⟩
  have hle12 : σ₀ ≤ min σ1 σ2 := min_le_left _ _
  have hle34 : σ₀ ≤ min σ3 σ4 := (min_le_right _ _).trans (min_le_left _ _)
  have hlehalf : σ₀ ≤ min (1 / 2) (1 / (2 * (Cst + 1))) := (min_le_right _ _).trans (min_le_right _ _)
  have hσhalf : σ ≤ 1 / 2 := hσ'.trans (hlehalf.trans (min_le_left _ _))
  have hσC : σ ≤ 1 / (2 * (Cst + 1)) := hσ'.trans (hlehalf.trans (min_le_right _ _))
  have hσone : σ ≤ 1 := hσhalf.trans (by norm_num)
  have hs1 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσone
  have hs0 : 0 ≤ σ ^ 2 := sq_nonneg _
  have hCs : Cst * σ ^ 2 ≤ 1 / 2 := by
    have a1 : σ * (2 * (Cst + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hσC
    have a2 : σ ^ 2 ≤ σ := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 hCst
    nlinarith
  obtain ⟨Q1, h1⟩ := h1 σ hσ (hσ'.trans (hle12.trans (min_le_left _ _)))
  obtain ⟨Q2, h2⟩ := h2 σ hσ (hσ'.trans (hle12.trans (min_le_right _ _)))
  obtain ⟨Q3, h3⟩ := h3 σ hσ (hσ'.trans (hle34.trans (min_le_left _ _)))
  obtain ⟨Q4, h4⟩ := h4 σ hσ (hσ'.trans (hle34.trans (min_le_right _ _)))
  refine ⟨max (max (max Q1 Q2) (max Q3 Q4)) 1,
    fun one lam q m hAp hQq T R hUn θ c L hL X hX Ω hΩ s _ F => ?_⟩
  have hQ12 : max Q1 Q2 ≤ ‖toC q‖ := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hQq
  have hQ34 : max Q3 Q4 ≤ ‖toC q‖ := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hQq
  have h1 := h1 one lam q m hAp ((le_max_left _ _).trans hQ12) T R hUn θ _ X hX
  have h2 := h2 one lam q m hAp ((le_max_right _ _).trans hQ12) T R hUn θ s F
  have h3 := h3 one lam q m hAp ((le_max_left _ _).trans hQ34) T R hUn θ c L hL X hX Ω hΩ s
  have h4 := h4 one lam q m hAp ((le_max_right _ _).trans hQ34) T R hUn θ c L hL Ω hΩ
  have hq1 : 1 ≤ ‖toC q‖ := le_trans (le_max_right _ _) hQq
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at hq1
    linarith
  have hN1 : 1 ≤ NN q := one_le_NN hq1
  have hN : 0 < NN q := lt_of_lt_of_le one_pos hN1
  -- the period error
  set κ : ℝ := epsOf lam q m / NN q with hκ
  have heps0 : 0 ≤ epsOf lam q m := norm_nonneg _
  have heps : epsOf lam q m ≤ σ ^ 2 := by
    have a1 := hAp.2.2.2.1
    have a2 : σ ^ 2 * (2 * σ) ≤ σ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) hs0
    have a3 : 2 * σ ^ 3 = σ ^ 2 * (2 * σ) := by ring
    linarith
  have hκ0 : 0 ≤ κ := div_nonneg heps0 hN.le
  have hκσ : κ ≤ σ ^ 2 := (div_le_self heps0 hN1).trans heps
  set n : ℝ := ((boxAt c L).ncard : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hΩn : (Ω.card : ℝ) ≤ n := by
    have := Set.ncard_le_ncard hΩ (boxAt_finite c L)
    rw [Set.ncard_coe_finset] at this
    rw [hn]
    exact_mod_cast this
  have hκn : κ * n ≤ σ ^ 2 * (n / NN q) := by
    have a1 : κ * n = epsOf lam q m * (n / NN q) := by rw [hκ]; ring
    rw [a1]
    exact mul_le_mul_of_nonneg_right heps (div_nonneg hn0 hN.le)
  have hfinX := sumsFinite_holds Cu q m (by linarith) T R hUn X Cst σ hσ hCst hCs
  have hwt : ∀ (s : Scale) (z : ℂ) (k ℓ : Z2), 0 ≤ wt_a Cst σ s one z k ℓ :=
    fun s z k ℓ => ((hu Cst σ hCst hσ hσone hCs s one z).1 k ℓ).1
  -- the summands of `D` and of `C` at a site
  set f : Scale → Z2 → Z2 × Z2 → ℝ := fun s x a =>
    wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * lossF T X lam (zetaAt T lam θ x) x a.1 a.2 with hf
  set g : Z2 → (Z2 × Z2) × (Z2 × Z2) → ℝ := fun x ab =>
    wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2 * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
      * pairF T (zetaAt T lam θ x) x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2 with hg
  -- the sums `D` over `Ω`, site by site
  have hD : ∀ s : Scale,
      (DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω).toReal
          = ∑ x ∈ Ω, ∑' a, f s x a ∧ ∀ x ∈ Ω, 0 ≤ ∑' a, f s x a := by
    intro s
    have hnn : ∀ x ∈ Ω, ∀ a : Z2 × Z2, 0 ≤ f s x a := by
      intro x hx a
      by_cases hk : Compatible a.1 a.2
      swap
      · simp only [hf, M0.wt_eq_zero Cst σ s one (zetaAt T lam θ x) hk, zero_mul, le_refl]
      refine mul_nonneg (hwt _ _ _ _) ?_
      have e : lossF T X lam (zetaAt T lam θ x) x a.1 a.2
          = (∑ d, edgeLoss T X lam (zetaAt T lam θ x) x a.1 a.2 d) / 2 := by
        unfold lossF edgeLoss
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      refine div_nonneg (Finset.sum_nonneg fun d _ => ?_) zero_le_two
      have hxB := box_nbr (hΩ hx)
      obtain ⟨k, hk'⟩ := (he q m hq T _ lam θ X hX x d hxB.1 (hxB.2 d) a.1 a.2 hk).1
      have hk'' : edgeLoss T X lam (zetaAt T lam θ x) x a.1 a.2 d = k := hk'
      rw [hk'']
      exact Nat.cast_nonneg _
    refine ⟨?_, fun x hx => tsum_nonneg (hnn x hx)⟩
    exact DsumOf_toReal T Cst σ s one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω hnn
      (hfinX s one lam θ Ω Ω.finite_toSet).1
  -- the sum `C` over `Ω`
  have hCC : (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) Ω).toReal
      = ∑ x ∈ Ω, ∑' ab, g x ab := by
    refine CsumOf_toReal T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) Ω ?_
      (hfinX s one lam θ Ω Ω.finite_toSet).2.2.1
    intro x _ ab
    by_cases hk : Compatible ab.1.1 ab.1.2
    swap
    · rw [M0.wt_eq_zero Cst σ s one (zetaAt T lam θ x) hk]; simp
    by_cases hk' : Compatible ab.2.1 ab.2.2
    swap
    · rw [M0.wt_eq_zero Cst σ s one (zetaAt T lam θ x) hk']; simp
    exact div_nonneg (mul_nonneg (mul_nonneg (hwt _ _ _ _) (hwt _ _ _ _))
      (M3Both.pairF_nonneg T (zetaAt T lam θ x) x hr hq hk hk')) zero_le_two
  rw [(hD s).1, (hD .thirtytwo).1, hCC]
  set D32 : ℝ := ∑ x ∈ Ω, ∑' a, f .thirtytwo x a with hD32
  have hD320 : 0 ≤ D32 := Finset.sum_nonneg (hD .thirtytwo).2
  have hdens : ∑ x ∈ Ω, dens32 T X Cst σ one lam (zetaAt T lam θ x) x = D32 := rfl
  rw [hdens] at h3
  set G : ℝ := D32 + n / NN q with hG
  have hnN : 0 ≤ n / NN q := div_nonneg hn0 hN.le
  have hG0 : 0 ≤ G := add_nonneg hD320 hnN
  -- abbreviations at the half-edges
  set e : Z2 → Fin 4 → ℝ := fun x d => |stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d| with he'
  set a : Z2 → Fin 4 → ℝ := fun x d => |alphaHalf X x d - altil T Cst σ s one (zetaAt T lam θ x) x d| with ha'
  set BE : Z2 → Fin 4 → ℝ := fun x d => sumBE T (zetaAt T lam θ x) x d with hBE'
  set BP : Z2 → Fin 4 → ℝ := fun x d => sumBP T (zetaAt T lam θ x) x d with hBP'
  have hBE0 : ∀ x d, 0 ≤ BE x d := fun x d =>
    tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hBP0 : ∀ x d, 0 ≤ BP x d := fun x d =>
    tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  -- the two sums of products with a tail sum
  have S1 : ∑ x ∈ Ω, ∑ d : Fin 4, e x d * BP x d ≤ M3 * G := by
    exact h3.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG0)
  have S2 : ∑ x ∈ Ω, ∑ d : Fin 4, a x d * BE x d ≤ M3 * G := by
    exact h3.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG0)
  have S3 : ∑ x ∈ Ω, ∑ d : Fin 4, BE x d * BP x d ≤ M4 * G := by
    refine le_trans h4 ?_
    rw [mul_div_assoc]
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left hD320) hnN hM40
  -- the vertex identity and the differences without tail sums
  have hvx : ∀ x ∈ Ω, _ := fun x hx => h1 x (box_nbr (hΩ hx)).1 (box_nbr (hΩ hx)).2 s
  have S4 : ∑ x ∈ Ω, ∑ d : Fin 4, (e x d + a x d) ≤ M1 * ((Ω.card : ℝ) + D32) := by
    have b : ∀ x ∈ Ω, ∑ d : Fin 4, (e x d + a x d)
        ≤ M1 * (1 + dens32 T X Cst σ one lam (zetaAt T lam θ x) x) := by
      intro x hx
      refine (hvx x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact add_nonneg zero_le_one ((hD .thirtytwo).2 x hx)
    refine (Finset.sum_le_sum b).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hdens]
  -- the expansion
  set P : Z2 → ℝ := fun x => ∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
    * (alphaHalf X x d - altil T Cst σ s one (zetaAt T lam θ x) x d) / 2 with hP
  have T1 : |(∑ x ∈ Ω, ∑' a, f s x a) - (∑ x ∈ Ω, ∑' ab, g x ab) + ∑ x ∈ Ω, P x|
      ≤ M1 * (κ * ((Ω.card : ℝ) + D32)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have b : ∀ x ∈ Ω, _ ≤ M1 * κ * (1 + dens32 T X Cst σ one lam (zetaAt T lam θ x) x) := fun x hx =>
      (hvx x hx).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left K1 0) hκ0) (add_nonneg zero_le_one ((hD .thirtytwo).2 x hx)))
    refine (Finset.sum_le_sum b).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hdens, mul_assoc]
  -- the three products
  have T2 : |(-∑ x ∈ Ω, P x) - F.TsumF X Ω|
      ≤ ∑ x ∈ Ω, ∑ d : Fin 4, (M2 * σ ^ 2 * (e x d * BP x d) + M2 * σ ^ 2 * (a x d * BE x d)
          + M2 ^ 2 * σ ^ 2 * (BE x d * BP x d) + M2 * κ * (e x d + a x d)
          + M2 ^ 2 * (2 * M2 + 1) * σ ^ 2 * κ) := by
    have hid : (-∑ x ∈ Ω, P x) - F.TsumF X Ω
        = -∑ x ∈ Ω, ∑ d : Fin 4, ((stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
              * (alphaHalf X x d - altil T Cst σ s one (zetaAt T lam θ x) x d) / 2
            - (stepVal X.E x d - stepVal F.Et x d) * ((alphaHalf X x d - stepVal F.alt x d) / 2)) := by
      unfold TrialFields.TsumF alphaHalf
      rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hP, alphaHalf]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hid, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    obtain ⟨_, _, hBEK, hBPK, hY, hZ⟩ := h2 x d
    refine three (hBE0 x d) (hBP0 x d) (hBEK.trans (le_max_left _ _)) (hBPK.trans (le_max_left _ _))
      hκ0 hκσ hs1 ?_ ?_
    · exact hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (mul_nonneg hs0 (hBE0 x d)) hκ0))
    · exact hZ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (mul_nonneg hs0 (hBP0 x d)) hκ0))
  -- the sum of the bounds
  have T3 : ∑ x ∈ Ω, ∑ d : Fin 4, (M2 * σ ^ 2 * (e x d * BP x d) + M2 * σ ^ 2 * (a x d * BE x d)
          + M2 ^ 2 * σ ^ 2 * (BE x d * BP x d) + M2 * κ * (e x d + a x d)
          + M2 ^ 2 * (2 * M2 + 1) * σ ^ 2 * κ)
      = M2 * σ ^ 2 * (∑ x ∈ Ω, ∑ d : Fin 4, e x d * BP x d)
        + M2 * σ ^ 2 * (∑ x ∈ Ω, ∑ d : Fin 4, a x d * BE x d)
        + M2 ^ 2 * σ ^ 2 * (∑ x ∈ Ω, ∑ d : Fin 4, BE x d * BP x d)
        + M2 * κ * (∑ x ∈ Ω, ∑ d : Fin 4, (e x d + a x d))
        + 4 * (M2 ^ 2 * (2 * M2 + 1)) * σ ^ 2 * (κ * (Ω.card : ℝ)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- the period error against the main term
  have hκΩ : κ * (Ω.card : ℝ) ≤ σ ^ 2 * (n / NN q) := (mul_le_mul_of_nonneg_left hΩn hκ0).trans hκn
  have hκG : κ * ((Ω.card : ℝ) + D32) ≤ σ ^ 2 * G := by
    rw [hG, mul_add, mul_add, add_comm (σ ^ 2 * D32)]
    exact add_le_add hκΩ (mul_le_mul_of_nonneg_right hκσ hD320)
  have B1 : M2 * σ ^ 2 * (∑ x ∈ Ω, ∑ d : Fin 4, e x d * BP x d) ≤ M2 * σ ^ 2 * (M3 * G) :=
    mul_le_mul_of_nonneg_left S1 (mul_nonneg hM20 hs0)
  have B2 : M2 * σ ^ 2 * (∑ x ∈ Ω, ∑ d : Fin 4, a x d * BE x d) ≤ M2 * σ ^ 2 * (M3 * G) :=
    mul_le_mul_of_nonneg_left S2 (mul_nonneg hM20 hs0)
  have B3 : M2 ^ 2 * σ ^ 2 * (∑ x ∈ Ω, ∑ d : Fin 4, BE x d * BP x d) ≤ M2 ^ 2 * σ ^ 2 * (M4 * G) :=
    mul_le_mul_of_nonneg_left S3 (mul_nonneg (sq_nonneg _) hs0)
  have B4 : M2 * κ * (∑ x ∈ Ω, ∑ d : Fin 4, (e x d + a x d)) ≤ M2 * (M1 * (σ ^ 2 * G)) := by
    refine (mul_le_mul_of_nonneg_left S4 (mul_nonneg hM20 hκ0)).trans ?_
    have := mul_le_mul_of_nonneg_left hκG (mul_nonneg hM20 hM10)
    linear_combination this
  have B5 : 4 * (M2 ^ 2 * (2 * M2 + 1)) * σ ^ 2 * (κ * (Ω.card : ℝ))
      ≤ 4 * (M2 ^ 2 * (2 * M2 + 1)) * σ ^ 2 * G := by
    refine mul_le_mul_of_nonneg_left (hκΩ.trans ?_) (by positivity)
    calc σ ^ 2 * (n / NN q) ≤ 1 * (n / NN q) := mul_le_mul_of_nonneg_right hs1 hnN
      _ ≤ G := by rw [one_mul]; exact le_add_of_nonneg_left hD320
  have B0 : M1 * (κ * ((Ω.card : ℝ) + D32)) ≤ M1 * (σ ^ 2 * G) := mul_le_mul_of_nonneg_left hκG hM10
  have hsplit : ∀ d c t p : ℝ, |d - c - t| ≤ |d - c + p| + |(-p) - t| := by
    intro d c t p
    have : d - c - t = (d - c + p) + ((-p) - t) := by ring
    rw [this]
    exact abs_add_le _ _
  refine (hsplit _ _ _ (∑ x ∈ Ω, P x)).trans ?_
  refine (add_le_add T1 T2).trans ?_
  rw [T3, hK]
  linear_combination B0 + B1 + B2 + B3 + B4 + B5

end FinalRotors

#print axioms FinalRotors.cost1Assembly_holds
