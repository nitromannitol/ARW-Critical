/-
From the shell lemma to the two gaps: the union over the radius `m` (l.199-206 of the text) and the passage from
`m` to the outer radius `R` and to `r` (l.249-251).

`fewVisits_holds`: the `n` sleepers lie at distinct visited sites, so `n ≤ (2R+1)^d`, and the shell lemma is summed
over the integers `m ≥ (n^(1/d)-1)/2`. The sum is bounded by comparison with `∑ m⁻²`.

`deterministic_holds`: `A` is contained in `F`; `m - 1 ≤ R ≤ m`; `r` is at most a constant times `R`, and
`α log x - C log log x` is increasing for large `x`.
-/
import ArwExcursions.Root

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint Filter
open scoped Topology NNReal ENNReal

namespace ArwExcursions

namespace Final

variable {d : ℕ}

/-! ### The outer radius and the number of sites -/

lemma norm_le_outRad {A : Set (Site d)} (hA : A.Finite) {x : Site d} (hx : x ∈ A) : ‖toE d x‖ ≤ outRad d A :=
  le_csSup (hA.image _).bddAbove ⟨x, hx, rfl⟩

lemma outRad_nonneg (A : Set (Site d)) : 0 ≤ outRad d A := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

lemma abs_coord_le (x : Site d) (i : Fin d) : |(x i : ℝ)| ≤ ‖toE d x‖ := by
  have := PiLp.norm_apply_le (toE d x) i
  simpa [toE, Real.norm_eq_abs] using this

lemma ncard_le_outRad {A : Set (Site d)} (hA : A.Finite) : (A.ncard : ℝ) ≤ (2 * outRad d A + 1) ^ d := by
  set N : ℤ := ⌊outRad d A⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (outRad_nonneg A)
  have hsub : A ⊆ ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-N) N : Finset (Site d)) : Set (Site d)) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have h := (abs_coord_le x i).trans (norm_le_outRad hA hx)
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have : -(x i) ≤ N := Int.le_floor.2 (by push_cast; linarith [h.1])
      omega
    · exact Int.le_floor.2 h.2
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset] at hcard
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : ((N + 1 - -N).toNat : ℝ) ≤ 2 * outRad d A + 1 := by
    have h4 : ((N + 1 - -N).toNat : ℤ) = 2 * N + 1 := by omega
    have h3 : ((N + 1 - -N).toNat : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast h4
    have h5 : (N : ℝ) ≤ outRad d A := Int.floor_le _
    rw [h3]
    linarith
  calc (A.ncard : ℝ) ≤ (((N + 1 - -N).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((N + 1 - -N).toNat : ℝ) ^ d := by rw [Nat.cast_pow]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 d

lemma root_le (hd : 1 ≤ d) {A : Set (Site d)} (hA : A.Finite) {n : ℕ} (hn : n ≤ A.ncard) :
    (n : ℝ) ^ ((d : ℝ)⁻¹) ≤ 2 * outRad d A + 1 := by
  have h0 : 0 ≤ 2 * outRad d A + 1 := by linarith [outRad_nonneg A]
  have h1 : (n : ℝ) ≤ (2 * outRad d A + 1) ^ d := le_trans (by exact_mod_cast hn) (ncard_le_outRad hA)
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg n) h1 (inv_nonneg.2 (Nat.cast_nonneg d))
  rwa [Real.pow_rpow_inv_natCast h0 (by omega)] at h2

lemma tendsto_root (hd : 1 ≤ d) : Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ)⁻¹)) atTop atTop :=
  (tendsto_rpow_atTop (inv_pos.2 (Nat.cast_pos.2 (by omega)))).comp tendsto_natCast_atTop_atTop

/-! ### The union over `m` -/

lemma k_mul_exp (hd : 1 ≤ d) {m : ℕ} (hL : 1 ≤ Real.log m) :
    kOf d m * Real.exp (-tOf d m) = (Real.log m) ^ 3 := by
  have hm : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hL
    · exact_mod_cast h
  have hL0 : 0 < Real.log m := by linarith
  have h1 : Real.exp (-tOf d m) = ((m : ℝ) ^ (d - 1))⁻¹ * (Real.log m) ^ ((d : ℝ) + 4) := by
    have h2 : Real.exp (((d : ℝ) - 1) * Real.log m) = (m : ℝ) ^ (d - 1) := by
      have h3 : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
      rw [h3, Real.exp_nat_mul, Real.exp_log hm]
    rw [Real.rpow_def_of_pos hL0, ← h2, ← Real.exp_neg, ← Real.exp_add]
    unfold tOf
    ring_nf
  have hp : (m : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hm _).ne'
  rw [h1, kOf]
  have h4 : (Real.log m) ^ (-(d : ℝ) - 1) * (Real.log m) ^ ((d : ℝ) + 4) = (Real.log m) ^ 3 := by
    rw [← Real.rpow_add hL0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  calc (m : ℝ) ^ (d - 1) * (Real.log m) ^ (-(d : ℝ) - 1) *
        (((m : ℝ) ^ (d - 1))⁻¹ * (Real.log m) ^ ((d : ℝ) + 4))
      = ((m : ℝ) ^ (d - 1) * ((m : ℝ) ^ (d - 1))⁻¹) *
          ((Real.log m) ^ (-(d : ℝ) - 1) * (Real.log m) ^ ((d : ℝ) + 4)) := by ring
    _ = (Real.log m) ^ 3 := by rw [mul_inv_cancel₀ hp, one_mul, h4]

/-- The facts on `m` used for one term of the union. -/
lemma eventually_m (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log m ∧ 0 ≤ tOf d m ∧ 4 ≤ c0 * (Real.log m) ^ 2 := by
  have h1 : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ x : ℝ in atTop, ((d : ℝ) + 4) * Real.log x ≤ x := by
    have hpos : (0 : ℝ) < ((d : ℝ) + 4)⁻¹ := by positivity
    filter_upwards [Real.isLittleO_log_id_atTop.def hpos, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
    have h3 := (le_abs_self _).trans hx
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
    linarith
  filter_upwards [h1.eventually h2, h1.eventually_ge_atTop (max 1 (4 / c0))] with m hm hm'
  have hL : 1 ≤ Real.log m := (le_max_left _ _).trans hm'
  have h4 : 4 / c0 ≤ Real.log m := (le_max_right _ _).trans hm'
  rw [div_le_iff₀ hc0] at h4
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hL, ?_, ?_⟩
  · have h5 : Real.log m ≤ ((d : ℝ) - 1) * Real.log m := le_mul_of_one_le_left (by linarith) (by linarith)
    unfold tOf
    linarith
  · have h6 : Real.log m ≤ (Real.log m) ^ 2 := by nlinarith
    nlinarith

end Final

open Final

/-- Union over the radius `m` of the shell lemma. -/
theorem fewVisits_holds : FewVisitsPiece := by
  intro stab hshell d lam hd hlam
  obtain ⟨c0, hc0, hS⟩ := hshell d lam (by omega) hlam
  have hd1 : 1 ≤ d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hsum : Summable fun m : ℕ => (((m : ℝ)) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 (by norm_num)
  set S : ℝ := ∑' m : ℕ, (((m : ℝ)) ^ 2)⁻¹ with hSdef
  refine ⟨c0 / (32 * (d : ℝ) ^ 3), by positivity, ?_⟩
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (eventually_m hd hc0)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [(tendsto_root hd1).eventually_ge_atTop (max 2 (2 * (M0 : ℝ) + 1)),
    hlog.eventually_ge_atTop (max (max 1 (2 * d * Real.log 4)) (32 * (d : ℝ) ^ 3 * S / c0)),
    eventually_ge_atTop 1] with n hroot hln hn1
  set ρ : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹) with hρ
  set M : ℕ := ⌈(ρ - 1) / 2⌉₊ with hM
  have hρ2 : 2 ≤ ρ := (le_max_left _ _).trans hroot
  have hρM : 2 * (M0 : ℝ) + 1 ≤ ρ := (le_max_right _ _).trans hroot
  have hMge : (ρ - 1) / 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hMM0 : M0 ≤ M := by
    have : (M0 : ℝ) ≤ (M : ℝ) := le_trans (by linarith) hMge
    exact_mod_cast this
  -- one term
  set B : ℕ → Set (Site d → ℕ → Instr d) := fun m =>
    {ins | (visited d n ins).Finite ∧ outRad d (visited d n ins) ≤ (m : ℝ) ∧
      ⌈kOf d m⌉₊ ≤ (visited d n ins ∩ shell d lam m (tOf d m)).ncard} with hB
  set e : ℝ := Real.exp (-(c0 / 2) * (Real.log M) ^ 3) with he
  have hterm : ∀ j : ℕ, instrMeasure d lam (B (M + j))
      ≤ ENNReal.ofReal e * ENNReal.ofReal ((((M + j : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro j
    obtain ⟨hL, ht, hc⟩ := hM0 (M + j) (by omega)
    refine (hS n ((M + j : ℕ) : ℝ) (tOf d (M + j)) ht ⌈kOf d (M + j)⌉₊).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : (0 : ℝ) < ((M + j : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (M + j) with h | h
      · rw [h] at hL; norm_num at hL
      · exact_mod_cast h
    have hinv : ((((M + j : ℕ) : ℝ)) ^ 2)⁻¹ = Real.exp (-(2 * Real.log ((M + j : ℕ) : ℝ))) := by
      have h2 : Real.exp (2 * Real.log ((M + j : ℕ) : ℝ)) = (((M + j : ℕ) : ℝ)) ^ 2 := by
        have h3 := Real.exp_nat_mul (Real.log ((M + j : ℕ) : ℝ)) 2
        rw [Real.exp_log hm] at h3
        exact_mod_cast h3
      rw [Real.exp_neg, h2]
    rw [hinv, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hMpos : 0 < M := by
      have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by linarith) hMge
      exact_mod_cast this
    have hLM : Real.log M ≤ Real.log ((M + j : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.2 hMpos) (by exact_mod_cast Nat.le_add_right M j)
    have hLM0 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
    have hcube := pow_le_pow_left₀ hLM0 hLM 3
    have hk := k_mul_exp hd1 hL
    have hceil : kOf d (M + j) ≤ (⌈kOf d (M + j)⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (Real.log ((M + j : ℕ) : ℝ)) ^ 3 ≤ (⌈kOf d (M + j)⌉₊ : ℝ) * Real.exp (-tOf d (M + j)) := by
      rw [← hk]; exact mul_le_mul_of_nonneg_right hceil (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    set L := Real.log ((M + j : ℕ) : ℝ) with hLdef
    have h3 : 4 * L ≤ c0 * L ^ 3 := by
      have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ L)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left hcube (by linarith : (0 : ℝ) ≤ c0 / 2)
    nlinarith
  -- the bad set
  have hnull : instrMeasure d lam
      {ins | ¬((visited d n ins).Finite ∧ (∀ x, odometer d (source d n ins) x ≠ ⊤) ∧
        n ≤ (visited d n ins).ncard)} = 0 := ae_iff.1 (stab d lam hd1 hlam n)
  have hsub : {ins | ¬FewOK d lam n ins} ⊆
      {ins | ¬((visited d n ins).Finite ∧ (∀ x, odometer d (source d n ins) x ≠ ⊤) ∧
        n ≤ (visited d n ins).ncard)} ∪ ⋃ j : ℕ, B (M + j) := by
    intro ins hbad
    by_cases hg : (visited d n ins).Finite ∧ (∀ x, odometer d (source d n ins) x ≠ ⊤) ∧
        n ≤ (visited d n ins).ncard
    swap
    · exact Or.inl hg
    obtain ⟨hfin, -, hcard⟩ := hg
    refine Or.inr (Set.mem_iUnion.2 ?_)
    have hR := root_le hd1 hfin hcard
    have hMm : M ≤ ⌈outRad d (visited d n ins)⌉₊ := Nat.ceil_mono (by rw [← hρ] at hR; linarith)
    refine ⟨⌈outRad d (visited d n ins)⌉₊ - M, ?_⟩
    rw [Nat.add_sub_cancel' hMm]
    refine ⟨hfin, Nat.le_ceil _, Nat.ceil_le.2 ?_⟩
    by_contra h
    exact hbad ⟨hfin, hcard, not_le.1 h⟩
  have htail : ∑' j : ℕ, ENNReal.ofReal ((((M + j : ℕ) : ℝ)) ^ 2)⁻¹ ≤ ENNReal.ofReal S := by
    rw [hSdef, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
    exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective M)
      (fun m : ℕ => ENNReal.ofReal (((m : ℝ)) ^ 2)⁻¹)
  have hbound : instrMeasure d lam {ins | ¬FewOK d lam n ins} ≤ ENNReal.ofReal (e * S) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, zero_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hterm).trans ?_)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right htail _
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  -- from `log M` to `log n`
  set ℓ : ℝ := Real.log n with hℓ
  have hℓ1 : 1 ≤ ℓ := ((le_max_left _ _).trans (le_max_left _ _)).trans hln
  have hℓ4 : 2 * d * Real.log 4 ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ _)).trans hln
  have hℓS : 32 * (d : ℝ) ^ 3 * S / c0 ≤ ℓ := (le_max_right _ _).trans hln
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hρ0 : 0 < ρ := by linarith
  have hlogρ : Real.log ρ = (d : ℝ)⁻¹ * ℓ := Real.log_rpow hn0 _
  have hρ4 : ρ / 4 ≤ (M : ℝ) := le_trans (by linarith) hMge
  have hlogM : ℓ / (2 * d) ≤ Real.log M := by
    have h1 := Real.log_le_log (by positivity) hρ4
    rw [Real.log_div hρ0.ne' (by norm_num), hlogρ] at h1
    have h2 : Real.log 4 ≤ ℓ / (2 * d) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (d : ℝ)⁻¹ * ℓ = ℓ / (2 * d) + ℓ / (2 * d) := by
      field_simp
      ring
    linarith
  have hcube := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ℓ / (2 * d)) hlogM 3
  have h8 : (ℓ / (2 * d)) ^ 3 = ℓ ^ 3 / (8 * (d : ℝ) ^ 3) := by ring
  set a : ℝ := c0 * ℓ ^ 3 / (32 * (d : ℝ) ^ 3) with ha
  have hSa : S ≤ a := by
    have h1 : ℓ ≤ ℓ ^ 3 := le_self_pow₀ hℓ1 (by norm_num)
    rw [div_le_iff₀ hc0] at hℓS
    rw [ha, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith
  have hSexp : S ≤ Real.exp a := hSa.trans (by linarith [Real.add_one_le_exp a])
  have he2 : e ≤ Real.exp (-(2 * a)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hcube (by linarith : (0 : ℝ) ≤ c0 / 2)
    have h2 : c0 / 2 * (ℓ / (2 * d)) ^ 3 = 2 * a := by rw [h8, ha]; ring
    linarith
  have hS0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  calc e * S ≤ Real.exp (-(2 * a)) * Real.exp a := mul_le_mul he2 hSexp hS0 (Real.exp_pos _).le
    _ = Real.exp (-(c0 / (32 * (d : ℝ) ^ 3)) * ℓ ^ 3) := by
      rw [← Real.exp_add, ha]; ring_nf

namespace Final

/-! ### From `m` to `R` and `r` -/

lemma log_sub_mono {α C x y : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hx1 : 1 ≤ Real.log x) (hxC : C / α ≤ Real.log x)
    (hx0 : 0 < x) (hxy : x ≤ y) :
    α * Real.log x - C * Real.log (Real.log x) ≤ α * Real.log y - C * Real.log (Real.log y) := by
  have hL0 : 0 < Real.log x := by linarith
  have hxy' : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hy0 : 0 < Real.log y := by linarith
  have h1 : Real.log (Real.log y) - Real.log (Real.log x) ≤ (Real.log y - Real.log x) / Real.log x := by
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hL0)
    rw [Real.log_div hy0.ne' hL0.ne'] at this
    rw [sub_div, div_self hL0.ne']
    exact this
  have h2 : C / Real.log x ≤ α := by
    rw [div_le_iff₀ hL0]
    rw [div_le_iff₀ hα] at hxC
    linarith
  have h3 : C * (Real.log (Real.log y) - Real.log (Real.log x)) ≤ α * (Real.log y - Real.log x) := by
    calc _ ≤ C * ((Real.log y - Real.log x) / Real.log x) := mul_le_mul_of_nonneg_left h1 hC
      _ = (C / Real.log x) * (Real.log y - Real.log x) := by ring
      _ ≤ α * (Real.log y - Real.log x) := mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith

/-- A bound with `log m` gives the bounds with `log r` and `log R`. -/
lemma gap_of_m {α Cg G C K R r v m : ℝ} (hα : 0 < α) (hG0 : 0 ≤ G) (hCg : Cg ≤ G) (hK : 1 ≤ K)
    (hC : 2 * G + 1 + α * Real.log K ≤ C) (hRm : R ≤ m) (hmR : m ≤ R + 1) (hr0 : 0 < r) (hrK : r ≤ K * R)
    (hT1 : Real.exp 1 ≤ Real.log (r / K)) (hT2 : (2 * G + 1) / α ≤ Real.log (r / K))
    (hg : α * Real.log m - Cg * Real.log (Real.log m) ≤ m - v) :
    α * Real.log r - C * Real.log (Real.log r) ≤ R - v ∧
      α * Real.log R - C * Real.log (Real.log R) ≤ R - v := by
  have hK0 : 0 < K := by linarith
  set x : ℝ := r / K with hx
  have hx0 : 0 < x := div_pos hr0 hK0
  have hxR : x ≤ R := by rw [hx, div_le_iff₀ hK0]; linarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx1 : 1 ≤ Real.log x := by linarith
  have hR2 : 2 ≤ R := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    linarith
  have hR0 : 0 < R := by linarith
  have hlogxR : Real.log x ≤ Real.log R := Real.log_le_log hx0 hxR
  have heR : Real.exp 1 ≤ Real.log R := hT1.trans hlogxR
  have hLR0 : 0 < Real.log R := by linarith
  have hllR : 1 ≤ Real.log (Real.log R) := by
    have := Real.log_le_log (Real.exp_pos 1) heR
    rwa [Real.log_exp] at this
  have hm0 : 0 < m := by linarith
  have hlogm : Real.log R ≤ Real.log m := Real.log_le_log hR0 hRm
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogm2 : Real.log m ≤ 2 * Real.log R := by
    have h1 := Real.log_le_log hm0 (show m ≤ 2 * R by linarith)
    rw [Real.log_mul (by norm_num) hR0.ne'] at h1
    linarith
  have hllm : Real.log (Real.log m) ≤ 2 * Real.log (Real.log R) := by
    have h1 := Real.log_le_log (by linarith) hlogm2
    rw [Real.log_mul (by norm_num) hLR0.ne'] at h1
    linarith
  have hllm0 : 0 ≤ Real.log (Real.log m) := Real.log_nonneg (by linarith)
  have hR : α * Real.log R - (2 * G + 1) * Real.log (Real.log R) ≤ R - v := by
    have h1 := mul_le_mul_of_nonneg_left hlogm hα.le
    have h2 : Cg * Real.log (Real.log m) ≤ G * (2 * Real.log (Real.log R)) :=
      (mul_le_mul_of_nonneg_right hCg hllm0).trans (mul_le_mul_of_nonneg_left hllm hG0)
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hαK : 0 ≤ α * Real.log K := mul_nonneg hα.le hlogK
  have hlogx : Real.log x = Real.log r - Real.log K := Real.log_div hr0.ne' hK0.ne'
  have hxr : Real.log x ≤ Real.log r := by linarith
  have hllx : Real.log (Real.log x) ≤ Real.log (Real.log r) := Real.log_le_log (by linarith) hxr
  have hllr : 1 ≤ Real.log (Real.log r) := by
    have := Real.log_le_log (Real.exp_pos 1) (hT1.trans hxr)
    rwa [Real.log_exp] at this
  constructor
  · have hmono := log_sub_mono hα (by linarith : (0 : ℝ) ≤ 2 * G + 1) hx1 hT2 hx0 hxR
    have h1 := mul_le_mul_of_nonneg_left hllx (by linarith : (0 : ℝ) ≤ 2 * G + 1)
    have h2 : α * Real.log K ≤ α * Real.log K * Real.log (Real.log r) := le_mul_of_one_le_right hαK hllr
    have h3 := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ Real.log (Real.log r))
    have h4 : α * Real.log x = α * Real.log r - α * Real.log K := by rw [hlogx]; ring
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right (show 2 * G + 1 ≤ C by linarith)
      (by linarith : (0 : ℝ) ≤ Real.log (Real.log R))
    linarith

lemma ballVol_pos (d : ℕ) : 0 < ballVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E d) one_pos).ne' measure_ball_lt_top.ne

end Final

/-- From `m` to `R` and `r`. -/
theorem deterministic_holds : DeterministicPiece := by
  intro hrate hgeom d lam hd hlam hrho _
  obtain ⟨Cg, m0, hGeo⟩ := hgeom d lam hd hlam
  obtain ⟨hbs, hbb⟩ := hrate d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set α1 : ℝ := ((d : ℝ) - 1) * bStar d lam with hα1
  set α2 : ℝ := ((d : ℝ) - 1) * bBar d lam with hα2
  have h1pos : 0 < α1 := mul_pos (by linarith) hbs
  have h2pos : 0 < α2 := mul_pos (by linarith) hbb
  set G : ℝ := max Cg 0 with hGdef
  have hG0 : 0 ≤ G := le_max_right _ _
  set ρ : ℝ := (rhoC d lam : ℝ) * ballVol d with hρ
  have hρ0 : 0 < ρ := mul_pos (by exact_mod_cast hrho) (ballVol_pos d)
  set w : ℝ := ρ ^ ((d : ℝ)⁻¹) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hρ0 _
  set K : ℝ := max 1 (3 / w) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  set T : ℝ := max (Real.exp 1) (max ((2 * G + 1) / α1) ((2 * G + 1) / α2)) with hT
  set C : ℝ := 2 * G + 1 + (α1 + α2) * Real.log K with hC
  have hrtop : Tendsto (fun n : ℕ => ((n : ℝ) / ρ) ^ ((d : ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 (Nat.cast_pos.2 (by omega)))).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hρ0)
  refine ⟨C, ?_⟩
  apply eventually_atTop.1
  filter_upwards [(Real.tendsto_log_atTop.comp hrtop).eventually_ge_atTop (T + Real.log K),
    hrtop.eventually_ge_atTop 1,
    (tendsto_root hd1).eventually_ge_atTop (2 * max (m0 : ℝ) 1 + 1)] with n hlr hr1 hroot
  intro ins hok
  obtain ⟨hfin, hcard, hfew⟩ := hok
  unfold Good
  set A := visited d n ins with hA
  set r : ℝ := ((n : ℝ) / ρ) ^ ((d : ℝ)⁻¹) with hr
  have hr0 : 0 < r := by linarith
  set R := outRad d A with hR
  have hroot' := root_le hd1 hfin hcard
  rw [← hR] at hroot'
  have hRm0 : max (m0 : ℝ) 1 ≤ R := by linarith
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hRm0
  set m : ℕ := ⌈R⌉₊ with hm
  have hRm : R ≤ (m : ℝ) := Nat.le_ceil _
  have hmR : (m : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hm0 : m0 ≤ m := by
    have : (m0 : ℝ) ≤ (m : ℝ) := ((le_max_left _ _).trans hRm0).trans hRm
    exact_mod_cast this
  obtain ⟨hFfin, hI, hV⟩ := hGeo m hm0 A hfin hRm hfew
  set F := filled d A with hF
  have hAF : A ⊆ F := fun x hx => Or.inl hx
  have hFc : (Fᶜ).Nonempty := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact hFfin.infinite_compl.nonempty
  have hIAF : inRad d A ≤ inRad d F := by
    refine csInf_le_csInf ⟨0, ?_⟩ (hFc.image _) (Set.image_mono (Set.compl_subset_compl.2 hAF))
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg _
  have hvAF : volRad d A ≤ volRad d F := by
    refine Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (ballVol_pos d).le) ?_
      (inv_nonneg.2 (Nat.cast_nonneg d))
    exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard hAF hFfin) (ballVol_pos d).le
  have hrK : r ≤ K * R := by
    have h1 : r = (n : ℝ) ^ ((d : ℝ)⁻¹) / w := Real.div_rpow (Nat.cast_nonneg n) hρ0.le _
    have h2 : r ≤ 3 / w * R := by
      rw [h1, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hw0.le
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hTx : T ≤ Real.log (r / K) := by
    rw [Real.log_div hr0.ne' (by linarith : K ≠ 0)]
    have : T + Real.log K ≤ Real.log r := hlr
    linarith
  have hC1 : 2 * G + 1 + α1 * Real.log K ≤ C := by
    have := mul_nonneg h2pos.le hlogK
    rw [hC]; linarith
  have hC2 : 2 * G + 1 + α2 * Real.log K ≤ C := by
    have := mul_nonneg h1pos.le hlogK
    rw [hC]; linarith
  have g1 := gap_of_m (v := inRad d F) (m := (m : ℝ)) h1pos hG0 (le_max_left Cg 0) hK1 hC1 hRm hmR hr0 hrK
    ((le_max_left _ _).trans hTx) (((le_max_left _ _).trans (le_max_right _ _)).trans hTx) hI
  have g2 := gap_of_m (v := volRad d F) (m := (m : ℝ)) h2pos hG0 (le_max_left Cg 0) hK1 hC2 hRm hmR hr0 hrK
    ((le_max_left _ _).trans hTx) (((le_max_right _ _).trans (le_max_right _ _)).trans hTx) hV
  exact ⟨hfin, hFfin, by linarith, by linarith, g1.1, g2.1, g1.2, g2.2⟩

end ArwExcursions

#print axioms ArwExcursions.fewVisits_holds
#print axioms ArwExcursions.deterministic_holds
