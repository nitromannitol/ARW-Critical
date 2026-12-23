/-
Point (iii) of the geometry of excursions (l.241-247): the inner radius.

The text compares volumes over a cap around a coordinate vector. Here the same layer over the same cap is
counted in lattice points: each `v` in a box of side about `m / log m` in the last `d - 1` coordinates gives one
site `(x₀, v)` with `s ≤ |x| < s + 1`, where `s = m - t b_* + C₀`. If all these sites belonged to the set, there
would be at least `(m / log m)^(d-1)` of its sites in the shell, and it has at most `C₁ m^(d-1) (log m)^(-d)`.
-/
import ArwExcursions.GeometryPoints

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint Filter
open scoped Topology NNReal

namespace ArwExcursions

namespace InnerRadius

lemma norm_sq {d : ℕ} (x : Site d) : ‖toE d x‖ ^ 2 = ∑ k, (x k : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [toE]

/-- The direction of a site near the first axis. -/
lemma dir_near_axis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x e : F} (hx : x ≠ 0) {δ : ℝ}
    (h : ‖x - ‖x‖ • e‖ ≤ δ) : ‖‖x‖⁻¹ • x - e‖ ≤ δ / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e1 : ‖x‖⁻¹ • x - e = ‖x‖⁻¹ • (x - ‖x‖ • e) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [e1, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  gcongr

/-- A lattice point in the layer `s ≤ |x| < s + 1` over `v`. -/
lemma layer_point {n : ℕ} (v : Fin n → ℤ) {s : ℝ} (hs : 1 ≤ s) (hv : ∑ k, (v k : ℝ) ^ 2 ≤ (s / 2) ^ 2) :
    ∃ x0 : ℤ, s ≤ ‖toE (n + 1) (Fin.cons x0 v)‖ ∧ ‖toE (n + 1) (Fin.cons x0 v)‖ < s + 1 ∧
      ‖toE (n + 1) (Fin.cons x0 v) -
          ‖toE (n + 1) (Fin.cons x0 v)‖ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ ^ 2
        ≤ 2 * ∑ k, (v k : ℝ) ^ 2 := by
  set q : ℝ := ∑ k, (v k : ℝ) ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw0 : 0 ≤ s ^ 2 - q := by nlinarith
  set w : ℝ := Real.sqrt (s ^ 2 - q) with hw
  have hwsq : w ^ 2 = s ^ 2 - q := Real.sq_sqrt hw0
  have hwnn : 0 ≤ w := Real.sqrt_nonneg _
  have hws : w ≤ s := by nlinarith
  refine ⟨⌈w⌉, ?_⟩
  set a : ℝ := ((⌈w⌉ : ℤ) : ℝ) with ha
  have h1 : w ≤ a := Int.le_ceil _
  have h2 : a < w + 1 := Int.ceil_lt_add_one _
  set x : Site (n + 1) := Fin.cons ⌈w⌉ v with hx
  set y := toE (n + 1) x with hy
  have hy2 : ‖y‖ ^ 2 = a ^ 2 + q := by
    rw [hy, norm_sq, Fin.sum_univ_succ]
    simp [hx, hq, ha]
  have hyn : 0 ≤ ‖y‖ := norm_nonneg _
  have hlo : s ≤ ‖y‖ := by nlinarith
  have hhi : ‖y‖ < s + 1 := by nlinarith
  refine ⟨hlo, hhi, ?_⟩
  have hay : a ≤ ‖y‖ := by nlinarith
  have hfirst : (‖y‖ - a) ^ 2 ≤ q := by nlinarith
  have hsq : ‖y - ‖y‖ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ ^ 2 = (a - ‖y‖) ^ 2 + q := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [hy, toE, hx, hq, ha, Fin.succ_ne_zero]
  rw [hsq]
  nlinarith

/-- The conditions on `m` which are used; they hold for every large `m`. -/
lemma large (d : ℕ) (hd : 2 ≤ d) (b C0 C1 : ℝ) (hb : 0 < b) : ∀ᶠ m : ℕ in atTop,
    1 ≤ Real.log m ∧ C1 < Real.log m ∧ 4 * (d : ℝ) ≤ Real.log m ∧ C0 + 1 ≤ tOf d m * b ∧
      tOf d m ≤ ((d : ℝ) - 1) * Real.log m ∧ 0 ≤ tOf d m ∧ tOf d m * b ≤ (m : ℝ) / 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc1 : (0 : ℝ) < 1 / (2 * ((d : ℝ) + 4)) := by positivity
  have hc2 : (0 : ℝ) < 1 / (2 * (((d : ℝ) - 1) * b + 1)) := by
    have : 0 < ((d : ℝ) - 1) * b := mul_pos (by linarith) hb
    positivity
  have hLL := hL.eventually (Real.isLittleO_log_id_atTop.bound hc1)
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Real.isLittleO_log_id_atTop.bound hc2)
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_gt_atTop C1, hL.eventually_ge_atTop (4 * (d : ℝ)),
    hL.eventually_ge_atTop (2 * (C0 + 1) / b), hLL, hm] with m h1 h2 h3 h4 h5 h6
  have hll : 0 ≤ Real.log (Real.log m) := Real.log_nonneg h1
  have h5' : Real.log (Real.log m) ≤ 1 / (2 * ((d : ℝ) + 4)) * Real.log m := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hll, abs_of_nonneg (zero_le_one.trans h1)] using h5
  have h7 : ((d : ℝ) + 4) * Real.log (Real.log m) ≤ Real.log m / 2 := by
    have := mul_le_mul_of_nonneg_left h5' (show (0 : ℝ) ≤ (d : ℝ) + 4 by positivity)
    refine this.trans_eq ?_
    field_simp
  have ht : tOf d m = ((d : ℝ) - 1) * Real.log m - ((d : ℝ) + 4) * Real.log (Real.log m) := rfl
  have htlo : Real.log m / 2 ≤ tOf d m := by
    have : Real.log m ≤ ((d : ℝ) - 1) * Real.log m := le_mul_of_one_le_left (by linarith) (by linarith)
    rw [ht]; linarith
  have hthi : tOf d m ≤ ((d : ℝ) - 1) * Real.log m := by
    have : 0 ≤ ((d : ℝ) + 4) * Real.log (Real.log m) := mul_nonneg (by positivity) hll
    rw [ht]; linarith
  have ht0 : 0 ≤ tOf d m := by linarith
  refine ⟨h1, h2, h3, ?_, hthi, ht0, ?_⟩
  · have : 2 * (C0 + 1) ≤ Real.log m * b := (div_le_iff₀ hb).1 h4
    nlinarith
  · have hmnn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h6' : Real.log m ≤ 1 / (2 * (((d : ℝ) - 1) * b + 1)) * (m : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1), abs_of_nonneg hmnn] using h6
    have hA : 0 ≤ ((d : ℝ) - 1) * b := mul_nonneg (by linarith) hb.le
    have h8 : Real.log m * (2 * (((d : ℝ) - 1) * b + 1)) ≤ m := by
      rw [one_div, inv_mul_eq_div] at h6'
      exact (le_div_iff₀ (by linarith)).1 h6'
    have h9 := mul_le_mul_of_nonneg_right hthi hb.le
    nlinarith

end InnerRadius

open InnerRadius in
set_option maxHeartbeats 800000 in
theorem inner_holds : InnerPiece := by
  intro root lip d lam hd hlam C1
  obtain ⟨⟨K, hK⟩, haxis⟩ := lip d lam (by omega) hlam
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set e0 : E (n + 1) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) with he0
  have he0n : ‖e0‖ = 1 := by simp [he0]
  set b := bStar (n + 1) lam with hbdef
  have hb0 : bRate (n + 1) lam e0 = b := haxis 0
  have hbpos : 0 < b := by
    obtain ⟨⟨amax, h⟩, -⟩ := root (n + 1) lam (by omega) hlam
    rw [← hb0]
    exact inv_pos.2 (h e0 he0n).1
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hD
  have hD2 : (2 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd
  set C0 : ℝ := 4 * K' * D ^ 2 with hC0
  have hC00 : 0 ≤ C0 := by positivity
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (large (n + 1) hd b C0 C1 hbpos)
  refine ⟨C0 + 1, m0, fun m hm F hF => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm0 m hm
  rw [← hD] at h3 h5
  obtain ⟨hFfin, -, hFcard⟩ := hF
  set L := Real.log m with hL
  set t := tOf (n + 1) m with htdef
  have hLpos : 0 < L := by linarith
  have hmpos : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [hL, h] at h1; norm_num at h1
    · exact_mod_cast h
  set s : ℝ := m - t * b + C0 with hs
  have hshalf : (m : ℝ) / 2 ≤ s := by rw [hs]; linarith
  have hspos : 0 < s := by linarith
  have hLm : L ≤ m := by
    have := Real.log_le_sub_one_of_pos hmpos
    rw [← hL] at this
    linarith
  have hs1 : 1 ≤ s := by
    have : (8 : ℝ) ≤ m := by linarith
    linarith
  by_contra hcon
  have hin : s + 1 < inRad (n + 1) F := by
    have := not_lt.1 (fun h => hcon (le_of_lt h) : ¬ inRad (n + 1) F < m - t * bStar (n + 1) lam + (C0 + 1))
    rcases lt_or_eq_of_le this with h | h
    · rw [hs, hbdef]; linarith
    · exact absurd (le_of_eq h.symm) hcon
  -- every site of norm below `s + 1` belongs to `F`
  have hmem : ∀ x : Site (n + 1), ‖toE (n + 1) x‖ < s + 1 → x ∈ F := by
    intro x hx
    by_contra hxF
    have : inRad (n + 1) F ≤ ‖toE (n + 1) x‖ :=
      csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg _⟩ ⟨x, hxF, rfl⟩
    linarith
  set R : ℝ := m / L with hR
  have hR0 : 0 ≤ R := by positivity
  set N : ℤ := ⌊R⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 hR0
  set box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-N) N) with hbox
  have hboxsum : ∀ v ∈ box, ∑ k, (v k : ℝ) ^ 2 ≤ D * R ^ 2 := by
    intro v hv
    have hk : ∀ k, (v k : ℝ) ^ 2 ≤ R ^ 2 := by
      intro k
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hv k)
      have hNR : (N : ℝ) ≤ R := Int.floor_le _
      have a1 : (-(N : ℝ)) ≤ v k := by exact_mod_cast this.1
      have a2 : (v k : ℝ) ≤ N := by exact_mod_cast this.2
      exact sq_le_sq' (by linarith) (by linarith)
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hD]; exact_mod_cast Nat.le_succ n
  have hRs : D * R ^ 2 ≤ (s / 2) ^ 2 := by
    have h16 : 16 * D * R ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hRL : R * L = m := div_mul_cancel₀ _ hLpos.ne'
      have h16' : 16 * D ≤ L ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h16' (sq_nonneg R)
      rw [← hRL]; nlinarith
    nlinarith
  -- one site of `F` in the shell for every `v` in the box
  have hpt : ∀ v ∈ box, ∃ x0 : ℤ, (Fin.cons x0 v : Site (n + 1)) ∈ F ∩ shell (n + 1) lam m t := by
    intro v hv
    obtain ⟨x0, hlo, hhi, hax⟩ := layer_point v hs1 ((hboxsum v hv).trans hRs)
    refine ⟨x0, hmem _ hhi, ?_⟩
    set x : Site (n + 1) := Fin.cons x0 v with hx
    have hypos : 0 < ‖toE (n + 1) x‖ := lt_of_lt_of_le hspos hlo
    have hy0 : toE (n + 1) x ≠ 0 := norm_pos_iff.1 hypos
    have hx0 : x ≠ 0 := by
      intro h
      apply hy0
      rw [h]; ext i; simp [toE]
    have hdist : ‖toE (n + 1) x - ‖toE (n + 1) x‖ • e0‖ ≤ 2 * D * R := by
      have hq := hboxsum v hv
      have h' : ‖toE (n + 1) x - ‖toE (n + 1) x‖ • e0‖ ^ 2 ≤ (2 * D * R) ^ 2 := by
        refine hax.trans ?_
        have : D * R ^ 2 ≤ D ^ 2 * R ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        nlinarith [sq_nonneg (D * R)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h'
    have hdir : ‖‖toE (n + 1) x‖⁻¹ • toE (n + 1) x - e0‖ ≤ 4 * D / L := by
      refine (dir_near_axis hy0 hdist).trans ?_
      rw [div_le_iff₀ hypos, hR]
      have : (m : ℝ) / 2 ≤ ‖toE (n + 1) x‖ := hshalf.trans hlo
      have h4D : 0 ≤ 4 * D / L := by positivity
      have := mul_le_mul_of_nonneg_left this h4D
      refine le_trans (le_of_eq ?_) this
      ring
    have hunit : ‖‖toE (n + 1) x‖⁻¹ • toE (n + 1) x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hypos.ne']
    have hbdiff : b - bRate (n + 1) lam (‖toE (n + 1) x‖⁻¹ • toE (n + 1) x) ≤ K' * (4 * D / L) := by
      have h := hK _ _ hunit he0n
      rw [hb0] at h
      have h' := (neg_le_abs _).trans h
      rw [neg_sub] at h'
      exact h'.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hdir hK'0))
    have htb : t * (b - bRate (n + 1) lam (‖toE (n + 1) x‖⁻¹ • toE (n + 1) x)) ≤ C0 := by
      refine (mul_le_mul_of_nonneg_left hbdiff h6).trans ?_
      have htD : t ≤ D * L := h5.trans (mul_le_mul_of_nonneg_right (by linarith) hLpos.le)
      have := mul_le_mul_of_nonneg_right htD (show 0 ≤ K' * (4 * D / L) by positivity)
      refine this.trans_eq ?_
      rw [hC0]; field_simp
    refine ⟨hx0, ?_, ?_⟩
    · have : (m : ℝ) - t * bRate (n + 1) lam (‖toE (n + 1) x‖⁻¹ • toE (n + 1) x) ≤ s := by
        rw [hs]; nlinarith
      exact this.trans hlo
    · have : s + 1 ≤ m := by rw [hs]; linarith
      linarith
  -- count
  choose! x0 hx0 using hpt
  have hcount : box.card ≤ (F ∩ shell (n + 1) lam m t).ncard := by
    have himg : ((box.image fun v => (Fin.cons (x0 v) v : Site (n + 1))) : Set (Site (n + 1)))
        ⊆ F ∩ shell (n + 1) lam m t := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hx0 v hv
    have := Set.ncard_le_ncard himg (hFfin.inter_of_left _)
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective] at this
    intro v w h
    have := congrArg Fin.tail h
    simpa using this
  have hcard : R ^ n ≤ (box.card : ℝ) := by
    have hc : box.card = (2 * N + 1).toNat ^ n := by
      rw [hbox, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 2; ring
    rw [hc]; push_cast
    refine pow_le_pow_left₀ hR0 ?_ n
    have h2N : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      have : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [h2N]
    have := Int.lt_floor_add_one R
    rw [← hN] at this
    have hNr : (0 : ℝ) ≤ N := by exact_mod_cast hN0
    linarith
  have hfinal : R ^ n ≤ C1 * L * kOf (n + 1) m :=
    hcard.trans ((by exact_mod_cast hcount : (box.card : ℝ) ≤ ((F ∩ shell (n + 1) lam m t).ncard : ℝ)).trans hFcard)
  have hk : kOf (n + 1) m = (m : ℝ) ^ n / L ^ (n + 2) := by
    rw [kOf, Nat.add_sub_cancel, ← hL,
      show -(((n + 1 : ℕ)) : ℝ) - 1 = -(((n + 2 : ℕ)) : ℝ) by push_cast; ring,
      Real.rpow_neg hLpos.le, Real.rpow_natCast, div_eq_mul_inv]
  set q : ℝ := R ^ n with hq
  have hq0 : 0 < q := pow_pos (div_pos hmpos hLpos) n
  have e : C1 * L * kOf (n + 1) m = C1 * q / L := by
    rw [hk, hq, hR, div_pow, pow_succ, pow_succ]
    field_simp
  rw [e, le_div_iff₀ hLpos] at hfinal
  exact absurd hfinal (not_le.2 (by rw [mul_comm C1]; exact mul_lt_mul_of_pos_left h2 hq0))

end ArwExcursions
