/-
The upper bound of the survival threshold (`pol:thm:main-d`, proof): `UpperBoundAsmStmt`. The survival
asymptotics is used at a large depth, at `r_h + D^{-q}`, and the expansion moves the bound to the
depth asked for.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

private lemma tauOf_tendsto : Tendsto tauOf atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (2 * d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  exact (tendsto_const_nhds.div_atTop h).congr fun d => rfl

private lemma tauOf_nonneg (d : ℕ) : 0 ≤ tauOf d := by unfold tauOf; positivity

theorem UpperBoundAsmStmt_holds : UpperBoundAsmStmt := by
  intro hSurv hExp lam hlam q h hq hh
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by unfold sOf; rw [div_lt_one (by linarith)]; linarith
  set H := 4000 * (q + 3) with hH
  obtain ⟨c, hc0, _, _, hc⟩ := hExp lam hlam
  obtain ⟨C1, d1, h1⟩ := hc q h (by omega) (by omega) hh
  obtain ⟨C2, d2, h2⟩ := hc q H (by omega) (by omega) (by omega)
  have hτq : Tendsto (fun d => tauOf d ^ q) atTop (𝓝 0) := by
    have := tauOf_tendsto.pow q
    rwa [zero_pow (by omega : q ≠ 0)] at this
  have hsurv := hSurv lam hlam q H (by omega)
    (by rw [hH]; exact dvd_mul_of_dvd_left (by norm_num) _) (by omega)
    (fun d => tauOf d ^ q) hτq (Eventually.of_forall fun d => le_rfl)
  have hroot : Tendsto (fun d => rh d lam H) atTop (𝓝 (sOf lam)) := by
    have hS : Tendsto (fun d => ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j) atTop
        (𝓝 (sOf lam)) := by
      have hcont : Continuous fun x : ℝ => ∑ j ∈ Finset.range (q + 1), c j * x ^ j := by fun_prop
      have := (hcont.tendsto 0).comp tauOf_tendsto
      rwa [Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ => by rw [zero_pow (by omega),
        mul_zero]), zero_add, pow_zero, mul_one, hc0] at this
    have hD : Tendsto (fun d => rh d lam H - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun d => C2 * tauOf d ^ (q + 1)) ?_ ?_
      · filter_upwards [eventually_ge_atTop d2] with d hd
        exact h2 d hd
      · simpa using (tauOf_tendsto.pow (q + 1)).const_mul C2
    simpa using hD.add hS
  have hpos : ∀ᶠ d in atTop, 0 < theta d lam (rh d lam H + tauOf d ^ q) := by
    filter_upwards [hsurv.eventually_const_lt (one_div_pos.2 hs0)] with d hd
    have h0 : 0 ≤ theta d lam (rh d lam H + tauOf d ^ q) := measureReal_nonneg
    refine h0.lt_of_ne fun e => ?_
    rw [← e, zero_div] at hd
    exact lt_irrefl _ hd
  have hle : ∀ᶠ d in atTop, rh d lam H + tauOf d ^ q ≤ 1 := by
    have := hroot.add hτq
    rw [add_zero] at this
    exact this.eventually_le_const hs1
  have hτ1 : ∀ᶠ d in atTop, tauOf d ≤ 1 := tauOf_tendsto.eventually_le_const one_pos
  have key : ∀ᶠ d in atTop, rhoStar d lam ≤ rh d lam h + (1 + |C1| + |C2|) * tauOf d ^ q := by
    filter_upwards [hpos, hle, hτ1, eventually_ge_atTop d1, eventually_ge_atTop d2]
      with d hp hl ht hd1 hd2
    have hτ0 := tauOf_nonneg d
    have hr0 : 0 ≤ rh d lam H := Real.sInf_nonneg fun x hx => hx.1.1
    have hmem : rhoStar d lam ≤ rh d lam H + tauOf d ^ q :=
      csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨⟨add_nonneg hr0 (pow_nonneg hτ0 _), hl⟩, hp⟩
    refine hmem.trans ?_
    have a1 := (abs_le.1 (h1 d hd1)).1
    have a2 := (abs_le.1 (h2 d hd2)).2
    have hp1 : tauOf d ^ (q + 1) ≤ tauOf d ^ q := pow_le_pow_of_le_one hτ0 ht (by omega)
    have hp0 : 0 ≤ tauOf d ^ (q + 1) := pow_nonneg hτ0 _
    have b1 : C1 * tauOf d ^ (q + 1) ≤ |C1| * tauOf d ^ q :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp0).trans
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
    have b2 : C2 * tauOf d ^ (q + 1) ≤ |C2| * tauOf d ^ q :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp0).trans
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
    rw [add_mul, add_mul, one_mul]
    linarith
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 key
  exact ⟨_, d₀, hd₀⟩

end ArwHighDim.Seeded
