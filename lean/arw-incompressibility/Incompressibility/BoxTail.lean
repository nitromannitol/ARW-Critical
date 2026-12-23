/- The upper tail of the number of particles on a large cube, for the wired law of the cube. -/
import Incompressibility.Pieces
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

private lemma occ_zeroExt {d : ℕ} (U : Finset (Site d)) (x : U → Bool) :
    (occ U (zeroExt U x) : ℝ) = ∑ v : U, bitReal (x v) := by
  rw [occ, Finset.natCast_card_filter, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun v _ => by simp [zeroExt, bitReal]

private lemma law_iid (hW : WiredStack) (d : ℕ) [NeZero d] (lam : ℝ) (hlam : 0 < lam)
    (V : Finset (Site d)) (E : Set (V → Bool)) :
    (gridNet d V).stat (iidBits fun _ => lam / (1 + lam)) E =
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x => x ∈ E), wired d lam V x) :=
  hW.1 d lam hlam V E

private lemma tendsto_far {d : ℕ} {lam ρ ε : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (hε : 0 < ε)
    (h : Tendsto (fun r : ℕ =>
      ∑ x : cube d r → Bool, wired d lam (cube d r) x * meanPot d r ρ x) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ => ∑ x ∈ Finset.univ.filter
      (fun x : cube d r → Bool => x ∈ {η | ε < meanPot d r ρ η}), wired d lam (cube d r) x)
      atTop (𝓝 0) := by
  have hw := (family_wired (lam := lam) hd hlam).nonneg
  have hm : ∀ (r : ℕ) (x : cube d r → Bool), 0 ≤ meanPot d r ρ x := fun r x =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine squeeze_zero (fun r => Finset.sum_nonneg fun x _ => hw _ x) (fun r => ?_)
    (g := fun r : ℕ => (∑ x : cube d r → Bool, wired d lam (cube d r) x * meanPot d r ρ x) / ε)
    (by simpa using h.div_const ε)
  rw [le_div_iff₀ hε, Finset.sum_mul]
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => mul_nonneg (hw _ x) (hm r x))
  exact mul_le_mul_of_nonneg_left (le_of_lt (Finset.mem_filter.1 hx).2) (hw _ x)

theorem BoxTail_holds : ThermoARW → WiredStack → WeakLimit → BoxTail := by
  intro hT hW hWL d lam hd hlam μ hμ δ hδ
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure μ := hμ.1
  have hρ : dens d μ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hfar : ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℕ =>
      (gridNet d (cube d r)).stat (iidBits fun _ => lam / (1 + lam))
        {η | ε < meanPot d r (dens d μ) η}) atTop (𝓝 0) := by
    intro ε hε
    have h := ENNReal.tendsto_ofReal
      (tendsto_far (by omega) hlam hε (hWL d lam hd hlam μ hμ))
    rw [ENNReal.ofReal_zero] at h
    exact h.congr fun r => (law_iid hW d lam hlam _ _).symm
  obtain ⟨c, hc, n0, h⟩ :=
    hT d hd lam hlam (dens d μ) hρ (fun r => r) tendsto_id hfar (δ / 2) (by positivity)
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (max n0 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast hn1) _
  have key := h n ((le_max_left _ _).trans hn)
  rw [law_iid hW d lam hlam, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, neg_mul] at key
  refine le_trans ?_ key
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
    fun x _ _ => (family_wired (lam := lam) (by omega) hlam).nonneg _ x
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have h1 : (dens d μ + δ) * (n : ℝ) ^ d ≤ ∑ v, bitReal (x v) :=
    (occ_zeroExt (cube d n) x) ▸ (Finset.mem_filter.1 hx).2
  rw [← le_div_iff₀ hpos] at h1
  exact lt_of_lt_of_le (by linarith : δ / 2 < (∑ v, bitReal (x v)) / (n : ℝ) ^ d - dens d μ)
    (le_abs_self _)

end ArwIncompressibility
