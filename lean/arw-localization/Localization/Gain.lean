/-
The gain of sleepers in a cube (localization.tex l.553-566): under a law of density at most
`1/a` against the law from Poisson input of mean below the critical density, adding one
particle at every site of a cube increases the mean number of sleepers in it by a multiple of
its volume.
-/
import Localization.Pieces

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

/-- A functional in the cone is monotone for tests compared on stable states. -/
private lemma cone_mono {V : Type} [Fintype V] [DecidableEq V] {N : Data V}
    {μ : (Conf V → ℝ) → ℝ} (h : InCone N Finset.univ μ) {f g : Conf V → ℝ}
    (hfg : ∀ η, StableOn Finset.univ η → f η ≤ g η) : μ f ≤ μ g := by
  have h0 := h.nonneg (g - f) fun η hη => sub_nonneg.2 (hfg η hη)
  rw [h.lin.map_sub] at h0
  linarith

/-- There are at most `r^d` sleepers in a cube of side `r`. -/
lemma occIn_le (d : ℕ) (z : Site d) (r : ℕ) (V : Finset (Site d)) (η : Conf V) :
    occIn d V (cubeAt d z r) η ≤ (r : ℝ) ^ d := by
  have h1 : (Finset.univ.filter fun x : V => (x : Site d) ∈ cubeAt d z r ∧ η x = none).card
      ≤ (cubeAt d z r).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun x hx => (Finset.mem_filter.1 hx).2.1)
      Subtype.val_injective.injOn
  have h2 : (cubeAt d z r).card = r ^ d := by
    unfold cubeAt ArwDensity.shift cube
    rw [Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Int.card_Ico,
      Finset.card_univ, Fintype.card_fin]
    simp
  unfold occIn
  exact_mod_cast h1.trans_eq h2

/-- `C exp(-c g r)` tends to zero when `g` tends to infinity. -/
lemma tendsto_const_mul_exp_neg (C c : ℝ) (hc : 0 < c) {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun r => C * Real.exp (-c * g r)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (hg.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  simpa using h.const_mul C

theorem Gain_holds : Gain := by
  intro hBefore hAfter hTT hDT hSpread d lam hd2 hlam p hp
  have hd0 : d ≠ 0 := by omega
  have hρ := (hDT d lam hd2 hlam).1
  set ρ : ℝ := (rhoC d lam : ℝ) with hρdef
  have hpρ : (p : ℝ) < ρ := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  set δ : ℝ := (ρ - p) / 5 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C1, c1, hc1, hbef⟩ := hBefore hSpread d lam hd2 hlam p hp δ hδ0
  obtain ⟨C0, C2, c2, hc2, r2, haft⟩ := hAfter hDT hSpread hTT d lam hd2 hlam δ hδ0
  have t1 : Tendsto (fun r : ℕ => C1 * Real.exp (-(c1 / 2) * Real.sqrt r)) atTop (𝓝 0) :=
    tendsto_const_mul_exp_neg C1 (c1 / 2) (by positivity)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have t2 : Tendsto (fun r : ℕ => C2 * Real.exp (-c2 * (r : ℝ) ^ d)) atTop (𝓝 0) :=
    tendsto_const_mul_exp_neg C2 c2 hc2
      ((tendsto_pow_atTop hd0).comp tendsto_natCast_atTop_atTop)
  obtain ⟨r3, h3⟩ := eventually_atTop.1
    ((t1.eventually_le_const (half_pos hδ0)).and (t2.eventually_le_const (half_pos hδ0)))
  refine ⟨C0, c1 / 2, by positivity, max (max r2 r3) 1, ?_⟩
  intro N r hN hr hC z hD q hq a ha ξ hξ
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hr2 : r2 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  obtain ⟨hε1, hε2⟩ := h3 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
  set D := cubeAt d z r with hDdef
  set ε1 : ℝ := C1 * Real.exp (-(c1 / 2) * Real.sqrt r) with hε1def
  set ε2 : ℝ := C2 * Real.exp (-c2 * (r : ℝ) ^ d) with hε2def
  set t : ℝ := (ρ - δ) * (r : ℝ) ^ d with ht
  set u : ℝ := (p + δ) * (r : ℝ) ^ d with hu
  have hrd : (0 : ℝ) ≤ (r : ℝ) ^ d := by positivity
  have hρδ0 : 0 ≤ ρ - δ := by rw [hδ]; linarith
  have hρδ1 : ρ - δ ≤ 1 := by linarith [hρ.2]
  have ht0 : 0 ≤ t := mul_nonneg hρδ0 hrd
  have hN' : Admissible (net d lam (box d N)) := gridAdmissible d (by omega) lam hlam _
  have const : ∀ c : ℝ, ξ (fun _ => c) = c := fun c => by
    have e : (fun _ : Conf (box d N) => c) = c • fun _ => (1 : ℝ) := by
      funext η; simp
    rw [e, hξ.cone.lin.map_smul, hξ.mass, smul_eq_mul, mul_one]
  -- after the particles are added
  have low : t * (1 - ε2)
      ≤ addAll d lam (box d N) D ξ (occIn d (box d N) D) := by
    rw [← const (t * (1 - ε2))]
    refine cone_mono hξ.cone fun η0 hη0 => ?_
    have h := haft N r hN hr2 hC z hD η0 fun i => hη0 i (Finset.mem_univ i)
    set ind : Conf (box d N) → ℝ := fun η => if occIn d (box d N) D η < t then 1 else 0
      with hind
    have h1 : stab (net d lam (box d N)) Finset.univ (fun η => t - t * ind η)
          (addOn d (box d N) D η0)
        ≤ stab (net d lam (box d N)) Finset.univ (occIn d (box d N) D)
          (addOn d (box d N) D η0) := by
      refine stab_mono hN' (fun ζ _ => ?_) _
      have h0 : 0 ≤ occIn d (box d N) D ζ := Nat.cast_nonneg _
      simp only [hind]
      split
      · linarith
      · rename_i hlt
        linarith [not_lt.1 hlt]
    rw [stab_sub hN', stab_const hN', stab_smul hN'] at h1
    have h2 := mul_le_mul_of_nonneg_left h ht0
    rw [mul_sub, mul_one]
    exact le_trans (sub_le_sub_left h2 t) h1
  -- before
  have up : ξ (occIn d (box d N) D) ≤ u + (r : ℝ) ^ d * ε1 := by
    set ind : Conf (box d N) → ℝ := fun η => if u < occIn d (box d N) D η then 1 else 0
      with hind
    have h1 : ξ (occIn d (box d N) D) ≤ ξ ((fun _ => u) + (r : ℝ) ^ d • ind) := by
      refine cone_mono hξ.cone fun η _ => ?_
      have h0 := occIn_le d z r (box d N) η
      rw [← hDdef] at h0
      have hu0 : 0 ≤ u := mul_nonneg (by linarith) hrd
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hind]
      split
      · linarith
      · rename_i hlt
        linarith [not_lt.1 hlt]
    rw [hξ.cone.lin.map_add, hξ.cone.lin.map_smul, const, smul_eq_mul] at h1
    have h2 : muP d lam (box d N) q ind ≤ C1 * Real.exp (-c1 * Real.sqrt r) :=
      hbef (box d N) q hq z r hr1 hD
    have h3 := hξ.le ind fun η _ => by
      simp only [hind]; split <;> norm_num
    have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
    have hai : a⁻¹ ≤ Real.exp (c1 / 2 * Real.sqrt r) := by
      refine (inv_anti₀ (Real.exp_pos _) ha).trans_eq ?_
      rw [← Real.exp_neg, neg_mul, neg_neg]
    have h4 : ξ ind ≤ ε1 := by
      refine h3.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ha0.le)).trans ?_)
      have hC1 : 0 ≤ C1 * Real.exp (-c1 * Real.sqrt r) := by
        refine le_trans ?_ h2
        -- the mean of an indicator is nonnegative
        refine integral_nonneg fun h => stab_nonneg hN' (fun ζ _ => ?_) _
        simp only [hind]
        split <;> norm_num
      refine (mul_le_mul_of_nonneg_right hai hC1).trans_eq ?_
      rw [hε1def, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    exact h1.trans (by
      have := mul_le_mul_of_nonneg_left h4 hrd
      linarith)
  -- subtract
  have e1 : (ρ - δ) * ε2 ≤ δ / 2 := by
    rcases le_total ε2 0 with h | h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hρδ0 h) (by linarith)
    · exact (mul_le_of_le_one_left h hρδ1).trans hε2
  have key : (r : ℝ) ^ d * (2 * δ) ≤ t * (1 - ε2) - (u + (r : ℝ) ^ d * ε1) := by
    have e : t * (1 - ε2) - (u + (r : ℝ) ^ d * ε1)
        = (r : ℝ) ^ d * ((ρ - p - 2 * δ) - (ρ - δ) * ε2 - ε1) := by
      rw [ht, hu]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hrd
    have h5 : ρ - p = 5 * δ := by rw [hδ]; ring
    linarith
  have e2 : 2 * ((ρ - p) / 5) * (r : ℝ) ^ d = (r : ℝ) ^ d * (2 * δ) := by rw [hδ]; ring
  rw [e2]
  exact key.trans (sub_le_sub low up)

end ArwLocalization
