/-
The density theorem from two statements and two theorems on the stacks: a density along
one sequence of cubes (`FirstARW_proved`) and its passage to all cubes (`ThermoARW_holds`).
-/
import Thermodynamic.Statements
import ArwStacks.SharedAll
import ArwDensity.FamilyWired
import ArwDensity.Driven

open MeasureTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwThermodynamic

/-- The probability under the wired law on the cube of side `n` that the number of particles
divided by `n^d` differs from `m` by more than `δ`. -/
noncomputable def cubeFluct (d : ℕ) (lam : ℝ) (n : ℕ) (m δ : ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : cube d n → Bool => δ < |(occ x : ℝ) / (n : ℝ) ^ d - m|),
    wired d lam (cube d n) x

/-- The terminal law of the walk with independent bits is the wired law. -/
def StatWired : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ (V : Finset (Site d)) (E : Set (V → Bool)),
    (gridNet d V).stat (iidBits fun _ => lam / (1 + lam)) E
      = ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x => x ∈ E), wired d lam V x)

/-- A density around which the wired laws on the cubes concentrate is the fixation threshold. -/
def RhoIdent : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ ρ : ℝ,
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n => cubeFluct d lam n ρ δ) atTop (𝓝 0)) →
    ρ = rhoC d lam

theorem densityTheoremAll_of_pieces (sw : StatWired) (ri : RhoIdent) : DensityTheoremAll := by
  intro d lam hd hlam
  have : NeZero d := ⟨by omega⟩
  have fam := family_wired (d := d) (lam := lam) (by omega) hlam
  obtain ⟨ρ, hρ, r, hr, h⟩ := FirstARWAll_proved d hd lam hlam
  have conc := ThermoARWAll_holds d hd lam hlam ρ hρ r hr h
  have occ_sum : ∀ (n : ℕ) (η : cube d n → Bool), (∑ x, bitReal (η x)) = (occ η : ℝ) := by
    intro n η
    simp [bitReal, occ, Finset.sum_boole]
  have wconc : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      cubeFluct d lam n ρ δ ≤ Real.exp (-c * (n : ℝ) ^ d) := by
    intro δ hδ
    obtain ⟨c, hc, n0, hn⟩ := conc δ hδ
    refine ⟨c, hc, n0, fun n h0 => ?_⟩
    have h1 := hn n h0
    rw [sw d lam hlam, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
    refine le_of_eq_of_le ?_ h1
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [Set.mem_ofPred_eq, occ_sum]
  have lim : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => cubeFluct d lam n ρ δ) atTop (𝓝 0) := by
    intro δ hδ
    obtain ⟨c, hc, n0, hn⟩ := wconc δ hδ
    have hexp : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ d)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact ((tendsto_pow_atTop (by omega : d ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hc)
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hexp
    · exact Finset.sum_nonneg fun x _ => fam.nonneg _ _
    · filter_upwards [eventually_ge_atTop n0] with n h0 using hn n h0
  have e := ri d lam (by omega) hlam ρ lim
  have stat : ∀ n : ℕ, 1 ≤ n → IsStationary d lam (cube d n) (wired d lam (cube d n)) ∧
      ∀ p, IsStationary d lam (cube d n) p → p = wired d lam (cube d n) := by
    intro n hn
    have hne : (cube d n).Nonempty :=
      ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, by
        rw [Pi.zero_apply]; exact_mod_cast hn⟩⟩
    have h := driven_stationary d lam (by omega) hlam (cube d n) hne
    exact ⟨⟨fam.nonneg _, fam.sum_one _, h.1⟩, fun p hp => h.2 p hp.1 hp.2.1 hp.2.2⟩
  rw [e] at hρ wconc
  refine ⟨hρ, fun n hn => ⟨_, (stat n hn).1, (stat n hn).2⟩, fun δ hδ => ?_⟩
  obtain ⟨c, hc, n0, hn0⟩ := wconc δ hδ
  refine ⟨c, hc, max n0 1, le_max_right _ _, fun n hn p hp => ?_⟩
  rw [(stat n (le_trans (le_max_right _ _) hn)).2 p hp]
  exact hn0 n (le_trans (le_max_left _ _) hn)

theorem densityTheorem_of_pieces (sw : StatWired) (ri : RhoIdent) : DensityTheorem :=
  fun d lam hd => densityTheoremAll_of_pieces sw ri d lam (le_trans one_le_two hd)

end ArwThermodynamic
