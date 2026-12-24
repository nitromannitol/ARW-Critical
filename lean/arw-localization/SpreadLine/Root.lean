/-
Spread for both models and localization, every `d ≥ 1`, from the pieces.

`I` are the pieces of the sandpile half for `d ≥ 2`; all but one are free of the dimension, and the
one that is not (`boxTail`) is not used here. `one` and `pos` are the facts about the sandpile on the
line; they are theorems of critical-densities (LineInputs.lean).
-/
import SpreadLine.Pieces
import SandpileSpread.Root
import Spread.Root
import Spread.Main

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SpreadLine

/-- `p:grow` for a model, from its facts and `p:high`. -/
theorem grow_of (L : LinePieces) (d : ℕ) [NeZero d] (hd : 1 ≤ d) (m : Model d) (B : ModelBase m)
    (hb : SameBits m) (hh : HighForAll m) : Grow m :=
  have dir := L.dir L.gradGreen
  L.grow (L.compact dir.2) (L.pde L.etaRho) d hd m B.facts B.meas
    (L.cond dir.1 L.step.1 L.step.2 L.poissonPot d hd m B.facts
      (L.localDensity d hd m B.facts hb hh B.cover))

theorem growWalk_of (L : LinePieces) (d : ℕ) [NeZero d] (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam) :
    Grow (arwModel d lam) :=
  grow_of L d hd _ ((L.base d hd).1 lam hlam) (Or.inr ⟨lam, hlam, fun _ => rfl⟩)
    (L.highWalk L.walkConc d hd lam hlam)

theorem growSandpile_of (L : LinePieces) (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    Grow (ssmModel d) ∧ Grow (wovenModel d) :=
  have h := L.highSandpile L.walkConc (L.parity L.walkConc) d hd
  ⟨grow_of L d hd _ (L.base d hd).2.1 (Or.inl fun _ => rfl) h.1,
    grow_of L d hd _ (L.base d hd).2.2 (Or.inl fun _ => rfl) h.2⟩

theorem spreadARWAll_of (L : LinePieces) : SpreadARWAll := by
  intro d lam hd hlam
  have conc : ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam →
      (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) (rhoC d lam) := by
    intro d _ hd lam hlam
    obtain ⟨ρ, hρ, r, hr, h⟩ := FirstARWAll_proved d hd lam hlam
    have c : Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) ρ :=
      ThermoARWAll_holds d hd lam hlam ρ hρ r hr h
    have e := L.rhoEq d hd lam hlam ρ hρ c
    exact e ▸ ⟨hρ, c⟩
  have growAt : GrowAtRhoCAll := fun d _ hd lam hlam =>
    growWalk_of L d hd lam hlam _ (conc d hd lam hlam).1 (conc d hd lam hlam).2
  have emptyAt : EmptyAtRhoCAll := fun d _ hd lam hlam =>
    L.emptyWalk L.walkConc d hd lam hlam (growWalk_of L d hd lam hlam) _ (conc d hd lam hlam).1
      (by exact_mod_cast (density_conjecture_holds d lam hd hlam).1) (conc d hd lam hlam).2
  have dc := density_conjecture_holds d lam hd hlam
  have bt : ArwSpread.BoxTailAt d lam :=
    L.boxTail growAt ArwSpread.TameAE_holds ArwSpread.ShiftCov_holds TupleBalance_holds SubStab_holds
      ArwSpread.Doubling_holds ArwSpread.ScaleSum_holds d lam hd hlam
  have tail : ArwSpread.OdometerTail d lam :=
    L.tailZd ArwSpread.TameAE_holds ArwSpread.JumpsMono_holds d lam hd hlam bt
  refine ⟨dc.1, dc.2.1, ?_, tail, L.moments d lam hd hlam tail,
    L.confinement emptyAt ArwSpread.TameAE_holds ArwSpread.JumpsMono_holds ArwSpread.ShiftCov_holds
      ArwSpread.StableVolume_holds ArwSpread.PathBack_holds ArwSpread.Segment_holds d lam hd hlam bt⟩
  intro δ hδ
  obtain ⟨c, hc, n0, hn0, h⟩ := (ArwThermodynamic.densityTheoremAll d lam hd hlam).2.2 δ hδ
  refine L.ballTransfer d lam hd hlam _ δ ⟨c, hc, n0, fun n hn => h n hn _ ?_⟩
  -- the wired law is a stationary law of the driven chain
  have : NeZero d := ⟨by omega⟩
  have fam := family_wired (d := d) (lam := lam) hd hlam
  have h1 : 1 ≤ n := hn0.trans hn
  have hne : (cube d n).Nonempty :=
    ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, by
      rw [Pi.zero_apply]; exact_mod_cast h1⟩⟩
  exact ⟨fam.nonneg _, fam.sum_one _, (driven_stationary d lam hd hlam _ hne).1⟩

/-- The driven density of the sandpile is `ρ_c`, positive and at most `1`. -/
theorem density_sandpile (one : IdentSSMOne) (pos : 0 < rhoCS 1) (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    (rhoCS d : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < rhoCS d ∧
      Concentrates d (fun _ => parityBits) (rhoCS d) := by
  rcases eq_or_lt_of_le hd with h | h
  · subst h
    obtain ⟨ρ, hρ, hc, e⟩ := one
    rw [e] at hρ hc
    exact ⟨hρ, pos, hc⟩
  · obtain ⟨ρ, hρ, hc⟩ := exists_driven d h
    have e : ρ = (rhoCS d : ℝ) := identSSM_holds d h ρ hρ hc
    rw [e] at hρ hc
    exact ⟨hρ, (mainSandpile_holds d h).1, hc⟩

theorem spreadSandpileAll_of (L : LinePieces) (I : SandpileSpread.SpreadPieces) (one : IdentSSMOne)
    (pos : 0 < rhoCS 1) : SpreadSandpileAll := by
  intro d _ hd
  obtain ⟨hρ, hpos, hc⟩ := density_sandpile one pos d hd
  have odo : SOdoBasics := odo_of identPieces
  have g := growSandpile_of L d hd
  have bt : SandpileSpread.BoxTailS d := L.boxTailS odo L.ssmTuple d hd (g.1 _ hρ hc)
  have tail : SandpileSpread.OdometerTailS d := I.tail odo d bt
  have empty : EmptyPathFor (wovenModel d) :=
    L.emptyWoven L.walkConc d hd g.2 _ hρ (by exact_mod_cast hpos) hc
  exact ⟨hpos, by exact_mod_cast hρ.2, I.boxConc d _ hc, tail, I.moments d tail,
    I.confine (blockMap sandpilePieces)
      (I.confineDet identPieces.weaveP (I.arrive identPieces.weaveP)) d empty bt⟩

theorem localizationAll_of (L : LinePieces) : LocalizationAll := L.localization (spreadARWAll_of L)

/-! The public statements for `d ≥ 2` are special cases. -/

theorem spreadARW_of_all (h : SpreadARWAll) : ArwSpread.SpreadARW :=
  fun d lam hd => h d lam (by omega)

theorem spreadSandpile_of_all (h : SpreadSandpileAll) : SandpileSpread.SpreadSandpile :=
  fun d _ hd => h d (by omega)

theorem localizationARW_of_all (h : LocalizationAll) : ArwLocalization.LocalizationARW :=
  fun d hd => h d (by omega)

end SpreadLine
