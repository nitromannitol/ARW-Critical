/-
Theorem `t:main` of `spread.tex` for activated random walk, from the pieces and the four
statements which are taken from elsewhere:
* `ArwThermodynamic.DensityTheorem`: the density theorem (part (i) on cubes);
* `ArwPoint.RhoEqARW`: the proposition `rho_eq` of the point source;
* `ArwPoint.Grow`, `ArwPoint.EmptyPath` for `ArwPoint.arwModel`: `p:grow` and `p:empty_path`.
The last two are used only at the dimension of the conclusion, so the blocks `p9` and `p15`, which
use them, are taken at one dimension.
-/
import Spread.Pieces
import ArwStacks.SharedAll
import ArwDensity.FamilyWired
import ArwDensity.Driven
import ArwDensity.DensityConjectureFinal

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

theorem spreadARW_of
    (density : ArwThermodynamic.DensityTheorem) (rhoEq : RhoEqARW)
    (grow : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam))
    (empty : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPath (arwModel d lam))
    (p1 : BallTransfer) (p2 : TameAE) (p3 : JumpsMono) (p4 : ShiftCov) (p5 : TupleBalance)
    (p6 : SubStab) (p7 : Doubling) (p8 : ScaleSum)
    (p9 : ∀ (d : ℕ) [NeZero d] (lam : ℝ), GrowFor (arwModel d lam) (rhoC d lam) → TameAE →
      ShiftCov → TupleBalance → SubStab → Doubling → ScaleSum → 1 ≤ d → 0 < lam → BoxTailAt d lam)
    (p10 : TailZd)
    (p11 : Moments) (p12 : StableVolume) (p13 : PathBack) (p14 : Segment)
    (p15 : ∀ (d : ℕ) [NeZero d] (lam : ℝ), EmptyPathFor (arwModel d lam) → JumpsMono →
      StableVolume → PathBack → Segment → 1 ≤ d → 0 < lam → BoxTailAt d lam → Confinement d lam) :
    SpreadARW := by
  intro d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  -- the density of the walk is `ρ_c` (l.361-363)
  have conc : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam →
      (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) (rhoC d lam) := by
    intro d _ hd lam hlam
    obtain ⟨ρ, hρ, r, hr, h⟩ := FirstARW_proved d hd lam hlam
    have c : Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) ρ :=
      ThermoARW_holds d hd lam hlam ρ hρ r hr h
    have e := rhoEq d (by omega) lam hlam ρ hρ c
    exact e ▸ ⟨hρ, c⟩
  have growAt : GrowFor (arwModel d lam) (rhoC d lam) :=
    grow d hd lam hlam _ (conc d hd lam hlam).1 (conc d hd lam hlam).2
  have emptyAt : EmptyPathFor (arwModel d lam) :=
    empty d hd lam hlam _ (conc d hd lam hlam).1
      (by exact_mod_cast (density_conjecture_holds d lam (by omega) hlam).1)
      (conc d hd lam hlam).2
  have dc := density_conjecture_holds d lam (by omega) hlam
  have bt : BoxTailAt d lam := p9 d lam growAt p2 p4 p5 p6 p7 p8 hd1 hlam
  have tail : OdometerTail d lam := p10 p2 p3 d lam hd1 hlam bt
  refine ⟨dc.1, dc.2.1, ?_, tail, p11 d lam hd1 hlam tail,
    p15 d lam emptyAt p3 p12 p13 p14 hd1 hlam bt⟩
  intro δ hδ
  obtain ⟨c, hc, n0, hn0, h⟩ := (density d lam hd hlam).2.2 δ hδ
  refine p1 d lam hd1 hlam _ δ ⟨c, hc, n0, fun n hn => h n hn _ ?_⟩
  -- the wired law is a stationary law of the driven chain
  have fam := family_wired (d := d) (lam := lam) (by omega) hlam
  have h1 : 1 ≤ n := hn0.trans hn
  have hne : (cube d n).Nonempty :=
    ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, by
      rw [Pi.zero_apply]; exact_mod_cast h1⟩⟩
  exact ⟨fam.nonneg _, fam.sum_one _, (driven_stationary d lam (by omega) hlam _ hne).1⟩

end ArwSpread
