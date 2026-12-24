import HyperuniformD1.LimitFamily.Steps
import ArwStacks.AllMeasurable
import HyperuniformD1.Common.Responses
import HyperuniformD1.Common.Counts

/-!
The countable family of discrete quantities is measurable. The responses are measurable by
`LineShiftStmt`; the cut also reads the least solution, whose measurability is in the library
`ArwStacks`, at a letter count that depends on the environment.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem L5a_holds : L5a := by
  intro shift lam S hlam j
  have hresp := (shift lam hlam).1
  have hdisc : ∀ (θ : ℝ) (x y : ℚ) (a c : ℤ),
      Measurable fun ω => discAt lam θ S j x y a c ω := by
    intro θ x y a c
    exact (((measurable_fst.comp (hresp θ _ _ a c)).div_const _)).prodMk
      ((measurable_snd.comp (hresp θ _ _ a c)).div_const _)
  refine Measurable.of_eval fun i => ?_
  rcases i with ⟨x, y, a, c, s⟩ | ⟨x, y, K, k⟩ | ⟨x, w, y, a, c, s⟩
  · change Measurable fun ω => if x < y then
      pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋ ω) else 0
    split_ifs
    · cases s
      · exact measurable_fst.comp (hdisc _ _ _ _ _)
      · exact measurable_snd.comp (hdisc _ _ _ _ _)
    · exact measurable_const
  · change Measurable fun ω => if x < y then riseSup lam (S.θ j) S j x y K k ω else 0
    split_ifs
    · refine measurable_fold_max _ _ fun p => ?_
      split_ifs
      · exact ((measurable_fst.comp (hdisc _ _ _ _ _)).sub
            (measurable_fst.comp (hdisc _ _ _ _ _))).max
          ((measurable_snd.comp (hdisc _ _ _ _ _)).sub
            (measurable_snd.comp (hdisc _ _ _ _ _)))
      · exact measurable_const
    · exact measurable_const
  · change Measurable fun ω => if h : x < w ∧ w < y then
      pick s (discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω) else 0
    split_ifs with h
    · have hcut : Measurable fun ω =>
          discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω := by
        unfold discCut
        dsimp only
        split_ifs with hk
        · have hy := measurable_sol lam (S.θ j) ⌊(S.n j : ℚ) * x⌋
            (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋
          have hs := measurable_count_arrows
            (⌊(S.n j : ℚ) * x⌋ + ((⌊(S.n j : ℚ) * w⌋ - ⌊(S.n j : ℚ) * x⌋).toNat : ℕ) + 1) {false}
            _ ((measurable_pi_apply (⟨_, hk.2⟩ : Fin _)).comp hy)
          have hr := measurable_count_arrows
            (⌊(S.n j : ℚ) * x⌋ + ((⌊(S.n j : ℚ) * w⌋ - ⌊(S.n j : ℚ) * x⌋).toNat : ℕ)) {true}
            _ ((measurable_pi_apply (⟨_, lt_of_le_of_lt (Nat.sub_le _ 1) hk.2⟩ : Fin _)).comp hy)
          refine Measurable.prodMk ?_ ?_
          · exact ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp hs).div_const _
          · exact ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp (hs.sub hr)).div_const _
        · exact measurable_const
      cases s
      · exact measurable_fst.comp hcut
      · exact measurable_snd.comp hcut
    · exact measurable_const

end ArwHyper
