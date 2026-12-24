/-
Line 768: the exponential tails of the zero-input error give the bound on its
norm on every scale above the square root.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem CritOneStmt_holds (𝓜 : Set Model) : CritOneStmt 𝓜 := by
  intro shift critTail tailMoment lam β hlam hβ
  obtain ⟨c, C, hc, hC, htail⟩ := critTail lam β hlam hβ
  obtain ⟨K, hK, hmom⟩ := tailMoment c C hc hC
  refine ⟨K, hK, fun n hn θ => ?_⟩
  have hresp := (shift lam hlam).1 θ 0 n 0 0
  have hmeas : Measurable fun ω => errZero lam θ ω n :=
    (measurable_fst.comp hresp).abs.max (measurable_snd.comp hresp).abs
  refine hmom LineEnv (lawLeft lam) (fun ω => errZero lam θ ω n) hmeas
    (fun ω => le_max_of_le_left (abs_nonneg _)) ((n : ℝ) ^ β)
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) fun t ht => htail n hn θ t ht

end ArwHyper

#print axioms ArwHyper.CritOneStmt_holds
