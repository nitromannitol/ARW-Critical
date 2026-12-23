import Sphere.Counterexample

/-!
# The solution for the ball

The statement of `BallChallenge.lean`, elaborated in the environment of the library, where the definitions are the
library's own; the proof applies the library theorem.
-/

set_option autoImplicit false
open Metric Filter Topology

namespace Audit

open Sphere

open scoped Classical in
theorem ball :
    GraphFacts ∧
    (∀ (N : ℕ) (v : V), chips N 0 v = if v = origin then (N : ℤ) else 0) ∧
    (∀ (N : ℕ) (u : Field) (v w : V), chips N (boost u {v}) w = chips N u w +
      (if Adj v w then 1 else 0) - (if w = v then degree w else 0)) ∧
    (∀ N : ℕ, ∃! u : Field, Pile N u) ∧
    ∃ c : ℝ, 0 < c ∧ Sandwich c ∧
      (∀ u : ℕ → Field, (∀ N, Pile N (u N)) → ∀ o : Kind → Space,
        (∀ N, (place o N '' {v | 0 < u N v}).Finite) ∧
        (∀ᶠ N in atTop, (place o N '' {v | 0 < u N v}).Nonempty) ∧
        Tendsto (fun N => hausdorffDist (place o N '' {v | 0 < u N v}) (closedBall 0 c)) atTop (𝓝 0)) ∧
      (IsPathConnected (closedBall (0 : Space) c)ᶜ ∧ ¬Bornology.IsBounded (closedBall (0 : Space) c)ᶜ) ∧
      closedBall (0 : Space) c = {x | normSq x ≤ c^2} ∧
      frontier (closedBall (0 : Space) c) = {x | normSq x = c^2} ∧
      ContDiff ℝ 2 normSq ∧ AnalyticOnNhd ℝ normSq Set.univ ∧
      ∀ x ∈ frontier (closedBall (0 : Space) c), Function.Surjective (fderiv ℝ normSq x) := by
  obtain ⟨hg, hd, c, hc, hs, hlim, hext, hsmooth⟩ := Sphere.counterexample
  refine ⟨hg, hd.start, hd.one, hd.final, c, hc, hs, ?_, hext, hsmooth⟩
  intro u hu o
  have h : u = fun N => odom N := funext fun N => (hd.final N).unique (hu N) (hd.actual N)
  subst h
  exact hlim o

end Audit
