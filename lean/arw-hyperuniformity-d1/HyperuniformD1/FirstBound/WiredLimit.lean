import HyperuniformD1.FirstBound.Steps

/-!
The infinite-volume limit of the wired laws is invariant under translation, stated for the pattern
on an interval of the line.
-/

open MeasureTheory ArwStacks ArwMonotonicity ArwDensity

namespace ArwHyper

/-- The pattern of `ω` on `x, ..., x + m - 1` lies in `A`. -/
def Lib_WiredLimit_ev (x : ℤ) (m : ℕ) (A : Set (Fin m → Bool)) : Set (Site 1 → Bool) :=
  {ω | (fun i : Fin m => ω fun _ => x + (i.1 : ℤ)) ∈ A}

lemma Lib_WiredLimit_measurable (x : ℤ) (m : ℕ) (A : Set (Fin m → Bool)) :
    MeasurableSet (Lib_WiredLimit_ev x m A) := by
  have h : Measurable (fun (ω : Site 1 → Bool) (i : Fin m) => ω fun _ => x + (i.1 : ℤ)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact h A.toFinite.measurableSet

/-- The limit gives the same probability to a pattern wherever the interval starts. -/
lemma Lib_WiredLimit_invariant {lam : ℝ} {μ : Measure (Site 1 → Bool)}
    (hμ : IsWiredLimit 1 lam μ) (x y : ℤ) (m : ℕ) (A : Set (Fin m → Bool)) :
    μ.real (Lib_WiredLimit_ev x m A) = μ.real (Lib_WiredLimit_ev y m A) := by
  have hm : Measurable (fun (ω : Site 1 → Bool) z => ω (z + fun _ => x - y)) :=
    Measurable.of_eval fun z => measurable_pi_apply _
  conv_rhs => rw [← hμ.2.1 (fun _ => x - y)]
  rw [map_measureReal_apply hm (Lib_WiredLimit_measurable y m A)]
  congr 1
  ext ω
  have e : (fun i : Fin m => ω fun _ => x + (i.1 : ℤ))
      = fun i : Fin m => ω ((fun _ => y + (i.1 : ℤ)) + fun _ => x - y) := by
    funext i
    congr 1
    funext _
    change x + (i.1 : ℤ) = y + (i.1 : ℤ) + (x - y)
    ring
  change (fun i : Fin m => ω fun _ => x + (i.1 : ℤ)) ∈ A
    ↔ (fun i : Fin m => ω ((fun _ => y + (i.1 : ℤ)) + fun _ => x - y)) ∈ A
  rw [e]

end ArwHyper
