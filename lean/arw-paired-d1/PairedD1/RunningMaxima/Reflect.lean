/-
Activated random walk in dimension one, section 8: the reflected family has the same unit
function.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open MeasureTheory

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The two residuals of an interval of the reflected family are those of the reflected interval,
exchanged. -/
private lemma ReflectPiece_resid {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (x s : ℚ) (a c : ℝ)
    (ω : Ω) :
    resid (reflect G) (reflect F) x (x + s) a c ω
      = ((resid F G (-x - s) (-x - s + s) c a ω).2,
        (resid F G (-x - s) (-x - s + s) c a ω).1) := by
  have h1 : -(x + s) = -x - s := by ring
  have h2 : -x - s + s = -x := by ring
  have h3 : (((x + s : ℚ)) : ℝ) - (x : ℝ) = s := by push_cast; ring
  have h4 : ((-x : ℚ) : ℝ) - ((-x - s : ℚ) : ℝ) = s := by push_cast; ring
  simp only [resid, reflect, h1, h2, h3, h4]

/-- The reflected family has the same unit function. -/
theorem ReflectPiece_holds : ReflectPiece := by
  intro hR Ω _ P _ F G q κ hU
  refine ⟨κ, ⟨hR Ω P F G q κ hU.family, hU.one, hU.le_sqrt, hU.ratio, ?_⟩⟩
  obtain ⟨Lc, p₀, η, hLc, hp₀, hη, J₀, h⟩ := hU.pulses
  refine ⟨Lc, p₀, η, hLc, hp₀, hη, J₀, fun J hJ => ?_⟩
  obtain ⟨K, hK1, hK2, hK⟩ := h J hJ
  refine ⟨K, hK1, hK2, fun j hj => ?_⟩
  obtain ⟨s, u, v, hs, hs1, hs2, huv, habs, hp⟩ := hK j hj
  refine ⟨s, v, u, hs, hs1, hs2, by linarith, by linarith, fun x a c => ?_⟩
  refine (hp (-x - s) c a).trans (le_of_eq (congrArg P ?_))
  ext ω
  simp only [Set.mem_ofPred_eq, ReflectPiece_resid F G x s a c ω]
  exact and_comm

end ArwHyper.RunningMaxima
