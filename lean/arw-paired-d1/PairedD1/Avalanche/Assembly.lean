/-
`th:q` from the steps of the avalanche, from `le:parity`, from eq:prod and the fair-bit domination,
and from the bound on full windows.
-/
import PairedD1.Avalanche.Statements

namespace ArwPaired

theorem thQ_of
    (h1 : AvalancheBasics) (h2 : WalkFresh) (h3 : ArtificialStep) (h4 : ExceptionPiece)
    (h5 : BackPiece) (h6 : ManyPiece) (h7 : EarlyPiece) (h8 : FrequencyPiece)
    (h9 : BadPiece) (h10 : EndPiece) (h0 : ArriveFresh)
    (hJ : ParityComparison) (hp : BlockProduct) (hf : FairBelow) (hfull : FullExp) : ThQ := by
  obtain ⟨γ, C, hγ, hC, h⟩ :=
    h10 h1 (h7 h1 h2 h3 (h4 h1 h2) (h5 h1 h2) (h6 h2) hJ) (h8 hp) (h9 hf hp hfull)
  refine ⟨γ, hγ, C, hC, fun n R h2R hR => ?_⟩
  rw [h0 n R (by omega) hR]
  exact h n R h2R hR

end ArwPaired

#print axioms ArwPaired.thQ_of
