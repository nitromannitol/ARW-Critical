/-
Lines 405 to 406: the fluxes across every cut are monotone in the two
inputs. The least solution at the larger inputs is a supersolution at the smaller ones.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Blocks

namespace ArwHyper

theorem P1_Mono_holds (𝓜 : Set Model) : P1_Mono 𝓜 := by
  intro _ ω hω h u m a a' c c' ha hc k hk
  have hsup : Lib_Blocks.IsSup h ω u m a c (Lib_Blocks.zN h ω u m a' c') := by
    intro j hj
    refine le_trans ?_ (Lib_Blocks.zN_isSup hω h u m a' c' j hj)
    exact add_le_add (add_le_add le_rfl (Lib_Blocks.fr_le ω u ha fun _ => le_rfl))
      (Lib_Blocks.fl_le ω u m hc fun _ => le_rfl)
  have hz := Lib_Blocks.zN_le hω hsup
  have hd : ∀ j < m, Lib_Blocks.dp ω u (Lib_Blocks.zN h ω u m a c) j
      ≤ Lib_Blocks.dp ω u (Lib_Blocks.zN h ω u m a' c') j :=
    fun j hj => Lib_Blocks.dp_le ω u (hz j hj)
  rw [Lib_Blocks.cutR_eq h ω u m a c k hk, Lib_Blocks.cutR_eq h ω u m a' c' k hk,
    Lib_Blocks.cutL_eq, Lib_Blocks.cutL_eq]
  exact ⟨Lib_Blocks.fr_le ω u ha fun h0 => hd _ (by omega),
    Lib_Blocks.fl_le ω u m hc fun h1 => hd _ h1⟩

end ArwHyper

#print axioms ArwHyper.P1_Mono_holds
