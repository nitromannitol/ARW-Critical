import HyperuniformD1.Maps.Statements

/-!
The statements on the maps of intervals, in five steps, and what the later parts take from them.

`GlueListStmt` of `Maps.Statements` is used by no later part.
-/

namespace ArwHyper.Maps

def A1 : Prop := BelowStmt ∧ EvMeasurableStmt ∧ GlueMeasurableStmt

def A2 : Prop := MapFamilyOfLimit

def A3 : Prop := BelowStmt → DataStmt ∧ CutPosStmt

def A4 : Prop := DataStmt → CutPosStmt → GlueStmt

def A5 : Prop := GlueMeasurableStmt → DataStmt → GlueStmt → PiecesLawStmt ∧ GlueLawStmt

theorem mapsRoot_of (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) :
    EvMeasurableStmt ∧ MapFamilyOfLimit ∧ DataStmt ∧ GlueStmt ∧ PiecesLawStmt ∧ GlueLawStmt :=
  have h3 := a3 a1.1
  have h4 := a4 h3.1 h3.2
  have h5 := a5 a1.2.2 h3.1 h4
  ⟨a1.2.1, a2, h3.1, h4, h5.1, h5.2⟩

end ArwHyper.Maps
