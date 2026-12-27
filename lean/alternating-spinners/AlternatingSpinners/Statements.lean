import AlternatingSpinners.Main

namespace Alternating

def Separation : Prop := ∀ (m : Menu) (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ)
    (hρ₁ : ρ < weight m),
    ∃ a ε S : ℝ, 0 < a ∧ a < R ∧ 0 < ε ∧ 0 < S ∧
      ∀ s : ℝ, S < s → ∀ (p : Phase) (n : ℕ) (k : Counts), Reach m p n k →
        ¬ Fits k s R (ρ / weight m) a ε

def NoExtension : Prop := ∀ (m : Menu),
    ¬ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < weight m ∧ Proposed m R ρ

def HVStatement : Prop :=
    ¬ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < 1 ∧ Proposed .HV R ρ

def ABStatement : Prop :=
    ¬ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ρ < 3 ∧ Proposed .AB R ρ

theorem Separation_holds : Separation := separation

theorem NoExtension_holds : NoExtension := no_extension

theorem HVStatement_holds : HVStatement := HV

theorem ABStatement_holds : ABStatement := AB

end Alternating
