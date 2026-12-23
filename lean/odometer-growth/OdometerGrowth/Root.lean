import OdometerGrowth.Statements

/-!
The main statements from the intermediate ones. Each of these enters as a hypothesis whose type is
its statement in `Statements.lean`, with the statements that it needs as premises.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped Pointwise ENNReal Classical

namespace OdometerGrowth

/-- Theorem 2 from the cut, the two cases and their exclusion. -/
theorem theoremTwo_of (hcut : DensityCut) (hup : UpperCase) (hlow : LowerCase)
    (hex : Exclusive) : TheoremTwo := by
  intro d hd P M hP
  have := hP.prob
  have hb : ∀ᵐ η ∂P, ∀ x, |η x| ≤ M := ae_all_iff.2 hP.bounded
  have hor : (∀ᵐ η ∂P, Subq η) ∨ ∃ c : ℝ, 0 < c ∧ ∀ᵐ η ∂P, Quad c η := by
    rcases hcut d hd P M hP with h | ⟨l, hl, h⟩
    · exact Or.inl (by filter_upwards [h, hb] with η h₁ h₂ using hup d hd M η h₂ h₁)
    · obtain ⟨c, hc, H⟩ := hlow d hd l hl
      exact Or.inr ⟨c, hc, h.mono fun η h₁ => H η h₁⟩
  have hnot : (∀ᵐ η ∂P, Subq η) → ¬ ∃ c : ℝ, 0 < c ∧ ∀ᵐ η ∂P, Quad c η := by
    rintro hs ⟨c, hc, hq⟩
    obtain ⟨η, h₁, h₂⟩ := (hs.and hq).exists
    exact hex d hd η c hc h₂ h₁
  rcases hor with h | h
  · exact Or.inl ⟨h, hnot h⟩
  · exact Or.inr ⟨h, fun h' => hnot h' h⟩

/-- If `Rec` or `RecOpen` fails with positive probability, the growth is subquadratic. -/
theorem subqOfNotRec_of (h2 : TheoremTwo) (hint : InteriorRecurrent) : SubqOfNotRec := by
  intro d hd P M hP hnot
  rcases h2 d hd P M hP with ⟨h, -⟩ | ⟨⟨c, hc, hq⟩, -⟩
  · exact h
  · have h₁ : ∀ᵐ η ∂P, Rec η := hq.mono fun η h => (hint d hd η c hc h).1
    have h₂ : ∀ᵐ η ∂P, RecOpen η := hq.mono fun η h => (hint d hd η c hc h).2.1
    exact (hnot.elim (fun h => h h₁) fun h => h h₂).elim

/-- Theorem 1 from the statement for all ergodic fields. -/
theorem theoremOne_of (h : SubqOfNotRec) (hiid : IidIsErgodic) : TheoremOne := by
  intro P M hP hind hid hb _ _ _ hrec
  refine h 2 le_rfl P M (hiid 2 one_le_two P M hP hind hid hb) (Or.inl fun hr => ?_)
  obtain ⟨η, h₁, h₂⟩ := (hrec.and hr).exists
  exact h₁ h₂

/-- All the statements of `Statements.lean`, from the intermediate ones. -/
theorem all_of_pieces
    (p0a : SinkIsCount) (p0b : OpenIsCount) (p0c : RoundedLimit)
    (p1 : DensityCut)
    (p2 : SlopeLemma)
    (p3 : PositiveNearby)
    (p4 : FrontierCount)
    (p5 : SlopeLemma → ManyHighContacts)
    (p6 : PositiveNearby → BallVanish)
    (p7 : FrontierCount → ManyHighContacts → BallVanish → UpperCase)
    (p8 : SinkIsCount → SlopeLemma → LowerCase)
    (p9 : SinkIsCount → OpenIsCount → SinkLeOpen)
    (p10 : SinkIsCount → OpenIsCount → ToppledBurn)
    (p11 : IidIsErgodic)
    (p12 : SinkLeOpen → Exclusive)
    (p13 : SinkIsCount → OpenIsCount → SinkLeOpen → ToppledBurn → InteriorRecurrent)
    (p14 : InteriorRecurrent → Trimming)
    (p15a : OpenIsCount → ConstantHeight) (p15b : SinkIsCount → ConstantFull) :
    (TheoremOne ∧ TheoremTwo ∧ SubqOfNotRec) ∧
      (Exclusive ∧ InteriorRecurrent ∧ Trimming ∧ RoundedLimit) ∧
      (SinkIsCount ∧ OpenIsCount ∧ ConstantHeight ∧ ConstantFull) := by
  have h9 := p9 p0a p0b
  have h12 := p12 h9
  have h13 := p13 p0a p0b h9 (p10 p0a p0b)
  have h2 := theoremTwo_of p1 (p7 p4 (p5 p2) (p6 p3)) (p8 p0a p2) h12
  have h3 := subqOfNotRec_of h2 h13
  exact ⟨⟨theoremOne_of h3 p11, h2, h3⟩, ⟨h12, h13, p14 h13, p0c⟩,
    ⟨p0a, p0b, p15a p0b, p15b p0a⟩⟩

end OdometerGrowth

#print axioms OdometerGrowth.all_of_pieces
