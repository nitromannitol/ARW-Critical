/-
The bad events of the growth argument are measurable and local, and the stabilizations on a small
cube take few different inputs, for the stochastic sandpile. Both facts are carried over from
activated random walk with sleep rate one, played on the woven instruction lists.
-/
import HighDim.Ident.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- On a finite set, the jumps and occupations of the sandpile agree with given values exactly
when those of activated random walk on the woven lists do: the jumps are equal, and the
occupations are equal once the jumps are finite, which the given values guarantee. -/
private lemma cube_iff (W : WeavePiece) {d : ℕ} [NeZero d] (Q : Finset (Site d))
    (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ) (η : Site d → Bool) :
    (∀ x ∈ Q, (u x : ℕ∞) = (ssmModel d).jumps Q h a x ∧ η x = (ssmModel d).occ Q h a x) ↔
      ∀ x ∈ Q, (u x : ℕ∞) = (arwModel d 1).jumps Q h (weave (fun _ => false) a) x ∧
        η x = (arwModel d 1).occ Q h (weave (fun _ => false) a) x := by
  obtain ⟨-, -, hj, hocc⟩ := W d 1 one_pos
  constructor
  · intro H x hx
    have hfin : ∀ y ∈ Q, (ssmModel d).jumps Q h a y ≠ ⊤ := fun y hy => by
      rw [← (H y hy).1]; exact ENat.natCast_ne_top _
    rw [← hj, ← hocc Q h a hfin]
    exact H x hx
  · intro H x hx
    have hfin : ∀ y ∈ Q, (ssmModel d).jumps Q h a y ≠ ⊤ := fun y hy => by
      rw [hj, ← (H y hy).1]; exact ENat.natCast_ne_top _
    rw [hj, hocc Q h a hfin]
    exact H x hx

/-- A tuple satisfies the stabilization conditions for the sandpile with directions `a` exactly
when it does for activated random walk on the woven lists. -/
private lemma stab_iff (W : WeavePiece) {d : ℕ} [NeZero d] (N : ℕ) (M : ℝ) (R : ℕ)
    (ν0 : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (t : Tuple d) :
    Stabilizes (ssmModel d) N M R ν0 a t ↔
      Stabilizes (arwModel d 1) N M R ν0 (weave (fun _ => false) a) t := by
  obtain ⟨-, harr, -, -⟩ := W d 1 one_pos
  have ha : (arwModel d 1).arrow (weave (fun _ => false) a) = (ssmModel d).arrow a := by
    funext y k; exact harr _ _ _ _
  constructor
  · intro hs
    refine ⟨hs.domain, hs.seed, hs.vanish, hs.cap, fun x hx hV => ?_, fun Q hQ hQV hQN => ?_⟩
    · rw [ha]; exact hs.balance x hx hV
    · have hst := hs.stab Q hQ hQV hQN
      dsimp only at hst ⊢
      rw [ha]
      exact (cube_iff W Q _ a t.u t.η).1 hst
  · intro hs
    refine ⟨hs.domain, hs.seed, hs.vanish, hs.cap, fun x hx hV => ?_, fun Q hQ hQV hQN => ?_⟩
    · rw [← ha]; exact hs.balance x hx hV
    · have hst := hs.stab Q hQ hQV hQN
      dsimp only at hst ⊢
      rw [ha] at hst
      exact (cube_iff W Q _ a t.u t.η).2 hst

/-- Measurability and locality of the bad events, and the cover of the inputs on small cubes,
hold for the stochastic sandpile. -/
theorem SsmTransfer_holds : SsmTransfer := by
  intro W hE hT d _ hd
  obtain ⟨hmeas, -, -, -⟩ := W d 1 one_pos
  have hf : Measurable fun ω : (Site d → ℕ) × (Site d → ℕ → Fin d × Bool) =>
      (ω.1, weave (fun _ => false) ω.2) :=
    measurable_fst.prodMk ((hmeas _).comp measurable_snd)
  have hpre : ∀ (M : ℝ) (A R : ℕ) (p : ℝ≥0) (ρ : ℝ), growEventFor (ssmModel d) M A R p ρ =
      (fun ω : (Site d → ℕ) × (Site d → ℕ → Fin d × Bool) =>
        (ω.1, weave (fun _ => false) ω.2)) ⁻¹' growEvent d 1 M A R p ρ := by
    intro M A R p ρ
    ext ω
    exact exists_congr fun t => and_congr_left' (stab_iff W _ M R ω.1 ω.2 t)
  refine ⟨fun M hM A R hA hR p ρ => ⟨?_, ?_⟩, fun M hM R s hR hs z => ?_⟩
  · rw [hpre]
    exact (hE d hd 1 one_pos M hM A R hA hR p ρ).1.preimage hf
  · intro ω ω' hω
    rw [hpre]
    exact (hE d hd 1 one_pos M hM A R hA hR p ρ).2 _ _ fun y hy =>
      ⟨(hω y hy).1, congrArg (weaveSite false) (hω y hy).2⟩
  · obtain ⟨F, hF, hcov⟩ := hT d hd 1 M one_pos hM R s hR hs z
    refine ⟨F, hF, fun N ν0 a t hst hz hV => ?_⟩
    obtain ⟨w, hw, hx⟩ := hcov N ν0 (weave (fun _ => false) a) t ((stab_iff W N M R ν0 a t).1 hst)
      hz hV
    exact ⟨w, hw, (cube_iff W _ _ a t.u t.η).2 hx⟩

end ArwHighDim
