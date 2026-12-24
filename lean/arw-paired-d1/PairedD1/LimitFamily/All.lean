/-
The limit family of response maps: `LimitFamily` follows from the steps of `Common/LimitSteps.lean`
and the named inputs.
-/

import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The assembly: the steps and the five named inputs give the limiting family. -/
theorem limitRoot_of {𝓜 : Set Model} (h1a : L1a 𝓜) (h1b : L1b 𝓜) (h2a : L2a 𝓜) (h2b : L2b 𝓜) (h2c : L2c 𝓜) (h3 : L3 𝓜)
    (h4a : L4a 𝓜) (h4b : L4b 𝓜) (h4c : L4c 𝓜) (h5a : L5a 𝓜) (h5a2 : L5a2 𝓜) (h5b : L5b) (h6a : L6a)
    (h6b : L6b 𝓜) (h6b2 : L6b2 𝓜) (h6c : L6c 𝓜)
    (h6d : L6d 𝓜) (h7a : L7a 𝓜) (h7b : L7b 𝓜) (h8a : L8a 𝓜) (h8b1 : L8b1 𝓜) (h8b2 : L8b2 𝓜) (h8c : L8c 𝓜)
    (h9a : L9a) (h9b : L9b 𝓜) (h9c : L9c 𝓜) (h9d : L9d 𝓜) (h10a1 : L10a1) (h10a2 : L10a2 𝓜)
    (h10b0 : L10b0 𝓜) (h10b : L10b 𝓜) (h10c1a : L10c1a 𝓜) (h10c1b : L10c1b 𝓜) (h10c2 : L10c2 𝓜)
    (h10c3 : L10c3 𝓜) (h11a : L11a 𝓜) (h11b : L11b 𝓜) (h11c : L11c 𝓜) :
    LimitRoot 𝓜 := by
  intro line box ui co pc
  have solve := h1a line
  have sh := h1b line
  have cut := h2a line solve
  have one := h2b solve cut
  have ct := h2c box solve sh cut
  have inc := h3 box solve sh cut one
  have anchor := h4a co
  have gap := h4b box ui solve sh inc anchor
  have osc := h4c inc gap
  have tight : CoordTightStmt 𝓜 := ⟨h5a sh, h5a2 box sh inc ct⟩
  have sub : SubseqRepStmt := h5b
  have ext : ExtStmt := h6a
  have small := h6b solve sh inc
  have rises : RisesStmt 𝓜 := ⟨small, h6b2 ext small⟩
  have pts := h6c sh osc ext rises
  have icont := h6d sh osc
  have ind := h7a sh
  have sinp := h7b co sh osc pts
  have anyp := h8a pc sh osc pts
  have short := h8b1 box solve sh cut
  have stretch := h8b2 box solve sh cut short osc
  have shs := h8c sh pts anyp stretch
  have norm : NormLimitStmt := h9a
  have mom := h9b ui sh pts sinp
  have tail := h9c box sh ext rises pts sinp
  have ncv := h9d ui sh pts anyp stretch norm
  have cross : CrossingStmt := h10a1
  have tails : TailsStmt 𝓜 := h10a2
  have exc := h10b0 ext rises tail tails
  have lvl := h10b ext rises ind sinp cross tail tails exc
  have cin := h10c1a cut sh ct osc ext rises pts cross tail tails lvl
  have cprob := h10c1b cut sh ct ext rises cross tail tails cin
  have cid := h10c2 cut sh ext rises pts cross tail tails lvl cprob
  have cconv := h10c3 sh pts cprob
  have cuts : CutStmt 𝓜 := ⟨cid, cconv⟩
  have dr := h11a sh inc
  have len := h11b ui sh pts norm
  have rnd := h11c cuts shs sinp mom len
  intro lam b B κ q S hyp
  have hmeas := tight.1 lam S hyp.lam_mem
  have htight := tight.2 lam b B κ q S hyp
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Yd, Y, hmd, hm, hlaw, hconv⟩ :=
    sub LineEnv Coord (lawLeft lam) (fun j ω => coord lam S j ω) hmeas htight
  let r : Rep lam S φ := @Rep.mk lam S φ Ω mΩ P hP Yd Y hmd hm hlaw hconv
  refine ⟨φ, hφ, Ω, mΩ, P, hP, limF r, limG r, limR r, ?_⟩
  exact
    { measF := fun x y _ => measurable_limF r x y
      measG := fun x y _ => measurable_limG r x y
      anyPhase := anyp lam b B κ q S hyp φ hφ r
      inputCont := fun x y hxy α γ a c ha hc θ ε hε =>
        (icont lam b B κ q S hyp x y hxy α γ a c ha hc θ ε hε).comp hφ.tendsto_atTop
      endSite := by
        intro u m l hl hm' α γ θ ε hε d hd
        have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hyp.n_top
        have h1 : Tendsto (fun j => (((u j - d) - u j : ℤ) : ℝ) / S.n j) atTop (𝓝 0) := by
          have e : ∀ j, (((u j - d) - u j : ℤ) : ℝ) = -(d : ℝ) := fun j => by push_cast; ring
          simp only [e]
          exact hn.const_div_atTop _
        have h2 : Tendsto (fun j => (((m j + 1 : ℕ) : ℝ) - m j) / S.n j) atTop (𝓝 0) := by
          have e : ∀ j, ((m j + 1 : ℕ) : ℝ) - m j = 1 := fun j => by push_cast; ring
          simp only [e]
          exact hn.const_div_atTop _
        exact (stretch lam b B κ q S hyp α γ u (fun j => u j - d) m (fun j => m j + 1) l hl hm'
          h1 h2 θ ε hε).comp hφ.tendsto_atTop
      normConv := ncv lam b B κ q S hyp φ hφ r
      shift := shs lam b B κ q S hyp φ hφ r
      indep := ind lam b B κ q S hyp φ hφ r
      inputShift := sinp lam b B κ q S hyp φ hφ r
      moment := (mom lam b B κ q S hyp φ hφ r).1
      allMoments := (mom lam b B κ q S hyp φ hφ r).2
      boxTail := tail lam b B κ q S hyp φ hφ r
      usc := by
        intro x y hxy
        filter_upwards [rises.1 lam b B κ q S hyp φ hφ r x y hxy] with ω h
        exact ⟨(ext _ h.1).2.2.1, (ext _ h.2.1).2.2.1⟩
      fromBelow := by
        intro x y hxy
        filter_upwards [rises.1 lam b B κ q S hyp φ hφ r x y hxy] with ω h a c
        exact ((ext _ h.1).2.1 a c).prodMk_nhds ((ext _ h.2.1).2.1 a c)
      opposite := by
        intro x y hxy
        filter_upwards [rises.1 lam b B κ q S hyp φ hφ r x y hxy] with ω h
        exact ⟨(ext _ h.1).2.2.2.2.2.2.1 h.2.2.1, (ext _ h.2.1).2.2.2.2.2.2.2 h.2.2.2.1⟩
      smallRise := by
        intro x y hxy
        filter_upwards [rises.1 lam b B κ q S hyp φ hφ r x y hxy] with ω h M ε hε
        obtain ⟨δ₁, hδ₁, hF⟩ := (ext _ h.1).2.2.2.1 M ε hε
        obtain ⟨δ₂, hδ₂, hG⟩ := (ext _ h.2.1).2.2.2.1 M ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p p' h1 h2 h3 h4 hp h5 h6 => ?_⟩
        exact ⟨hF p p' h1 h2 h3 h4 hp (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _)),
          hG p p' h1 h2 h3 h4 hp (h5.trans (min_le_right _ _)) (h6.trans (min_le_right _ _))⟩
      contAt := fun x y hxy a c => (pts lam b B κ q S hyp φ hφ r x y hxy a c).1
      lineLeft := by
        intro x y hxy a
        filter_upwards [rises.1 lam b B κ q S hyp φ hφ r x y hxy] with ω h c
        exact ((ext _ h.1).2.2.2.2.1 a c).prodMk_nhds ((ext _ h.2.1).2.2.2.2.1 a c)
      lineRight := by
        intro x y hxy c
        filter_upwards [rises.1 lam b B κ q S hyp φ hφ r x y hxy] with ω h a
        exact ((ext _ h.1).2.2.2.2.2.1 a c).prodMk_nhds ((ext _ h.2.1).2.2.2.2.2.1 a c)
      measR := fun x w y _ _ a c => measurable_limR r x w y a c
      cut := cid lam b B κ q S hyp φ hφ r
      cutConv := cconv lam b B κ q S hyp φ hφ r
      discRise := by
        intro x y hxy θ M ε hε
        obtain ⟨δ, hδ, h⟩ := dr lam b B κ q S hyp x y hxy θ M ε hε
        exact ⟨δ, hδ, hφ.tendsto_atTop.eventually h⟩
      lengthOne := len lam b B κ q S hyp φ hφ r
      random := rnd lam b B κ q S hyp φ hφ r }

end ArwHyper

#print axioms ArwHyper.limitRoot_of
