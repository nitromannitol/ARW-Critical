import StoredChips.Network
import StoredChips.S1

/-
Taken from `lean/arw-stacks/ArwStacks/S1b1.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`S1b1`: given the terminal state, the departures of the conditioned environment are good. This is
the inverse estimate for the walk on `V`, with `g` the bound on the diagonal of the Green matrix and
`v` a multiple of `log (2 N)`. The other statements which are used are hypotheses.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- `S1b1`. -/
theorem S1b1_holds (ha : S1a) (hf : S1f) (hinv : InverseEstimate.{0, 0} Ht) (hgreen : GreenBasicAll)
    (htr : GridTransient) : S1b1 Ht := by
  intro d _ hd K0 c2 ε τ hK0 hε hτ
  obtain ⟨C, hC, HI⟩ := hinv
  obtain ⟨C0, hC0, HG⟩ := hgreen d hd
  obtain ⟨r0, hr0, HF⟩ := hf d K0 C C0 c2 ε τ hd hK0 hC hC0 hε hτ
  refine ⟨r0, hr0, ?_⟩
  intro r N hr hrN hN z0 V hV ν hν t η B hB1 hB2 hh
  have hN1 : 1 ≤ N := le_trans hr0 (le_trans hr hrN)
  obtain ⟨hv, hΛε, hΛB, hprob, -⟩ := HF r N hr hrN hN B hB1 hB2
  set g : ℝ := max 1 (C0 * gBound d N) with hg
  set v : ℝ := (2 * d + 5) * Real.log (2 * N) with hvdef
  set Λ : ℝ := C * (Real.sqrt (B * g * v) + g * v) with hΛ
  obtain ⟨hgreq, hsym, -⟩ := ha d V
  have hgg : ∀ x : V, (gridNet d V).green x x ≤ g := by
    intro x
    rw [hgreq]
    exact le_trans ((HG N hN1 z0 V hV).2 x x).2.2 (le_max_right _ _)
  have hsum : ∀ i : V, ∑ j, (gridNet d V).green i j * (bitReal (η j) - (t j : ℝ))
      = ∑ j, greenMat d V i j * (bitReal (η j) - (t j : ℝ)) := by
    intro i
    rw [hgreq]
  have H := HI V (fun _ => Fin d × Bool) (gridNet d V) ν hν (htr d V) hsym g (le_max_left _ _) hgg
    t η B v hv (fun i => by
      have h := hh i
      rw [← hsum] at h
      exact h) hΛB
  have hsub : {ω | (gridNet d V).eta ω t = η ∧ ¬ InvGood V ω t (ε * (r : ℝ) ^ 2)}
      ⊆ {ω | (gridNet d V).eta ω t = η ∧
          ¬ ∀ i : V, |((gridNet d V).ysol ω t i : ℝ)
              + ∑ j, (gridNet d V).green i j * (bitReal (η j) - (t j : ℝ))| ≤ Λ ∧
            ∀ a : Fin d × Bool, |(count (ω.1 i) {a} ((gridNet d V).ysol ω t i) : ℝ)
              - ((gridNet d V).p i a).toReal * ((gridNet d V).ysol ω t i : ℝ)| ≤ Λ} := by
    rintro ω ⟨hη, hbad⟩
    refine ⟨hη, fun hgood => hbad fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hgood i
    rw [hsum] at h1
    refine ⟨?_, fun a => le_trans (h2 a) hΛε⟩
    rw [hη]
    exact le_trans h1 hΛε
  refine le_trans (measure_mono hsub) (le_trans H ?_)
  gcongr
  refine le_trans ?_ hprob
  -- the number of sites and letters
  have hcard : Fintype.card V ≤ N ^ d := by
    rw [Fintype.card_coe]
    refine le_trans (Finset.card_le_card hV) (le_of_eq ?_)
    simp [ArwDensity.shift, ArwDensity.cube]
  have hcard' : (Fintype.card V : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast hcard
  have hsumc : ∑ _i : V, (Fintype.card (Fin d × Bool) : ℝ) = (Fintype.card V : ℝ) * (d * 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    ring
  rw [hsumc]
  have h2 : (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * (d * 2) ≤ (2 * d + 1) * (N : ℝ) ^ d := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  gcongr

end HeightStacks
