import StoredChips.Network
import StoredChips.FirstCut

/-
Taken from `lean/arw-stacks/ArwStacks/FirstClassBound.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`ClassBound` of `FirstCut.lean`: the bound of one class, with `p:test` (l.600-606).
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Fi

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- The triangle inequality for `D`. -/
private lemma dAbs_sub_le {d : ℕ} (r : ℕ) (A : Finset (Site d)) (u w : A → ℝ) :
    dAbs r A (fun x => u x - w x) ≤ dAbs r A u + dAbs r A w := by
  unfold dAbs
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have h : pot d A (fun y => u y - w y) x = pot d A u x - pot d A w x := by
    unfold pot
    rw [show (fun y => u y - w y) = u - w from rfl, Matrix.mulVec_sub, Pi.sub_apply]
  rw [h]
  exact abs_sub _ _

theorem ClassBound_of : ClassBound Ht := by
  intro d _ hd C ν hC hTest K0 hK0 ε b p hε hε1 hεb hb1 hp hp1 hCε
  obtain ⟨δ, -, hδ, rt, -, H⟩ := hTest K0 hK0 ε hε hε1
  have hsmall : ∀ᶠ r in atTop, δ r ≤ p / 4 := hδ.eventually_le_const (by linarith)
  obtain ⟨rd, hrd⟩ := eventually_atTop.1 hsmall
  refine ⟨max rt rd, fun r N hr hN hNK ξ Z hin hdis c hc hbad E hE => ?_⟩
  obtain ⟨EA, -, h2, h3⟩ := H r N (le_trans (le_max_left _ _) hr) hN (Or.inl hNK) ξ
  refine (h2 Z hin hdis E hE (Or.inl hNK)).trans (mul_le_mul_right ?_ 2)
  refine Finset.prod_le_pow_card _ _ _ fun z hz => ?_
  have hsub := hin z hz
  obtain ⟨-, -, h⟩ := h3 z hsub
  have hb : 0 < b := hε.trans_le hεb
  refine (h b hb hb1).trans ?_
  have hset : {ζ : ArwDensity.shift d z (cube d r) → Ht |
        dAbs r (ArwDensity.shift d z (cube d r))
          (fun x => bitReal (ξ ⟨x, hsub x.2⟩) - bitReal (ζ x)) ≤ b}
      ⊆ close d r (ArwDensity.shift d z (cube d r)) (c z) (2 * b) := by
    intro ζ hζ
    have h1 : dAbs r (ArwDensity.shift d z (cube d r))
        (fun x => bitReal (ξ ⟨x, hsub x.2⟩) - c z) ≤ ε / 8 := hc z hz hsub
    have h4 := dAbs_sub_le r (ArwDensity.shift d z (cube d r))
      (fun x => bitReal (ξ ⟨x, hsub x.2⟩) - c z)
      (fun x => bitReal (ξ ⟨x, hsub x.2⟩) - bitReal (ζ x))
    have h5 : (fun x : ArwDensity.shift d z (cube d r) =>
          (bitReal (ξ ⟨x, hsub x.2⟩) - c z) - (bitReal (ξ ⟨x, hsub x.2⟩) - bitReal (ζ x)))
        = fun x => bitReal (ζ x) - c z := funext fun x => by ring
    rw [h5] at h4
    have h6 : dAbs r (ArwDensity.shift d z (cube d r))
        (fun x => bitReal (ξ ⟨x, hsub x.2⟩) - bitReal (ζ x)) ≤ b := hζ
    show dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (ζ x) - c z) ≤ 2 * b
    linarith
  have hδr : δ r ≤ p / 4 := hrd r (le_trans (le_max_right _ _) hr)
  calc _ ≤ ENNReal.ofReal (1 - p) + ENNReal.ofReal (p / 2) :=
        add_le_add ((measure_mono hset).trans (hbad z hz))
          (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (1 - p / 2) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

end Fi

end HeightStacks
