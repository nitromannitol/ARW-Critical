/-
`th:unif`, l.2032: shifting a window that stays far from both sinks by one place changes its law
little. The window at `x` on `1, ..., n` and the window at `x - 1` are both compared with the window
at `x` on `1, ..., n + 1`: the second by `le:tv`, the first by `le:tv` after reflection.
-/
import PairedD1.Uniform.Statements
import PairedD1.Chain.StatLine
import PairedD1.Avalanche.AvalancheBasics

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwStacks ArwDensity ArwPoint ArwHyper
open scoped Classical ENNReal

namespace ArwPaired

namespace TransProof

/-- The reflection of the interval carries the line network onto itself. -/
lemma flip_line (n : ℕ) :
    Relabels (lineZ n) (lineZ n) Fin.revPerm (fun _ => Equiv.boolNot) := by
  refine ⟨fun i => ?_, fun i a => ?_⟩
  · change coin (1 / 2) = (coin (1 / 2)).map Equiv.boolNot
    have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h' : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
      rw [h]; exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
    have hc : ∀ b : Bool, coin (1 / 2) b = 2⁻¹ := fun b => by
      rw [coin, PMF.ofFintype_apply]
      cases b
      · simp only [Bool.cond_false, h', ENNReal.one_sub_inv_two]
      · simp only [Bool.cond_true, h']
    ext b
    rw [PMF.map_apply, tsum_bool, hc]
    cases b <;> simp [-one_div, hc, Equiv.boolNot]
  · have hi := i.2
    have hr : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
    cases a
    · change (lineZ n).head (Fin.rev i) true = ((lineZ n).head i false).map Fin.revPerm
      simp only [lineZ, Bool.cond_true, Bool.cond_false]
      by_cases h0 : i.1 = 0
      · rw [dite_eq_right (by omega), ite_eq_left h0, Option.map_none]
      · rw [dite_eq_left (by omega), ite_eq_right h0, Option.map_some]
        refine congrArg some (Fin.ext ?_)
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
    · change (lineZ n).head (Fin.rev i) false = ((lineZ n).head i true).map Fin.revPerm
      simp only [lineZ, Bool.cond_true, Bool.cond_false]
      by_cases h0 : i.1 + 1 < n
      · rw [dite_eq_left h0, ite_eq_right (by omega), Option.map_some]
        refine congrArg some (Fin.ext ?_)
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      · rw [dite_eq_right h0, ite_eq_left (by omega), Option.map_none]

/-- The terminal law of the line is invariant under reflection. -/
lemma stat_flip (n : ℕ) :
    Measure.map (relabel Fin.revPerm) ((lineZ n).stat parityBits)
      = (lineZ n).stat parityBits := by
  have hstat : Stationary (parityBits (V := seg 1 n)) :=
    (BitLawsStationary_holds (V := seg 1 n)).2
  have both : Relabels (gridNet 1 (seg 1 n)) (lineZ n)
      ((LineProof.num n).trans Fin.revPerm)
      (fun _ => (Equiv.uniqueProd Bool (Fin 1)).trans Equiv.boolNot) := by
    refine ⟨fun i => ?_, fun i a => ?_⟩
    · have h1 := (LineProof.relabels n).1 i
      have h2 := (flip_line n).1 (LineProof.num n i)
      rw [Equiv.trans_apply, h2, h1, PMF.map_comp]
      rfl
    · have h1 := (LineProof.relabels n).2 i a
      have h2 := (flip_line n).2 (LineProof.num n i) (Equiv.uniqueProd Bool (Fin 1) a)
      rw [Equiv.trans_apply, Equiv.trans_apply, h2, h1, Option.map_map]
      rfl
  have H : ∀ (e : seg 1 n ≃ Fin n) (f : seg 1 n → (Fin 1 × Bool ≃ Bool)),
      Relabels (gridNet 1 (seg 1 n)) (lineZ n) e f →
      (lineZ n).stat parityBits
        = Measure.map (relabel e) ((gridNet 1 (seg 1 n)).stat parityBits) := by
    intro e f hr
    have h := StatRelabel_holds (seg 1 n) (Fin n) (fun _ => Fin 1 × Bool) (fun _ => Bool)
      (gridNet 1 (seg 1 n)) (lineZ n) e f hr (GridTransient_holds 1 (seg 1 n)) parityBits hstat
    have hb : Measure.map (relabel e) (parityBits (V := seg 1 n)) = parityBits :=
      parityBits_comp _ e.symm.injective
    rwa [hb] at h
  have hA := H _ _ (LineProof.relabels n)
  have hB := H _ _ both
  conv_lhs => rw [hA]
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  exact hB.symm

/-- Reflection of a window. -/
lemma pat_flip (n x m : ℕ) (h : x + m ≤ n) (E : Set (Fin m → Bool)) :
    pat n x m E = pat n (n - (x + m)) m ((fun z => z ∘ Fin.rev) ⁻¹' E) := by
  unfold pat
  conv_lhs => rw [← stat_flip n]
  rw [map_measureReal_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
  congr 1
  ext y
  have key : part x m (relabel Fin.revPerm y) = part (n - (x + m)) m y ∘ Fin.rev := by
    funext j
    have hj := j.2
    have hr : (Fin.rev j).1 = m - (j.1 + 1) := Fin.val_rev j
    have h1 : x + j.1 < n := by omega
    have h2 : n - (x + m) + (Fin.rev j).1 < n := by omega
    simp only [part, Function.comp_apply, dite_eq_left h1, dite_eq_left h2, relabel]
    congr 1
    refine Fin.ext ?_
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, key]

/-- A window as an event on all the sites from its left end on. -/
lemma pat_tail (N a m L : ℕ) (h : m ≤ L) (E : Set (Fin m → Bool)) :
    pat N a L ((fun z (j : Fin m) => z ⟨j.1, lt_of_lt_of_le j.2 h⟩) ⁻¹' E) = pat N a m E := rfl

lemma pat_mem (N a m : ℕ) (E : Set (Fin m → Bool)) : 0 ≤ pat N a m E ∧ pat N a m E ≤ 1 := by
  have : IsProbabilityMeasure ((lineZ N).stat parityBits) := AvBasics.pile_prob N
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

end TransProof

open TransProof in
/-- L.2032: `le:tv` gives the bound for a shift by one place. -/
theorem TransAt_holds : ∀ γ : ℝ, 0 < γ → TvAt γ → TransAt γ := by
  intro γ hγ ⟨C, hC, htv⟩
  refine ⟨2 * max C 1, by positivity, ?_⟩
  intro n m x D hD hm hx hxn E
  have hz : -(γ / 3) ≤ 0 := by linarith
  -- the window at `y` on `n + 1` sites against the window at `y - 1` on `n` sites
  have step : ∀ y, D ≤ y → y + m ≤ n → ∀ F : Set (Fin m → Bool),
      |pat (n + 1) y m F - pat n (y - 1) m F| ≤ max C 1 * (D : ℝ) ^ (-(γ / 3)) := by
    intro y hy hyn F
    by_cases h1 : y = 1
    · have hD1 : D = 1 := by omega
      rw [hD1, Nat.cast_one, Real.one_rpow, mul_one]
      refine le_trans ?_ (le_max_right C 1)
      have a := pat_mem (n + 1) y m F
      have b := pat_mem n (y - 1) m F
      exact abs_sub_le_iff.2 ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
    · have hL : m ≤ n + 1 - y := by omega
      have h := htv n y (by omega) (by omega)
        ((fun z (j : Fin m) => z ⟨j.1, lt_of_lt_of_le j.2 hL⟩) ⁻¹' F)
      rw [pat_tail (n + 1) y m _ hL F, pat_tail n (y - 1) m _ hL F] at h
      refine h.trans (mul_le_mul (le_max_left C 1) ?_ (by positivity) (by positivity))
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hD) (by exact_mod_cast hy) hz
  have hA := step x hx (by omega) E
  have hB := step (n + 1 - (x + m)) (by omega) (by omega) ((fun z => z ∘ Fin.rev) ⁻¹' E)
  have e1 : pat (n + 1) x m E
      = pat (n + 1) (n + 1 - (x + m)) m ((fun z => z ∘ Fin.rev) ⁻¹' E) :=
    pat_flip (n + 1) x m (by omega) E
  have e2 : pat n x m E
      = pat n (n + 1 - (x + m) - 1) m ((fun z => z ∘ Fin.rev) ⁻¹' E) := by
    rw [pat_flip n x m (by omega) E]
    congr 1
    omega
  rw [← e1, ← e2] at hB
  rw [abs_sub_comm] at hB
  refine (abs_sub_le (pat n x m E) (pat (n + 1) x m E) (pat n (x - 1) m E)).trans ?_
  linarith

end ArwPaired
