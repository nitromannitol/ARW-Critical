import ArwHockey.Root

/-!
After `k` additions the law of the configuration is the average, over the words of `k` sites, of
the law obtained from the numbers of letters.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

section Words

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

omit [Fintype V] in
/-- One more letter adds one to the number of that letter. -/
lemma cnt_snoc {k : ℕ} (w : Fin k → V) (i v : V) :
    cnt (Fin.snoc w i : Fin (k + 1) → V) v = cnt w v + if i = v then 1 else 0 := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype V] in
/-- Adding a particle at `i` to the input of the word `w` gives the input of the longer word. -/
lemma addParticle_cnt {k : ℕ} (w : Fin k → V) (i : V) :
    addParticle (fun v => some (cnt w v)) i =
      fun v => some (cnt (Fin.snoc w i : Fin (k + 1) → V) v) := by
  funext v
  unfold addParticle
  rw [cnt_snoc]
  by_cases h : v = i
  · subst h
    rw [Function.update_self]
    simp [arrive]
  · rw [Function.update_of_ne h]
    simp [Ne.symm h]

/-- With no particle the law is the empty pattern. -/
lemma law_zero (hN : Admissible N) (y : V → Bool) :
    law N (fun _ => 0) y = (Pi.single (fun _ => false) 1 : (V → Bool) → ℝ) y := by
  have hs : Stable (ofPattern (fun _ : V => false)) := by
    rw [stable_iff_stableOn]
    intro i _
    simp [ofPattern, actives]
  have h0 : (fun _ : V => (some 0 : Option ℕ)) = ofPattern (fun _ : V => false) := by
    funext v; simp [ofPattern]
  have hp : pattern (ofPattern (fun _ : V => false)) = fun _ => false := by
    funext v; simp [pattern, ofPattern]
  unfold law
  rw [h0, lawFrom_eq_stab' hN, stab_of_stable ((stable_iff_stableOn _).mp hs)]
  unfold atPat
  rw [hp, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- One addition to the law of a word, summed over the sites. -/
lemma addAt_word (hN : Admissible N) {k : ℕ} (w : Fin k → V) (i : V) (y : V → Bool) :
    ∑ x, law N (cnt w) x * lawFrom N (addParticle (ofPattern x) i) y =
      law N (cnt (Fin.snoc w i : Fin (k + 1) → V)) y := by
  unfold law
  rw [sum_lawFrom_add hN, addParticle_cnt]

end Words

theorem wordLaw : WordLaw := by
  intro d lam hd hlam V _ k
  have hN := gridAdmissible d hd lam hlam V
  induction k with
  | zero =>
    intro y
    have h : ∀ w : Fin 0 → V, cnt w = fun _ => 0 := fun w => by
      funext v; simp [cnt]
    rw [Finset.sum_congr rfl fun w _ => by rw [h w, law_zero hN]]
    simp [chain]
  | succ k ih =>
    intro y
    have hstep : chain d lam V (k + 1) = driven d lam V (chain d lam V k) := by
      unfold chain
      rw [Function.iterate_succ_apply']
    have hadd : ∀ i : V, addAt (grid d lam V) i (chain d lam V k) y =
        (∑ w : Fin k → V, law (grid d lam V) (cnt (Fin.snoc w i : Fin (k + 1) → V)) y)
          / (V.card : ℝ) ^ k := by
      intro i
      rw [addAt_eq]
      simp only [ih, div_mul_eq_mul_div, Finset.sum_mul]
      rw [← Finset.sum_div, Finset.sum_comm]
      exact congrArg (· / (V.card : ℝ) ^ k)
        (Finset.sum_congr rfl fun w _ => addAt_word hN w i y)
    have hsum : ∑ i : V, ∑ w : Fin k → V,
          law (grid d lam V) (cnt (Fin.snoc w i : Fin (k + 1) → V)) y =
        ∑ w : Fin (k + 1) → V, law (grid d lam V) (cnt w) y := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (k + 1) => V) _ _ fun _ => rfl
    rw [hstep]
    unfold driven
    rw [Finset.sum_congr rfl fun i _ => hadd i, ← Finset.sum_div, hsum, div_div, ← pow_succ]

#print axioms wordLaw

end ArwHockey
