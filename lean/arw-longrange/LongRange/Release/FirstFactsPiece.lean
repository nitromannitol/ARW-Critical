/-
`FirstFactsPiece` (lines 223-233 of the text): the error of `eq:first` in coefficient norm, over all
sets and over the sets which contain a given other site. Both are averages over the steps of the
bounds of `FirstFactsTools`, so they are bounded by the probability of a late hit, respectively of
a late hit together with a visit.
-/
import LongRange.Release.FirstFactsTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

open FirstFacts

private lemma sOf_pos_le (lam : ℝ) (h : 0 < lam) : 0 < sOf lam ∧ sOf lam ≤ 1 := by
  unfold sOf
  refine ⟨div_pos h (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

open Classical in
/-- The error over a family `𝒮` of sets, from a bound on each path by an event `E`. -/
private lemma err_sum (h1 : LevelOnePiece) (h2 : TreeQueuePiece) (hf : TreeFubiniPiece)
    (hm : MeanLeadPiece) {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (P : V → V → ℝ) (ε c s p r : ℝ) (D : ℕ) (hK : Kernel P ε c) (hD : 2 ≤ D) (hs : s ≠ 0)
    (v : V) (𝒮 : Finset (Finset V)) (K : ℝ) (E : (Fin (2 ^ D) → V) → Prop)
    (hE : ∀ Y, pathW P D Y ≠ 0 → ∑ B ∈ 𝒮, |cf (fun _ => r)
      (fun x => treeVal s p r D ∅ (posY D v Y) v x (endProd r ∅ {v}) -
        mPath s p r (posY D v Y) v x) B| ≤ K * (if E Y then 1 else 0)) :
    ∑ B ∈ 𝒮, |mu P s p r D 1 ({v}, {v}, B) - lead s p r P v B| ≤ K * pathProb P D E := by
  refine (Finset.sum_le_sum fun B _ =>
    diff_lead h1 h2 hf hm P ε c s p r D hK hD hs v B).trans ?_
  rw [Finset.sum_comm, pathProb, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← Finset.mul_sum]
  by_cases hY : pathW P D Y = 0
  · simp [hY]
  have h0 : 0 ≤ pathW P D Y := Finset.prod_nonneg fun k _ => hK.nonneg _ _
  refine (mul_le_mul_of_nonneg_left (hE Y hY) h0).trans (le_of_eq ?_)
  ring

theorem FirstFactsPiece_holds : FirstFactsPiece := by
  intro h1 h2 hf h3 h4 h5 hm ho ht
  constructor
  · intro lam hlam q hq c hc
    obtain ⟨C, hC, h⟩ := ho q hq c hc
    refine ⟨3 ^ (2 ^ (2 * q)) * 3 * C, by positivity, ?_⟩
    intro V _ _ _ P ε p r hK h3' hp hr _ v
    classical
    obtain ⟨hs0, hs1⟩ := sOf_pos_le lam hlam
    have hD : 2 ≤ 2 * q := by omega
    have := err_sum h1 h2 hf hm P ε c (sOf lam) p r (2 * q) hK hD hs0.ne' v Finset.univ
      (3 ^ (2 ^ (2 * q)) * 3) (fun Y => LateHit (2 * q) (posY (2 * q) v Y) v)
      (fun Y hY => (diff_coef h3 h4 h5 hD ⟨hs0.le, hs1⟩ hp hr (posY (2 * q) v Y) v
        (first_step_ne P hD (hK.diag 0) v Y hY) _ rfl).1)
    refine this.trans ?_
    rw [mul_assoc _ C]
    exact mul_le_mul_of_nonneg_left (h V P ε hK h3' v) (by positivity)
  · intro lam hlam q hq c hc
    obtain ⟨C, hC, h⟩ := ht q hq c hc
    refine ⟨3 ^ (2 ^ (2 * q)) * 3 * C, by positivity, ?_⟩
    intro V _ _ _ P ε p r hK h3' hp hr _ v w hvw
    classical
    obtain ⟨hs0, hs1⟩ := sOf_pos_le lam hlam
    have hD : 2 ≤ 2 * q := by omega
    have := err_sum h1 h2 hf hm P ε c (sOf lam) p r (2 * q) hK hD hs0.ne' v
      (Finset.univ.filter (fun B : Finset V => w ∈ B)) (3 ^ (2 ^ (2 * q)) * 3)
      (fun Y => LateHit (2 * q) (posY (2 * q) v Y) v ∧ Visits (2 * q) (posY (2 * q) v Y) w)
      (fun Y hY => by
        convert (diff_coef h3 h4 h5 hD ⟨hs0.le, hs1⟩ hp hr (posY (2 * q) v Y) v
          (first_step_ne P hD (hK.diag 0) v Y hY) _ rfl).2 w)
    refine this.trans ?_
    have e : 3 ^ (2 ^ (2 * q)) * 3 * C * ε ^ 2 * P v w =
        3 ^ (2 ^ (2 * q)) * 3 * (C * ε ^ 2 * P v w) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (h V P ε hK h3' v w hvw) (by positivity)

end Release
end StageB
end ArwLongrange
