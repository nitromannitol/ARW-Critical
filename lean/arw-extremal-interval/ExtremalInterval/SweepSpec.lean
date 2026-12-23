/-
What one step of the sweep from left to right does (l.485-508 of the text).
-/
import ExtremalInterval.Pieces

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private lemma lefts_succ (σ : ℕ → Instr 1) (k : ℕ) :
    lefts σ (k + 1) = lefts σ k + if σ k = some (0, false) then 1 else 0 := by
  unfold lefts
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- The first sleep on a good level gives a prefix on that level which ends with a sleep. -/
private lemma sleepPrefix {σ : ℕ → Instr 1} {l : ℕ} (h : Good σ l) :
    lefts σ (sInf {k | σ k = none ∧ lefts σ k = l} + 1) = l ∧
      sl σ (sInf {k | σ k = none ∧ lefts σ k = l} + 1) = 1 := by
  obtain ⟨h1, h2⟩ := Nat.sInf_mem (s := {k | σ k = none ∧ lefts σ k = l}) h
  constructor
  · rw [lefts_succ, h2, h1]
    simp
  · simp [sl, h1]

/-- The first prefix with `m` left jumps does not end with a sleep. -/
private lemma leftPrefix {σ : ℕ → Instr 1} (hr : ∀ m, ∃ k, lefts σ k = m) (m : ℕ) :
    lefts σ (sInf {k | lefts σ k = m}) = m ∧ sl σ (sInf {k | lefts σ k = m}) = 0 := by
  have h1 : lefts σ (sInf {k | lefts σ k = m}) = m := Nat.sInf_mem (s := {k | lefts σ k = m}) (hr m)
  refine ⟨h1, ?_⟩
  unfold sl
  rw [ite_eq_right]
  rintro ⟨h0, hn⟩
  obtain ⟨k, hk⟩ : ∃ k, sInf {k | lefts σ k = m} = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [hk] at h1 hn
  rw [Nat.add_sub_cancel] at hn
  rw [lefts_succ, hn] at h1
  simp at h1
  exact Nat.notMem_of_lt_sInf (s := {k | lefts σ k = m}) (by omega) h1

/-- If there is a good level in `[r, r + w]`, the sweep takes the highest one and one sleep. -/
private lemma pickH_good {σ : ℕ → Instr 1} {r w : ℕ} (h : ∃ l, r ≤ l ∧ l ≤ r + w ∧ Good σ l) :
    ∃ L, r ≤ L ∧ L ≤ r + w ∧ Good σ L ∧ (∀ l, r ≤ l → l ≤ r + w → Good σ l → l ≤ L) ∧
      lefts σ (pickH σ r w) = L ∧ sl σ (pickH σ r w) = 1 := by
  classical
  have hb : BddAbove {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l} := ⟨r + w, fun l hl => hl.2.1⟩
  have hm := Nat.sSup_mem (s := {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l}) h hb
  refine ⟨_, hm.1, hm.2.1, hm.2.2, fun l h1 h2 h3 => le_csSup hb ⟨h1, h2, h3⟩, ?_⟩
  rw [pickH, ite_eq_left h]
  exact sleepPrefix hm.2.2

theorem pSweepSpec_holds : pSweepSpec := by
  intro τ hτ j R W h
  have hnext : (sweep τ (j + 1)).2 = lefts (τ j) h + sl (τ j) h - R := rfl
  by_cases hg : ∃ l, R ≤ l ∧ l ≤ R + W ∧ Good (τ j) l
  · obtain ⟨L, h1, h2, h3, htop, hl, hs⟩ := pickH_good hg
    change lefts (τ j) h = L at hl
    change sl (τ j) h = 1 at hs
    rw [hnext, hl, hs]
    refine ⟨h1, h2, by omega, fun d hd hgood hbad => ?_, fun hno => ?_⟩
    · have hL : L = R + W - d := by
        have hle : R + W - d ≤ L := htop _ (by omega) (by omega) hgood
        by_contra hne
        exact hbad (R + W - L) (by omega) (by rwa [Nat.sub_sub_self h2])
      exact ⟨by omega, rfl⟩
    · have := hno (R + W - L) (by omega)
      rw [Nat.sub_sub_self h2] at this
      exact absurd h3 this
  · have hp : h = sInf {k | lefts (τ j) k = R + W} := ite_eq_right hg
    obtain ⟨hl, hs⟩ := leftPrefix (hτ j).1 (R + W)
    rw [← hp] at hl hs
    rw [hnext, hl, hs]
    refine ⟨by omega, le_rfl, by omega, fun d hd hgood _ => ?_, fun _ => ⟨by omega, rfl⟩⟩
    exact absurd ⟨R + W - d, by omega, by omega, hgood⟩ hg

end ArwExtremal
