import HighDimSeeded.Proofs.Shared.OExplore

/-!
# One generation of the oriented exploration against the free one

The two rules differ only when the new vertex lands on the position of an earlier one. From a
given parent at most `k` directions do that before vertex `k`, whatever the forest is.
-/

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace OCollide

open OExplore

variable {d h : ℕ} {lam r : ℝ}

/-- The directions from the parent of `k` to the positions of earlier vertices. -/
def bad (F : OForest d) (k : ℕ) : Finset (Fin d × Bool) :=
  Finset.univ.filter fun e =>
    ∃ j < k, (F j).isSome = true ∧ opos F j = opos F (parent k) + nbr (0 : Site d) e

lemma card_bad_le (F : OForest d) (k : ℕ) : (bad F k).card ≤ k := by
  have h1 : (bad F k).card ≤ ((Finset.range k).image (opos F)).card := by
    refine Finset.card_le_card_of_injOn (fun e => opos F (parent k) + nbr (0 : Site d) e) ?_ ?_
    · intro e he
      obtain ⟨j, hj, _, hp⟩ := (Finset.mem_filter.1 he).2
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, hp⟩
    · intro e _ e' _ hee
      exact nbr_zero_injective (add_left_cancel hee)
  exact h1.trans (Finset.card_image_le.trans_eq (Finset.card_range k))

lemma diff_le (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {g : OState d h → ℝ} {B : ℝ} (hg : ∀ t, |g t| ≤ B) (N : ℕ) :
    ∀ ks : List ℕ, (∀ k ∈ ks, k ≤ N) → ∀ F : OForest d,
      |gExplore oAdd lam r (oKids g) ks F - gExplore oFreeAdd lam r (oKids g) ks F|
        ≤ ks.length * (4 * B * (N / (2 * d))) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg fun _ => none)
  intro ks
  induction ks with
  | nil => intro _ F; simp [gExplore]
  | cons k ks ih =>
      intro hks F
      have ih' := ih fun j hj => hks j (List.mem_cons_of_mem _ hj)
      set δ : ℝ := 4 * B * (N / (2 * d)) with hδ
      have hδ0 : 0 ≤ δ := by positivity
      have hlen : (((k :: ks).length : ℕ) : ℝ) * δ = ks.length * δ + δ := by
        rw [List.length_cons]; push_cast; ring
      rw [hlen]
      simp only [gExplore]
      split
      · have hc : ∀ c : (Fin d × Bool) × Bool × Bool,
            |gExplore oAdd lam r (oKids g) ks (oAdd F k c)
              - gExplore oFreeAdd lam r (oKids g) ks (oFreeAdd F k c)|
              ≤ ks.length * δ + (if c.1 ∈ bad F k then 4 * B else 0) := by
          intro c
          by_cases hcb : c.1 ∈ bad F k
          · rw [ite_eq_left hcb]
            have h1 := ih' (oAdd F k c)
            have h2 := abs_gExplore_kids_le (add := oFreeAdd) hlam hd hr hg ks (oAdd F k c)
            have h3 := abs_gExplore_kids_le (add := oFreeAdd) hlam hd hr hg ks (oFreeAdd F k c)
            have h4 := abs_le.1 h1
            have h5 := abs_le.1 h2
            have h6 := abs_le.1 h3
            rw [abs_le]
            constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
          · rw [ite_eq_right hcb, add_zero]
            have e : oAdd F k c = oFreeAdd F k c := by
              refine oAdd_eq_oFreeAdd F k c fun j hj hs hp => hcb ?_
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, hs, hp⟩
            rw [← e]
            exact ih' _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hw : ∀ c : (Fin d × Bool) × Bool × Bool,
            |oWeight d lam r c * gExplore oAdd lam r (oKids g) ks (oAdd F k c)
              - oWeight d lam r c * gExplore oFreeAdd lam r (oKids g) ks (oFreeAdd F k c)|
              ≤ oWeight d lam r c * (ks.length * δ)
                + (if c.1 ∈ bad F k then oWeight d lam r c else 0) * (4 * B) := by
          intro c
          have h0 := oWeight_nonneg (d := d) hlam hr c
          rw [← mul_sub, abs_mul, abs_of_nonneg h0]
          refine (mul_le_mul_of_nonneg_left (hc c) h0).trans (le_of_eq ?_)
          split <;> ring
        refine (Finset.sum_le_sum fun c _ => hw c).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, oWeight_sum hd, one_mul,
          sum_oWeight_dir hd]
        have hcard : (((bad F k).card : ℕ) : ℝ) ≤ N := by
          exact_mod_cast (card_bad_le F k).trans (hks k List.mem_cons_self)
        have h7 : ((bad F k).card : ℝ) / (2 * d) * (4 * B) ≤ δ := by
          rw [hδ, mul_comm (4 * B)]
          gcongr
        linarith
      · exact (ih' F).trans (le_add_of_nonneg_right hδ0)

end OCollide

open OCollide in
theorem OCollideStmt_holds : OCollideStmt := by
  intro lam hlam h _
  refine ⟨2 ^ (2 * h + 2), by positivity, ?_⟩
  intro d hd r hr g B hg t
  rw [oMat_mulVec, oFreeMat_mulVec]
  have hks : ∀ k ∈ List.range' (2 ^ h - 1) (2 ^ h), k ≤ 2 ^ (h + 1) := by
    intro k hk
    have h1 := (List.mem_range'_1.1 hk).2
    rw [pow_succ]
    omega
  refine (diff_le hlam hd hr hg (2 ^ (h + 1)) _ hks (oForest t)).trans (le_of_eq ?_)
  have hd' : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact this.ne'
  rw [List.length_range']
  push_cast
  field_simp
  ring

end ArwHighDim.Seeded
