/-
Infinitely many jumps means that the tree is infinite, and so do infinitely many new visits
(l.196-201). Existing vertices are closed under parents, so a missing generation leaves finitely
many vertices, each with at most two jumps. A vertex with a child emits a jump, so a tree with
vertices in every generation has infinitely many jumps.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.VStep

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

private lemma JumpInf_genSet (k n : ℕ) : k ∈ genSet n ↔ gen k = n := by
  have h1 := VStep.gen_lt_iff k n
  have h2 := VStep.gen_lt_iff k (n + 1)
  rw [genSet, Finset.mem_Ico]
  omega

private lemma JumpInf_gen_parent (k : ℕ) (hk : k ≠ 0) : gen k = gen (parent k) + 1 := by
  obtain ⟨p, c, hc, e, hp, -⟩ := VStep.eq_child k hk
  rw [hp, e, VStep.gen_child p c hc]

private lemma JumpInf_down (seed : Bool) (h : ℕ∞) (ω : Marks d) (g k : ℕ)
    (ha : Alive seed h ω k) (hg : g ≤ gen k) : ∃ j, gen j = g ∧ Alive seed h ω j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases hg.eq_or_lt with he | hlt
    · exact ⟨k, he.symm, ha⟩
    have hk : k ≠ 0 := by
      rintro rfl
      have : gen 0 = 0 := VStep.gen_eq 0 0 (by norm_num) (by norm_num)
      omega
    have := JumpInf_gen_parent k hk
    exact ih (parent k) (by unfold parent; omega) (VStep.alive_parent seed h ω k hk ha)
      (by omega)

private lemma JumpInf_surv (h : ℕ∞) (ω : Marks d) :
    Surv h ω ↔ ∀ g, ∃ k, gen k = g ∧ Alive true h ω k := by
  classical
  refine forall_congr' fun g => ?_
  rw [Ntr, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, JumpInf_genSet]

/-- A tree which is not infinite has finitely many vertices. -/
private lemma JumpInf_bounded (h : ℕ∞) (ω : Marks d) (hs : ¬Surv h ω) :
    ∃ N, ∀ k, N ≤ k → ¬Alive true h ω k := by
  rw [JumpInf_surv] at hs
  obtain ⟨g, hg⟩ := not_forall.1 hs
  refine ⟨2 ^ g - 1, fun k hk ha => hg (JumpInf_down true h ω g k ha ?_)⟩
  have := VStep.gen_lt_iff k g
  omega

private lemma JumpInf_finite (f : ℕ → ℝ≥0∞) (N : ℕ) (h0 : ∀ k, N ≤ k → f k = 0)
    (h1 : ∀ k, f k ≠ ⊤) : ∑' k, f k ≠ ⊤ := by
  rw [tsum_eq_sum (s := Finset.range N) fun k hk => h0 k (by simpa using hk)]
  exact ENNReal.sum_ne_top.2 fun k _ => h1 k

/-- A vertex with a child emits a jump. -/
private lemma JumpInf_emitted (h : ℕ∞) (ω : Marks d) (k : ℕ) (hk : k ≠ 0)
    (ha : Alive true h ω k) : 1 ≤ emitted true h ω (parent k) := by
  unfold Alive at ha
  rw [data] at ha
  simp only [dite_eq_right hk, Bool.and_eq_true, decide_eq_true_eq] at ha
  unfold emitted
  omega

theorem JumpInfStmt_holds : JumpInfStmt := by
  classical
  intro d h ω
  have htop : jumpTotal true h ω = ⊤ → Surv h ω := by
    intro ht
    by_contra hs
    obtain ⟨N, hN⟩ := JumpInf_bounded h ω hs
    refine JumpInf_finite _ N (fun k hk => ?_) (fun k => ?_) ht
    · exact ite_eq_right (hN k hk)
    · split_ifs <;> simp
  refine ⟨⟨htop, fun hs => ?_⟩, fun ht => ?_⟩
  · have hv : ∀ g, ∃ v, gen v = g ∧ Alive true h ω v ∧ 1 ≤ emitted true h ω v := by
      intro g
      obtain ⟨k, hg, ha⟩ := (JumpInf_surv h ω).1 hs (g + 1)
      have hk : k ≠ 0 := by
        rintro rfl
        have : gen 0 = 0 := VStep.gen_eq 0 0 (by norm_num) (by norm_num)
        omega
      have := JumpInf_gen_parent k hk
      exact ⟨parent k, by omega, VStep.alive_parent true h ω k hk ha,
        JumpInf_emitted h ω k hk ha⟩
    choose v hg ha he using hv
    have hinj : Function.Injective v := fun a b hab => by
      rw [← hg a, ← hg b, hab]
    refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' g, (if Alive true h ω (v g) then (emitted true h ω (v g) : ℝ≥0∞) else 0) :=
          ENNReal.tsum_le_tsum fun g => by
            rw [ite_eq_left (ha g)]
            exact_mod_cast he g
      _ ≤ jumpTotal true h ω := ENNReal.tsum_comp_le_tsum_of_injective hinj
          fun k => if Alive true h ω k then (emitted true h ω k : ℝ≥0∞) else 0
  · by_contra hs
    obtain ⟨N, hN⟩ := JumpInf_bounded h ω hs
    refine JumpInf_finite _ N (fun k hk => ?_) (fun k => ?_) ht
    · exact ite_eq_right fun hc => hN k hk hc.1
    · split_ifs <;> simp

end ArwHighDim.Seeded
