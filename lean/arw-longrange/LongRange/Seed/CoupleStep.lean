/-
Omitting all but the last `h` ancestors (lines 142-144): if no repeat falls outside the ancestor
subtree, the lookback `h` and the lookback `L` read the same earlier visit at each of the first `L`
steps, so the two explorations agree.
-/
import LongRange.StageBSeedParts
import LongRange.StepLaw
import LongRange.MarkLaws
import LongRange.WalkMassPiece
import LongRange.Seed.ExploreMeasurable

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {d : ℕ} (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d)

private lemma keep_suffix (s : Exploration d) : s.1 <:+ (exploreKeep K h ω s).1 := by
  obtain ⟨done, rest⟩ := s
  rcases rest with _ | ⟨⟨w, x⟩, rest⟩
  · simp [exploreKeep]
  · exact List.suffix_cons _ _

private lemma done_suffix_le {n m : ℕ} (hnm : n ≤ m) :
    (after K h n ω).1 <:+ (after K h m ω).1 := by
  induction m, hnm using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ m _ ih =>
    rw [after_succ]
    exact ih.trans (keep_suffix K h ω _)

private lemma find_agree (L : ℕ) (w : List (Fin 2)) (x : Site d) (hw : w.length ≤ L)
    (done : List (Visit d)) (hd : ∀ v ∈ done, x = v.pos → w.take (w.length - h) <+: v.addr) :
    (open Classical in
      done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr))
      = open Classical in
        done.find? fun v => decide (v.pos = x ∧ w.take (w.length - L) <+: v.addr) := by
  classical
  induction done with
  | nil => rfl
  | cons v done ih =>
    have e : decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr)
        = decide (v.pos = x ∧ w.take (w.length - L) <+: v.addr) := by
      rw [decide_eq_decide, Nat.sub_eq_zero_of_le hw, List.take_zero]
      exact and_congr_right fun hv =>
        iff_of_true (hd v (List.mem_cons_self ..) hv.symm) List.nil_prefix
    simp only [List.find?_cons, e, ih fun u hu => hd u (List.mem_cons_of_mem _ hu)]

/-- Without repeats outside the ancestor subtree the two explorations agree. -/
private lemma after_eq (L : ℕ) (hN : NoOutsideRepeat K h L ω) :
    after K h L ω = after K L L ω := by
  suffices ∀ n ≤ L, after K h n ω = after K L n ω from this L le_rfl
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    rw [after_succ, after_succ, ← ih (by omega)]
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rfl
    have hw : w.length ≤ n :=
      length_queue_keep ω n (w, x) (by rw [e]; exact List.mem_cons_self ..)
    have hd : ∀ v ∈ done, x = v.pos → w.take (w.length - h) <+: v.addr := by
      have hs := done_suffix_le K h ω hn
      rw [after_succ, e] at hs
      have := hN.sublist hs.sublist
      exact (List.pairwise_cons.1 this).1
    simp only [exploreKeep, find_agree h L w x (by omega) done hd]

theorem CoupleStep_holds : CoupleStep := by
  intro hC d hd lam hlam k h hk hh
  obtain ⟨α₀, hα₀, hb⟩ := hC d hd lam hlam k h hk hh
  refine ⟨min α₀ (1 / 4), lt_min hα₀ (by norm_num), fun α hα r hr K hK => ?_⟩
  obtain ⟨-, c₀, C₀, -, -, hmass⟩ := WalkMassPiece_holds d hd
  obtain ⟨-, -, hP, hsum⟩ := hmass α ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob (Short.MarkLaws.sOf_nonneg hlam)
    (Short.MarkLaws.sOf_lt_one hlam).le
  have := Short.StepLawFacts.prob α (fun x => (hP x).1) hsum
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    unfold markLaw; infer_instance
  obtain ⟨h1, h2⟩ := hb α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ r hr K hK
  refine ⟨le_trans (measureReal_mono ?_) h1, le_trans (measureReal_mono ?_) h2⟩
  · exact fun ω hne hN => hne (after_eq K h ω _ hN)
  · exact fun ω hne hN => hne (after_eq K h (rootZero ω) _ hN)

end StageB
end ArwLongrange
