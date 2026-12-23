/-
Least action: quotas which satisfy the particle inequality bound every legal run.
-/
import ExtremalInterval.StableQuota

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private lemma arrivals_mono (I : Instrs) {h h' : Site 1 → ℕ} (hh : ∀ y, h y ≤ h' y)
    (x : Site 1) : arrivals I h x ≤ arrivals I h' x :=
  Finset.sum_le_sum fun y _ => jumpsTo_mono (0, I) y x (hh y)

theorem pQuota_holds : pQuota := by
  intro hbal V I z h hq l
  induction l using List.reverseRecOn with
  | nil => exact fun _ x => by simp
  | append_singleton l a ih =>
    intro hl x
    rw [legal_snoc] at hl
    obtain ⟨hl, haV, ha⟩ := hl
    have ih := ih hl
    have hlt : l.count a < h a := by
      refine lt_of_le_of_ne (ih a) fun heq => ?_
      have b := hbal V I z l hl a
      have m := arrivals_mono I ih a
      have q := hq a haV
      rw [heq] at b
      have hc : count ((runList 1 (z, I) l).1 a) ≤ asleep I h a := by omega
      have has : asleep I h a ≤ 1 := by
        unfold asleep
        split_ifs <;> omega
      have e : asleep I (fun y => l.count y) a = asleep I h a := by
        unfold asleep
        simp only [heq]
      cases hη : (runList 1 (z, I) l).1 a with
      | none => rw [hη] at ha; simp [actives] at ha
      | some k =>
        rw [hη] at ha hc
        change 0 < k at ha
        change k ≤ asleep I h a at hc
        have h1 : asleep I h a = 1 := by omega
        rcases (sleep_state V I z l hl a).2 (e.trans h1) with h' | h' <;> rw [hη] at h'
        · cases h'
        · change 2 ≤ k at h'
          omega
    rw [List.count_append, List.count_singleton]
    by_cases hx : x = a
    · subst hx
      simp
      omega
    · simpa [Ne.symm hx] using ih x

end ArwExtremal
