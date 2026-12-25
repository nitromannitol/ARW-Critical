import StoredChipsThreshold.Claims
import StoredChipsThreshold.JumpCountFacts

/-!
`LegalListSupremum`: the jump count is the supremum over the legal lists of jumps, and when it is
finite one legal list has exactly these counts. Nothing is asked of the heights: the number of
required jumps is a sum of natural numbers, so it grows with the number of arrivals.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

section Lists

variable {d B : ℕ} {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
  {b : Site d → ℕ → Fin (B + 1)}

theorem deliver_mono {u v : Site d → ℕ} (h : ∀ y, u y ≤ v y) (x : Site d) :
    deliver V e u x ≤ deliver V e v x :=
  Finset.sum_le_sum fun y _ => sentTo_mono e y x (h y)

/-- At finite numbers of jumps the required number is the one of `needed`. -/
theorem required_natCast (u : Site d → ℕ) {x : Site d} (hx : x ∈ V) :
    required V t e b (fun y => (u y : ℕ∞)) x = needed (b x) (t x + deliver V e u x) := by
  have h : (t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (u y)
      = ((t x + deliver V e u x : ℕ) : ℕ∞) := by
    rw [Finset.sum_congr rfl fun y _ => upto_natCast (sentTo_mono e y x) (u y)]
    unfold deliver
    push_cast
    rfl
  unfold required
  rw [ite_eq_left hx, h, upto_natCast (needed_mono (b x))]

theorem count_snoc (l : List (Site d)) (x y : Site d) :
    (l ++ [x]).count y = l.count y + if y = x then 1 else 0 := by
  rw [List.count_append]
  by_cases h : y = x
  · subst h
    simp
  · rw [List.count_eq_zero.2 (show y ∉ [x] by simpa using h), ite_eq_right h]

theorem legal_nil : LegalList V t e b [] := fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- A list with one more entry is legal when the shorter one is and the entry has its turn. -/
theorem legal_snoc {l : List (Site d)} {x : Site d} :
    LegalList V t e b (l ++ [x]) ↔ LegalList V t e b l ∧ x ∈ V ∧
      l.count x < needed (b x) (t x + deliver V e (fun y => l.count y) x) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have h1 := h k (by rw [List.length_append]; omega)
      simp only [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at h1
      exact h1
    · have h1 := h l.length (by simp)
      simpa using h1
  · rintro ⟨h, hx, hc⟩ k hk
    rcases Nat.lt_or_ge k l.length with hkl | hkl
    · simp only [List.getElem_append_left hkl, List.take_append_of_le_length hkl.le]
      exact h k hkl
    · obtain rfl : k = l.length := by
        rw [List.length_append, List.length_singleton] at hk
        omega
      simpa using And.intro hx hc

/-- A legal list makes at most the jumps of every `u` that has the jumps which it requires. -/
theorem legal_count_le {u : Site d → ℕ∞} (hu : required V t e b u ≤ u) (l : List (Site d)) :
    LegalList V t e b l → ∀ y, (l.count y : ℕ∞) ≤ u y := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ y => by simp
  | append_singleton l x ih =>
    intro h y
    obtain ⟨hl, hx, hc⟩ := legal_snoc.1 h
    rw [count_snoc]
    split_ifs with hy
    · subst hy
      calc ((l.count y + 1 : ℕ) : ℕ∞)
          ≤ needed (b y) (t y + deliver V e (fun z => l.count z) y) := by exact_mod_cast hc
        _ = required V t e b (fun z => (l.count z : ℕ∞)) y :=
            (required_natCast (fun z => l.count z) hx).symm
        _ ≤ required V t e b u y := required_mono V t e b (ih hl) y
        _ ≤ u y := hu y
    · exact ih hl y

/-- Two legal lists have a legal list that makes at least the jumps of both. -/
theorem legal_merge {l1 : List (Site d)} (h1 : LegalList V t e b l1) (l2 : List (Site d)) :
    LegalList V t e b l2 → ∃ l, LegalList V t e b l ∧ (∀ y, l1.count y ≤ l.count y) ∧
      ∀ y, l2.count y ≤ l.count y := by
  induction l2 using List.reverseRecOn with
  | nil => exact fun _ => ⟨l1, h1, fun _ => le_rfl, fun y => by simp⟩
  | append_singleton l x ih =>
    intro h
    obtain ⟨hl, hx, hc⟩ := legal_snoc.1 h
    obtain ⟨m, hm, h1m, h2m⟩ := ih hl
    by_cases hlt : l.count x < m.count x
    · refine ⟨m, hm, h1m, fun y => ?_⟩
      rw [count_snoc]
      split_ifs with hy
      · subst hy
        exact hlt
      · exact h2m y
    · refine ⟨m ++ [x], legal_snoc.2 ⟨hm, hx, ?_⟩, fun y => ?_, fun y => ?_⟩
      · exact ((not_lt.1 hlt).trans_lt hc).trans_le
          (needed_mono _ (Nat.add_le_add_left (deliver_mono h2m x) _))
      · rw [count_snoc]
        exact (h1m y).trans (Nat.le_add_right _ _)
      · rw [count_snoc, count_snoc]
        exact Nat.add_le_add_right (h2m y) _

/-- After a legal list the site `x` can go on until it has made the jumps required there. -/
theorem legal_reach {l : List (Site d)} (hl : LegalList V t e b l) {x : Site d} (hx : x ∈ V)
    (m : ℕ) : m ≤ needed (b x) (t x + deliver V e (fun y => l.count y) x) →
      ∃ l', LegalList V t e b l' ∧ (∀ y, l.count y ≤ l'.count y) ∧ m ≤ l'.count x := by
  induction m with
  | zero => exact fun _ => ⟨l, hl, fun _ => le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    intro hm
    obtain ⟨l', hl', hle, hml⟩ := ih (Nat.le_of_succ_le hm)
    by_cases hlt : m < l'.count x
    · exact ⟨l', hl', hle, hlt⟩
    · refine ⟨l' ++ [x], legal_snoc.2 ⟨hl', hx, ?_⟩, fun y => ?_, ?_⟩
      · exact ((not_lt.1 hlt).trans_lt hm).trans_le
          (needed_mono _ (Nat.add_le_add_left (deliver_mono hle x) _))
      · rw [count_snoc]
        exact (hle y).trans (Nat.le_add_right _ _)
      · rw [count_snoc, ite_eq_left rfl]
        exact Nat.succ_le_succ hml

variable (V t e b)

/-- A sequence of legal lists with growing counts that overtakes every legal list. -/
theorem exists_legal_seq : ∃ L : ℕ → List (Site d), (∀ k, LegalList V t e b (L k)) ∧
    (∀ y, Monotone fun k => (L k).count y) ∧
    ∀ l, LegalList V t e b l → ∃ k, ∀ y, l.count y ≤ (L k).count y := by
  have : Nonempty {l // LegalList V t e b l} := ⟨⟨[], legal_nil⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {l // LegalList V t e b l}
  choose g hg h1 h2 using fun a c : {l // LegalList V t e b l} => legal_merge a.2 c.1 c.2
  let L : ℕ → {l // LegalList V t e b l} := fun k =>
    Nat.rec (f 0) (fun k a => ⟨g a (f (k + 1)), hg a (f (k + 1))⟩) k
  refine ⟨fun k => (L k).1, fun k => (L k).2, fun y => monotone_nat_of_le_succ fun k =>
    h1 (L k) (f (k + 1)) y, fun l hl => ?_⟩
  obtain ⟨k, hk⟩ := hf ⟨l, hl⟩
  refine ⟨k, fun y => ?_⟩
  have hc : l.count y = (f k).1.count y := by rw [hk]
  rw [hc]
  cases k with
  | zero => exact le_rfl
  | succ k => exact h2 (L k) (f (k + 1)) y

/-- The counts of such a sequence grow to the jump counts. -/
theorem exists_legal_seq_jumps : ∃ L : ℕ → List (Site d), (∀ k, LegalList V t e b (L k)) ∧
    (∀ y, Monotone fun k => (L k).count y) ∧
    ∀ x, jumps V t e b x = ⨆ k, ((L k).count x : ℕ∞) := by
  obtain ⟨L, hL, hmono, hover⟩ := exists_legal_seq V t e b
  refine ⟨L, hL, hmono, fun x => le_antisymm ?_ (iSup_le fun k =>
    legal_count_le (required_jumps V t e b).le (L k) (hL k) x)⟩
  refine jumps_le V t e b (u := fun y => ⨆ k, ((L k).count y : ℕ∞)) (fun x => ?_) x
  by_cases hx : x ∈ V
  · have hg : ∀ y, Monotone fun k => upto (sentTo e y x) ((L k).count y : ℕ∞) :=
      fun y _ _ h => upto_mono _ (by exact_mod_cast hmono y h)
    have hsup : required V t e b (fun y => ⨆ k, ((L k).count y : ℕ∞)) x
        = ⨆ k, required V t e b (fun y => ((L k).count y : ℕ∞)) x := by
      unfold required
      simp only [ite_eq_left hx, upto_iSup]
      rw [ENat.sum_iSup_of_monotone hg, ENat.add_iSup, upto_iSup]
    rw [hsup]
    refine iSup_le fun k => ?_
    rw [required_natCast (fun y => (L k).count y) hx]
    obtain ⟨l, hl, -, hm⟩ := legal_reach (hL k) hx _ le_rfl
    obtain ⟨j, hj⟩ := hover l hl
    exact le_iSup_of_le j (Nat.cast_le.2 (hm.trans (hj x)))
  · unfold required
    rw [ite_eq_right hx]
    exact zero_le

end Lists

/-- **`LegalListSupremum`.** -/
theorem legalListSupremum_holds : LegalListSupremum := by
  intro R d _ V t e b
  obtain ⟨L, hL, hmono, hsup⟩ := exists_legal_seq_jumps V t e b
  refine ⟨fun x => le_antisymm ?_ (iSup₂_le fun l hl =>
    legal_count_le (required_jumps V t e b).le l hl x), fun hfin => ?_⟩
  · rw [hsup x]
    exact iSup_le fun k => le_iSup₂ (f := fun (l : List (Site d)) (_ : LegalList V t e b l) =>
      (l.count x : ℕ∞)) (L k) (hL k)
  · have hatt : ∀ x, ∃ k, ((L k).count x : ℕ∞) = jumps V t e b x := fun x => by
      rw [hsup x]
      exact ENat.exists_eq_iSup_of_lt_top (hsup x ▸ lt_top_iff_ne_top.2 (hfin x))
    choose K hK using hatt
    refine ⟨L (V.sup K), hL _, fun x => le_antisymm
      (legal_count_le (required_jumps V t e b).le _ (hL _) x) ?_⟩
    by_cases hx : x ∈ V
    · rw [← hK x]
      exact_mod_cast hmono x (Finset.le_sup hx)
    · rw [jumps_of_notMem V t e b hx]
      exact zero_le

end HeightStacks.Threshold
