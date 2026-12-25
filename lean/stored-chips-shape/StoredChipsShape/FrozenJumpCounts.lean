import StoredChipsShape.Claims
import StoredChipsThreshold.LegalListSupremum

/-!
The frozen process (S l.396): the jump counts are the least fixed point of the required numbers,
and they are the counts of every legal list that ends stable.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ} {k : ℕ} {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
  {b : Site d → ℕ → Fin (B + 1)}

/-! ### The least fixed point -/

theorem frozenReq_mono : Monotone (frozenReq k V t e b) := fun _ _ h x =>
  min_le_min (required_mono V t e b h x) le_rfl

theorem frozenReq_frozenJumps :
    frozenReq k V t e b (frozenJumps k V t e b) = frozenJumps k V t e b :=
  (⟨frozenReq k V t e b, frozenReq_mono⟩ : (Site d → ℕ∞) →o (Site d → ℕ∞)).map_lfp

theorem frozenJumps_le {u : Site d → ℕ∞} (h : frozenReq k V t e b u ≤ u) :
    frozenJumps k V t e b ≤ u :=
  (⟨frozenReq k V t e b, frozenReq_mono⟩ : (Site d → ℕ∞) →o (Site d → ℕ∞)).lfp_le h

theorem frozenReq_of_notMem (u : Site d → ℕ∞) {x : Site d} (hx : x ∉ V) :
    frozenReq k V t e b u x = 0 := by
  simp [frozenReq, required, hx]

theorem frozenJumps_of_notMem {x : Site d} (hx : x ∉ V) : frozenJumps k V t e b x = 0 := by
  rw [← frozenReq_frozenJumps]
  exact frozenReq_of_notMem _ hx

theorem frozenJumps_le_cap (x : Site d) : frozenJumps k V t e b x ≤ k := by
  rw [← frozenReq_frozenJumps]
  exact min_le_right _ _

theorem frozenJumps_le_jumps : frozenJumps k V t e b ≤ jumps V t e b :=
  frozenJumps_le fun x => (min_le_left _ _).trans (congrFun (required_jumps V t e b) x).le

/-- If no site of `V` is frozen, the frozen counts are the counts without freezing. -/
theorem frozenJumps_eq_jumps (h : ∀ x ∈ V, frozenJumps k V t e b x < k) :
    frozenJumps k V t e b = jumps V t e b := by
  refine le_antisymm frozenJumps_le_jumps (jumps_le V t e b fun x => ?_)
  by_cases hx : x ∈ V
  · have hF : min (required V t e b (frozenJumps k V t e b) x) (k : ℕ∞)
        = frozenJumps k V t e b x := congrFun frozenReq_frozenJumps x
    have hlt : required V t e b (frozenJumps k V t e b) x < k :=
      (min_lt_iff.1 (hF.trans_lt (h x hx))).resolve_right (lt_irrefl _)
    exact ((min_eq_left hlt.le).symm.trans hF).le
  · simp [required, hx]

theorem frozenJumps_mono {W : Finset (Site d)} {t' : Site d → ℕ} (hVW : V ⊆ W) (ht : t ≤ t') :
    frozenJumps k V t e b ≤ frozenJumps k W t' e b := by
  refine frozenJumps_le fun x => ?_
  by_cases hx : x ∈ V
  · refine le_trans (min_le_min ?_ le_rfl) (congrFun frozenReq_frozenJumps x).le
    unfold required
    rw [ite_eq_left hx, ite_eq_left (hVW hx)]
    exact upto_mono _ (add_le_add (by exact_mod_cast ht x) (Finset.sum_le_sum_of_subset hVW))
  · rw [frozenReq_of_notMem _ hx]
    exact zero_le

/-! ### Legal lists -/

theorem frozenLegal_nil : FrozenLegal k V t e b [] := fun _ hn => absurd hn (Nat.not_lt_zero _)

/-- A list with one more entry is legal if and only if the shorter one is and the entry may
jump. -/
private theorem frozenLegal_snoc {l : List (Site d)} {x : Site d} :
    FrozenLegal k V t e b (l ++ [x]) ↔ FrozenLegal k V t e b l ∧ Elig k V t e b l x := by
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_⟩
    · have h1 := h n (by rw [List.length_append]; omega)
      simp only [List.getElem_append_left hn, List.take_append_of_le_length hn.le] at h1
      exact h1
    · have h1 := h l.length (by simp)
      simpa using h1
  · rintro ⟨h, hx⟩ n hn
    rcases Nat.lt_or_ge n l.length with hnl | hnl
    · simp only [List.getElem_append_left hnl, List.take_append_of_le_length hnl.le]
      exact h n hnl
    · obtain rfl : n = l.length := by
        rw [List.length_append, List.length_singleton] at hn
        omega
      simpa using hx

/-- A legal list makes at most the jumps of every `u` that has the jumps which it requires. -/
theorem frozen_count_le {u : Site d → ℕ∞} (hu : frozenReq k V t e b u ≤ u) (l : List (Site d)) :
    FrozenLegal k V t e b l → ∀ y, (l.count y : ℕ∞) ≤ u y := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ y => by simp
  | append_singleton l x ih =>
    intro h y
    obtain ⟨hl, hx, hc⟩ := frozenLegal_snoc.1 h
    rw [count_snoc]
    split_ifs with hy
    · subst hy
      have hreq : frozenReq k V t e b (fun z => (l.count z : ℕ∞)) y
          = ((min (needed (b y) (arrAfter V t e l y)) k : ℕ) : ℕ∞) := by
        unfold frozenReq arrAfter
        rw [required_natCast (fun z => l.count z) hx]
        exact ((Nat.mono_cast (α := ℕ∞)).map_min).symm
      calc ((l.count y + 1 : ℕ) : ℕ∞)
          ≤ frozenReq k V t e b (fun z => (l.count z : ℕ∞)) y := by
            rw [hreq]; exact Nat.cast_le.2 (Nat.succ_le_of_lt hc)
        _ ≤ frozenReq k V t e b u y := frozenReq_mono (ih hl) y
        _ ≤ u y := hu y
    · exact ih hl y

theorem frozen_count_le_frozenJumps {l : List (Site d)} (hl : FrozenLegal k V t e b l)
    (x : Site d) : (l.count x : ℕ∞) ≤ frozenJumps k V t e b x :=
  frozen_count_le frozenReq_frozenJumps.le l hl x

theorem frozenLegal_length_le {l : List (Site d)} (hl : FrozenLegal k V t e b l) :
    l.length ≤ V.card * k := by
  have hmem : ∀ a ∈ (l : Multiset (Site d)), a ∈ V := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 (Multiset.mem_coe.1 ha)
    exact (hl n hn).1
  have hsum : ∑ a ∈ V, l.count a = l.length := by
    simpa using Multiset.sum_count_eq_card hmem
  have hcount : ∀ a ∈ V, l.count a ≤ k := fun a _ => by
    exact_mod_cast (frozen_count_le_frozenJumps hl a).trans (frozenJumps_le_cap a)
  rw [← hsum, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul V _ k hcount

/-- There is a legal list that ends stable. -/
theorem exists_frozenStable (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) :
    ∃ l, FrozenLegal k V t e b l ∧ FrozenStable k V t e b l := by
  by_contra hc
  have h : ∀ n, ∃ l, FrozenLegal k V t e b l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], frozenLegal_nil, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, hn⟩ := ih
      have hs : ¬ FrozenStable k V t e b l := fun hs => hc ⟨l, hl, hs⟩
      obtain ⟨a, ha⟩ := not_forall.1 hs
      exact ⟨l ++ [a], frozenLegal_snoc.2 ⟨hl, not_not.1 ha⟩, by simp [hn]⟩
  obtain ⟨l, hl, hn⟩ := h (V.card * k + 1)
  have := frozenLegal_length_le hl
  omega

/-- The counts of a legal list that ends stable are the jump counts. -/
theorem frozenJumps_eq_count {l : List (Site d)} (hl : FrozenLegal k V t e b l)
    (hs : FrozenStable k V t e b l) (x : Site d) : frozenJumps k V t e b x = (l.count x : ℕ∞) := by
  refine le_antisymm ?_ (frozen_count_le_frozenJumps hl x)
  refine frozenJumps_le (u := fun z => (l.count z : ℕ∞)) (fun z => ?_) x
  by_cases hz : z ∈ V
  · have h : min (needed (b z) (arrAfter V t e l z)) k ≤ l.count z :=
      not_lt.1 fun h => hs z ⟨hz, h⟩
    unfold frozenReq
    rw [required_natCast (fun y => l.count y) hz]
    rw [← (Nat.mono_cast (α := ℕ∞)).map_min]
    exact Nat.cast_le.2 h
  · rw [frozenReq_of_notMem _ hz]
    exact zero_le

end HeightStacks.Shape
