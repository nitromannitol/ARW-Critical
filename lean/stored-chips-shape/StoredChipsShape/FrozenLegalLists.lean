import ArwDensity.Conservation
import StoredChipsShape.Claims
import StoredChipsThreshold.RequiredJumps
import StoredChipsThreshold.LegalListSupremum

/-!
Lists of single jumps of the frozen process (S l.396-401): what one more jump changes, the bounds
for the counts of a legal list, the particles present when the heights start at `0` and rise by at
most `1`, and the final numbers of particles read from a stable legal list. For `PairOccasion`,
`PairTrap`, `PairStep` and `FrozenMeanInequality`.
-/

open ArwMonotonicity ArwDensity ArwStacks
open scoped Classical
open HeightStacks.Threshold HeightStacks.Threshold.TwoStage

namespace HeightStacks.Shape

variable {d B k : ℕ} {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
  {b : Site d → ℕ → Fin (B + 1)} {rk : Site d → ℕ}

theorem Adj.ne_sites {x y : Site d} (h : Adj x y) : x ≠ y := by
  rintro rfl
  simp [Adj] at h

/-! ### One more jump -/

theorem sentTo_succ (e : DirSt d) (y x : Site d) (n : ℕ) :
    sentTo e y x (n + 1) = sentTo e y x n + if nbr y (e y n) = x then 1 else 0 := by
  simp only [sentTo, Finset.card_filter, Finset.sum_range_succ]

/-- One more jump, from `a`, brings one particle to the site that the direction points to. -/
theorem arrAfter_snoc (t : Site d → ℕ) (e : DirSt d) (w : List (Site d)) {a : Site d} (ha : a ∈ V)
    (x : Site d) : arrAfter V t e (w ++ [a]) x
      = arrAfter V t e w x + if nbr a (e a (w.count a)) = x then 1 else 0 := by
  have h : ∀ y ∈ V, sentTo e y x ((w ++ [a]).count y) = sentTo e y x (w.count y)
      + if y = a then (if nbr a (e a (w.count a)) = x then 1 else 0) else 0 := by
    intro y _
    by_cases hy : y = a
    · subst hy
      rw [count_snoc, ite_eq_left rfl, ite_eq_left rfl, sentTo_succ]
    · rw [count_snoc, ite_eq_right hy, ite_eq_right hy, add_zero, add_zero]
  unfold arrAfter Threshold.deliver
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq' V a, ite_eq_left ha,
    add_assoc]

theorem presentAfter_snoc (t : Site d → ℕ) (e : DirSt d) (w : List (Site d)) {a : Site d}
    (ha : a ∈ V) (x : Site d) : presentAfter V t e (w ++ [a]) x
      = presentAfter V t e w x + (if nbr a (e a (w.count a)) = x then 1 else 0)
        - if x = a then 1 else 0 := by
  unfold presentAfter
  rw [arrAfter_snoc t e w ha, count_snoc]
  push_cast
  ring

/-! ### Legal lists -/

theorem frozenLegal_snoc {w : List (Site d)} {a : Site d} :
    FrozenLegal k V t e b (w ++ [a]) ↔ FrozenLegal k V t e b w ∧ Elig k V t e b w a := by
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_⟩
    · have h1 := h n (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hn, List.take_append_of_le_length hn.le] at h1
    · have h1 := h w.length (by simp)
      simpa using h1
  · rintro ⟨h, ha⟩ n hn
    rw [List.length_append, List.length_singleton] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | rfl
    · rw [List.getElem_append_left hn', List.take_append_of_le_length hn'.le]
      exact h n hn'
    · simpa using ha

theorem follows_snoc {w : List (Site d)} {a : Site d} :
    Follows k V t e b rk (w ++ [a]) ↔ Follows k V t e b rk w ∧ IsNext k V t e b rk w a := by
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_⟩
    · have h1 := h n (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hn, List.take_append_of_le_length hn.le] at h1
    · have h1 := h w.length (by simp)
      simpa using h1
  · rintro ⟨h, ha⟩ n hn
    rw [List.length_append, List.length_singleton] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | rfl
    · rw [List.getElem_append_left hn', List.take_append_of_le_length hn'.le]
      exact h n hn'
    · simpa using ha

theorem Follows.legal {w : List (Site d)} (h : Follows k V t e b rk w) : FrozenLegal k V t e b w :=
  fun n hn => (h n hn).1

theorem Follows.take {w : List (Site d)} (h : Follows k V t e b rk w) (n : ℕ) :
    Follows k V t e b rk (w.take n) := by
  intro m hm
  have h1 : m < n ∧ m < w.length := by
    rw [List.length_take] at hm
    omega
  have h2 := h m h1.2
  rw [List.getElem_take, List.take_take, min_eq_left h1.1.le]
  exact h2

/-- A site has not jumped more often than required, nor more than `k` times. -/
theorem FrozenLegal.count_le {w : List (Site d)} (h : FrozenLegal k V t e b w) (y : Site d) :
    w.count y ≤ needed (b y) (arrAfter V t e w y) ∧ w.count y ≤ k := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    obtain ⟨hw, ha, hc⟩ := frozenLegal_snoc.1 h
    obtain ⟨h1, h2⟩ := ih hw
    have h3 : needed (b y) (arrAfter V t e w y) ≤ needed (b y) (arrAfter V t e (w ++ [a]) y) := by
      refine needed_mono (b y) ?_
      rw [arrAfter_snoc t e w ha]
      exact Nat.le_add_right _ _
    rw [count_snoc]
    obtain ⟨h4, h5⟩ := lt_min_iff.1 hc
    split_ifs with hy
    · subst hy
      omega
    · omega

theorem FrozenLegal.count_of_notMem {w : List (Site d)} (h : FrozenLegal k V t e b w) {y : Site d}
    (hy : y ∉ V) : w.count y = 0 := by
  refine List.count_eq_zero.2 fun hm => hy ?_
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
  exact (h n hn).1

/-! ### Particles present when the heights start at `0` and rise by at most `1` -/

/-- The number of particles present is the height, plus the required jumps not yet made. -/
theorem present_eq (hb : FromZero b) (w : List (Site d)) (y : Site d) :
    presentAfter V t e w y + w.count y
      = needed (b y) (arrAfter V t e w y) + ((b y (arrAfter V t e w y) : ℕ) : ℤ) := by
  have h := needed_add_height (hb y).1 (hb y).2 (arrAfter V t e w y)
  unfold presentAfter
  omega

theorem FrozenLegal.height_le (hb : FromZero b) {w : List (Site d)} (h : FrozenLegal k V t e b w)
    (y : Site d) : ((b y (arrAfter V t e w y) : ℕ) : ℤ) ≤ presentAfter V t e w y := by
  have h1 := present_eq (V := V) (t := t) (e := e) hb w y
  have h2 := (h.count_le y).1
  omega

/-- A site that may jump holds more particles than its height. -/
theorem Elig.height_lt (hb : FromZero b) {w : List (Site d)} {a : Site d}
    (h : Elig k V t e b w a) :
    ((b a (arrAfter V t e w a) : ℕ) : ℤ) < presentAfter V t e w a := by
  have h1 := present_eq (V := V) (t := t) (e := e) hb w a
  have h2 := (lt_min_iff.1 h.2).1
  omega

/-! ### The end of a stable legal list -/

/-- When the jump counts are those of a list, the arrivals and the final numbers in `V` are those
after the list. -/
theorem frozen_of_counts {w : List (Site d)}
    (h : ∀ x, frozenJumps k V t e b x = (w.count x : ℕ∞)) {x : Site d} (hx : x ∈ V) :
    frozenMade k V t (e, b) x = w.count x ∧ frozenArrived k V t (e, b) x = arrAfter V t e w x ∧
      frozenFinal k V t (e, b) x = presentAfter V t e w x := by
  have h1 : frozenMade k V t (e, b) = fun y => w.count y := funext fun y => by
    change (frozenJumps k V t e b y).toNat = _
    rw [h y, ENat.toNat_natCast]
  have h2 : frozenArrived k V t (e, b) x = arrAfter V t e w x := by
    unfold frozenArrived arrAfter
    rw [ite_eq_left hx, h1]
  refine ⟨congrFun h1 x, h2, ?_⟩
  unfold frozenFinal presentAfter
  rw [h2, h1]

end HeightStacks.Shape
