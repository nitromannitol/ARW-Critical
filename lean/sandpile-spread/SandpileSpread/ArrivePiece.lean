/-
If a particle of the sandpile of the direction lists `a` jumps from `y` along the direction number
`k`, then the site it reaches is toppled at least once by activated random walk on the woven lists
of `a`, from the same initial configuration.

Copied from `lean/sandpile-point-source/SandpilePoint/ReadBackPiece.lean` at commit f59317d: the
private definition `jumpsAt` and the private lemmas `jumpsOut_eq_count`, `woven_ne_none`,
`woven_infinite`, `woven_some`, `le_jumpsOut_woven`, `actives_of_arrival`, `count_le_odometer`,
`odometer_ne_zero`, `exists_legal_count` and `exists_legal_jump`. The proof of the theorem is
adapted from the same file, with an arbitrary initial configuration in place of the point source.
-/
import SandpileSpread.Pieces
import SandpilePoint.ReadBackPiece

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

variable {d : ℕ}

/-- The number of jumps among the first `k` instructions, with the value `⊤` at `⊤`. -/
private def jumpsAt (ω : Stacks d) (x : Site d) (k : ℕ∞) : ℕ∞ :=
  if k = ⊤ then ⊤ else (jumpsOut d ω x k.toNat : ℕ∞)

private lemma jumpsOut_eq_count (ω : Stacks d) (x : Site d) (k : ℕ) :
    jumpsOut d ω x k = Nat.count (fun j => ω.2 x j ≠ none) k :=
  (Nat.count_eq_card_filter_range _ _).symm

private lemma woven_ne_none (a : Site d → ℕ → Fin d × Bool) (x : Site d) (j : ℕ) (hj : j % 3 ≠ 0) :
    woven a x j ≠ none := by
  simp [woven, weave, weaveSite, hj]

private lemma woven_infinite (a : Site d → ℕ → Fin d × Bool) (x : Site d) :
    {j | woven a x j ≠ none}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 3 * n + 1)
    (fun m n h => by simp only at h; omega) (fun n => woven_ne_none a x _ (by omega))

/-- A jump instruction of a woven list carries the direction numbered by the jumps before it. -/
private lemma woven_some (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d) (i : ℕ)
    (e : Fin d × Bool) (hi : woven a y i = some e) :
    a y (jumpsOut d (h, woven a) y i) = e := by
  have hf : jumpsOut d (h, woven a) y i = ((Finset.range i).filter fun j => j % 3 ≠ 0).card := by
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    by_cases hj : j % 3 = 0 <;> simp [woven, weave, weaveSite, hj]
  rw [hf]
  by_cases hj : i % 3 = 0
  · simp [woven, weave, weaveSite, hj] at hi
  · simpa [woven, weave, weaveSite, hj] using hi

private lemma le_jumpsOut_woven (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d)
    (m k : ℕ) (hk : 3 * m ≤ k) : m ≤ jumpsOut d (h, woven a) x k := by
  have := Finset.card_le_card_of_injOn (s := Finset.range m)
    (t := (Finset.range k).filter fun j => woven a x j ≠ none) (fun i => 3 * i + 1)
    (fun i hi => by
      rw [Finset.coe_range, Set.mem_Iio] at hi
      rw [Finset.coe_filter]
      exact ⟨Finset.mem_range.2 (show 3 * i + 1 < k by omega),
        woven_ne_none a x _ (show (3 * i + 1) % 3 ≠ 0 by omega)⟩)
    (fun i _ j _ hij => by simp only at hij; omega)
  rwa [Finset.card_range] at this

/-- A site which has not been used and to which a particle has jumped holds an active particle. -/
private lemma actives_of_arrival (ω : Stacks d) (x : Site d) (l : List (Site d)) (hx : x ∉ l)
    (y : Site d) (i : ℕ) (e : Fin d × Bool) (hi : i < l.count y) (he : ω.2 y i = some e)
    (hn : nbr y e = x) : 0 < actives ((runList d ω l).1 x) := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l z ih =>
    rw [List.mem_append, List.mem_singleton, not_or] at hx
    obtain ⟨hxl, hxz⟩ := hx
    rw [runList_snoc]
    simp only [toppleAt, runList_snd]
    by_cases hil : i < l.count y
    · have h0 := ih hxl hil
      cases hz : ω.2 z (l.count z) with
      | none => simpa [useInstr, Function.update_of_ne hxz] using h0
      | some p =>
        simp only [useInstr]
        by_cases hxp : x = nbr z p
        · rw [hxp, Function.update_self]
          exact actives_arrive_pos _
        · rwa [Function.update_of_ne hxp, Function.update_of_ne hxz]
    · rw [List.count_append, List.count_singleton] at hi
      have hzy : z = y := by
        by_contra hne
        simp [hne] at hi
        exact hil hi
      subst z
      simp only [beq_self_eq_true, ite_true] at hi
      have hic : l.count y = i := by omega
      rw [hic, he]
      simp only [useInstr, hn, Function.update_self]
      exact actives_arrive_pos _

private lemma count_le_odometer {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) (x : Site d) : (l.count x : ℕ∞) ≤ odometer d ω x :=
  le_iSup_of_le V (le_iSup₂_of_le l hl le_rfl)

private lemma odometer_ne_zero {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) {x : Site d} (hx : x ∈ l) : odometer d ω x ≠ 0 := by
  intro h0
  have h1 := count_le_odometer hl x
  rw [h0, nonpos_iff_eq_zero, Nat.cast_eq_zero, List.count_eq_zero] at h1
  exact h1 hx

private lemma exists_legal_count {V : Finset (Site d)} {ω : Stacks d} {y : Site d} (m : ℕ)
    (hm : (m : ℕ∞) ≤ odoV d V ω y) : ∃ l, Legal d V ω l ∧ m ≤ l.count y := by
  cases m with
  | zero => exact ⟨[], legal_nil V ω, Nat.zero_le _⟩
  | succ m =>
    have h1 : (m : ℕ∞) < odoV d V ω y :=
      lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self m)) hm
    obtain ⟨l, hl⟩ := lt_iSup_iff.1 h1
    obtain ⟨hleg, hlt⟩ := lt_iSup_iff.1 hl
    exact ⟨l, hleg, Nat.cast_lt.1 hlt⟩

/-- A jump counted by the odometer of jumps is made by some legal sequence. -/
private lemma exists_legal_jump (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d)
    (k : ℕ) {V : Finset (Site d)}
    (hk : (k : ℕ∞) < jumpsAt (h, woven a) y (odoV d V (h, woven a) y)) :
    ∃ l, Legal d V (h, woven a) l ∧ k < jumpsOut d (h, woven a) y (l.count y) := by
  unfold jumpsAt at hk
  split_ifs at hk with htop
  · obtain ⟨l, hl, hc⟩ := exists_legal_count (V := V) (ω := (h, woven a)) (y := y)
      (3 * (k + 1)) (htop ▸ le_top)
    exact ⟨l, hl, le_jumpsOut_woven h a y (k + 1) _ hc⟩
  · obtain ⟨l, hl, hc⟩ := exists_legal_count (V := V) (ω := (h, woven a)) (y := y)
      _ (ENat.natCast_toNat htop).le
    refine ⟨l, hl, (Nat.cast_lt.1 hk).trans_le ?_⟩
    rw [jumpsOut_eq_count, jumpsOut_eq_count]
    exact Nat.count_monotone _ hc

/-- A site to which a particle of the sandpile jumps is toppled at least once by activated random
walk on the woven lists: the jump is made by some legal sequence of topplings, and the site it
reaches is either in that sequence or holds an active particle at its end, so that it may be
toppled next. -/
theorem ArrivePiece_holds : ArrivePiece := by
  intro hW d _ h a y k hk
  set ω : Stacks d := (h, woven a) with hω
  rw [← (jumps_woven_eq_sOdometer hW d h a y)] at hk
  have hk' : (k : ℕ∞) < ⨆ V : Finset (Site d), jumpsAt ω y (odoV d V ω y) := by
    refine lt_of_lt_of_le hk ?_
    rw [jumps_woven_eq_sOdometer hW d h a y]
    exact iSup_le fun V => le_iSup_of_le V ((hW d 1 one_pos).2.2.1 V _ a y).le
  obtain ⟨V, hV⟩ := lt_iSup_iff.1 hk'
  obtain ⟨l, hl, hkl⟩ := exists_legal_jump h a y k hV
  rw [jumpsOut_eq_count] at hkl
  have hinf : {j | ω.2 y j ≠ none}.Infinite := woven_infinite a y
  set i := Nat.nth (fun j => ω.2 y j ≠ none) k
  have hil : i < l.count y := Nat.nth_lt_of_lt_count hkl
  have hne : ω.2 y i ≠ none := Nat.nth_mem_of_infinite hinf k
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
  have hik : jumpsOut d ω y i = k := by
    rw [jumpsOut_eq_count]
    exact Nat.count_nth_of_infinite hinf k
  have hae : a y k = e := by
    have := woven_some h a y i e he
    rwa [← hω, hik] at this
  rw [hae]
  by_cases hxl : nbr y e ∈ l
  · exact odometer_ne_zero hl hxl
  have hpos := actives_of_arrival ω (nbr y e) l hxl y i e hil he rfl
  have hl' : Legal d (insert (nbr y e) V) ω (l ++ [nbr y e]) :=
    (legal_snoc _ _ _ _).2
      ⟨hl.mono (Finset.subset_insert _ _), Finset.mem_insert_self _ _, hpos⟩
  exact odometer_ne_zero hl' (by simp)

end SandpileSpread
