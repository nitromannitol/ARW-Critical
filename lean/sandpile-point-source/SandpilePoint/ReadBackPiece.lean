/-
`ReadBackPiece`: the sandpile of the arrow lists `a` and activated random walk on the woven lists
of `a` have the same odometer of jumps, for every initial configuration, and the same visited sites
for a point source with at least one particle.
-/
import SandpilePoint.Pieces

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Classical

namespace SandpilePoint

variable {d : ℕ}

/-- The number of jumps among the first `k` instructions, with the value `⊤` at `⊤`. -/
def jumpsAt (ω : Stacks d) (x : Site d) (k : ℕ∞) : ℕ∞ :=
  if k = ⊤ then ⊤ else (jumpsOut d ω x k.toNat : ℕ∞)

/-- The number of jumps counts the instructions which are not sleep attempts. -/
lemma jumpsOut_eq_count (ω : Stacks d) (x : Site d) (k : ℕ) :
    jumpsOut d ω x k = Nat.count (fun j => ω.2 x j ≠ none) k :=
  (Nat.count_eq_card_filter_range _ _).symm

/-- The number of jumps is monotone in the number of instructions. -/
lemma jumpsAt_mono (ω : Stacks d) (x : Site d) : Monotone (jumpsAt ω x) := by
  intro k l hkl
  unfold jumpsAt
  by_cases hl : l = ⊤
  · rw [ite_eq_left hl]
    exact le_top
  have hk : k ≠ ⊤ := ne_top_of_le_ne_top hl hkl
  rw [ite_eq_right hl, ite_eq_right hk, jumpsOut_eq_count, jumpsOut_eq_count]
  exact_mod_cast Nat.count_monotone _ (ENat.toNat_le_toNat hkl hl)

/-- An entry of a woven list whose number `3` does not divide is a jump. -/
lemma woven_ne_none (a : Site d → ℕ → Fin d × Bool) (x : Site d) (j : ℕ) (hj : j % 3 ≠ 0) :
    woven a x j ≠ none := by
  simp [woven, weave, weaveSite, hj]

/-- A woven list has infinitely many jumps. -/
lemma woven_infinite (a : Site d → ℕ → Fin d × Bool) (x : Site d) :
    {j | woven a x j ≠ none}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 3 * n + 1)
    (fun m n h => by simp only at h; omega) (fun n => woven_ne_none a x _ (by omega))

/-- A jump instruction of a woven list carries the direction numbered by the jumps before it. -/
lemma woven_some (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d) (i : ℕ)
    (e : Fin d × Bool) (hi : woven a y i = some e) :
    a y (jumpsOut d (h, woven a) y i) = e := by
  have hf : jumpsOut d (h, woven a) y i = ((Finset.range i).filter fun j => j % 3 ≠ 0).card := by
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    by_cases hj : j % 3 = 0 <;> simp [woven, weave, weaveSite, hj]
  rw [hf]
  by_cases hj : i % 3 = 0
  · simp [woven, weave, weaveSite, hj] at hi
  · simpa [woven, weave, weaveSite, hj] using hi

/-- Among the first `3 m` entries of a woven list at least `m` are jumps. -/
lemma le_jumpsOut_woven (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d)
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

/-- The odometer of jumps of activated random walk on the woven lists of `a`, started from `h`, is
the odometer of the sandpile of `a` started from `h`. Both may be `⊤`. -/
theorem jumps_woven_eq_sOdometer (hW : WeavePiece) (d : ℕ) [NeZero d] (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (x : Site d) :
    (if odometer d (h, woven a) x = ⊤ then ⊤
      else (jumpsOut d (h, woven a) x (odometer d (h, woven a) x).toNat : ℕ∞))
      = sOdometer d (h, a) x := by
  have hV : ∀ V : Finset (Site d),
      sOdoV d V (h, a) x = jumpsAt (h, woven a) x (odoV d V (h, woven a) x) :=
    fun V => (hW d 1 one_pos).2.2.1 V h a x
  change jumpsAt (h, woven a) x (⨆ V : Finset (Site d), odoV d V (h, woven a) x)
    = ⨆ V : Finset (Site d), sOdoV d V (h, a) x
  simp only [hV]
  refine le_antisymm ?_
    (iSup_le fun V => jumpsAt_mono _ _ (le_iSup (fun V => odoV d V (h, woven a) x) V))
  by_cases htop : ⨆ V : Finset (Site d), odoV d V (h, woven a) x = ⊤
  · have : ⨆ V : Finset (Site d), jumpsAt (h, woven a) x (odoV d V (h, woven a) x) = ⊤ := by
      refine ENat.eq_top_iff_forall_ge.2 fun m => ?_
      have hm : ((3 * m : ℕ) : ℕ∞) < ⨆ V : Finset (Site d), odoV d V (h, woven a) x :=
        htop ▸ ENat.natCast_lt_top _
      obtain ⟨V, hlt⟩ := lt_iSup_iff.1 hm
      refine le_iSup_of_le V ?_
      unfold jumpsAt
      split_ifs with hV'
      · exact le_top
      · refine Nat.cast_le.2 (le_jumpsOut_woven h a x m _ ?_)
        rw [← ENat.natCast_toNat hV', Nat.cast_lt] at hlt
        exact hlt.le
    rw [this]
    exact le_top
  · obtain ⟨V, hVm⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.2 htop)
    rw [← hVm]
    exact le_iSup (fun V => jumpsAt (h, woven a) x (odoV d V (h, woven a) x)) V

/-! ### Visited sites -/

/-- A site which has not been used and to which a particle has jumped holds an active particle. -/
lemma actives_of_arrival (ω : Stacks d) (x : Site d) (l : List (Site d)) (hx : x ∉ l)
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

/-- A site without particles which has not been used and to which no particle has jumped is still
empty. -/
private lemma empty_of_no_arrival (ω : Stacks d) (x : Site d) (h0 : ω.1 x = 0) (l : List (Site d))
    (hx : x ∉ l) (hno : ∀ y i e, i < l.count y → ω.2 y i = some e → nbr y e ≠ x) :
    (runList d ω l).1 x = some 0 := by
  induction l using List.reverseRecOn with
  | nil => exact congrArg some h0
  | append_singleton l z ih =>
    rw [List.mem_append, List.mem_singleton, not_or] at hx
    obtain ⟨hxl, hxz⟩ := hx
    have h1 := ih hxl fun y i e hi => hno y i e
      (hi.trans_le (by rw [List.count_append]; exact Nat.le_add_right _ _))
    rw [runList_snoc]
    simp only [toppleAt, runList_snd]
    cases hz : ω.2 z (l.count z) with
    | none => simpa [useInstr, Function.update_of_ne hxz] using h1
    | some p =>
      have hxp : x ≠ nbr z p :=
        (hno z (l.count z) p (by rw [List.count_append, List.count_singleton_self]; omega) hz).symm
      simpa [useInstr, Function.update_of_ne hxp, Function.update_of_ne hxz] using h1

/-- A legal sequence topples a site at most as often as the odometer says. -/
lemma count_le_odometer {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) (x : Site d) : (l.count x : ℕ∞) ≤ odometer d ω x :=
  le_iSup_of_le V (le_iSup₂_of_le l hl le_rfl)

/-- A site which a legal sequence topples has a nonzero odometer. -/
lemma odometer_ne_zero {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) {x : Site d} (hx : x ∈ l) : odometer d ω x ≠ 0 := by
  intro h0
  have h1 := count_le_odometer hl x
  rw [h0, nonpos_iff_eq_zero, Nat.cast_eq_zero, List.count_eq_zero] at h1
  exact h1 hx

/-- Topplings counted by the odometer on `V` are made by some legal sequence. -/
lemma exists_legal_count {V : Finset (Site d)} {ω : Stacks d} {y : Site d} (m : ℕ)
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
lemma exists_legal_jump (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d)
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

private lemma visited_woven (hW : WeavePiece) (d : ℕ) [NeZero d] (n : ℕ)
    (a : Site d → ℕ → Fin d × Bool) (hn : 1 ≤ n) : visited d n (woven a) = sVisited d n a := by
  ext x
  set ω : Stacks d := (Pi.single 0 n, woven a) with hω
  change odometer d ω x ≠ 0 ↔ x = 0 ∨ ∃ y, ∃ k : ℕ,
    (k : ℕ∞) < sOdometer d (Pi.single 0 n, a) y ∧ nbr y (a y k) = x
  have hjo : ∀ y, sOdometer d (Pi.single 0 n, a) y = jumpsAt ω y (odometer d ω y) :=
    fun y => (jumps_woven_eq_sOdometer hW d (Pi.single 0 n) a y).symm
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    refine Or.inr ?_
    obtain ⟨V, l, hl, hxl⟩ : ∃ V l, Legal d V ω l ∧ x ∈ l := by
      by_contra hcon
      refine hx (nonpos_iff_eq_zero.1 (iSup_le fun V => iSup₂_le fun l hl => ?_))
      rw [List.count_eq_zero.2 fun hm => hcon ⟨V, l, hl, hm⟩, Nat.cast_zero]
    obtain ⟨l1, l2, hl12, hx1⟩ := List.eq_append_cons_of_mem hxl
    have hlen : l1.length < l.length := by simp [hl12]
    have hat : l[l1.length] = x := by simp [hl12]
    have htake : l.take l1.length = l1 := by simp [hl12]
    have hpos := (hl l1.length hlen).2
    rw [hat, htake] at hpos
    obtain ⟨y, i, e, hi, he, hne⟩ :
        ∃ y i e, i < l1.count y ∧ ω.2 y i = some e ∧ nbr y e = x := by
      by_contra hcon
      have h0 : ω.1 x = 0 := Pi.single_eq_of_ne (M := fun _ : Site d => ℕ) hx0 n
      rw [empty_of_no_arrival ω x h0 l1 hx1
        (fun y i e hi he hne => hcon ⟨y, i, e, hi, he, hne⟩)] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨y, jumpsOut d ω y i, ?_, ?_⟩
    · have h1 : jumpsOut d ω y i < jumpsOut d ω y (l.count y) := by
        rw [jumpsOut_eq_count, jumpsOut_eq_count]
        refine Nat.count_strict_mono (by rw [he]; exact Option.some_ne_none e)
          (hi.trans_le ?_)
        rw [hl12, List.count_append]
        exact Nat.le_add_right _ _
      have h2 := jumpsAt_mono ω y (count_le_odometer hl y)
      rw [hjo]
      refine lt_of_lt_of_le ?_ h2
      unfold jumpsAt
      rw [ite_eq_right (ENat.natCast_ne_top _), ENat.toNat_natCast]
      exact Nat.cast_lt.2 h1
    · rw [woven_some (Pi.single 0 n) a y i e he, hne]
  · rintro (rfl | ⟨y, k, hk, rfl⟩)
    · have hl : Legal d {0} ω ([] ++ [0]) := by
        refine (legal_snoc _ _ _ _).2 ⟨legal_nil _ _, Finset.mem_singleton_self _, ?_⟩
        show 0 < (Pi.single (M := fun _ => ℕ) (0 : Site d) n) 0
        rw [Pi.single_eq_same]
        omega
      exact odometer_ne_zero hl (by simp)
    · rw [← (jumps_woven_eq_sOdometer hW d (Pi.single 0 n) a y)] at hk
      have hk' : (k : ℕ∞) < ⨆ V : Finset (Site d), jumpsAt ω y (odoV d V ω y) := by
        refine lt_of_lt_of_le hk ?_
        rw [jumps_woven_eq_sOdometer hW d (Pi.single 0 n) a y]
        exact iSup_le fun V => le_iSup_of_le V ((hW d 1 one_pos).2.2.1 V _ a y).le
      obtain ⟨V, hV⟩ := lt_iSup_iff.1 hk'
      obtain ⟨l, hl, hkl⟩ := exists_legal_jump (Pi.single 0 n) a y k hV
      rw [jumpsOut_eq_count] at hkl
      have hinf : {j | ω.2 y j ≠ none}.Infinite := woven_infinite a y
      set i := Nat.nth (fun j => ω.2 y j ≠ none) k with hi
      have hil : i < l.count y := Nat.nth_lt_of_lt_count hkl
      have hne : ω.2 y i ≠ none := Nat.nth_mem_of_infinite hinf k
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
      have hik : jumpsOut d ω y i = k := by
        rw [jumpsOut_eq_count]
        exact Nat.count_nth_of_infinite hinf k
      have hae : a y k = e := by
        have := woven_some (Pi.single 0 n) a y i e he
        rwa [← hω, hik] at this
      rw [hae]
      by_cases hxl : nbr y e ∈ l
      · exact odometer_ne_zero hl hxl
      have hpos := actives_of_arrival ω (nbr y e) l hxl y i e hil he rfl
      have hl' : Legal d (insert (nbr y e) V) ω (l ++ [nbr y e]) :=
        (legal_snoc _ _ _ _).2
          ⟨hl.mono (Finset.subset_insert _ _), Finset.mem_insert_self _ _, hpos⟩
      exact odometer_ne_zero hl' (by simp)

private lemma sVisited_zero_finite (hW : WeavePiece) (d : ℕ) [NeZero d]
    (a : Site d → ℕ → Fin d × Bool) : (sVisited d 0 a).Finite := by
  have h0 : ∀ y, odometer d (Pi.single 0 0, woven a) y = 0 := by
    refine fun y => nonpos_iff_eq_zero.1 (iSup_le fun V => iSup₂_le fun l hl => ?_)
    have : l = [] := by
      rcases l with _ | ⟨z, l⟩
      · rfl
      · have hpos := (hl 0 (Nat.succ_pos _)).2
        change 0 < (Pi.single (M := fun _ => ℕ) (0 : Site d) 0) z at hpos
        rw [Pi.single_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
    simp [this]
  have hs : ∀ y, sOdometer d (sSource d 0 a) y = 0 := by
    intro y
    refine (jumps_woven_eq_sOdometer hW d (Pi.single 0 0) a y).symm.trans ?_
    rw [h0 y]
    simp [jumpsOut]
  refine (Set.finite_singleton (0 : Site d)).subset ?_
  rintro x (hx | ⟨y, k, hk, -⟩)
  · exact hx
  · rw [hs] at hk
    exact absurd hk not_lt_zero

theorem ReadBackPiece_holds : ReadBackPiece := by
  intro hW d _ n a
  exact ⟨fun x => jumps_woven_eq_sOdometer hW d (Pi.single 0 n) a x, visited_woven hW d n a,
    sVisited_zero_finite hW d a⟩

end SandpilePoint
