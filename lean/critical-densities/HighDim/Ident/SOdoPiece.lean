/-
The finite-volume odometer of the stochastic sandpile. Finiteness holds in every dimension: a site
toppled without bound sends an unbounded number of particles in a fixed coordinate direction,
while the number of particles in a finite set is conserved. The other facts follow from the least
action principle.
-/
import HighDim.Ident.Pieces
import ArwStacks.GridRestrict
import ArwPoint.Toppling

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical ENNReal Topology

namespace ArwHighDim

variable {d : ℕ}

/-! ### Lists of topplings -/

private lemma sRun_snoc (ω : SStacks d) (l : List (Site d)) (z : Site d) :
    sRun d ω (l ++ [z]) = sTopple d ω.2 (sRun d ω l) z := by
  simp [sRun, List.foldl_append]

private lemma sRun_snd (ω : SStacks d) (l : List (Site d)) (y : Site d) :
    (sRun d ω l).2 y = 2 * l.count y := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l z ih =>
    rw [sRun_snoc, List.count_append, List.count_singleton]
    show Function.update (sRun d ω l).2 z ((sRun d ω l).2 z + 2) y = _
    by_cases h : y = z
    · subst h
      rw [Function.update_self, ih]
      simp
      omega
    · rw [Function.update_of_ne h, ih]
      simp [Ne.symm h]

private lemma slegal_nil (V : Finset (Site d)) (ω : SStacks d) : SLegal d V ω [] :=
  fun k h => by simp at h

private lemma slegal_snoc (V : Finset (Site d)) (ω : SStacks d) (l : List (Site d)) (z : Site d) :
    SLegal d V ω (l ++ [z]) ↔ SLegal d V ω l ∧ z ∈ V ∧ 2 ≤ (sRun d ω l).1 z := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, hz⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using hz

private lemma slegal_mem {V : Finset (Site d)} {ω : SStacks d} {l : List (Site d)}
    (hl : SLegal d V ω l) : ∀ y ∈ l, y ∈ V := fun y hy => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact (hl k hk).1

private lemma slegal_count {V : Finset (Site d)} {ω : SStacks d} {l : List (Site d)}
    (hl : SLegal d V ω l) {y : Site d} (hy : y ∉ V) : l.count y = 0 :=
  List.count_eq_zero.2 fun h => hy (slegal_mem hl y h)

private lemma upd_succ (g : Site d → ℕ) (A w : Site d) :
    Function.update g A (g A + 1) w = g w + if w = A then 1 else 0 := by
  by_cases h : w = A
  · subst h
    simp
  · simp [h]

private lemma sTopple_fst (ins : Site d → ℕ → Fin d × Bool) (s : (Site d → ℕ) × (Site d → ℕ))
    (z w : Site d) :
    (sTopple d ins s z).1 w
      = (if w = z then s.1 z - 2 else s.1 w) + (if w = nbr z (ins z (s.2 z)) then 1 else 0)
        + (if w = nbr z (ins z (s.2 z + 1)) then 1 else 0) := by
  simp only [sTopple]
  rw [upd_succ, upd_succ, Function.update_apply]

private lemma sTopple_apply (ins : Site d → ℕ → Fin d × Bool) (s : (Site d → ℕ) × (Site d → ℕ))
    (z w : Site d) (hz : 2 ≤ s.1 z) :
    (sTopple d ins s z).1 w + (if w = z then 2 else 0)
      = s.1 w + (if w = nbr z (ins z (s.2 z)) then 1 else 0)
        + (if w = nbr z (ins z (s.2 z + 1)) then 1 else 0) := by
  rw [sTopple_fst]
  by_cases h : w = z
  · subst h
    simp only [ite_true]
    omega
  · simp only [h, ite_false]
    omega

private lemma mem_nbrs {x z : Site d} {q : Fin d × Bool} (h : nbr z q = x) :
    z ∈ Finset.univ.image (nbr x) :=
  Finset.mem_image.2 ⟨(q.1, !q.2), Finset.mem_univ _, by rw [← h, nbr_back]⟩

/-! ### Arrivals -/

private def into (a : Site d → ℕ → Fin d × Bool) (x y : Site d) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => nbr y (a y k) = x).card

private lemma arrivals_eq (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ) (F : Finset (Site d))
    (x : Site d) : arrivals a u F x = ∑ y ∈ F, into a x y (u y) := rfl

private lemma into_succ (a : Site d → ℕ → Fin d × Bool) (x y : Site d) (n : ℕ) :
    into a x y (n + 1) = into a x y n + if nbr y (a y n) = x then 1 else 0 := by
  unfold into
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

private lemma into_mono (a : Site d → ℕ → Fin d × Bool) (x y : Site d) :
    Monotone (into a x y) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma into_zero (a : Site d → ℕ → Fin d × Bool) (x y : Site d) : into a x y 0 = 0 := by
  simp [into]

private lemma into_of_not_nbr (a : Site d → ℕ → Fin d × Bool) {x y : Site d}
    (h : y ∉ Finset.univ.image (nbr x)) (n : ℕ) : into a x y n = 0 := by
  unfold into
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ c => h (mem_nbrs c)

private lemma arrivals_mono (a : Site d → ℕ → Fin d × Bool) {u v : Site d → ℕ}
    (F : Finset (Site d)) (x : Site d) (h : ∀ y ∈ F, u y ≤ v y) :
    arrivals a u F x ≤ arrivals a v F x :=
  Finset.sum_le_sum fun y hy => into_mono a x y (h y hy)

private lemma arrivals_congr (a : Site d → ℕ → Fin d × Bool) {u v : Site d → ℕ}
    (F : Finset (Site d)) (x : Site d) (h : ∀ y ∈ F, u y = v y) :
    arrivals a u F x = arrivals a v F x :=
  Finset.sum_congr rfl fun y hy => by rw [h y hy]

private lemma arrivals_sdiff (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ)
    {A V : Finset (Site d)} (h : A ⊆ V) (x : Site d) :
    arrivals a u (V \ A) x + arrivals a u A x = arrivals a u V x :=
  Finset.sum_sdiff h

private lemma arrivals_nbrs (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ)
    (V : Finset (Site d)) (x : Site d) (hu : ∀ y ∉ V, u y = 0) :
    arrivals a u (Finset.univ.image (nbr x)) x = arrivals a u V x := by
  rw [arrivals_eq, arrivals_eq]
  have h1 : ∑ y ∈ Finset.univ.image (nbr x), into a x y (u y)
      = ∑ y ∈ Finset.univ.image (nbr x) ∪ V, into a x y (u y) :=
    Finset.sum_subset Finset.subset_union_left fun y _ hy => into_of_not_nbr a hy _
  have h2 : ∑ y ∈ V, into a x y (u y)
      = ∑ y ∈ Finset.univ.image (nbr x) ∪ V, into a x y (u y) :=
    Finset.sum_subset Finset.subset_union_right fun y _ hy => by rw [hu y hy, into_zero]
  rw [h1, h2]

private lemma sand_count (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (l : List (Site d)) (hl : SLegal d V (h, a) l) (x : Site d) :
    (sRun d (h, a) l).1 x + 2 * l.count x
      = h x + arrivals a (fun y => 2 * l.count y) V x := by
  rw [← arrivals_nbrs a _ V x fun y hy => by rw [slegal_count hl hy, Nat.mul_zero], arrivals_eq]
  induction l using List.reverseRecOn with
  | nil => simp [sRun, into_zero]
  | append_singleton l z ih =>
    rw [slegal_snoc] at hl
    obtain ⟨hl, -, hz⟩ := hl
    have ih := ih hl
    have t := sTopple_apply a (sRun d (h, a) l) z x hz
    rw [sRun_snd] at t
    have hs : sRun d (h, a) (l ++ [z]) = sTopple d a (sRun d (h, a) l) z := sRun_snoc _ _ _
    have e : ∀ y, into a x y (2 * (l ++ [z]).count y) = into a x y (2 * l.count y)
        + if y = z then (if nbr z (a z (2 * l.count z)) = x then 1 else 0)
            + (if nbr z (a z (2 * l.count z + 1)) = x then 1 else 0) else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      by_cases hy : y = z
      · subst hy
        simp only [beq_self_eq_true, ite_true]
        rw [Nat.mul_add, Nat.mul_one, into_succ, into_succ, add_assoc]
      · simp [hy, Ne.symm hy]
    have hc : (l ++ [z]).count x = l.count x + if x = z then 1 else 0 := by
      rw [List.count_append, List.count_singleton]
      congr 1
      rcases eq_or_ne x z with e | e
      · subst e; simp
      · simp [e, e.symm]
    rw [hs, hc, Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    have i1 : (if x = nbr z (a z (2 * l.count z)) then 1 else 0)
        = if nbr z (a z (2 * l.count z)) = x then 1 else 0 := ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    have i2 : (if x = nbr z (a z (2 * l.count z + 1)) then 1 else 0)
        = if nbr z (a z (2 * l.count z + 1)) = x then 1 else 0 := ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    rw [i1, i2] at t
    by_cases hmem : z ∈ Finset.univ.image (nbr x)
    · rw [ite_eq_left hmem]
      split_ifs at t ⊢ <;> omega
    · have n1 : nbr z (a z (2 * l.count z)) ≠ x := fun c => hmem (mem_nbrs c)
      have n2 : nbr z (a z (2 * l.count z + 1)) ≠ x := fun c => hmem (mem_nbrs c)
      rw [ite_eq_right hmem]
      rw [ite_eq_right n1, ite_eq_right n2] at t
      split_ifs at t ⊢ <;> omega

/-! ### Least action -/

/-- If `w` topplings leave at most one particle at every site of `V`, then no legal list topples a
site more than `w` times. -/
private lemma least (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (w : Site d → ℕ) (hw : ∀ z ∈ V, h z + arrivals a (fun y => 2 * w y) V z ≤ 2 * w z + 1)
    (l : List (Site d)) (hl : SLegal d V (h, a) l) : ∀ y, l.count y ≤ w y := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l z ih =>
    have hl' := hl
    rw [slegal_snoc] at hl
    obtain ⟨hl, hzV, hz⟩ := hl
    have ih := ih hl
    have lt : l.count z < w z := by
      refine lt_of_le_of_ne (ih z) fun eq => ?_
      have c := sand_count V h a l hl z
      have m := arrivals_mono a (u := fun y => 2 * l.count y) (v := fun y => 2 * w y) V z
        fun y _ => Nat.mul_le_mul_left 2 (ih y)
      have := hw z hzV
      omega
    intro y
    rw [List.count_append, List.count_singleton]
    by_cases hy : y = z
    · subst hy
      simp only [beq_self_eq_true, ite_true]
      omega
    · simp [Ne.symm hy, ih y]

private lemma le_sOdoV {V : Finset (Site d)} {ω : SStacks d} {l : List (Site d)}
    (hl : SLegal d V ω l) (x : Site d) : 2 * (l.count x : ℕ∞) ≤ sOdoV d V ω x :=
  le_iSup₂_of_le l hl le_rfl

/-- When all odometers are finite, a longest legal list attains them and leaves at most one
particle at every site of `V`. -/
private lemma maximal (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (fin : ∀ y, sOdoV d V (h, a) y ≠ ⊤) :
    ∃ l, SLegal d V (h, a) l ∧ (∀ y, sOdoV d V (h, a) y = 2 * (l.count y : ℕ∞)) ∧
      ∀ z ∈ V, (sRun d (h, a) l).1 z ≤ 1 := by
  set B := ∑ y ∈ V, (sOdoV d V (h, a) y).toNat with hB
  have len : ∀ l, SLegal d V (h, a) l → l.length ≤ B := by
    intro l hl
    have sum : ∑ y ∈ V, l.count y = l.length := by
      have : ∀ y ∈ l.toFinset, y ∈ V := fun y hy => slegal_mem hl y (List.mem_toFinset.1 hy)
      rw [← List.sum_toFinset_count_eq_length l]
      exact (Finset.sum_subset this fun y _ hy =>
        List.count_eq_zero.2 fun m => hy (List.mem_toFinset.2 m)).symm
    rw [← sum, hB]
    refine Finset.sum_le_sum fun y _ => ?_
    have := le_sOdoV hl y
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (fin y)
    rw [← hn] at this ⊢
    rw [ENat.toNat_natCast]
    have : 2 * l.count y ≤ n := by exact_mod_cast this
    omega
  let P : ℕ → Prop := fun n => ∃ l, SLegal d V (h, a) l ∧ l.length = n
  have P0 : P 0 := ⟨[], slegal_nil _ _, rfl⟩
  obtain ⟨l, hl, hlen⟩ : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) P0
  have stable : ∀ z ∈ V, (sRun d (h, a) l).1 z ≤ 1 := by
    intro z hz
    by_contra c
    have long : SLegal d V (h, a) (l ++ [z]) := (slegal_snoc _ _ _ _).2 ⟨hl, hz, by omega⟩
    have : (l ++ [z]).length ≤ Nat.findGreatest P B :=
      Nat.le_findGreatest (len _ long) ⟨_, long, rfl⟩
    rw [List.length_append, List.length_singleton] at this
    omega
  refine ⟨l, hl, fun y => le_antisymm (iSup₂_le fun l' hl' => ?_) (le_sOdoV hl y), stable⟩
  have := least V h a (fun y => l.count y) (fun z hz => by
    have c := sand_count V h a l hl z
    have := stable z hz
    omega) l' hl' y
  gcongr

/-! ### Monotonicity and exhaustion -/

private lemma mono_set (V W : Finset (Site d)) (ω : SStacks d) (h : V ⊆ W) (x : Site d) :
    sOdoV d V ω x ≤ sOdoV d W ω x :=
  iSup₂_le fun _ hl => le_sOdoV (fun k hk => ⟨h (hl k hk).1, (hl k hk).2⟩) x

private lemma cubes (ω : SStacks d) (x : Site d) :
    sOdometer d ω x = ⨆ n : ℕ, sOdoV d (nbox 0 n) ω x := by
  refine le_antisymm (iSup_le fun V => ?_) (iSup_le fun n => le_iSup (fun V => sOdoV d V ω x) _)
  have : ∃ n, V ⊆ nbox 0 n := by
    refine ⟨V.sup fun y => Finset.univ.sup fun i => (y i).natAbs, fun y hy => ?_⟩
    rw [nbox, Fintype.mem_piFinset]
    intro i
    have h1 : (y i).natAbs ≤ V.sup fun y => Finset.univ.sup fun i => (y i).natAbs :=
      le_trans (Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun y => Finset.univ.sup fun i => (y i).natAbs) hy)
    rw [Finset.mem_Icc, Pi.zero_apply]
    omega
  obtain ⟨n, hn⟩ := this
  exact le_iSup_of_le n (mono_set _ _ _ hn x)

private lemma mono_input (V : Finset (Site d)) (h h' : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (hh : h ≤ h') (x : Site d) :
    sOdoV d V (h, a) x ≤ sOdoV d V (h', a) x := by
  have legal : ∀ l, SLegal d V (h, a) l → SLegal d V (h', a) l := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => slegal_nil _ _
    | append_singleton l z ih =>
      intro hl
      rw [slegal_snoc] at hl ⊢
      obtain ⟨hl, hzV, hz⟩ := hl
      refine ⟨ih hl, hzV, ?_⟩
      have c := sand_count V h a l hl z
      have c' := sand_count V h' a l (ih hl) z
      have : h z ≤ h' z := hh z
      omega
  exact iSup₂_le fun l hl => le_sOdoV (legal l hl) x

/-! ### Restriction, support and balance -/

private lemma outside (V : Finset (Site d)) (ω : SStacks d) (x : Site d) (hx : x ∉ V) :
    sOdoV d V ω x = 0 := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
  rw [slegal_count hl hx]
  simp

private lemma toNat_two (n : ℕ) : (2 * (n : ℕ∞)).toNat = 2 * n := by
  have : (2 * (n : ℕ∞)) = ((2 * n : ℕ) : ℕ∞) := by push_cast; rfl
  rw [this, ENat.toNat_natCast]

private lemma restrict (A V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (hAV : A ⊆ V) (fin : ∀ y, sOdoV d V (h, a) y ≠ ⊤) (x : Site d) (hx : x ∈ A) :
    sOdoV d V (h, a) x
      = sOdoV d A (fun z => h z
          + arrivals a (fun y => (sOdoV d V (h, a) y).toNat) (V \ A) z, a) x := by
  obtain ⟨l₀, hl₀, hu, stable⟩ := maximal V h a fin
  have hu' : (fun y => (sOdoV d V (h, a) y).toNat) = fun y => 2 * l₀.count y := by
    funext y
    rw [hu y, toNat_two]
  rw [hu', hu x]
  set h' : Site d → ℕ := fun z => h z + arrivals a (fun y => 2 * l₀.count y) (V \ A) z with hh'
  refine le_antisymm ?_ (iSup₂_le fun l hl => ?_)
  swap
  · have := least A h' a (fun y => l₀.count y) (fun z hz => by
      have c := sand_count V h a l₀ hl₀ z
      have s := arrivals_sdiff a (fun y => 2 * l₀.count y) hAV z
      have := stable z (hAV hz)
      simp only [hh']
      omega) l hl x
    gcongr
  have le₀ : ∀ l, SLegal d V (h, a) l → ∀ y, l.count y ≤ l₀.count y :=
    least V h a (fun y => l₀.count y) fun z hz => by
      have c := sand_count V h a l₀ hl₀ z
      have := stable z hz
      omega
  have count_filter : ∀ (l : List (Site d)) (y : Site d),
      (l.filter fun z => decide (z ∈ A)).count y = if y ∈ A then l.count y else 0 := by
    intro l y
    split_ifs with hy
    · exact List.count_filter (by simpa using hy)
    · exact List.count_eq_zero.2 fun m => hy (by simpa using (List.mem_filter.1 m).2)
  have legal : ∀ l, SLegal d V (h, a) l →
      SLegal d A (h', a) (l.filter fun z => decide (z ∈ A)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => slegal_nil _ _
    | append_singleton l z ih =>
      intro hl
      rw [slegal_snoc] at hl
      obtain ⟨hl, -, hz⟩ := hl
      have ih := ih hl
      rw [List.filter_append]
      by_cases hzA : z ∈ A
      · have e : List.filter (fun z => decide (z ∈ A)) [z] = [z] := by simp [hzA]
        rw [e, slegal_snoc]
        refine ⟨ih, hzA, ?_⟩
        have c := sand_count V h a l hl z
        have c' := sand_count A h' a _ ih z
        rw [count_filter, ite_eq_left hzA] at c'
        have e1 : arrivals a (fun y => 2 * (l.filter fun z => decide (z ∈ A)).count y) A z
            = arrivals a (fun y => 2 * l.count y) A z :=
          arrivals_congr a A z fun y hy => by rw [count_filter, ite_eq_left hy]
        have s := arrivals_sdiff a (fun y => 2 * l.count y) hAV z
        have m := arrivals_mono a (u := fun y => 2 * l.count y) (v := fun y => 2 * l₀.count y)
          (V \ A) z fun y _ => Nat.mul_le_mul_left 2 (le₀ l hl y)
        have hz' : h' z = h z + arrivals a (fun y => 2 * l₀.count y) (V \ A) z := rfl
        omega
      · have e : List.filter (fun z => decide (z ∈ A)) [z] = [] := by simp [hzA]
        rw [e, List.append_nil]
        exact ih
  have := le_sOdoV (legal l₀ hl₀) x
  rwa [count_filter, ite_eq_left hx] at this

private lemma balance (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (fin : ∀ y, sOdoV d V (h, a) y ≠ ⊤) (x : Site d) :
    (sOdoV d V (h, a) x).toNat
        ≤ h x + arrivals a (fun y => (sOdoV d V (h, a) y).toNat) V x ∧
      (x ∈ V → h x + arrivals a (fun y => (sOdoV d V (h, a) y).toNat) V x
        - (sOdoV d V (h, a) x).toNat ≤ 1) := by
  obtain ⟨l₀, hl₀, hu, stable⟩ := maximal V h a fin
  have hu' : (fun y => (sOdoV d V (h, a) y).toNat) = fun y => 2 * l₀.count y := by
    funext y
    rw [hu y, toNat_two]
  rw [hu', hu x, toNat_two]
  have c := sand_count V h a l₀ hl₀ x
  refine ⟨by omega, fun hx => ?_⟩
  have := stable x hx
  omega

/-! ### Translation -/

private lemma nbr_add (x z : Site d) (q : Fin d × Bool) : nbr (x + z) q = nbr x q + z := by
  funext j
  by_cases h : j = q.1
  · subst h
    simp only [nbr, Function.update_self, Pi.add_apply]
    split <;> ring
  · simp [nbr, Function.update_of_ne h]

private lemma shift_run (z : Site d) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool)
    (l : List (Site d)) :
    (∀ w, (sRun d (shiftCfg z h, shiftCfg z a) l).1 w
        = (sRun d (h, a) (l.map (· + z))).1 (w + z)) ∧
      ∀ w, (l.map (· + z)).count (w + z) = l.count w := by
  have cnt : ∀ (l : List (Site d)) (w : Site d), (l.map (· + z)).count (w + z) = l.count w :=
    fun l w => List.count_map_of_injective l (· + z) (add_left_injective z) w
  refine ⟨?_, cnt l⟩
  induction l using List.reverseRecOn with
  | nil => exact fun w => rfl
  | append_singleton l x ih =>
    intro w
    have e : (l ++ [x]).map (· + z) = l.map (· + z) ++ [x + z] := by simp
    rw [e, sRun_snoc, sRun_snoc, sTopple_fst, sTopple_fst, sRun_snd, sRun_snd, cnt, ih w, ih x]
    have q : ∀ m, (shiftCfg z h, shiftCfg z a).2 x m = (h, a).2 (x + z) m := fun _ => rfl
    have r : ∀ q', (w + z = nbr (x + z) q') = (w = nbr x q') := fun q' => by
      rw [nbr_add]
      exact propext (add_left_inj z)
    have t : ∀ m, shiftCfg z a x m = a (x + z) m := fun _ => rfl
    simp only [r, t, add_left_inj]

private lemma translate (z : Site d) (W : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (y : Site d) :
    sOdoV d (W.image fun w => w - z) (shiftCfg z h, shiftCfg z a) y
      = sOdoV d W (h, a) (y + z) := by
  have mem : ∀ x, x ∈ W.image (fun w => w - z) ↔ x + z ∈ W := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [sub_add_cancel]
    · exact fun hx => ⟨_, hx, add_sub_cancel_right x z⟩
  have iff : ∀ l, SLegal d (W.image fun w => w - z) (shiftCfg z h, shiftCfg z a) l
      ↔ SLegal d W (h, a) (l.map (· + z)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact iff_of_true (slegal_nil _ _) (slegal_nil _ _)
    | append_singleton l x ih =>
      have e : (l ++ [x]).map (· + z) = l.map (· + z) ++ [x + z] := by simp
      rw [e, slegal_snoc, slegal_snoc, ih, mem, (shift_run z h a l).1 x]
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · have := le_sOdoV ((iff l).1 hl) (y + z)
    rwa [(shift_run z h a l).2 y] at this
  · have e : (l.map (· - z)).map (· + z) = l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun x _ => sub_add_cancel x z
    have := le_sOdoV ((iff (l.map (· - z))).2 (by rwa [e])) y
    rwa [← (shift_run z h a (l.map (· - z))).2 y, e] at this

/-! ### The law of the directions -/

private lemma arrowLaw_prob [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

private lemma law_shift [NeZero d] (z : Site d) :
    MeasurePreserving (shiftCfg z) (arrowMeasure d) (arrowMeasure d) := by
  have := arrowLaw_prob (d := d)
  refine ⟨measurable_pi_iff.2 fun y => measurable_pi_apply (y + z), ?_⟩
  exact infinitePi_comp_inj (Measure.infinitePi fun _ : ℕ => arrowLaw d) (fun y : Site d => y + z)
    (add_left_injective z)

/-- Almost surely every site has the direction `p` infinitely often. -/
private lemma ae_often [NeZero d] (p : Fin d × Bool) :
    ∀ᵐ a ∂arrowMeasure d, ∀ y : Site d, {k | a y k = p}.Infinite := by
  have := arrowLaw_prob (d := d)
  set ν : Measure (ℕ → Fin d × Bool) := Measure.infinitePi fun _ : ℕ => arrowLaw d with hν
  have hsing : ∀ q : Fin d × Bool, MeasurableSet {q} := fun q => measurableSet_singleton q
  have hlt : arrowLaw d ({p}ᶜ) < 1 := by
    have hpos : arrowLaw d {p} ≠ 0 := by
      have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
      have hle : ENNReal.ofReal (1 / (2 * d)) ≤ arrowLaw d {p} := by
        unfold arrowLaw
        rw [Measure.coe_finsetSum, Finset.sum_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p))
        simp [Measure.smul_apply, Measure.dirac_apply' _ (hsing _)]
      have : 0 < ENNReal.ofReal (1 / (2 * d)) := ENNReal.ofReal_pos.2 (by positivity)
      exact (this.trans_le hle).ne'
    rw [prob_compl_eq_one_sub (hsing _)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos
  have miss : ∀ n : ℕ, ν {w | ∀ j, n ≤ j → w j ≠ p} = 0 := by
    intro n
    have le : ∀ m : ℕ, ν {w | ∀ j, n ≤ j → w j ≠ p} ≤ (arrowLaw d ({p}ᶜ)) ^ m := by
      intro m
      have sub : {w : ℕ → Fin d × Bool | ∀ j, n ≤ j → w j ≠ p}
          ⊆ Set.pi (Finset.Ico n (n + m) : Set ℕ) fun _ => ({p}ᶜ : Set (Fin d × Bool)) :=
        fun w hw j hj => hw j (Finset.mem_Ico.1 hj).1
      refine le_trans (measure_mono sub) (le_of_eq ?_)
      rw [hν, Measure.infinitePi_pi _ fun _ _ => (hsing p).compl, Finset.prod_const,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    exact le_antisymm
      (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) le) zero_le
  have one : ∀ᵐ w ∂ν, {k | w k = p}.Infinite := by
    have : ∀ᵐ w ∂ν, ∀ n : ℕ, ¬ ∀ j, n ≤ j → w j ≠ p := by
      refine ae_all_iff.2 fun n => ?_
      rw [ae_iff]
      simpa only [not_not] using miss n
    filter_upwards [this] with w hw
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    have := hw (n + 1)
    push Not at this
    obtain ⟨j, hj, e⟩ := this
    exact ⟨j, e, hj⟩
  refine ae_all_iff.2 fun y => ?_
  have mp := measurePreserving_eval_infinitePi (fun _ : Site d => ν) y
  rw [← mp.map_eq] at one
  exact ae_of_ae_map mp.measurable.aemeasurable one

/-! ### Finiteness -/

private lemma finite [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ) :
    ∀ᵐ a ∂arrowMeasure d, ∀ x, sOdoV d V (h, a) x ≠ ⊤ := by
  set p : Fin d × Bool := (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true) with hp
  filter_upwards [ae_often (d := d) p] with a often x
  set W := V ∪ V.biUnion fun z => Finset.univ.image (nbr z) with hW
  set M := ∑ w ∈ W, h w with hM
  have nW : ∀ z ∈ V, ∀ q, nbr z q ∈ W := fun z hz q =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
  have total : ∀ l, SLegal d V (h, a) l → ∑ w ∈ W, (sRun d (h, a) l).1 w = M := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton l z ih =>
      intro hl
      rw [slegal_snoc] at hl
      obtain ⟨hl, hzV, hz⟩ := hl
      have e := Finset.sum_congr rfl fun w (_ : w ∈ W) =>
        sTopple_apply a (sRun d (h, a) l) z w hz
      have hzW : z ∈ W := Finset.mem_union_left _ hzV
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left hzW,
        ite_eq_left (nW z hzV _), ite_eq_left (nW z hzV _), ih hl] at e
      have hs : sRun d (h, a) (l ++ [z]) = sTopple d a (sRun d (h, a) l) z := sRun_snoc _ _ _
      rw [hs]
      omega
  let U : Site d → Prop := fun x => ∀ N : ℕ, ∃ l, SLegal d V (h, a) l ∧ N ≤ l.count x
  have mem : ∀ x, U x → x ∈ V := by
    intro x hx
    obtain ⟨l, hl, hc⟩ := hx 1
    exact slegal_mem hl x (List.count_pos_iff.1 (by omega))
  have next : ∀ x, U x → U (nbr x p) := by
    intro x hx N
    have hxV := mem x hx
    obtain ⟨t, ht, hcard⟩ := (often x).exists_subset_card_eq (2 * N + M)
    obtain ⟨l, hl, hc⟩ := hx (t.sup id + 1)
    refine ⟨l, hl, ?_⟩
    set y := nbr x p with hy
    have hyW : y ∈ W := nW x hxV p
    have few : (sRun d (h, a) l).1 y ≤ M := by
      rw [← total l hl]
      exact Finset.single_le_sum (f := fun w => (sRun d (h, a) l).1 w)
        (fun _ _ => Nat.zero_le _) hyW
    have many : 2 * N + M ≤ into a y x (2 * l.count x) := by
      rw [← hcard]
      refine Finset.card_le_card fun k hk => Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
      · have : k ≤ t.sup id := Finset.le_sup (f := id) hk
        omega
      · have : a x k = p := ht hk
        rw [this]
    have arr : into a y x (2 * l.count x) ≤ arrivals a (fun w => 2 * l.count w) V y :=
      Finset.single_le_sum (f := fun w => into a y w (2 * l.count w))
        (fun _ _ => Nat.zero_le _) hxV
    have c := sand_count V h a l hl y
    omega
  have bounded : ¬ U x := by
    intro hx
    have all : ∀ k : ℕ, U ((fun w => nbr w p)^[k] x) := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact next _ ih
    have coord : ∀ k : ℕ, (fun w => nbr w p)^[k] x p.1 = x p.1 + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have : ∀ w : Site d, nbr w p p.1 = w p.1 + 1 := fun w => by
          simp [nbr, hp]
        rw [this, ih]
        push_cast
        ring
    have inj : Function.Injective fun k : ℕ => (fun w => nbr w p)^[k] x := by
      intro i j hij
      have := congrArg (fun w : Site d => w p.1) hij
      simp only [coord] at this
      omega
    exact (Set.infinite_range_of_injective inj)
      (V.finite_toSet.subset (Set.range_subset_iff.2 fun k => mem _ (all k)))
  simp only [U, not_forall, not_exists, not_and, not_le] at bounded
  obtain ⟨N, hN⟩ := bounded
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * N)) (iSup₂_le fun l hl => ?_)
  have := hN l hl
  have : 2 * l.count x ≤ 2 * N := by omega
  exact_mod_cast this

/-! ### Measurability -/

private lemma run_measurable (l : List (Site d)) :
    ∀ w : Site d, Measurable fun ω : SStacks d => (sRun d ω l).1 w := by
  induction l using List.reverseRecOn with
  | nil => exact fun w => (measurable_pi_apply w).comp measurable_fst
  | append_singleton l z ih =>
    intro w
    have e : (fun ω : SStacks d => (sRun d ω (l ++ [z])).1 w) = fun ω =>
        (if w = z then (sRun d ω l).1 z - 2 else (sRun d ω l).1 w)
          + (if w = nbr z (ω.2 z (2 * l.count z)) then 1 else 0)
          + (if w = nbr z (ω.2 z (2 * l.count z + 1)) then 1 else 0) := by
      funext ω
      rw [sRun_snoc, sTopple_fst, sRun_snd]
    rw [e]
    have dir : ∀ m : ℕ, Measurable fun ω : SStacks d =>
        (if w = nbr z (ω.2 z m) then 1 else 0 : ℕ) := fun m =>
      (measurable_of_countable fun q : Fin d × Bool => (if w = nbr z q then 1 else 0 : ℕ)).comp
        ((measurable_pi_apply m).comp ((measurable_pi_apply z).comp measurable_snd))
    refine (Measurable.add ?_ (dir _)).add (dir _)
    by_cases h : w = z
    · simp only [h, ite_true]
      exact (measurable_of_countable fun n : ℕ => n - 2).comp (ih z)
    · simp only [h, ite_false]
      exact ih w

private lemma measurable_isup {α ι : Type*} [MeasurableSpace α] [Countable ι] (f : ι → α → ℕ∞)
    (hf : ∀ i, Measurable (f i)) : Measurable fun a => ⨆ i, f i a := by
  have le : ∀ c : ℕ∞, MeasurableSet {a | (⨆ i, f i a) ≤ c} := fun c => by
    have e : {a | (⨆ i, f i a) ≤ c} = ⋂ i, f i ⁻¹' Set.Iic c := by
      ext a
      simp [iSup_le_iff]
    rw [e]
    exact MeasurableSet.iInter fun i => hf i (Set.to_countable _).measurableSet
  refine measurable_to_countable' fun c => ?_
  have e : (fun a => ⨆ i, f i a) ⁻¹' {c}
      = {a | (⨆ i, f i a) ≤ c} \ ⋃ m : {m : ℕ∞ // m < c}, {a | (⨆ i, f i a) ≤ m.1} := by
    ext a
    constructor
    · intro h
      have h' : (⨆ i, f i a) = c := h
      refine ⟨h'.le, fun hm => ?_⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hm
      exact not_le.2 m.2 (h' ▸ hm)
    · rintro ⟨h1, h2⟩
      have h1' : (⨆ i, f i a) ≤ c := h1
      exact h1'.antisymm (not_lt.1 fun h => h2 (Set.mem_iUnion.2 ⟨⟨_, h⟩, le_refl (⨆ i, f i a)⟩))
  rw [e]
  exact (le c).diff (MeasurableSet.iUnion fun m => le m.1)

private lemma meas (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω : SStacks d => sOdoV d V ω x := by
  refine measurable_isup (fun l (ω : SStacks d) => ⨆ (_ : SLegal d V ω l), 2 * (l.count x : ℕ∞))
    fun l => ?_
  have set : MeasurableSet {ω : SStacks d | SLegal d V ω l} := by
    have e : {ω : SStacks d | SLegal d V ω l} = ⋂ k : ℕ, ⋂ h : k < l.length,
        ({_ω : SStacks d | l[k] ∈ V} ∩ {ω | 2 ≤ (sRun d ω (l.take k)).1 l[k]}) := by
      ext ω
      simp [SLegal]
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun h =>
      (MeasurableSet.const _).inter (measurableSet_le measurable_const (run_measurable _ _))
  have e : (fun ω : SStacks d => ⨆ (_ : SLegal d V ω l), 2 * (l.count x : ℕ∞))
      = fun ω => if SLegal d V ω l then 2 * (l.count x : ℕ∞) else 0 := by
    funext ω
    by_cases h : SLegal d V ω l <;> simp [h]
  rw [e]
  exact Measurable.ite set measurable_const measurable_const

theorem SOdoPiece_holds : SOdoPiece := by
  intro _ _ _ _ d _
  exact
    { mono_set := mono_set
      cubes := cubes
      mono_input := mono_input
      restrict := restrict
      translate := translate
      law_shift := law_shift
      meas := meas
      finite := finite
      outside := outside
      balance := balance }

end ArwHighDim
