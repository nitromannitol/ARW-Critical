/-
The abelian property of the filling: the turns at sites with at least two particles can be made
first, and the odometer of the rest of the stabilization adds to theirs.
-/
import ArwPoint.Toppling
import ArwPoint.PiecesA

open ArwMonotonicity ArwDensity

namespace ArwPoint

variable {d : ℕ}

/-! ### Filling lists -/

/-- Every site of `l` is in `V` and has at least two particles when its turn comes. -/
def FillLegal (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), l[k] ∈ V ∧ 2 ≤ actives ((runList d ω (l.take k)).1 l[k])

lemma fillLegal_nil (V : Finset (Site d)) (ω : Stacks d) : FillLegal d V ω [] := fun k h => by
  simp at h

lemma fillLegal_snoc (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) (a : Site d) :
    FillLegal d V ω (l ++ [a]) ↔
      FillLegal d V ω l ∧ a ∈ V ∧ 2 ≤ actives ((runList d ω l).1 a) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, ha⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using ha

lemma FillLegal.legal {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) : Legal d V ω l :=
  fun k hk => ⟨(hl k hk).1, lt_of_lt_of_le Nat.two_pos (hl k hk).2⟩

/-- A filling list leaves no sleeper, and every site which had a turn keeps a particle. -/
private lemma fill_active {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) :
    ∀ x, ∃ k, (runList d ω l).1 x = some k ∧ (x ∈ l → 1 ≤ k) := by
  induction l using List.reverseRecOn with
  | nil => exact fun x => ⟨ω.1 x, rfl, fun h => by simp at h⟩
  | append_singleton l a ih =>
    rw [fillLegal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    intro x
    have hs : (runList d ω (l ++ [a])).1 =
        useInstr d a (ω.2 a (l.count a)) (runList d ω l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    obtain ⟨m, hm, hm2⟩ : ∃ m, (runList d ω l).1 a = some m ∧ 2 ≤ m := by
      obtain ⟨m, hm, -⟩ := ih a
      rw [hm] at ha
      exact ⟨m, hm, ha⟩
    obtain ⟨n, hn, hn1⟩ := ih x
    have hmem : x ∈ l ++ [a] → x ≠ a → x ∈ l := fun h hne => by
      rcases List.mem_append.1 h with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h) hne
    rw [hs]
    cases hins : ω.2 a (l.count a) with
    | none =>
      simp only [useInstr]
      by_cases hx : x = a
      · subst hx
        refine ⟨m, ?_, fun _ => by omega⟩
        rw [Function.update_self, hm]
        match m, hm2 with
        | _ + 2, _ => rfl
      · rw [Function.update_of_ne hx]
        exact ⟨n, hn, fun h => hn1 (hmem h hx)⟩
    | some p =>
      have hne : nbr a p ≠ a := nbr_ne a p
      simp only [useInstr]
      by_cases hz : x = nbr a p
      · subst hz
        refine ⟨n + 1, ?_, fun _ => by omega⟩
        rw [Function.update_self, Function.update_of_ne hne, hn]
        rfl
      · rw [Function.update_of_ne hz]
        by_cases hx : x = a
        · subst hx
          refine ⟨m - 1, ?_, fun _ => by omega⟩
          rw [Function.update_self, hm]
          rfl
        · rw [Function.update_of_ne hx]
          exact ⟨n, hn, fun h => hn1 (hmem h hx)⟩

/-- The state after a filling list: every particle is active, and the numbers are `partCount`. -/
lemma fill_state {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (x : Site d) :
    (runList d ω l).1 x = some (partCount d ω (fun y => l.count y) x) := by
  obtain ⟨k, hk, -⟩ := fill_active hl x
  have h1 := count_add_jumpsOut V ω l hl.legal x
  rw [hk] at h1 ⊢
  simp only [count] at h1
  simp only [partCount]
  congr 1
  omega

lemma fill_two {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (x : Site d) :
    actives ((runList d ω l).1 x) = partCount d ω (fun y => l.count y) x := by
  rw [fill_state hl x]
  rfl

lemma fill_le {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)} (hl : FillLegal d V ω l)
    (x : Site d) : (l.count x : ℕ∞) ≤ fillOdo d V ω x :=
  le_iSup₂ (f := fun (l : List (Site d)) (_ : FillLegal d V ω l) => (l.count x : ℕ∞)) l hl

lemma fillOdo_le_odoV (V : Finset (Site d)) (ω : Stacks d) (x : Site d) :
    fillOdo d V ω x ≤ odoV d V ω x :=
  iSup₂_le fun l (hl : FillLegal d V ω l) =>
    le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d V ω l) => (l.count x : ℕ∞)) l hl.legal

/-- Two filling lists can be joined: the first one, followed by the turns of the second which it
lacks. -/
lemma fill_join {V : Finset (Site d)} {ω : Stacks d} {l₁ l₂ : List (Site d)}
    (h1 : FillLegal d V ω l₁) (h2 : FillLegal d V ω l₂) :
    ∃ m, FillLegal d V ω (l₁ ++ m) ∧ ∀ x, (l₁ ++ m).count x = max (l₁.count x) (l₂.count x) := by
  induction l₂ using List.reverseRecOn with
  | nil => exact ⟨[], by rwa [List.append_nil], fun x => by simp⟩
  | append_singleton p a ih =>
    rw [fillLegal_snoc] at h2
    obtain ⟨hp, haV, ha⟩ := h2
    obtain ⟨m, hm, hc⟩ := ih hp
    have hsnoc : ∀ x, (p ++ [a]).count x = p.count x + if x = a then 1 else 0 := by
      intro x
      rw [List.count_append, List.count_singleton]
      by_cases hx : x = a
      · subst hx
        simp
      · simp [hx, Ne.symm hx]
    by_cases hlt : p.count a < l₁.count a
    · refine ⟨m, hm, fun x => ?_⟩
      rw [hc x, hsnoc x]
      split_ifs with hx
      · subst hx
        omega
      · rw [add_zero]
    · have hca : (l₁ ++ m).count a = p.count a := by
        rw [hc a]
        omega
      refine ⟨m ++ [a], ?_, fun x => ?_⟩
      · rw [← List.append_assoc, fillLegal_snoc]
        refine ⟨hm, haV, ?_⟩
        rw [fill_two hm]
        rw [fill_two hp] at ha
        refine le_trans ha ?_
        simp only [partCount]
        rw [hca]
        refine Nat.sub_le_sub_right (Nat.add_le_add_left (Finset.sum_le_sum fun y _ => ?_) _) _
        refine jumpsTo_mono ω y a ?_
        change p.count y ≤ (l₁ ++ m).count y
        rw [hc y]
        exact le_max_right _ _
      · have e : (l₁ ++ (m ++ [a])).count x = (l₁ ++ m).count x + if x = a then 1 else 0 := by
          rw [← List.append_assoc, List.count_append, List.count_singleton]
          by_cases hx : x = a
          · subst hx
            simp
          · simp [hx, Ne.symm hx]
        rw [e, hc x, hsnoc x]
        split_ifs with hx
        · subst hx
          omega
        · rw [add_zero, add_zero]

/-- If the filling odometer is finite, one filling list realizes it at all sites. -/
lemma fill_max (V : Finset (Site d)) (ω : Stacks d) (hfin : ∀ x, fillOdo d V ω x ≠ ⊤) :
    ∃ l, FillLegal d V ω l ∧ ∀ x, fillOdo d V ω x = (l.count x : ℕ∞) := by
  have one : ∀ x, ∃ l, FillLegal d V ω l ∧ fillOdo d V ω x ≤ (l.count x : ℕ∞) := by
    intro x
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin x)
    cases n with
    | zero => exact ⟨[], fillLegal_nil _ _, by rw [← hn]; simp⟩
    | succ n =>
      by_contra hcon
      push Not at hcon
      have h : fillOdo d V ω x ≤ (n : ℕ∞) := by
        refine iSup₂_le fun l (hl : FillLegal d V ω l) => ?_
        have := hcon l hl
        rw [← hn, ENat.natCast_lt_natCast] at this
        exact ENat.natCast_le_natCast.2 (Nat.le_of_lt_succ this)
      rw [← hn, ENat.natCast_le_natCast] at h
      omega
  have all : ∀ S : Finset (Site d),
      ∃ l, FillLegal d V ω l ∧ ∀ x ∈ S, fillOdo d V ω x ≤ (l.count x : ℕ∞) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], fillLegal_nil _ _, fun x hx => by simp at hx⟩
    | insert a S _ ih =>
      obtain ⟨l₁, h1, k1⟩ := ih
      obtain ⟨l₂, h2, k2⟩ := one a
      obtain ⟨m, hm, hc⟩ := fill_join h1 h2
      refine ⟨l₁ ++ m, hm, fun x hx => ?_⟩
      rw [hc x]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_trans k2 (ENat.natCast_le_natCast.2 (le_max_right _ _))
      · exact le_trans (k1 x hx) (ENat.natCast_le_natCast.2 (le_max_left _ _))
  obtain ⟨l, hl, k⟩ := all V
  refine ⟨l, hl, fun x => le_antisymm ?_ (fill_le hl x)⟩
  by_cases hx : x ∈ V
  · exact k x hx
  · refine le_trans (fillOdo_le_odoV V ω x) ?_
    rw [odoV_eq_zero_of_notMem ω hx]
    exact zero_le

/-- When the filling is complete every site of `V` holds at most one particle, and an empty site
has had no turn. -/
lemma fill_final {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (hmax : ∀ x, fillOdo d V ω x = (l.count x : ℕ∞))
    (x : Site d) (hx : x ∈ V) :
    partCount d ω (fun y => l.count y) x ≤ 1 ∧
      (partCount d ω (fun y => l.count y) x = 0 → l.count x = 0) := by
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra h
    have hl' : FillLegal d V ω (l ++ [x]) := by
      rw [fillLegal_snoc]
      refine ⟨hl, hx, ?_⟩
      rw [fill_two hl]
      omega
    have := fill_le hl' x
    rw [hmax x, ENat.natCast_le_natCast, List.count_append, List.count_singleton_self] at this
    omega
  · by_contra h
    obtain ⟨k, hk, hk1⟩ := fill_active hl x
    have h1 := hk1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero h))
    rw [fill_state hl x, Option.some_inj] at hk
    omega

/-! ### The rest of the stabilization -/

private lemma jumpsTo_add (ω ω' : Stacks d) (y x : Site d) (a b : ℕ)
    (h : ∀ k, ω'.2 y k = ω.2 y (a + k)) :
    jumpsTo d ω y x (a + b) = jumpsTo d ω y x a + jumpsTo d ω' y x b := by
  induction b with
  | zero => simp [jumpsTo]
  | succ b ih => rw [← add_assoc, jumpsTo_succ, ih, jumpsTo_succ, h, add_assoc]

private lemma jumpsOut_add (ω ω' : Stacks d) (x : Site d) (a b : ℕ)
    (h : ∀ k, ω'.2 x k = ω.2 x (a + k)) :
    jumpsOut d ω x (a + b) = jumpsOut d ω x a + jumpsOut d ω' x b := by
  induction b with
  | zero => simp [jumpsOut]
  | succ b ih => rw [← add_assoc, jumpsOut_succ, ih, jumpsOut_succ, h, add_assoc]

/-- The final occupation is that of the filled configuration with the unused instructions. -/
private lemma fill_finalOcc {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (hfin : ∀ x, odoV d V ω x ≠ ⊤) (x : Site d) (hx : x ∈ V) :
    finalOcc d V ω x
      = finalOcc d V
          (fun z => if z ∈ V then partCount d ω (fun y => l.count y) z else 0,
            shiftIns d (fun y => l.count y) ω.2) x := by
  set u := fun y => l.count y with hu
  set ζ := fun z => if z ∈ V then partCount d ω u z else 0 with hζ
  set ω' : Stacks d := (ζ, shiftIns d u ω.2) with hω'
  have hrest : ∀ y, odoV d V ω y = odoV d V ω' y + (u y : ℕ∞) := fun y =>
    odoV_restart V ω l ζ hl.legal
      (fun z hz => by rw [fill_state hl z, hζ]; simp only [ite_eq_left hz, hu]) y
  have hsum : (fun y => (odoV d V ω y).toNat) = fun y => u y + (odoV d V ω' y).toNat := by
    funext y
    have h' : odoV d V ω' y ≠ ⊤ := ne_top_of_le_ne_top (hfin y) (by
      rw [hrest y]
      exact le_self_add)
    rw [hrest y, ENat.toNat_add h' (ENat.natCast_ne_top _), ENat.toNat_natCast, add_comm]
  have hpart : ∀ v : Site d → ℕ, partCount d ω (fun y => u y + v y) x = partCount d ω' v x := by
    intro v
    have h1 := count_add_jumpsOut V ω l hl.legal x
    have h2 : count ((runList d ω l).1 x) = ζ x := by
      rw [fill_state hl x, hζ]
      simp only [ite_eq_left hx, count, hu]
    have e1 : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (u y + v y)
        = (∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (u y))
          + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω' y x (v y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => jumpsTo_add ω ω' y x _ _ fun _ => rfl
    have e2 : jumpsOut d ω x (u x + v x) = jumpsOut d ω x (u x) + jumpsOut d ω' x (v x) :=
      jumpsOut_add ω ω' x _ _ fun _ => rfl
    have e3 : ω'.1 x = ζ x := rfl
    change count ((runList d ω l).1 x) + jumpsOut d ω x (u x)
      = ω.1 x + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (u y) at h1
    simp only [partCount]
    rw [e1, e2, e3]
    omega
  unfold finalOcc
  rw [hsum, hpart]

/-! ### The walk instructions -/

/-- Removing the sleeps commutes with removing used instructions, when one counts the jumps. -/
private lemma thin_shift [NeZero d] (h : Site d → ℕ) (ins : Site d → ℕ → Instr d) (u : Site d → ℕ)
    (hinf : ∀ y, {j | ins y j ≠ none}.Infinite) (y : Site d) (k : ℕ) :
    thin d (shiftIns d u ins) y k = thin d ins y (jumpsOut d (h, ins) y (u y) + k) := by
  set p := fun j => ins y j ≠ none with hp
  set q := fun j => ins y (u y + j) ≠ none with hq
  have hqinf : (Set.ofPred q).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨j, hj, hlt⟩ := (hinf y).exists_gt (u y + n)
    refine ⟨j - u y, ?_, by omega⟩
    change ins y (u y + (j - u y)) ≠ none
    rw [Nat.add_sub_cancel' (by omega)]
    exact hj
  have hmem : q (Nat.nth q k) := Nat.nth_mem_of_infinite hqinf k
  have hout : jumpsOut d (h, ins) y (u y) = Nat.count p (u y) := by
    rw [Nat.count_eq_card_filter_range]
    rfl
  have e : Nat.nth p (jumpsOut d (h, ins) y (u y) + k) = u y + Nat.nth q k := by
    have c : Nat.count p (u y + Nat.nth q k) = jumpsOut d (h, ins) y (u y) + k := by
      rw [hout, Nat.count_add, Nat.count_nth_of_infinite hqinf]
    rw [← c]
    exact Nat.nth_count (p := p) hmem
  change (ins y (u y + Nat.nth q k)).getD (0, true)
    = (ins y (Nat.nth p (jumpsOut d (h, ins) y (u y) + k))).getD (0, true)
  rw [e]

/-- The walk count of the initial configuration is the jumps of the filling plus the walk count of
the filled configuration with the unused instructions. -/
private lemma fill_walk [NeZero d] {V : Finset (Site d)} {h : Site d → ℕ} {ins : Site d → ℕ → Instr d}
    (hinf : ∀ y, {j | ins y j ≠ none}.Infinite) {l : List (Site d)}
    (hl : FillLegal d V (h, ins) l) (x : Site d) :
    walkOdo d V h (thin d ins) x
      = (jumpsOut d (h, ins) x (l.count x) : ℕ∞)
        + walkOdo d V
          (fun z => if z ∈ V then partCount d (h, ins) (fun y => l.count y) z else 0)
          (thin d (shiftIns d (fun y => l.count y) ins)) x := by
  obtain ⟨l', h1, h2, h3⟩ := drop_sleeps V h ins l hl.legal
  set ζ := fun z => if z ∈ V then partCount d (h, ins) (fun y => l.count y) z else 0 with hζ
  have hr := odoV_restart V (h, fun y k => some (thin d ins y k)) l' ζ h1
    (fun z hz => by
      rw [h3 z, fill_state hl z, hζ]
      simp only [ite_eq_left hz, count]) x
  have e : (fun y k => some (thin d ins y (l'.count y + k)))
      = fun y k => some (thin d (shiftIns d (fun y => l.count y) ins) y k) := by
    funext y k
    rw [h2 y, thin_shift h ins (fun y => l.count y) hinf]
  unfold walkOdo
  rw [hr, e, h2 x, add_comm]

/-! ### The piece -/

theorem FillAbelian_holds : FillAbelian := by
  intro d _ V h ins hinf hfin u ζ arr
  obtain ⟨l, hl, hmax⟩ := fill_max V (h, ins)
    fun x => ne_top_of_le_ne_top (hfin x) (fillOdo_le_odoV V (h, ins) x)
  have hu : u = fun y => l.count y := by
    funext y
    change (fillOdo d V (h, ins) y).toNat = l.count y
    rw [hmax y, ENat.toNat_natCast]
  have hζ : ζ = fun z => if z ∈ V then partCount d (h, ins) (fun y => l.count y) z else 0 := by
    funext z
    change (if z ∈ V then partCount d (h, ins) u z else 0) = _
    rw [hu]
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x _ => ?_, fun x hx h0 => ?_⟩
  · rw [hmax x]
    exact ENat.natCast_ne_top _
  · rw [hζ]
    simp only [ite_eq_left hx]
    exact (fill_final hl hmax x hx).1
  · rw [hζ, hu]
    exact fill_finalOcc hl hfin x hx
  · rw [hζ, hu]
    exact fill_walk hinf hl x
  · rw [hζ] at h0
    simp only [ite_eq_left hx] at h0
    rw [hu]
    change jumpsOut d (h, ins) x (l.count x) = 0
    rw [(fill_final hl hmax x hx).2 h0]
    simp [jumpsOut]

end ArwPoint
