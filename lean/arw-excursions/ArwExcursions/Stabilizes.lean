/-
Finitely many particles stabilise (l.119-121 of the text), and the `n` sleepers lie at distinct visited sites
(l.202).

From any configuration of `n` particles a fixed list of at most `n (n + 1) + n` instructions, chosen as the run
goes, leaves no active particle: while some site has two particles, one of them walks in the first coordinate
direction until it reaches an empty site; then each particle sleeps. So the run stops almost surely.
-/
import ArwExcursions.Root
import ArwDensity.StackProb
import ArwDensity.Conservation

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions

namespace Stabilizes

variable {d : ℕ}

/-- The configuration and the site of the walking particle. -/
abbrev State (d : ℕ) := (Site d → Option ℕ) × Option (Site d)

/-- `n` particles, all in a finite set. -/
def Total (n : ℕ) (η : Site d → Option ℕ) : Prop :=
  ∃ S : Finset (Site d), (∀ x, x ∉ S → η x = some 0) ∧ ∑ x ∈ S, count (η x) = n

/-! ### The run -/

/-- The walking particle if it still shares its site, else a site with two particles, else an active site. -/
noncomputable def pick (a : State d) : Option (Site d) := by
  classical
  exact
    if h : ∃ z, a.2 = some z ∧ 2 ≤ actives (a.1 z) then some h.choose
    else if h : ∃ x, 2 ≤ actives (a.1 x) then some h.choose
    else if h : ∃ x, 0 < actives (a.1 x) then some h.choose
    else none

/-- The step in the first coordinate direction. -/
def e1 (hd : 1 ≤ d) : Fin d × Bool := (⟨0, hd⟩, true)

/-- Use the instruction at the picked site; a particle which jumps to an occupied site goes on walking. -/
noncomputable def next (hd : 1 ≤ d) (a : State d) (i : Instr d) : State d := by
  classical
  exact
    match pick a with
    | none => a
    | some x =>
      (useInstr d x i a.1,
        if i = some (e1 hd) ∧ a.1 (nbr x (e1 hd)) ≠ some 0 then some (nbr x (e1 hd)) else none)

/-- The instruction which brings the run nearer to its end. -/
noncomputable def good (hd : 1 ≤ d) (a : State d) : Instr d := by
  classical
  exact if ∃ x, 2 ≤ actives (a.1 x) then some (e1 hd) else none

lemma pick_pos {a : State d} {x : Site d} (h : pick a = some x) : 0 < actives (a.1 x) := by
  unfold pick at h
  split_ifs at h with h1 h2 h3 <;> cases h
  · have := h1.choose_spec.2
    omega
  · have := h2.choose_spec
    omega
  · exact h3.choose_spec

lemma pick_two {a : State d} {x : Site d} (h : pick a = some x) (h2 : ∃ y, 2 ≤ actives (a.1 y)) :
    2 ≤ actives (a.1 x) := by
  unfold pick at h
  split_ifs at h with h1 <;> cases h
  · exact h1.choose_spec.2
  · exact h2.choose_spec

lemma pick_eq_none {a : State d} (h : pick a = none) (x : Site d) : actives (a.1 x) = 0 := by
  unfold pick at h
  split_ifs at h with h1 h2 h3
  by_contra hx
  exact h3 ⟨x, Nat.pos_of_ne_zero hx⟩

lemma pick_walker {a : State d} {z : Site d} (h : a.2 = some z) (h2 : 2 ≤ actives (a.1 z)) :
    pick a = some z := by
  have h' : ∃ z, a.2 = some z ∧ 2 ≤ actives (a.1 z) := ⟨z, h, h2⟩
  unfold pick
  rw [dite_eq_left h']
  exact h'.choose_spec.1.symm.trans h

/-! ### The particles -/

lemma useInstr_none_of_ne {x y : Site d} (h : y ≠ x) (i : Instr d) (η : Site d → Option ℕ)
    (_hx : actives (η x) = 0 ∨ True) : i = none → useInstr d x i η y = η y := by
  rintro rfl
  simp [useInstr, Function.update_of_ne h]

lemma jump_self (x : Site d) (p : Fin d × Bool) (η : Site d → Option ℕ) :
    useInstr d x (some p) η x = some (actives (η x) - 1) := by
  simp [useInstr, Function.update_of_ne (nbr_ne x p).symm]

lemma jump_nbr (x : Site d) (p : Fin d × Bool) (η : Site d → Option ℕ) :
    useInstr d x (some p) η (nbr x p) = arrive (η (nbr x p)) := by
  simp [useInstr, Function.update_of_ne (nbr_ne x p)]

lemma jump_other {x y : Site d} {p : Fin d × Bool} (h : y ≠ x) (h' : y ≠ nbr x p) (η : Site d → Option ℕ) :
    useInstr d x (some p) η y = η y := by
  simp [useInstr, Function.update_of_ne h, Function.update_of_ne h']

lemma sleep_self (x : Site d) (η : Site d → Option ℕ) : useInstr d x none η x = sleepTry (η x) := by
  simp [useInstr]

lemma sleep_other {x y : Site d} (h : y ≠ x) (η : Site d → Option ℕ) : useInstr d x none η y = η y := by
  simp [useInstr, Function.update_of_ne h]

lemma active_count {o : Option ℕ} (h : 0 < actives o) : count o = actives o := by
  cases o with
  | none => simp [actives] at h
  | some k => simp [count, actives]

/-- Toppling an active site keeps the number of particles. -/
lemma Total.use {n : ℕ} {η : Site d → Option ℕ} (h : Total n η) {x : Site d} (hx : 0 < actives (η x))
    (i : Instr d) : Total n (useInstr d x i η) := by
  classical
  obtain ⟨S, h0, hn⟩ := h
  have hxS : x ∈ S := by
    by_contra hc
    rw [h0 x hc] at hx
    simp [actives] at hx
  cases i with
  | none =>
    refine ⟨S, fun y hy => ?_, ?_⟩
    · rw [sleep_other (fun e : y = x => hy (e ▸ hxS))]
      exact h0 y hy
    · rw [← hn]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = x
      · rw [hy, sleep_self, count_sleepTry]
      · rw [sleep_other hy]
  | some p =>
    set z := nbr x p with hz
    have hzx : z ≠ x := nbr_ne x p
    refine ⟨insert z S, fun y hy => ?_, ?_⟩
    · rw [Finset.mem_insert, not_or] at hy
      rw [jump_other (fun e : y = x => hy.2 (e ▸ hxS)) hy.1]
      exact h0 y hy.2
    · have hsum : ∑ y ∈ insert z S, count (η y) = n := by
        rw [← hn]
        refine (Finset.sum_subset (Finset.subset_insert _ _) fun y _ hy => ?_).symm
        rw [h0 y hy]
        rfl
      have key : ∀ y ∈ insert z S, count (useInstr d x (some p) η y) + (if y = x then 1 else 0)
          = count (η y) + (if y = z then 1 else 0) := by
        intro y _
        by_cases hyx : y = x
        · subst hyx
          rw [jump_self, ite_eq_left rfl, ite_eq_right hzx.symm, active_count hx]
          simp only [count]
          omega
        · by_cases hyz : y = z
          · subst hyz
            rw [hz, jump_nbr, count_arrive', ← hz, ite_eq_right hzx, ite_eq_left rfl, add_zero]
          · rw [jump_other hyx hyz, ite_eq_right hyx, ite_eq_right hyz]
      have := Finset.sum_congr rfl key
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_insert_of_mem hxS), ite_eq_left (Finset.mem_insert_self _ _), hsum] at this
      omega

/-! ### The measure which decreases -/

/-- The occupied sites. -/
def Occ (η : Site d → Option ℕ) : Set (Site d) := {x | η x ≠ some 0}

lemma Total.finite {n : ℕ} {η : Site d → Option ℕ} (h : Total n η) : (Occ η).Finite := by
  obtain ⟨S, h0, -⟩ := h
  exact S.finite_toSet.subset fun x hx => by
    by_contra hc
    exact hx (h0 x hc)

lemma count_pos_of_mem {η : Site d → Option ℕ} {x : Site d} (h : x ∈ Occ η) : 0 < count (η x) := by
  rcases e : η x with _ | k
  · simp [count]
  · rcases k with _ | k
    · exact absurd e h
    · simp [count]

lemma Total.sum_occ {n : ℕ} {η : Site d → Option ℕ} (h : Total n η) :
    ∑ x ∈ h.finite.toFinset, count (η x) = n := by
  obtain ⟨S, h0, hn⟩ := id h
  refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_).trans hn
  · rw [Set.Finite.mem_toFinset] at hx
    by_contra hc
    exact hx (h0 x hc)
  · rw [Set.Finite.mem_toFinset] at hx
    have e : η x = some 0 := not_not.1 hx
    rw [e]
    rfl

lemma Total.ncard_le {n : ℕ} {η : Site d → Option ℕ} (h : Total n η) : (Occ η).ncard ≤ n := by
  rw [Set.ncard_eq_toFinset_card _ h.finite]
  calc h.finite.toFinset.card = ∑ _x ∈ h.finite.toFinset, 1 := by simp
    _ ≤ ∑ x ∈ h.finite.toFinset, count (η x) := Finset.sum_le_sum fun x hx =>
        count_pos_of_mem (h.finite.mem_toFinset.1 hx)
    _ = n := h.sum_occ

/-- The number of steps in direction `e1` from `x` to an empty site. -/
noncomputable def ahead (hd : 1 ≤ d) (η : Site d → Option ℕ) (x : Site d) : ℕ :=
  sInf {t | 1 ≤ t ∧ η ((fun y => nbr y (e1 hd))^[t] x) = some 0}

lemma iterate_e1 (hd : 1 ≤ d) (x : Site d) (t : ℕ) :
    ((fun y => nbr y (e1 hd))^[t] x) ⟨0, hd⟩ = x ⟨0, hd⟩ + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [nbr, e1, Function.update_self, ite_true] at ih ⊢
    rw [ih]
    push_cast
    ring

lemma ahead_spec (hd : 1 ≤ d) {n : ℕ} {η : Site d → Option ℕ} (h : Total n η) (x : Site d) :
    1 ≤ ahead hd η x ∧ η ((fun y => nbr y (e1 hd))^[ahead hd η x] x) = some 0 ∧
      ahead hd η x ≤ n + 1 := by
  classical
  set f : Site d → Site d := fun y => nbr y (e1 hd) with hf
  have hex : ∃ t, t ≤ n + 1 ∧ 1 ≤ t ∧ η (f^[t] x) = some 0 := by
    by_contra hc
    have hsub : (Finset.Icc 1 (n + 1)).image (fun t => f^[t] x) ⊆ h.finite.toFinset := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_Icc] at ht
      exact h.finite.mem_toFinset.2 fun e => hc ⟨t, ht.2, ht.1, e⟩
    have hinj : Function.Injective fun t => f^[t] x := by
      intro s t e
      have := congrFun e ⟨0, hd⟩
      simp only [hf] at this
      rw [iterate_e1 hd, iterate_e1 hd] at this
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, ← Set.ncard_eq_toFinset_card _ h.finite] at this
    have := h.ncard_le
    omega
  obtain ⟨t, htn, ht⟩ := hex
  have hmem : t ∈ {t | 1 ≤ t ∧ η (f^[t] x) = some 0} := ht
  have := Nat.sInf_mem ⟨t, hmem⟩
  exact ⟨this.1, this.2, (Nat.sInf_le hmem).trans htn⟩

open scoped Classical in
/-- The excess of particles over occupied sites with the distance of the walk, then the number of active
sites. -/
noncomputable def height (hd : 1 ≤ d) (n : ℕ) (a : State d) : ℕ :=
  if h : ∃ x, 2 ≤ actives (a.1 x) then
    (n - (Occ a.1).ncard) * (n + 2) + ahead hd a.1 ((pick a).getD h.choose)
  else {x | 0 < actives (a.1 x)}.ncard

lemma two_excess {n : ℕ} {η : Site d → Option ℕ} (h : Total n η) {x : Site d} (hx : 2 ≤ actives (η x)) :
    (Occ η).ncard < n := by
  classical
  have hc : 2 ≤ count (η x) := by
    rw [active_count (by omega)]
    exact hx
  have hxm : x ∈ h.finite.toFinset := by
    refine h.finite.mem_toFinset.2 fun e => ?_
    rw [e] at hx
    simp [actives] at hx
  rw [Set.ncard_eq_toFinset_card _ h.finite]
  calc h.finite.toFinset.card = ∑ _x ∈ h.finite.toFinset, 1 := by simp
    _ < ∑ y ∈ h.finite.toFinset, count (η y) := Finset.sum_lt_sum
        (fun y hy => count_pos_of_mem (h.finite.mem_toFinset.1 hy)) ⟨x, hxm, by omega⟩
    _ = n := h.sum_occ

lemma height_le (hd : 1 ≤ d) {n : ℕ} {a : State d} (h : Total n a.1) :
    height hd n a ≤ n * (n + 2) + (n + 1) := by
  unfold height
  split_ifs with h2
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (ahead_spec hd h _).2.2
  · have : {x | 0 < actives (a.1 x)} ⊆ Occ a.1 := by
      intro x hx e
      simp only [Set.mem_ofPred_eq, e] at hx
      simp [actives] at hx
    have := (Set.ncard_le_ncard this h.finite).trans h.ncard_le
    omega

/-- The good step from a running state lowers the height. -/
lemma height_good (hd : 1 ≤ d) {n : ℕ} {a : State d} (h : Total n a.1) {x : Site d} (hp : pick a = some x) :
    height hd n (next hd a (good hd a)) < height hd n a := by
  classical
  have hxpos := pick_pos hp
  by_cases h2 : ∃ y, 2 ≤ actives (a.1 y)
  · have hx2 := pick_two hp h2
    set z := nbr x (e1 hd) with hz
    have hzx : z ≠ x := nbr_ne x _
    have eg : good hd a = some (e1 hd) := by
      unfold good
      rw [ite_eq_left h2]
    have en : next hd a (good hd a)
        = (useInstr d x (some (e1 hd)) a.1, if a.1 z ≠ some 0 then some z else none) := by
      unfold next
      rw [hp, eg]
      simp only [true_and, ← hz]
    set η' := useInstr d x (some (e1 hd)) a.1 with hη'
    have hT : Total n η' := h.use hxpos _
    have ex : η' x = some (actives (a.1 x) - 1) := jump_self x _ _
    have ez : η' z = arrive (a.1 z) := jump_nbr x _ _
    have eo : ∀ y, y ≠ x → y ≠ z → η' y = a.1 y := fun y h1 h3 => jump_other h1 h3 _
    have hxO : x ∈ Occ a.1 := fun e => by
      rw [e] at hxpos
      simp [actives] at hxpos
    have hOcc : Occ η' = insert z (Occ a.1) := by
      ext y
      simp only [Occ, Set.mem_ofPred_eq, Set.mem_insert_iff]
      by_cases hyz : y = z
      · subst hyz
        simp only [true_or, iff_true, ez]
        cases a.1 z <;> simp [arrive]
      · by_cases hyx : y = x
        · subst hyx
          have : η' y ≠ some 0 := by
            rw [ex]
            simp
            omega
          exact iff_of_true this (Or.inr hxO)
        · rw [eo y hyx hyz]
          simp [hyz]
    have hold : height hd n a = (n - (Occ a.1).ncard) * (n + 2) + ahead hd a.1 x := by
      unfold height
      rw [dite_eq_left h2, hp]
      rfl
    have hlt := two_excess h hx2
    have hspec := ahead_spec hd h x
    rw [hold, en]
    by_cases hocc : a.1 z = some 0
    · -- the walk ends on an empty site
      have hzO : z ∉ Occ a.1 := fun e => e hocc
      have hcard : (Occ η').ncard = (Occ a.1).ncard + 1 := by
        rw [hOcc, Set.ncard_insert_of_notMem hzO h.finite]
      have hbound : ∀ w, height hd n (η', w) ≤ (n - (Occ η').ncard) * (n + 2) + (n + 1) := by
        intro w
        unfold height
        dsimp only
        split_ifs with h3
        · exact Nat.add_le_add_left (ahead_spec hd hT _).2.2 _
        · have hs : {y | 0 < actives (η' y)} ⊆ Occ η' := by
            intro y hy e
            simp only [Set.mem_ofPred_eq, e] at hy
            simp [actives] at hy
          have := (Set.ncard_le_ncard hs hT.finite).trans hT.ncard_le
          omega
      have hb := hbound (if a.1 z ≠ some 0 then some z else none)
      have e1' : n - (Occ a.1).ncard = (n - (Occ η').ncard) + 1 := by omega
      rw [e1', Nat.add_one_mul]
      omega
    · -- the walk goes on
      have hz2 : 2 ≤ actives (η' z) := by
        rw [ez]
        rcases e : a.1 z with _ | k
        · simp [arrive, actives]
        · rcases k with _ | k
          · exact absurd e hocc
          · simp [arrive, actives]
      have hcard : (Occ η').ncard = (Occ a.1).ncard := by
        rw [hOcc, Set.insert_eq_of_mem (show z ∈ Occ a.1 from hocc)]
      have hpick : pick (η', (some z : Option (Site d))) = some z := pick_walker rfl hz2
      have hahead : ahead hd η' z < ahead hd a.1 x := by
        set f : Site d → Site d := fun y => nbr y (e1 hd) with hf
        have hfx : f x = z := hz.symm
        obtain ⟨h1, h0, -⟩ := hspec
        have hne1 : ahead hd a.1 x ≠ 1 := by
          intro e
          rw [e, Function.iterate_one, hfx] at h0
          exact hocc h0
        set t := ahead hd a.1 x with ht
        have hit : f^[t - 1] z = f^[t] x := by
          rw [← hfx, ← Function.iterate_succ_apply]
          congr 2
          omega
        have hmem : t - 1 ∈ {s | 1 ≤ s ∧ η' (f^[s] z) = some 0} := by
          refine ⟨by omega, ?_⟩
          rw [hit]
          have hcoord : (f^[t] x) ⟨0, hd⟩ = x ⟨0, hd⟩ + (t : ℤ) := iterate_e1 hd x t
          have hnex : f^[t] x ≠ x := fun e => by
            rw [e] at hcoord
            omega
          have hnez : f^[t] x ≠ z := fun e => by
            have hc1 : (f x) ⟨0, hd⟩ = x ⟨0, hd⟩ + ((1 : ℕ) : ℤ) := iterate_e1 hd x 1
            rw [e, ← hfx, hc1] at hcoord
            omega
          rw [eo _ hnex hnez]
          exact h0
        have : ahead hd η' z ≤ t - 1 := Nat.sInf_le hmem
        omega
      have hnew : height hd n (η', if a.1 z ≠ some 0 then some z else none)
          = (n - (Occ η').ncard) * (n + 2) + ahead hd η' z := by
        rw [ite_eq_left hocc]
        unfold height
        rw [dite_eq_left ⟨z, hz2⟩, hpick]
        rfl
      rw [hnew, hcard]
      omega
  · -- every particle is alone and sleeps
    have hx1 : actives (a.1 x) = 1 := by
      have : ¬ 2 ≤ actives (a.1 x) := fun hc => h2 ⟨x, hc⟩
      omega
    have eg : good hd a = none := by
      unfold good
      rw [ite_eq_right h2]
    have en : (next hd a (good hd a)).1 = useInstr d x none a.1 := by
      unfold next
      rw [hp, eg]
    set η' := useInstr d x none a.1 with hη'
    have ex : η' x = none := by
      rw [hη', sleep_self]
      rcases e : a.1 x with _ | k
      · rw [e] at hx1
        simp [actives] at hx1
      · rw [e] at hx1
        simp only [actives, Option.getD_some] at hx1
        rw [hx1]
        rfl
    have eo : ∀ y, y ≠ x → η' y = a.1 y := fun y hy => sleep_other hy _
    have h2' : ¬ ∃ y, 2 ≤ actives ((next hd a (good hd a)).1 y) := by
      rw [en]
      rintro ⟨y, hy⟩
      by_cases hyx : y = x
      · rw [hyx, ex] at hy
        simp [actives] at hy
      · rw [eo y hyx] at hy
        exact h2 ⟨y, hy⟩
    have hset : {y | 0 < actives (η' y)} = {y | 0 < actives (a.1 y)} \ {x} := by
      ext y
      by_cases hyx : y = x
      · subst hyx
        simp [ex, actives]
      · simp [eo y hyx, hyx]
    have hfin : {y | 0 < actives (a.1 y)}.Finite := h.finite.subset fun y hy e => by
      simp only [Set.mem_ofPred_eq, e] at hy
      simp [actives] at hy
    unfold height
    rw [dite_eq_right h2, dite_eq_right h2', en, hset]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show x ∈ {y | 0 < actives (a.1 y)} from hxpos) hfin

/-! ### The invariant and the good step -/

lemma next_total (hd : 1 ≤ d) {n : ℕ} {a : State d} (h : Total n a.1) (i : Instr d) :
    Total n (next hd a i).1 := by
  unfold next
  rcases hp : pick a with _ | x
  · exact h
  · exact h.use (pick_pos hp) i

/-- One good step; a stopped state stays. -/
noncomputable def goodStep (hd : 1 ≤ d) (a : State d) : State d := next hd a (good hd a)

lemma goodStep_stop (hd : 1 ≤ d) {a : State d} (h : pick a = none) : goodStep hd a = a := by
  unfold goodStep next
  rw [h]

lemma stops (hd : 1 ≤ d) {n : ℕ} (k : ℕ) (a : State d) (h : Total n a.1) (hk : height hd n a ≤ k) :
    pick ((goodStep hd)^[k] a) = none := by
  induction k generalizing a with
  | zero =>
    rcases hp : pick a with _ | x
    · simpa using hp
    · have := height_good hd h hp
      omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases hp : pick a with _ | x
    · have e := goodStep_stop hd hp
      rw [e, Function.iterate_fixed e]
      exact hp
    · have := height_good hd h hp
      exact ih _ (next_total hd h _) (by unfold goodStep; omega)

/-! ### The probability that the run goes on -/

open scoped Classical in
/-- The probability, from the state `a`, that the run has not stopped after `j` steps. -/
noncomputable def alive (hd : 1 ≤ d) (lam : ℝ) : ℕ → State d → ℝ≥0∞
  | 0, a => if pick a = none then 0 else 1
  | j + 1, a => stepMean d lam pick (next hd) (alive hd lam j) a

/-- The least probability of an instruction. -/
noncomputable def qmin (d : ℕ) (lam : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (lam / (1 + lam))) (ENNReal.ofReal (1 / ((1 + lam) * (2 * d))))

lemma qmin_pos (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) : 0 < qmin d lam := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  refine lt_min (ENNReal.ofReal_pos.2 ?_) (ENNReal.ofReal_pos.2 ?_) <;> positivity

lemma qmin_le (lam : ℝ) (i : Instr d) : qmin d lam ≤ instrLaw d lam {i} := by
  unfold instrLaw
  rw [Measure.add_apply]
  cases i with
  | none =>
    refine (min_le_left _ _).trans (le_trans ?_ le_self_add)
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]
  | some p =>
    refine (min_le_right _ _).trans (le_trans ?_ le_add_self)
    rw [Measure.finsetSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p))
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]

variable {lam : ℝ}

lemma alive_le_one (hd : 1 ≤ d) (hlam : 0 < lam) (j : ℕ) (a : State d) : alive hd lam j a ≤ 1 := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  induction j generalizing a with
  | zero =>
    simp only [alive]
    split_ifs <;> simp
  | succ j ih =>
    simp only [alive, stepMean]
    split
    · exact ih a
    · exact (lintegral_mono fun i => ih _).trans (by simp)

lemma alive_stop (hd : 1 ≤ d) (j : ℕ) {a : State d} (h : pick a = none) : alive hd lam j a = 0 := by
  induction j with
  | zero => simp [alive, h]
  | succ j ih =>
    simp only [alive, stepMean, h]
    exact ih

/-- If the good steps stop the run within `j` steps, it stops with probability at least `qmin ^ j`. -/
lemma alive_bound (hd : 1 ≤ d) (hlam : 0 < lam) (j : ℕ) (a : State d)
    (h : pick ((goodStep hd)^[j] a) = none) : alive hd lam j a ≤ 1 - qmin d lam ^ j := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  induction j generalizing a with
  | zero =>
    have h' : pick a = none := h
    simp [alive, h']
  | succ j ih =>
    rcases hp : pick a with _ | x
    · rw [alive_stop hd _ hp]
      exact zero_le
    have hg : alive hd lam j (next hd a (good hd a)) ≤ 1 - qmin d lam ^ j := by
      refine ih _ ?_
      rwa [Function.iterate_succ_apply] at h
    have hq1 : qmin d lam ≤ 1 := (qmin_le lam none).trans prob_le_one
    simp only [alive, stepMean, hp]
    rw [← lintegral_add_compl _ (MeasurableSet.singleton (good hd a)), lintegral_singleton]
    set p := instrLaw d lam {good hd a} with hpdef
    have hrest : ∫⁻ i in {good hd a}ᶜ, alive hd lam j (next hd a i) ∂instrLaw d lam ≤ 1 - p := by
      refine (lintegral_mono fun i => alive_le_one hd hlam j _).trans ?_
      rw [setLIntegral_one, prob_compl_eq_one_sub (MeasurableSet.singleton _)]
    refine (add_le_add (mul_le_mul_left hg p) hrest).trans ?_
    set c := qmin d lam ^ j with hc
    have hc1 : c ≤ 1 := pow_le_one₀ (zero_le) hq1
    have hp1 : p ≤ 1 := prob_le_one
    have hqp : qmin d lam ≤ p := qmin_le lam _
    have hsum : (1 - c) * p + (1 - p) + c * p = 1 := by
      rw [add_right_comm, ← add_mul, tsub_add_cancel_of_le hc1, one_mul, add_tsub_cancel_of_le hp1]
    refine ENNReal.le_sub_of_add_le_right
      (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hq1)) ?_
    refine le_trans (add_le_add_right ?_ _) hsum.le
    rw [pow_succ, ← hc]
    exact mul_le_mul_right hqp c

/-! ### The run stops -/

lemma ae_stops (run : RunStatement) (hd : 1 ≤ d) (hlam : 0 < lam) {n : ℕ} (a0 : State d)
    (h0 : Total n a0.1) :
    ∀ᵐ ins ∂instrMeasure d lam, ∃ k, pick (runState d pick (next hd) a0 ins k).1 = none := by
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hP : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  set K := n * (n + 2) + (n + 1) with hK
  set st := fun (ins : Site d → ℕ → Instr d) (k : ℕ) => (runState d pick (next hd) a0 ins k).1 with hst
  set μ := instrMeasure d lam with hμ
  have hR := fun (Φ : State d → ℝ≥0∞) (k : ℕ) => run d lam hd hlam (State d) pick (next hd) a0 Φ k
  have htot : ∀ ins k, Total n (st ins k).1 := by
    intro ins k
    induction k with
    | zero => exact h0
    | succ k ih =>
      simp only [hst, runState] at ih ⊢
      split
      · exact ih
      · exact next_total hd ih _
  -- the mean of `alive j` after `k` steps is the mean of `alive 0` after `k + j` steps
  have shift : ∀ j k, ∫⁻ ins, alive hd lam j (st ins k) ∂μ = ∫⁻ ins, alive hd lam 0 (st ins (k + j)) ∂μ := by
    intro j
    induction j with
    | zero => exact fun k => rfl
    | succ j ih =>
      intro k
      rw [show k + (j + 1) = (k + 1) + j by omega, ← ih (k + 1)]
      exact ((hR (alive hd lam j) k).2).symm
  set δ := 1 - qmin d lam ^ K with hδ
  have hδ1 : δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (pow_ne_zero _ (qmin_pos hd hlam).ne')
  have decay : ∀ m, ∫⁻ ins, alive hd lam 0 (st ins (m * K)) ∂μ ≤ δ ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact (lintegral_mono fun ins => alive_le_one hd hlam 0 _).trans (by simp)
    | succ m ih =>
      rw [Nat.add_one_mul, ← shift K (m * K), pow_succ']
      have step : ∀ ins, alive hd lam K (st ins (m * K)) ≤ δ * alive hd lam 0 (st ins (m * K)) := by
        intro ins
        rcases hp : pick (st ins (m * K)) with _ | x
        · rw [alive_stop hd _ hp]
          exact zero_le
        · have e : alive hd lam 0 (st ins (m * K)) = 1 := by simp [alive, hp]
          rw [e, mul_one]
          exact alive_bound hd hlam _ _ (stops hd K _ (htot _ _) (height_le hd (htot _ _)))
      refine (lintegral_mono step).trans ?_
      rw [lintegral_const_mul _ (hR (alive hd lam 0) (m * K)).1]
      exact mul_le_mul_right ih δ
  set B := {ins | ∀ k, pick (st ins k) ≠ none} with hB
  have hBle : ∀ m, μ B ≤ δ ^ m := by
    intro m
    refine le_trans ?_ (decay m)
    have hm : MeasurableSet {ins | alive hd lam 0 (st ins (m * K)) = 1} :=
      (hR (alive hd lam 0) (m * K)).1 (MeasurableSet.singleton 1)
    refine le_trans (measure_mono (t := {ins | alive hd lam 0 (st ins (m * K)) = 1}) fun ins hins => ?_) ?_
    · simp only [Set.mem_ofPred_eq, alive, ite_eq_right (hins (m * K))]
    · rw [← lintegral_indicator_one hm]
      refine lintegral_mono fun ins => ?_
      by_cases hx : ins ∈ {ins | alive hd lam 0 (st ins (m * K)) = 1}
      · have h1 : alive hd lam 0 (st ins (m * K)) = 1 := hx
        rw [Set.indicator_of_mem hx, h1]
        rfl
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
  have hB0 : μ B = 0 := le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hδ1) hBle) (zero_le)
  rw [ae_iff]
  refine measure_mono_null (fun ins hins => ?_) hB0
  simp only [Set.mem_ofPred_eq, not_exists] at hins
  exact hins

/-- A site holds a sleeper only if it was toppled. -/
lemma mem_of_sleeper (ω : Stacks d) (l : List (Site d)) (x : Site d) (h : (runList d ω l).1 x = none) :
    x ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [runList] at h
  | append_singleton l a ih =>
    rw [List.mem_append, List.mem_singleton]
    by_cases hxa : x = a
    · exact Or.inr hxa
    refine Or.inl (ih ?_)
    rw [runList_snoc] at h
    simp only [toppleAt] at h
    rcases e : ω.2 a ((runList d ω l).2 a) with _ | p
    · rwa [e, sleep_other hxa] at h
    · rw [e] at h
      by_cases hxn : x = nbr a p
      · rw [hxn, jump_nbr] at h
        exact absurd h (by cases (runList d ω l).1 (nbr a p) <;> simp [arrive])
      · rwa [jump_other hxa hxn] at h

end Stabilizes

open Stabilizes in
theorem stabilizes_holds : StabilizesPiece := by
  intro run link least d lam hd hlam n
  classical
  set a0 : State d := (fun x => some ((Pi.single 0 n : Site d → ℕ) x), none) with ha0
  have h0 : Total n a0.1 := by
    refine ⟨{0}, fun x hx => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hx
      simp [ha0, hx]
    · simp [ha0, count]
  filter_upwards [ae_stops run hd hlam a0 h0] with ins hins
  obtain ⟨k, hk⟩ := hins
  have htot : Total n (runState d pick (next hd) a0 ins k).1.1 := by
    clear hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      simp only [runState]
      split
      · exact ih
      · exact next_total hd ih _
  obtain ⟨l, -, -, hlegal, hrun, hstop⟩ := link d (State d) pick (next hd) a0 Prod.fst (Pi.single 0 n) rfl
    (fun a x h => pick_pos h) (fun a x i h => by simp only [next, h]) ins k
  have hstable := hstop (fun a h x => pick_eq_none h x) hk
  have hodo : ∀ x, odometer d (source d n ins) x = l.count x := fun x =>
    least d (source d n ins) l.toFinset l (hlegal _ fun y hy => List.mem_toFinset.2 hy) hstable x
  have hvis : visited d n ins = {x | x ∈ l} := by
    ext x
    simp only [visited, Set.mem_ofPred_eq, hodo, ne_eq, Nat.cast_eq_zero, List.count_eq_zero, not_not]
  have hfin : (visited d n ins).Finite := by
    rw [hvis]
    exact l.finite_toSet
  refine ⟨hfin, fun x => by rw [hodo]; exact ENat.natCast_ne_top _, ?_⟩
  set η := (runState d pick (next hd) a0 ins k).1.1 with hη
  have hfinal : (runList d (Pi.single 0 n, ins) l).1 = η := by rw [hrun]
  have hsleep : ∀ x ∈ htot.finite.toFinset, η x = none := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have ha := hstable x
    rw [hfinal] at ha
    rcases e : η x with _ | m
    · rfl
    · rw [e] at ha
      simp only [actives, Option.getD_some] at ha
      exact absurd (e.trans (by rw [ha])) hx
  have hcard : (Occ η).ncard = n := by
    rw [Set.ncard_eq_toFinset_card _ htot.finite]
    conv_rhs => rw [← htot.sum_occ]
    rw [Finset.sum_congr rfl fun x hx => by rw [hsleep x hx]]
    simp [count]
  calc n = (Occ η).ncard := hcard.symm
    _ ≤ (visited d n ins).ncard := by
      refine Set.ncard_le_ncard (fun x hx => ?_) hfin
      rw [hvis]
      refine mem_of_sleeper (Pi.single 0 n, ins) l x ?_
      rw [hfinal]
      exact hsleep x (htot.finite.mem_toFinset.2 hx)

end ArwExcursions

#print axioms ArwExcursions.stabilizes_holds
