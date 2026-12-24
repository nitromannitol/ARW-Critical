/-
The topplings which belong to the processing of one vertex: the jumps of its children, and one sleep
when the particle which stays is alone.
-/
import LongRange.Seed.ActualMoves

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.StageB.BoxLegal (departures_ofSteps)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-- **The topplings for one vertex.** At `x` there are `q ≥ 1` particles not yet processed and the
stored bit `β`; `D` jumps have been made. -/
lemma topple_vertex (a : Site d → Bool) (ins : Site d → ℕ → Step d)
    (hf : ∀ x, {j | ins x j ≠ none}.Infinite) (l : List (Site d)) (x : Site d) (q D c : ℕ)
    (β new : Bool) (hq : 1 ≤ q)
    (leg : TLegal (fun _ => 1) (ofSteps ins) (seedInit a) l)
    (hst : (mrun (ofSteps ins) (seedInit a) l).1 x = some (q + β.toNat))
    (hD : departures (ofSteps ins) x (l.count x) = D)
    (hptr : β = false → l.count x = gapStart (ins x) D)
    (hnew : new = gapBit (ins x) (D + β.toNat))
    (hc : c + new.toNat = 1 + β.toNat) :
    ∃ t : List (Site d), ∃ g : Site d → ℕ,
      TLegal (fun _ => 1) (ofSteps ins) (seedInit a) (l ++ t) ∧ (∀ z ∈ t, z = x) ∧
      (∀ y, g y = hits ins x y (l.count x) t.length) ∧
      (∀ w : List (Fin 2), ∀ y, g y = ((List.range c).map fun i =>
          (w ++ [Fin.ofNat 2 i], x + gapDir (ins x) (D + i))).countP
            fun p => decide (p.2 = y)) ∧
      (∀ y, y ≠ x → (mrun (ofSteps ins) (seedInit a) (l ++ t)).1 y
          = arrive^[g y] ((mrun (ofSteps ins) (seedInit a) l).1 y)) ∧
      (mrun (ofSteps ins) (seedInit a) (l ++ t)).1 x
          = (if q - 1 + g x = 0 then (if new then none else some 0)
              else some (q - 1 + g x + new.toNat)) ∧
      departures (ofSteps ins) x ((l ++ t).count x) = D + c ∧
      (new = false → (l ++ t).count x = gapStart (ins x) (D + c)) := by
  set p : ℕ → Prop := fun i => ins x i ≠ none with hp
  set s := ofSteps ins with hs
  set η := seedInit a with hη
  obtain ⟨-, hsnoc, hleg, hbal, -⟩ := RunPiece_holds (Site d) s η
  have hbit1 : new.toNat ≤ 1 := Bool.toNat_le new
  have hβ1 : β.toNat ≤ 1 := Bool.toNat_le β
  have dep : ∀ n, departures s x n = Nat.count p n := fun n => departures_ofSteps ins x n
  set t0 := l.count x with ht0
  set T := if c = 0 then t0 else Nat.nth p (D + c - 1) + 1 with hTdef
  have hT : t0 ≤ T ∧ Nat.count p T = D + c := by
    have h0 : Nat.count p t0 = D := by rw [← dep]; exact hD
    by_cases hc0 : c = 0
    · simp [hTdef, hc0, h0]
    · rw [hTdef, ite_eq_right hc0]
      refine ⟨?_, ?_⟩
      · have := (Nat.count_le_iff_le_nth (p := p) (hf x) (a := t0) (b := D + c - 1)).1
          (by omega)
        omega
      · rw [Nat.count_nth_succ_of_infinite (hf x)]; omega
  set r := T - t0 with hr
  have htr : t0 + r = T := by omega
  have hcnt : ∀ j, (l ++ List.replicate j x).count x = t0 + j := fun j => by
    rw [List.count_append, List.count_replicate_self]
  have hsucc : ∀ j, l ++ List.replicate (j + 1) x = (l ++ List.replicate j x) ++ [x] :=
    fun j => by rw [List.replicate_succ', List.append_assoc]
  have hmv : ∀ j, (mrun s η (l ++ List.replicate (j + 1) x)).1
      = move x (s x (t0 + j)) (mrun s η (l ++ List.replicate j x)).1 := fun j => by
    rw [hsucc, hsnoc, hcnt]
  have harr : ∀ j y, arrivals s (l ++ List.replicate j x) y
      = arrivals s l y + hits ins x y t0 j := fun j y => arrivals_replicate ins l x y j
  have balx : ∀ j, TLegal (fun _ => 1) s η (l ++ List.replicate j x) →
      ArwMonotonicity.count ((mrun s η (l ++ List.replicate j x)).1 x) + Nat.count p (t0 + j)
        = q + β.toNat + D + hits ins x x t0 j := by
    intro j hj
    have h1 := hbal (fun _ => 1) _ (fun _ => le_rfl) hj x
    have h2 := hbal (fun _ => 1) l (fun _ => le_rfl) leg x
    rw [hcnt, dep, harr] at h1
    rw [← ht0, hD, hst] at h2
    have h3 : ArwMonotonicity.count (some (q + β.toNat)) = q + β.toNat := rfl
    rw [h3] at h2
    omega
  have key : ∀ j ≤ r, TLegal (fun _ => 1) s η (l ++ List.replicate j x) ∧
      (mrun s η (l ++ List.replicate j x)).1 x ≠ none := by
    intro j
    induction j with
    | zero => intro _; simpa [hst] using leg
    | succ j ih =>
      intro hj
      obtain ⟨hl, hne⟩ := ih (by omega)
      have hc0 : c ≠ 0 := by
        intro h
        simp [hr, hTdef, h] at hj
      have hle : Nat.count p (t0 + j) ≤ D + c - 1 := by
        refine (Nat.count_le_iff_le_nth (p := p) (hf x)).2 ?_
        have : T = Nat.nth p (D + c - 1) + 1 := by rw [hTdef, ite_eq_right hc0]
        omega
      have hge : D ≤ Nat.count p (t0 + j) := by
        rw [← hD, dep]; exact Nat.count_monotone p (Nat.le_add_right _ _)
      have hb := balx j hl
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
      have hvc : ArwMonotonicity.count ((mrun s η (l ++ List.replicate j x)).1 x) = v := by
        rw [hv]; rfl
      rw [hvc] at hb
      have hv1 : 1 ≤ v := by omega
      refine ⟨?_, ?_⟩
      · rw [hsucc]
        refine (hleg (fun _ => 1) _ x).2 ⟨hl, ?_⟩
        rw [hv]
        exact_mod_cast hv1
      · rw [hmv]
        cases hi : ins x (t0 + j) with
        | none =>
          rw [hs, move_sleep ins _ x x _ hi, ite_eq_left rfl, ← hs, hv]
          intro h
          have v1 : v = 1 := by
            match v, hv1, h with
            | 1, _, _ => rfl
            | k + 2, _, h => simp [sleepTry] at h
          have hnf : new = false := by
            cases hn : new with
            | false => rfl
            | true => rw [hn] at hc hbit1; simp at hc; omega
          have hk : Nat.count p (t0 + j) = D + β.toNat := by
            rw [hnf] at hc; simp at hc; omega
          exact jump_of_bit (hf x) hk (hnew.symm.trans hnf) hi
        | some u =>
          rw [hs, move_jump ins _ x x u _ hi, ← hs]
          split
          · exact arrive_ne_sleeper _
          · simp [leave]
  have other : ∀ j y, y ≠ x → (mrun s η (l ++ List.replicate j x)).1 y
      = arrive^[hits ins x y t0 j] ((mrun s η l).1 y) := by
    intro j y hy
    induction j with
    | zero => simp [hits]
    | succ j ih =>
      rw [hmv, hits_succ]
      cases hi : ins x (t0 + j) with
      | none =>
        have : ofSteps ins x (t0 + j) ≠ some (some y) := by simp [ofSteps_eq_some, hi]
        rw [hs, move_sleep ins _ x y _ hi, ite_eq_right hy, ← hs, ih, ite_eq_right this,
          Nat.add_zero]
      | some u =>
        have hl : ∀ ζ : Conf (Site d), leave ζ x y = ζ y := fun ζ => by
          simp [leave, Function.update_of_ne hy]
        rw [hs, move_jump ins _ x y u _ hi, ← hs, hl, ih]
        by_cases h : y = x + u
        · have : ofSteps ins x (t0 + j) = some (some y) :=
            (ofSteps_eq_some ..).2 ⟨u, hi, h.symm⟩
          rw [ite_eq_left h, ite_eq_left this, Function.iterate_succ_apply']
        · have : ofSteps ins x (t0 + j) ≠ some (some y) := by
            rw [Ne, ofSteps_eq_some]
            rintro ⟨u', hu', he⟩
            rw [hi] at hu'
            exact h (by rw [Option.some.inj hu', he])
          rw [ite_eq_right h, ite_eq_right this, Nat.add_zero]
  set g : Site d → ℕ := fun y => hits ins x y t0 r with hg
  have gc : ∀ w : List (Fin 2), ∀ y, g y = ((List.range c).map fun i =>
      (w ++ [Fin.ofNat 2 i], x + gapDir (ins x) (D + i))).countP
        fun p => decide (p.2 = y) := fun w y =>
    hits_eq_countP ins x y (hf x) w t0 c D r hD (by rw [htr, ← hs, dep]; exact hT.2)
  have hl1 := (key r le_rfl).1
  have hx1 : (mrun s η (l ++ List.replicate r x)).1 x = some (q - 1 + new.toNat + g x) := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (key r le_rfl).2
    have hb := balx r hl1
    have hvc : ArwMonotonicity.count ((mrun s η (l ++ List.replicate r x)).1 x) = v := by
      rw [hv]; rfl
    rw [hvc, htr, hT.2] at hb
    rw [hv]
    exact congrArg some (by simp only [hg]; omega)
  by_cases hsl : new = true ∧ q - 1 + g x = 0
  · obtain ⟨hn, h0⟩ := hsl
    have h1 : (mrun s η (l ++ List.replicate r x)).1 x = some 1 := by
      rw [hx1, hn]
      exact congrArg some (by simp; omega)
    have hk : D + c = D + β.toNat := by rw [hn] at hc; simp at hc; omega
    have hTg : T = gapStart (ins x) (D + β.toNat) := by
      by_cases hc0 : c = 0
      · have hβ : β = false := by
          cases hb : β with
          | false => rfl
          | true => rw [hb, hn] at hc; simp [hc0] at hc
        rw [hTdef, ite_eq_left hc0, hptr hβ, hβ]
        rfl
      · rw [← hk, gapStart, ite_eq_right (by omega), hTdef, ite_eq_right hc0]
    have hsleep : ins x T = none := by
      have h := hnew.symm.trans hn
      rw [gapBit_eq, ← hTg] at h
      exact Option.isNone_iff_eq_none.1 h
    have hsT : s x T = none := by simp [hs, ofSteps, hsleep]
    have hz : ∀ y, hits ins x y t0 (r + 1) = g y := fun y => by
      rw [hits_succ, htr, ← hs, hsT]
      simp [hg]
    refine ⟨List.replicate (r + 1) x, g, ?_, fun z hz => List.eq_of_mem_replicate hz,
      fun y => by rw [List.length_replicate, hz], gc, fun y hy => by rw [other _ y hy, hz],
      ?_, ?_, fun h => by rw [hn] at h; exact Bool.noConfusion h⟩
    · rw [hsucc]
      refine (hleg (fun _ => 1) _ x).2 ⟨hl1, ?_⟩
      rw [h1]
      exact_mod_cast le_rfl (a := 1)
    · rw [hmv, htr, hs, move_sleep ins _ x x _ hsleep, ite_eq_left rfl, ← hs, h1,
        ite_eq_left h0, ite_eq_left hn]
      rfl
    · rw [hcnt, dep, ← Nat.add_assoc, htr, Nat.count_succ, ite_eq_right (by simp [hp, hsleep]),
        hT.2, Nat.add_zero]
  · refine ⟨List.replicate r x, g, hl1, fun z hz => List.eq_of_mem_replicate hz,
      fun y => by rw [List.length_replicate], gc, fun y hy => other r y hy, ?_, ?_, ?_⟩
    · rw [hx1]
      by_cases h0 : q - 1 + g x = 0
      · have hn : new = false := by
          cases h : new with
          | false => rfl
          | true => exact absurd ⟨h, h0⟩ hsl
        rw [ite_eq_left h0, hn]
        exact congrArg some (by simp; omega)
      · rw [ite_eq_right h0]
        exact congrArg some (by omega)
    · rw [hcnt, dep, htr, hT.2]
    · intro hn
      have hc0 : c ≠ 0 := by rw [hn] at hc; simp at hc; omega
      rw [hcnt, htr, hTdef, ite_eq_right hc0, gapStart, ite_eq_right (by omega)]

end ArwLongrange.StageB.Actual
