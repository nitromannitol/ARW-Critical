import StoredChipsThreshold.JumpCountFacts

/-!
Facts about the jump count that `TwoStagesLegal`, `TwoStagesJumps` and `WalkCompletion` use: the
number of required jumps cut into two parts, the same for values at possibly infinite arguments and
for the particles sent, the equation of the jump counts when they are finite, and the counts of the
two stages.
-/

open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold

namespace TwoStage

variable {d B : ℕ}

/-! ### The number of required jumps -/

theorem needed_add (s : ℕ → Fin (B + 1)) (a n : ℕ) :
    needed s (a + n) = needed s a + needed (fun k => s (a + k)) n := by
  unfold needed
  rw [Finset.sum_range_add]
  rfl

theorem needed_store (n : ℕ) : needed (store B) n = n - B := by
  induction n with
  | zero => simp [needed]
  | succ n ih =>
    have h : needed (store B) (n + 1)
        = needed (store B) n + ((store B n : ℕ) + 1 - (store B (n + 1) : ℕ)) :=
      Finset.sum_range_succ _ _
    rw [h, ih]
    simp only [store]
    omega

theorem needed_add_height {s : ℕ → Fin (B + 1)} (h0 : s 0 = 0)
    (h1 : ∀ n, (s (n + 1) : ℕ) ≤ (s n : ℕ) + 1) (n : ℕ) : needed s n + (s n : ℕ) = n := by
  induction n with
  | zero => simp [needed, h0]
  | succ n ih =>
    have h : needed s (n + 1) = needed s n + ((s n : ℕ) + 1 - (s (n + 1) : ℕ)) :=
      Finset.sum_range_succ _ _
    have := h1 n
    omega

/-! ### Values at possibly infinite arguments, cut at a finite number of jumps -/

theorem upto_shift {f g : ℕ → ℕ} (hf : Monotone f) {a : ℕ} (h : ∀ n, f (a + n) = f a + g n)
    (m : ℕ∞) : upto f ((a : ℕ∞) + m) = f a + upto g m := by
  have ha : (f a : ℕ∞) ≤ upto f ((a : ℕ∞) + m) := le_upto le_self_add
  refine le_antisymm (upto_le fun n hn => ?_) ?_
  · rcases le_total n a with hna | han
    · exact le_trans (by exact_mod_cast hf hna) le_self_add
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le han
      rw [Nat.cast_add, ENat.add_le_add_iff_left (ENat.natCast_ne_top a)] at hn
      rw [h, Nat.cast_add]
      exact add_le_add le_rfl (le_upto hn)
  · rw [← add_tsub_cancel_of_le ha]
    refine add_le_add le_rfl (upto_le fun n hn => ?_)
    refine (ENat.addLECancellable_of_ne_top (ENat.natCast_ne_top (f a))).le_tsub_of_add_le_left ?_
    rw [← Nat.cast_add, ← h]
    refine le_upto ?_
    rw [Nat.cast_add]
    exact add_le_add le_rfl hn

theorem sentTo_add (e : DirSt d) (u : Site d → ℕ) (y x : Site d) (n : ℕ) :
    sentTo e y x (u y + n) = sentTo e y x (u y) + sentTo (after e u) y x n := by
  simp only [sentTo, Finset.card_filter, Finset.sum_range_add]
  rfl

theorem deliver_add (V : Finset (Site d)) (e : DirSt d) (u w : Site d → ℕ) (x : Site d) :
    deliver V e (fun y => u y + w y) x = deliver V e u x + deliver V (after e u) w x := by
  unfold deliver
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => sentTo_add e u y x (w y)

theorem sum_upto_add (V : Finset (Site d)) (e : DirSt d) (u : Site d → ℕ) (m : Site d → ℕ∞)
    (x : Site d) :
    ∑ y ∈ V, upto (sentTo e y x) ((u y : ℕ∞) + m y)
      = (deliver V e u x : ℕ∞) + ∑ y ∈ V, upto (sentTo (after e u) y x) (m y) := by
  unfold deliver
  rw [Nat.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ =>
    upto_shift (sentTo_mono e y x) (sentTo_add e u y x) (m y)

/-! ### The equation of the jump counts -/

theorem required_of_mem {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {u : Site d → ℕ∞} {x : Site d} (hx : x ∈ V) :
    required V t e b u x = upto (needed (b x)) ((t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (u y)) :=
  ite_eq_left hx

theorem required_of_notMem {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {u : Site d → ℕ∞} {x : Site d} (hx : x ∉ V) :
    required V t e b u x = 0 :=
  ite_eq_right hx

theorem fixed_nat {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {u : Site d → ℕ}
    (h : jumps V t e b = fun x => (u x : ℕ∞)) {x : Site d} (hx : x ∈ V) :
    u x = needed (b x) (t x + deliver V e u x) := by
  have h1 := congrFun (required_jumps V t e b) x
  rw [h, required_of_mem hx] at h1
  have hs : ∑ y ∈ V, upto (sentTo e y x) (u y : ℕ∞) = (deliver V e u x : ℕ∞) := by
    unfold deliver
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ => upto_natCast (sentTo_mono e y x) (u y)
  rw [hs, ← Nat.cast_add, upto_natCast (needed_mono _)] at h1
  exact (Nat.cast_injective (R := ℕ∞) h1).symm

/-! ### The two stages -/

theorem first_jumps {V : Finset (Site d)} {h : Site d → ℕ} {e : DirSt d} (hF : Full B V h e) :
    jumps V (fun y => h y / 2) e (fun _ => store B) = fun x => (firstJ B V h e x : ℕ∞) := by
  funext x
  by_cases hx : x ∈ V
  · exact (ENat.natCast_toNat (hF x hx).1).symm
  · have h0 := jumps_of_notMem V (fun y => h y / 2) e (fun _ => store B) hx
    change _ = ((jumps V (fun y => h y / 2) e (fun _ => store B) x).toNat : ℕ∞)
    rw [h0]
    rfl

theorem first_count {V : Finset (Site d)} {h : Site d → ℕ} {e : DirSt d} (hF : Full B V h e)
    {x : Site d} (hx : x ∈ V) :
    firstJ B V h e x + B = h x / 2 + deliver V e (firstJ B V h e) x := by
  have h1 : firstJ B V h e x
      = needed (store B) (h x / 2 + deliver V e (firstJ B V h e) x) :=
    fixed_nat (first_jumps hF) hx
  have h2 : B ≤ h x / 2 + deliver V e (firstJ B V h e) x := by
    have h3 := (hF x hx).2
    rw [arrived, ite_eq_left hx] at h3
    exact h3
  rw [needed_store] at h1
  omega

theorem second_jumps {V : Finset (Site d)} {h : Site d → ℕ} {e : DirSt d}
    (hS : ∀ x, secondVisits B V h e x ≠ ⊤) :
    jumps V (fun y => (h y + 1) / 2) (after e (firstJ B V h e)) (fun _ => store 0)
      = fun y => ((secondVisits B V h e y).toNat : ℕ∞) := by
  funext y
  exact (ENat.natCast_toNat (hS y)).symm

theorem bothA_eq {V : Finset (Site d)} {h : Site d → ℕ} {e : DirSt d} (hF : Full B V h e)
    (hS : ∀ x, secondVisits B V h e x ≠ ⊤) {y : Site d} (hy : y ∈ V) :
    bothA B V h e y = bothJ B V h e y + B := by
  have h1 : (secondVisits B V h e y).toNat
      = needed (store 0) ((h y + 1) / 2 + deliver V (after e (firstJ B V h e))
          (fun z => (secondVisits B V h e z).toNat) y) :=
    fixed_nat (second_jumps hS) hy
  rw [needed_store] at h1
  have h2 := first_count hF hy
  have h3 : bothA B V h e y = h y + deliver V e (bothJ B V h e) y := ite_eq_left hy
  have h4 : bothJ B V h e = fun z => firstJ B V h e z + (secondVisits B V h e z).toNat := rfl
  rw [h3, h4, deliver_add]
  change h y + (deliver V e (firstJ B V h e) y
      + deliver V (after e (firstJ B V h e)) (fun z => (secondVisits B V h e z).toNat) y)
    = firstJ B V h e y + (secondVisits B V h e y).toNat + B
  omega

/-! ### Walks -/

/-- Walks visit a site as often as particles come there. -/
theorem upto_store_zero (m : ℕ∞) : upto (needed (store 0)) m = m := by
  refine le_antisymm (upto_le fun n hn => ?_) (ENat.forall_natCast_le_iff_le.1 fun n hn => ?_)
  · rwa [needed_store, Nat.sub_zero]
  · have h := le_upto (f := needed (store 0)) hn
    rwa [needed_store, Nat.sub_zero] at h

end TwoStage

end HeightStacks.Threshold
