/-
The run of `ChainRun` ends, ends in the terminal pattern of the least solution, and never reads the
bit of a site which has no active particle.
-/
import ArwStacks.ChainRun

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Chain

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-! ### The end of the run -/

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma next_stable (c : Conf V × Fwd A) (hs : Stable c.1) : next net c = c :=
  dite_eq_right fun ⟨i, hi⟩ => by rw [hs i] at hi; exact lt_irrefl 0 hi

lemma inv_run (ω : Env A) (Z : V → ℤ) (hZ : net.Super ω 1 Z) (n : ℕ) (c : Conf V × Fwd A)
    (y : V → ℤ) (h : Inv net ω Z c y) : ∃ y', Inv net ω Z ((next net)^[n] c) y' := by
  induction n generalizing c y with
  | zero => exact ⟨y, h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hs : Stable c.1
    · rw [next_stable net c hs]; exact ih c y h
    · obtain ⟨y', h', -⟩ := inv_next net ω Z hZ c y h hs
      exact ih _ y' h'

lemma reaches_stable (ω : Env A) (Z : V → ℤ) (hZ : net.Super ω 1 Z) (n : ℕ)
    (c : Conf V × Fwd A) (y : V → ℤ) (h : Inv net ω Z c y) (hn : potential ω Z c.1 y < n) :
    ∃ m, Stable ((next net)^[m] c).1 := by
  induction n generalizing c y with
  | zero =>
    have h1 : 0 ≤ ∑ i, (dep ω.2 Z i - y i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.2 (h.2.1 i)
    have h2 : (0 : ℤ) ≤ ∑ i, (if c.1 i = none then 0 else 1) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> omega
    unfold potential at hn
    omega
  | succ n ih =>
    by_cases hs : Stable c.1
    · exact ⟨0, hs⟩
    · obtain ⟨y', h', hlt⟩ := inv_next net ω Z hZ c y h hs
      obtain ⟨m, hm⟩ := ih _ y' h' (by omega)
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Each instruction uses a jump or puts a particle to sleep, so the run ends. -/
lemma eventually_stable (ω : Env A) (Z : V → ℤ) (hZ : net.Super ω 1 Z) (h0 : 0 ≤ dep ω.2 Z) :
    ∀ᶠ n in atTop, Stable ((next net)^[n] (fun _ => some 1, fwd ω)).1 := by
  set c : Conf V × Fwd A := (fun _ => some 1, fwd ω)
  obtain ⟨m, hm⟩ := reaches_stable net ω Z hZ ((potential ω Z c.1 0).toNat + 1) c 0
    (inv_start net ω Z h0) (by omega)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply,
    Function.iterate_fixed (next_stable net _ hm)]
  exact hm

/-- A stable state which is reached has the terminal pattern of the least solution. -/
lemma pattern_of_stable (ω : Env A) (Z : V → ℤ) (hZ : IsLeast {z | net.Super ω 1 z} Z)
    (c : Conf V × Fwd A) (y : V → ℤ) (h : Inv net ω Z c y) (hs : Stable c.1) :
    pattern c.1 = net.eta ω 1 := by
  obtain ⟨-, hyZ, -, -, hconf⟩ := h
  set z : V → ℤ := fun i => 1 + net.arr ω.1 y i with hz
  have hfin : ∀ i, dep ω.2 z i = y i ∧ pattern c.1 i = ω.2 i (z i) := by
    intro i
    have hd : dep ω.2 z i = z i - if ω.2 i (z i) then 1 else 0 := rfl
    have hzi : z i = 1 + net.arr ω.1 y i := rfl
    cases hc : c.1 i with
    | none =>
      obtain ⟨h1, h2⟩ := (hconf i).1 hc
      rw [← hzi] at h1 h2
      rw [h2, ite_eq_left rfl] at hd
      exact ⟨by omega, by simp [pattern, hc, h2]⟩
    | some k =>
      have hk : k = 0 := by
        have := hs i
        simpa [hc, actives] using this
      obtain ⟨h1, h2⟩ := (hconf i).2 k hc
      have h3 := h2 hk
      rw [← hzi] at h1 h3
      rw [h3, ite_eq_right Bool.false_ne_true] at hd
      exact ⟨by omega, by simp [pattern, hc, h3]⟩
  have hsuper : net.Super ω 1 z := by
    intro j
    rw [show dep ω.2 z = y from funext fun i => (hfin i).1]
    exact le_rfl
  have hzZ : z = Z := by
    refine le_antisymm (fun j => ?_) (hZ.2 hsuper)
    have h1 : net.arr ω.1 y j ≤ net.arr ω.1 (dep ω.2 Z) j := Least.arr_mono net ω.1 hyZ j
    have h2 : 1 + net.arr ω.1 (dep ω.2 Z) j ≤ Z j := hZ.1 j
    have hzj : z j = 1 + net.arr ω.1 y j := rfl
    show z j ≤ Z j
    omega
  have hsol : net.zsol ω 1 = Z := by
    have hex : ∃ w, IsLeast {z | net.Super ω 1 z} w := ⟨Z, hZ⟩
    unfold Net.zsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hZ
  funext i
  rw [(hfin i).2, Net.eta, hsol, hzZ]

lemma run_fwd (ω : Env A) (hF : ω ∈ net.Fev) (hex : ∃ Z, IsLeast {z | net.Super ω 1 z} Z) :
    ∀ᶠ n in atTop, Stable ((next net)^[n] (fun _ => some 1, fwd ω)).1 ∧
      pattern ((next net)^[n] (fun _ => some 1, fwd ω)).1 = net.eta ω 1 := by
  obtain ⟨Z, hZ⟩ := hex
  have h0 := (least_nonneg net ω hF Z hZ).1
  filter_upwards [eventually_stable net ω Z hZ.1 h0] with n hn
  obtain ⟨y, hy⟩ := inv_run net ω Z hZ.1 n _ _ (inv_start net ω Z h0)
  exact ⟨hn, pattern_of_stable net ω Z hZ _ y hy hn⟩

/-! ### The bit of an inactive site -/

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma run_agree (i : V) (n : ℕ) (η : Conf V) (ω ω' : Fwd A) (hi : actives (η i) = 0)
    (h1 : ω.1 = ω'.1) (h2 : ∀ j k, (j = i → k ≠ 0) → ω.2 j k = ω'.2 j k) :
    ((next net)^[n] (η, ω)).1 = ((next net)^[n] (η, ω')).1 := by
  induction n generalizing η ω ω' with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases h : ∃ j, 0 < actives (η j)
    swap
    · have e : ∀ w : Fwd A, next net (η, w) = (η, w) := fun w => dite_eq_right h
      rw [e, e]
      exact ih η ω ω' hi h1 h2
    have e : ∀ w : Fwd A, next net (η, w) = act net h.choose (η, w) := fun w => dite_eq_left h
    rw [e, e]
    have hl := h.choose_spec
    generalize h.choose = l at hl ⊢
    have hli : i ≠ l := by
      rintro rfl
      omega
    have hb : ω.2 l 0 = ω'.2 l 0 := h2 l 0 fun hh => absurd hh.symm hli
    unfold act
    simp only [← h1, ← hb]
    split_ifs
    · refine ih _ ω ω' ?_ h1 h2
      simpa [attempt, Function.update_of_ne hli] using hi
    cases ho : net.head l (ω.1 l 0) with
    | none =>
      refine ih _ _ _ ?_ (by simp [adv, h1]) (by simpa [adv, ho] using h2)
      simpa [moveTo, leave, Function.update_of_ne hli] using hi
    | some m =>
      rcases eq_or_ne m i with rfl | hmi
      · have : adv net l (ω.1 l 0) ω = adv net l (ω.1 l 0) ω' := by
          refine Prod.ext (by simp [adv, h1]) ?_
          simp only [adv, ho, Option.elim_some]
          funext j k
          rcases eq_or_ne j m with rfl | hj
          · simpa [shiftAt] using h2 j (k + 1) (fun _ => Nat.succ_ne_zero k)
          · simpa [shiftAt, Function.update_of_ne hj] using h2 j k (fun hh => absurd hh hj)
        rw [this]
      · refine ih _ _ _ ?_ (by simp [adv, h1]) (fun j k hjk => ?_)
        · simpa [moveTo_apply, hmi, leave, Function.update_of_ne hli] using hi
        · simp only [adv, ho, Option.elim_some]
          rcases eq_or_ne j m with rfl | hj
          · simpa [shiftAt] using h2 j (k + 1) (fun _ => Nat.succ_ne_zero k)
          · simpa [shiftAt, Function.update_of_ne hj] using h2 j k hjk

/-- The bit of a site with no active particle is never used. -/
lemma run_setBit (n : ℕ) (η : Conf V) (ω : Fwd A) (i : V) (hi : actives (η i) = 0) (b : Bool) :
    ((next net)^[n] (η, (ω.1, consAt (β := fun _ => Bool) i b
        (shiftAt (β := fun _ => Bool) i ω.2)))).1 = ((next net)^[n] (η, ω)).1 := by
  refine run_agree net i n η _ ω hi rfl fun j k hjk => ?_
  rcases eq_or_ne j i with rfl | hj
  · cases k with
    | zero => exact absurd rfl (hjk rfl)
    | succ k => simp [consAt, shiftAt]
  · simp [consAt, shiftAt, Function.update_of_ne hj]

end Chain

end ArwStacks
