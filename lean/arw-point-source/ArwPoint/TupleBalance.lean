/-
The balance equation for the stabilization of a finite set by activated random walk, with the two
facts behind it: finite odometers give a legal list which stabilizes, and the walk directions are
the jumps among the instructions.
-/
import ArwPoint.TupleFacts
import ArwPoint.Toppling

open ArwMonotonicity ArwDensity

namespace ArwPoint

variable {d : ℕ}

/-- If the odometer of a finite set is finite, some legal list stabilizes the set. -/
theorem exists_stable_list (V : Finset (Site d)) (ω : Stacks d) (hfin : ∀ x, odoV d V ω x ≠ ⊤) :
    ∃ l, Legal d V ω l ∧ ∀ x ∈ V, actives ((runList d ω l).1 x) = 0 := by
  classical
  set n := ∑ x ∈ V, (odoV d V ω x).toNat with hn
  have hlen : ∀ l, Legal d V ω l → l.length ≤ n := fun l hl => by
    rw [← List.sum_toFinset_count_eq_length]
    refine le_trans (Finset.sum_le_sum_of_subset fun x hx =>
      legal_mem hl x (List.mem_toFinset.1 hx)) (Finset.sum_le_sum fun x _ => ?_)
    have hle : (l.count x : ℕ∞) ≤ odoV d V ω x := le_iSup₂_of_le l hl le_rfl
    rw [← ENat.natCast_toNat (hfin x)] at hle
    exact_mod_cast hle
  set P : ℕ → Prop := fun k => ∃ l, Legal d V ω l ∧ l.length = k with hP
  have h0 : P 0 := ⟨[], legal_nil _ _, rfl⟩
  obtain ⟨l, hl, hk⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) h0
  refine ⟨l, hl, fun x hx => Nat.eq_zero_of_not_pos fun hact => ?_⟩
  have hl' : Legal d V ω (l ++ [x]) := (legal_snoc V ω l x).2 ⟨hl, hx, hact⟩
  have hle := hlen _ hl'
  refine Nat.findGreatest_is_greatest (P := P) (n := n) (k := l.length + 1) (by omega) ?_
    ⟨_, hl', by simp⟩
  simpa using hle

/-- The walk directions among the first `jumpsOut` arrows of `y` are the jumps among the first
`m` instructions of `y`. -/
theorem card_filter_thin [NeZero d] (ω : Stacks d) (y : Site d) (P : Fin d × Bool → Prop)
    [DecidablePred P] (m : ℕ) :
    ((Finset.range (jumpsOut d ω y m)).filter fun k => P (thin d ω.2 y k)).card
      = ((Finset.range m).filter fun j => ∃ p, ω.2 y j = some p ∧ P p).card := by
  induction m with
  | zero => simp [jumpsOut]
  | succ m ih =>
    rw [jumpsOut_succ, Finset.range_add_one (n := m), Finset.filter_insert]
    cases h : ω.2 y m with
    | none => simpa using ih
    | some p =>
      have e : thin d ω.2 y (jumpsOut d ω y m) = p := by
        have e1 : jumpsOut d ω y m = Nat.count (fun j => ω.2 y j ≠ none) m := by
          rw [Nat.count_eq_card_filter_range]
          rfl
        have e2 : Nat.nth (fun j => ω.2 y j ≠ none) (jumpsOut d ω y m) = m := by
          rw [e1]
          exact Nat.nth_count (p := fun j => ω.2 y j ≠ none) (by simp [h])
        rw [thin, e2, h]
        rfl
      have hex : (∃ q, some p = some q ∧ P q) ↔ P p := by simp
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true, hex,
        Finset.range_add_one, Finset.filter_insert, e]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), ih]
      · exact ih

/-- The number of jumps from `x`, read on a legal list which stabilizes. -/
theorem jumps_of_stable [NeZero d] (lam : ℝ) (V : Finset (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d) (l : List (Site d)) (hl : Legal d V (h, ins) l)
    (hs : ∀ x ∈ V, actives ((runList d (h, ins) l).1 x) = 0) (x : Site d) :
    (arwModel d lam).jumps V h ins x = (jumpsOut d (h, ins) x (l.count x) : ℕ∞) := by
  change (if odoV d V (h, ins) x = ⊤ then ⊤
    else (jumpsOut d (h, ins) x (odoV d V (h, ins) x).toNat : ℕ∞)) = _
  rw [odoV_eq_count V (h, ins) l hl hs x, ite_eq_right (ENat.natCast_ne_top _),
    ENat.toNat_natCast]

theorem TupleBalance_holds : TupleBalance := by
  intro d _ lam V h ins hfin u x hx
  obtain ⟨l, hl, hs⟩ := exists_stable_list V (h, ins) hfin
  have hu : ∀ y, u y = jumpsOut d (h, ins) y (l.count y) := fun y => by
    change ((arwModel d lam).jumps V h ins y).toNat = _
    rw [jumps_of_stable lam V h ins l hl hs, ENat.toNat_natCast]
  have hocc : (count ((runList d (h, ins) l).1 x) : ℝ)
      = if (arwModel d lam).occ V h ins x then 1 else 0 := by
    change _ = if finalOcc d V (h, ins) x then (1 : ℝ) else 0
    rw [finalOcc_eq_of_stable V (h, ins) l hl hs x hx]
    have h0 := hs x hx
    cases e : (runList d (h, ins) l).1 x with
    | none => simp [count]
    | some k =>
      rw [e] at h0
      simp only [actives, Option.getD_some] at h0
      simp [count, h0]
  set flip : Fin d × Bool ≃ Fin d × Bool :=
    (Equiv.refl (Fin d)).prodCongr ⟨not, not, Bool.not_not, Bool.not_not⟩ with hflip
  have hreindex : ∀ f : Site d → ℝ, ∑ e, f (nbr x (flip e)) = ∑ e, f (nbr x e) := fun f =>
    Equiv.sum_comp flip fun e => f (nbr x e)
  have hinj : ∀ z : Site d, Function.Injective (nbr z) := by
    intro z p q hpq
    obtain ⟨i, b⟩ := p
    obtain ⟨j, c⟩ := q
    have hi := congrFun hpq i
    simp only [nbr, Function.update_self] at hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi
      cases b <;> cases c <;> first | rfl | simp at hi
    · rw [Function.update_of_ne hij] at hi
      cases b <;> simp at hi
  have hdir : ∀ e : Fin d × Bool,
      ((Finset.range (u (nbr x (flip e)))).filter fun k =>
          (arwModel d lam).arrow ins (nbr x (flip e)) k = e).card
        = jumpsTo d (h, ins) (nbr x (flip e)) x (l.count (nbr x (flip e))) := by
    intro e
    have hback : nbr (nbr x (flip e)) e = x := by
      have := nbr_back x (flip e)
      simpa [hflip] using this
    have h1 := card_filter_thin (h, ins) (nbr x (flip e)) (fun p => p = e)
      (l.count (nbr x (flip e)))
    rw [hu]
    refine h1.trans (congrArg Finset.card (Finset.filter_congr fun j _ => ?_))
    refine exists_congr fun p => and_congr_right fun _ => ?_
    exact ⟨fun hp => hp ▸ hback, fun hp => hinj _ (hp.trans hback.symm)⟩
  have h1 := count_add_jumpsOut V (h, ins) l hl x
  have h2 : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (h, ins) y x (l.count y)
      = ∑ e : Fin d × Bool, jumpsTo d (h, ins) (nbr x (flip e)) x (l.count (nbr x (flip e))) := by
    rw [Finset.sum_image fun a _ b _ hab => hinj x hab]
    exact (Equiv.sum_comp flip fun e =>
      jumpsTo d (h, ins) (nbr x e) x (l.count (nbr x e))).symm
  have hdiv : divE ((arwModel d lam).arrow ins) u x
      = (∑ e : Fin d × Bool,
            (jumpsTo d (h, ins) (nbr x (flip e)) x (l.count (nbr x (flip e))) : ℝ))
          - (∑ e : Fin d × Bool, (u (nbr x e) : ℝ)) / (2 * d) := by
    rw [← hreindex fun y => (u y : ℝ), Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hdir e]
    rfl
  have h3 : (count ((runList d (h, ins) l).1 x) : ℝ) + (u x : ℝ)
      = (h x : ℝ) + ∑ e : Fin d × Bool,
          (jumpsTo d (h, ins) (nbr x (flip e)) x (l.count (nbr x (flip e))) : ℝ) := by
    rw [h2] at h1
    rw [hu x]
    exact_mod_cast h1
  rw [hdiv, ← hocc]
  unfold lap
  linarith

end ArwPoint
