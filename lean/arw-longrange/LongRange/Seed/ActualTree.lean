/-
The exploration of the tree with the marks which are read equals the exploration which reads the
places (line 93 of the text).
-/
import LongRange.Seed.ActualOnce

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.Forest

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-- **No place and no address is read twice.** -/
theorem once (v : ℕ → Mark d) (n n' : ℕ) (q q' : Place d × Addr) (hne : n ≠ n')
    (h : plan n (fun j => v j.val) = some q) (h' : plan n' (fun j => v j.val) = some q') :
    q.1 ≠ q'.1 ∧ q.2 ≠ q'.2 := by
  wlog hle : n / 4 ≤ n' / 4 generalizing n n' q q'
  · have := this n' n q' q hne.symm h' h (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  rw [plan_eq] at h h'
  obtain ⟨w, x, rest, hq, H⟩ := slot_spec h
  obtain ⟨w', x', rest', hq', H'⟩ := slot_spec h'
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨hw, hn, hu⟩ := (good_step (fun _ => (v (4 * (n / 4))).1)
      (fun _ _ => (v (4 * (n / 4) + 1)).2.1) (fun _ _ i => (v (4 * (n / 4) + 2 + i)).2.2) _
      (recon_good v (n / 4))).2.2 w x rest hq
    have L := recon_later v (n / 4 + 1) (n' / 4) hlt
    have hww : w ≠ w' := fun e => by
      have h1 := L.done w hw
      rw [e] at h1
      exact (List.nodup_append.1 (recon_good v (n' / 4)).nodup).2.2 w' h1 w'
        (by rw [hq']; simp) rfl
    have hN := hn.symm.le.trans (L.nxt x)
    have hU := hu.symm.le.trans (L.used x)
    have hN' := nxt_le (fun _ => (v (4 * (n' / 4))).1) (recon v (n' / 4)) w' x
    have hU' := used_le (fun _ => (v (4 * (n' / 4))).1) (recon v (n' / 4)) w' x
    refine ⟨?_, ?_⟩
    · rcases H with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨i, -, hi, rfl⟩ <;>
        rcases H' with ⟨-, hf, rfl⟩ | ⟨-, rfl⟩ | ⟨i', -, -, rfl⟩ <;>
        intro e <;> simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
          and_false] at e
      · subst e
        rw [nxt, hf] at hN
        exact absurd hN (Nat.not_succ_le_zero _)
      · obtain ⟨rfl, e⟩ := e
        omega
      · obtain ⟨rfl, e⟩ := e
        omega
    · rcases H with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨i, -, -, rfl⟩ <;>
        rcases H' with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨i', -, -, rfl⟩ <;>
        intro e <;> simp only [Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at e
      · exact hww e
      · exact hww e
      · exact hww (List.append_inj' e rfl).1
  · rw [← heq] at H' hq'
    rw [hq] at hq'
    obtain ⟨e, -⟩ := List.cons.inj hq'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hj : n % 4 ≠ n' % 4 := fun e => hne (by omega)
    rcases H with ⟨hj1, -, rfl⟩ | ⟨hj1, rfl⟩ | ⟨i, hj1, hi, rfl⟩ <;>
      rcases H' with ⟨hj2, -, rfl⟩ | ⟨hj2, rfl⟩ | ⟨i', hj2, hi', rfl⟩ <;>
      first
      | omega
      | (constructor <;> intro e <;> simp only [reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          Fin.reduceEq, and_false, and_true] at e <;> done)
      | skip
    have h1 := Bool.toNat_le (oldBit (fun _ => (v (4 * (n / 4))).1) (recon v (n / 4)) w x)
    refine ⟨fun e => ?_, fun e => ?_⟩
    · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e
      omega
    · have := congrArg Fin.val (List.singleton_inj.1
        (List.append_cancel_left (Prod.mk.inj e).1))
      simp only [Fin.val_ofNat] at this
      omega

/-! ## The marks which are read -/

/-- The three marks of a vertex, each from its own variable. -/
def marks (g : Addr → Mark d) (w : List (Fin 2)) : Mark d :=
  ((g (w, 0)).1, (g (w, 1)).2.1, (g (w, 2)).2.2)

lemma read_named (ξ : Place d → Mark d) (ζ : Addr → Mark d) (m j : ℕ) (hj : j < 4)
    {q : Place d × Addr}
    (h : slot (recon (readVal plan ξ) m) (readVal plan ξ (4 * m)).1
      (readVal plan ξ (4 * m + 1)).2.1 j = some q) :
    readVal plan ξ (4 * m + j) = ξ q.1 ∧ readOut plan (ξ, ζ) q.2 = ξ q.1 := by
  have h' : plan (4 * m + j) (fun i => readVal plan ξ i.val) = some q := by
    rw [plan_eq (readVal plan ξ), show (4 * m + j) / 4 = m by omega,
      show (4 * m + j) % 4 = j by omega]
    exact h
  have e : readVal plan ξ (4 * m + j) = ξ q.1 := by
    refine (AdaptRead.readVal_eq plan ξ _).trans ?_
    rw [h']
    rfl
  exact ⟨e, (AdaptRead.readOut_of_named plan once ξ ζ h').trans e⟩

lemma read_tree (ξ : Place d → Mark d) (ζ : Addr → Mark d) (M : ℕ) :
    after Set.univ M M (rootZero (marks (readOut plan (ξ, ζ))))
      = (run (aOf ξ) (bOf ξ) (eOf ξ) M).1 := by
  set g := readOut plan (ξ, ζ) with hg
  set v := readVal plan ξ with hv
  have key : ∀ m ≤ M, after Set.univ M m (rootZero (marks g)) = (run (aOf ξ) (bOf ξ) (eOf ξ) m).1
      ∧ recon v m = run (aOf ξ) (bOf ξ) (eOf ξ) m
      ∧ (run (aOf ξ) (bOf ξ) (eOf ξ) m).1.1.length ≤ m := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨rfl, rfl, le_rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have ha : after Set.univ M (m + 1) (rootZero (marks g))
          = exploreKeep Set.univ M (rootZero (marks g))
            (after Set.univ M m (rootZero (marks g))) := Function.iterate_succ_apply' ..
      rw [ha, h1, run_succ, recon, h2]
      have hG : Good (run (aOf ξ) (bOf ξ) (eOf ξ) m) := h2 ▸ recon_good v m
      have N := fun j (hj : j < 4) q => read_named ξ ζ m j hj (q := q)
      simp only [← hv, ← hg, h2] at N
      generalize run (aOf ξ) (bOf ξ) (eOf ξ) m = S at h3 hG N ⊢
      obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, n⟩ := S
      · exact ⟨rfl, rfl, h3.trans (Nat.le_succ _)⟩
      set S : State d := ((done, (w, x) :: rest), n) with hS
      have hold : oldBit (fun _ => (v (4 * m)).1) S w x = oldBit (aOf ξ) S w x ∧
          (found S x = none → w ≠ [] → (g (w, 0)).1 = aOf ξ x) := by
        by_cases hf : found S x = none ∧ w ≠ []
        · obtain ⟨e1, e2⟩ := N 0 (by omega) (.inl x, (w, 0)) (by simp [slot, hS, hf.2,
            show found ((done, (w, x) :: rest), n) x = none from hf.1])
          rw [Nat.add_zero] at e1
          refine ⟨by simp only [oldBit, e1, aOf], fun _ _ => by rw [e2]; rfl⟩
        · refine ⟨?_, fun h h' => absurd ⟨h, h'⟩ hf⟩
          unfold oldBit
          cases h : found S x
          · have : w = [] := by_contra fun c => hf ⟨h, c⟩
            simp [this]
          · rfl
      have hi : idx (fun _ => (v (4 * m)).1) S w x = idx (aOf ξ) S w x := by
        simp only [idx, hold.1]
      set k := idx (aOf ξ) S w x with hk
      set old := oldBit (aOf ξ) S w x with ho
      obtain ⟨b1, b2⟩ := N 1 (by omega) (.inr (x, .inl k), (w, 1)) (by
        rw [← hi]; simp [slot, hS])
      have hnew : (v (4 * m + 1)).2.1 = bOf ξ x k := by rw [b1]; rfl
      have hch : ∀ i < 1 + old.toNat - (bOf ξ x k).toNat,
          (v (4 * m + 2 + i)).2.2 = eOf ξ x (k - old.toNat) i ∧
          (g (w ++ [Fin.ofNat 2 i], 2)).2.2 = eOf ξ x (k - old.toNat) i := fun i hlt => by
        have := Bool.toNat_le old
        obtain ⟨c1, c2⟩ := N (i + 2) (by omega)
          (.inr (x, .inr (k - old.toNat + i)), (w ++ [Fin.ofNat 2 i], 2)) (by
          have e : i < 1 + old.toNat - (v (4 * m + 1)).2.1.toNat := by rw [hnew]; exact hlt
          rw [← hold.1, ← hi]
          rw [← hold.1] at e
          simp only [slot, hS, List.head?_cons, Option.bind_some]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
          exact ite_eq_left e)
        rw [show 4 * m + 2 + i = 4 * m + (i + 2) by omega, c1, c2]
        exact ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have hw : w.length - M = 0 := by
          have := hG.depth w (by simp [addrs, hS])
          have : w.length ≤ done.length := this
          have : done.length ≤ m := h3
          omega
        have r1 : (rootZero (marks g) w).1 = if w = [] then false else (g (w, 0)).1 := by
          unfold rootZero
          rw [Function.update_apply]
          split_ifs <;> rfl
        have r2 : (rootZero (marks g) w).2.1 = bOf ξ x k := by
          have : (rootZero (marks g) w).2.1 = (g (w, 1)).2.1 := by
            unfold rootZero
            rw [Function.update_apply]
            split_ifs with h
            · subst h; rfl
            · rfl
          rw [this, b2]
          rfl
        have r3 : ∀ i, (rootZero (marks g) (w ++ [Fin.ofNat 2 i])).2.2
            = (g (w ++ [Fin.ofNat 2 i], 2)).2.2 := fun i => by
          unfold rootZero
          rw [Function.update_of_ne (by simp)]
          rfl
        have hp : (fun u : Visit d => decide (u.pos = x ∧ w.take (w.length - M) <+: u.addr))
            = fun u => decide (u.pos = x) := by
          funext u
          simp [hw]
        have r0 : (done.find? fun u => decide (u.pos = x)).elim (rootZero (marks g) w).1
            Visit.bit = old := by
          rw [ho, oldBit, r1]
          change _ = (done.find? fun u => decide (u.pos = x)).elim _ _
          cases h : done.find? fun u => decide (u.pos = x) with
          | some u => rfl
          | none =>
            change (if w = [] then false else (g (w, 0)).1)
              = if w = [] then false else aOf ξ x
            split_ifs with hw0
            · rfl
            · exact hold.2 h hw0
        change _ = (vstep (aOf ξ) (bOf ξ) (eOf ξ) S).1
        have hs : (vstep (aOf ξ) (bOf ξ) (eOf ξ) S).1
            = (⟨w, x, bOf ξ x k⟩ :: done, rest ++ kids (eOf ξ) w x old (bOf ξ x k) k) := rfl
        rw [hs]
        simp only [hS, exploreKeep]
        rw [r2, hp]
        cases h : done.find? fun u => decide (u.pos = x) <;> rw [h] at r0 <;>
          dsimp only [Option.elim] at r0 ⊢ <;> rw [r0] <;> congr 2 <;>
          rw [List.filter_eq_self.2 (by simp), kids] <;>
          refine List.map_congr_left fun i h => ?_ <;>
          rw [r3, (hch i (List.mem_range.1 h)).2]
      · refine vstep_congr S fun w' x' rest' h' => ?_
        rw [hS] at h'
        obtain ⟨e, -⟩ := List.cons.inj h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rw [hi]
        refine ⟨hold.1, hnew, fun i h => ?_⟩
        rw [hold.1]
        exact (hch i (by rw [← hnew, ← hold.1]; exact h)).1
      · change done.length + 1 ≤ m + 1
        have : done.length ≤ m := h3
        omega
  exact (key M le_rfl).1

end ArwLongrange.StageB.Actual
