/-
On the stacks the run of the finite chain ends in the bits after the drive, and the letters which
it has read are those counted by `outCount`.
-/
import Hyperuniformity.LabelledSteps
import ArwStacks.RunStep
import ArwStacks.RunEnd
import ArwStacks.RestZero

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-- The product of the weights of the letters `1, ..., y i` at every site `i`. -/
private noncomputable def letterProd (r : ∀ i, S.A i → ℝ≥0∞) (ω : Env S.A) (y : S.V → ℤ) :
    ℝ≥0∞ :=
  ∏ i, ∏ k ∈ Finset.range (y i).toNat, r i (ω.1 i ((k : ℤ) + 1))

private lemma prod_step (r : ∀ i, S.A i → ℝ≥0∞) (ω : Env S.A) (y : S.V → ℤ) (hy : 0 ≤ y)
    (i : S.V) :
    S.letterProd r ω (y + Pi.single i 1) = r i (ω.1 i (y i + 1)) * S.letterProd r ω y := by
  have h : ∀ j, (∏ k ∈ Finset.range ((y + Pi.single i 1 : S.V → ℤ) j).toNat,
        r j (ω.1 j ((k : ℤ) + 1)))
      = (if j = i then r i (ω.1 i (y i + 1)) else 1)
        * ∏ k ∈ Finset.range (y j).toNat, r j (ω.1 j ((k : ℤ) + 1)) := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · have h0 : 0 ≤ y j := hy j
      have h1 : ((y + Pi.single j 1 : S.V → ℤ) j).toNat = (y j).toNat + 1 := by
        rw [Pi.add_apply, Pi.single_eq_same]; omega
      rw [h1, Finset.prod_range_succ, mul_comm, Int.toNat_of_nonneg h0, ite_eq_left rfl]
    · simp [hj]
  unfold letterProd
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- One instruction at an unstable state keeps the invariant and multiplies the product by the
weight of the letter which it reads. -/
private lemma inv_step (r : ∀ i, S.A i → ℝ≥0∞) (ω : Env S.A) (t : S.V → ℕ) (Z : S.V → ℤ)
    (hZ : ∀ j, (t j : ℤ) ≤ S.net.H ω Z j) (c : Conf S.V × Chain.Fwd S.A) (y : S.V → ℤ)
    (h : Rest.InvAt S.net ω t Z c y) (hs : ¬Stable c.1) :
    ∃ y', Rest.InvAt S.net ω t Z (Chain.next S.net c) y' ∧
      S.letterProd r ω y' = S.letterW r c * S.letterProd r ω y := by
  have hex : ∃ i, 0 < actives (c.1 i) := by
    simpa [Stable, Nat.pos_iff_ne_zero] using hs
  have hnext : Chain.next S.net c = Chain.act S.net hex.choose c := dite_eq_left hex
  have hW : S.letterW r c = if actives (c.1 hex.choose) = 1 ∧ c.2.2 hex.choose 0 = true then 1
      else r hex.choose (c.2.1 hex.choose 0) := dite_eq_left hex
  rw [hnext, hW]
  have hi := hex.choose_spec
  generalize hex.choose = i at hi ⊢
  obtain ⟨k, hk⟩ : ∃ k, c.1 i = some k := by
    cases hc : c.1 i with
    | none => simp [hc, actives] at hi
    | some k => exact ⟨k, rfl⟩
  have hk0 : 0 < k := by simpa [hk, actives] using hi
  obtain ⟨hy0, hyZ, hlet, hbit, hconf⟩ := h
  have hbit0 : c.2.2 i 0 = ω.2 i (t i + S.net.arr ω.1 y i) := by simpa using hbit i 0
  unfold Chain.act
  split_ifs with hc
  · -- the particle reads the bit and sleeps
    have hk1 : k = 1 := by simpa [hk, actives] using hc.1
    subst hk1
    have hb : ω.2 i (t i + S.net.arr ω.1 y i) = true := hbit0 ▸ hc.2
    have hsl : attempt c.1 i = Function.update c.1 i none := by simp [attempt, hk, sleepTry]
    have hkz := ((hconf i).2 1 hk).1
    push_cast at hkz
    refine ⟨y, ⟨hy0, hyZ, hlet, hbit, fun j => ?_⟩, (one_mul _).symm⟩
    simp only [hsl]
    rcases eq_or_ne j i with rfl | hj
    · refine ⟨fun _ => ⟨by omega, hb⟩, fun m hm => ?_⟩
      simp at hm
    · simpa [Function.update_of_ne hj] using hconf j
  · -- the particle jumps through the next letter
    have hc' : ¬(k = 1 ∧ ω.2 i (t i + S.net.arr ω.1 y i) = true) := fun h' =>
      hc ⟨by simp [hk, h'.1, actives], by rw [hbit0]; exact h'.2⟩
    have ha : c.2.1 i 0 = ω.1 i (y i + 1) := by simpa using hlet i 0
    have hlt : y i + 1 ≤ dL ω.2 Z i := by
      by_contra hcon
      have hyi : y i = dL ω.2 Z i := le_antisymm (hyZ i) (by omega)
      have h1 : S.net.arr ω.1 y i ≤ S.net.arr ω.1 (dL ω.2 Z) i := Least.arr_mono S.net ω.1 hyZ i
      have h2 : (t i : ℤ) ≤ Z i - S.net.arr ω.1 (dL ω.2 Z) i := hZ i
      have h3 : dL ω.2 Z i = (Z i - if ω.2 i (Z i) then 1 else 0) - (0 - bit ω.2 0 i) := rfl
      have h4 := ((hconf i).2 k hk).1
      have hb : ω.2 i (Z i) = true := by
        by_contra hb
        rw [ite_eq_right hb] at h3
        omega
      rw [ite_eq_left hb] at h3
      have hz : (t i : ℤ) + S.net.arr ω.1 y i = Z i := by omega
      exact hc' ⟨by omega, by rw [hz]; exact hb⟩
    set o := S.net.head i (c.2.1 i 0) with ho
    have harr : ∀ j, S.net.arr ω.1 (y + Pi.single i 1) j
        = S.net.arr ω.1 y j + if o = some j then 1 else 0 := fun j => by
      rw [Chain.arr_step, ← ha]
    -- the configuration after the particle has left
    have hle : ∀ j, leave c.1 i j = if j = i then some (k - 1) else c.1 j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [leave, hk, actives]
      · simp [leave, hj]
    have hm : ∀ j, (leave c.1 i j = none →
          t j + bit ω.2 0 j + S.net.arr ω.1 y j - (y + Pi.single i 1 : S.V → ℤ) j = 1 ∧
            ω.2 j (t j + S.net.arr ω.1 y j) = true) ∧
        ∀ m : ℕ, leave c.1 i j = some m →
          (m : ℤ) = t j + bit ω.2 0 j + S.net.arr ω.1 y j - (y + Pi.single i 1 : S.V → ℤ) j ∧
            (m = 0 → ω.2 j (t j + S.net.arr ω.1 y j) = false) := by
      intro j
      rw [hle, Pi.add_apply, Pi.single_apply]
      rcases eq_or_ne j i with rfl | hj
      · simp only [ite_true]
        refine ⟨by simp, fun m hm => ?_⟩
        obtain rfl : k - 1 = m := by simpa using hm
        have h1 := ((hconf j).2 k hk).1
        exact ⟨by omega, fun h0 => Bool.eq_false_iff.2 fun hb => hc' ⟨by omega, hb⟩⟩
      · simpa [hj] using hconf j
    refine ⟨y + Pi.single i 1, ⟨fun j => ?_, fun j => ?_, fun j m => ?_, fun j m => ?_,
      fun j => ?_⟩, ?_⟩
    · have h0 := hy0 j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.single_apply] at h0 ⊢
      split_ifs <;> omega
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hlt
      · simpa [hj] using hyZ j
    · show Chain.shiftAt i c.2.1 j m = _
      rcases eq_or_ne j i with rfl | hj
      · simp only [Chain.shiftAt, Function.update_self, Pi.add_apply, Pi.single_eq_same]
        rw [hlet]
        push_cast
        ring_nf
      · simp only [Chain.shiftAt, Function.update_of_ne hj, Pi.add_apply, Pi.single_eq_of_ne hj,
          add_zero]
        exact hlet j m
    · have key : (Chain.adv S.net i (c.2.1 i 0) c.2).2 j m
          = c.2.2 j (m + if o = some j then 1 else 0) := by
        unfold Chain.adv
        rw [← ho]
        cases o with
        | none => simp
        | some l =>
          rcases eq_or_ne j l with rfl | hj
          · simp [Chain.shiftAt]
          · simp [Chain.shiftAt, Function.update_of_ne hj, hj.symm]
      rw [key, hbit, harr]
      split_ifs <;> push_cast <;> ring_nf
    · show (Chain.moveTo c.1 i o j = none → _) ∧ ∀ m : ℕ, Chain.moveTo c.1 i o j = some m → _
      rw [Chain.moveTo_apply, harr]
      by_cases hoj : o = some j
      · simp only [ite_eq_left hoj]
        cases hmj : leave c.1 i j with
        | none =>
          have := ((hm j).1 hmj).1
          refine ⟨by simp [arrive], fun m h => ?_⟩
          obtain rfl : 2 = m := by simpa [arrive] using h
          exact ⟨by push_cast; omega, by simp⟩
        | some l =>
          have := ((hm j).2 l hmj).1
          refine ⟨by simp [arrive], fun m h => ?_⟩
          obtain rfl : l + 1 = m := by simpa [arrive] using h
          exact ⟨by push_cast; omega, by simp⟩
      · simpa only [ite_eq_right hoj, add_zero] using hm j
    · rw [S.prod_step r ω y hy0, ha]

private lemma inv_run (r : ∀ i, S.A i → ℝ≥0∞) (ω : Env S.A) (t : S.V → ℕ) (Z : S.V → ℤ)
    (hZ : ∀ j, (t j : ℤ) ≤ S.net.H ω Z j) (c : Conf S.V × Chain.Fwd S.A)
    (h : Rest.InvAt S.net ω t Z c 0) (n : ℕ) :
    ∃ y, Rest.InvAt S.net ω t Z ((Chain.next S.net)^[n] c) y ∧
      S.runW r n c = S.letterProd r ω y := by
  induction n with
  | zero => exact ⟨0, h, by simp [runW, letterProd]⟩
  | succ n ih =>
    obtain ⟨y, hy, hw⟩ := ih
    rw [Function.iterate_succ_apply']
    unfold runW at hw ⊢
    rw [Finset.prod_range_succ, hw]
    by_cases hs : Stable ((Chain.next S.net)^[n] c).1
    · have h1 : S.letterW r ((Chain.next S.net)^[n] c) = 1 :=
        dite_eq_right fun ⟨i, hi⟩ => hi.ne' (hs i)
      exact ⟨y, by rwa [Chain.next_stable S.net _ hs], by rw [h1, mul_one]⟩
    · obtain ⟨y', hy', hp⟩ := S.inv_step r ω t Z hZ _ y hy hs
      exact ⟨y', hy', by rw [hp, mul_comm]⟩

/-- At a stable state the number of letters read is that of the least solution. -/
private lemma stable_count (ω : Env S.A) (t : S.V → ℕ) (Z : S.V → ℤ)
    (hZ : IsLeast {z | S.int t ≤ S.net.H ω z} Z) (c : Conf S.V × Chain.Fwd S.A) (y : S.V → ℤ)
    (h : Rest.InvAt S.net ω t Z c y) (hs : Stable c.1) : y = dL ω.2 Z := by
  obtain ⟨-, hyZ, -, -, hconf⟩ := h
  set z : S.V → ℤ := fun i => t i + S.net.arr ω.1 y i with hz
  have hdz : dL ω.2 z = y := by
    funext i
    have hd : dL ω.2 z i = (z i - if ω.2 i (z i) then 1 else 0) - (0 - bit ω.2 0 i) := rfl
    have hzi : z i = t i + S.net.arr ω.1 y i := rfl
    cases hc : c.1 i with
    | none =>
      obtain ⟨h1, h2⟩ := (hconf i).1 hc
      rw [← hzi] at h2
      rw [h2, ite_eq_left rfl] at hd
      omega
    | some k =>
      have hk : k = 0 := by
        have := hs i
        simpa [hc, actives] using this
      obtain ⟨h1, h2⟩ := (hconf i).2 k hc
      have h3 := h2 hk
      rw [← hzi] at h3
      rw [h3, ite_eq_right Bool.false_ne_true] at hd
      omega
  have hmem : S.int t ≤ S.net.H ω z := by
    intro j
    have h1 : S.net.H ω z j = z j - S.net.arr ω.1 (dL ω.2 z) j := rfl
    have hzj : z j = t j + S.net.arr ω.1 y j := rfl
    rw [hdz] at h1
    show (t j : ℤ) ≤ S.net.H ω z j
    omega
  have hzZ : z = Z := by
    refine le_antisymm (fun j => ?_) (hZ.2 hmem)
    have h1 : S.net.arr ω.1 y j ≤ S.net.arr ω.1 (dL ω.2 Z) j := Least.arr_mono S.net ω.1 hyZ j
    have h2 : (t j : ℤ) ≤ Z j - S.net.arr ω.1 (dL ω.2 Z) j := hZ.1 j
    have hzj : z j = t j + S.net.arr ω.1 y j := rfl
    show z j ≤ Z j
    omega
  rw [← hdz, hzZ]

private lemma prod_letters {α : Type} [Fintype α] (f : α → ℝ≥0∞) (s : ℤ → α) (n : ℕ) :
    ∏ k ∈ Finset.range n, f (s ((k : ℤ) + 1)) = ∏ a, f a ^ (ArwStacks.count s {a} n).toNat := by
  have h0 : ∀ (a : α) (n : ℕ), 0 ≤ ArwStacks.count s {a} n := fun a n => by
    induction n with
    | zero => simp [Compare.count_zero]
    | succ n ih =>
      push_cast
      rw [Compare.count_succ]
      split_ifs <;> omega
  induction n with
  | zero => simp [Compare.count_zero]
  | succ n ih =>
    have h : ∀ a, f a ^ (ArwStacks.count s {a} ((n + 1 : ℕ) : ℤ)).toNat
        = f a ^ (ArwStacks.count s {a} n).toNat * (if s ((n : ℤ) + 1) = a then f a else 1) := by
      intro a
      have := h0 a n
      push_cast
      rw [Compare.count_succ]
      simp only [Set.mem_singleton_iff]
      split_ifs
      · rw [← pow_succ]; congr 1; omega
      · rw [add_zero, mul_one]
    rw [Finset.prod_range_succ, ih, Finset.prod_congr rfl fun a _ => h a,
      Finset.prod_mul_distrib, Finset.prod_ite_eq]
    simp

end Sys

open Sys

theorem pieceL3a_holds : PieceL3a := by
  intro S r t ω hG hex
  have hrun := Rest.PieceRunEnd_holds Rest.PieceRunStep_holds
    (fun V _ _ A _ _ _ net => ZeroAtZero_holds net) S.V S.A S.net ω t hG hex
  obtain ⟨Z, hZ⟩ := hex
  have hzL : S.arrivals t ω = Z := by
    have hex : ∃ w, IsLeast {z | S.int t ≤ S.net.H ω z} w := ⟨Z, hZ⟩
    unfold Sys.arrivals Net.zL least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hZ
  have h0 : 0 ≤ Z :=
    (ZeroAtZero_holds S.net ω hG).2 fun j => le_trans (Int.natCast_nonneg (t j)) (hZ.1 j)
  have hstart := (Rest.PieceRunStep_holds S.V S.A S.net ω t Z (fun j => hZ.1 j)
    (sub_nonneg.2 (Compare.dep_mono _ h0))).1
  filter_upwards [hrun] with n hn
  refine ⟨hn.1, hn.2, ?_⟩
  obtain ⟨y, hy, hw⟩ := S.inv_run r ω t Z (fun j => hZ.1 j) _ hstart n
  have hc : (S.start (bits0 ω) t, Rest.fwdAt t ω)
      = (Rest.initConf (fun i => ω.2 i 0) t, Rest.fwdAt t ω) := rfl
  rw [hc, hw, S.stable_count ω t Z hZ _ y hy hn.1, hzL]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (0 : ℤ) ≤ dL ω.2 Z i := sub_nonneg.2 (Compare.dep_mono _ h0) i
  rw [prod_letters (r i) (ω.1 i), Int.toNat_of_nonneg h1]
  rfl

end ArwLower
