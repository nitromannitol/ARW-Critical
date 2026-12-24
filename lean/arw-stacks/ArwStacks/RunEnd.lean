/-
The run of the finite chain from the state `x + t` stops, and it stops in the bits at the least
solution of `t <= H z` (l.374, l.439-447). One instruction and `ZeroAtZero` are premises.
-/
import ArwStacks.RestCut
import ArwStacks.ChainStop
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Rest

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma inv_run (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ)
    (step : ∀ c y, InvAt net ω t Z c y → ¬Stable c.1 →
      ∃ y', InvAt net ω t Z (Chain.next net c) y' ∧
        potAt ω Z (Chain.next net c).1 y' < potAt ω Z c.1 y)
    (n : ℕ) (c : Conf V × Chain.Fwd A) (y : V → ℤ) (h : InvAt net ω t Z c y) :
    ∃ y', InvAt net ω t Z ((Chain.next net)^[n] c) y' := by
  induction n generalizing c y with
  | zero => exact ⟨y, h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hs : Stable c.1
    · rw [Chain.next_stable net c hs]; exact ih c y h
    · obtain ⟨y', h', -⟩ := step c y h hs
      exact ih _ y' h'

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, MeasurableSpace (A i)] in
private lemma reaches_stable (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ)
    (step : ∀ c y, InvAt net ω t Z c y → ¬Stable c.1 →
      ∃ y', InvAt net ω t Z (Chain.next net c) y' ∧
        potAt ω Z (Chain.next net c).1 y' < potAt ω Z c.1 y)
    (n : ℕ) (c : Conf V × Chain.Fwd A) (y : V → ℤ) (h : InvAt net ω t Z c y)
    (hn : potAt ω Z c.1 y < n) : ∃ m, Stable ((Chain.next net)^[m] c).1 := by
  induction n generalizing c y with
  | zero =>
    have h1 : 0 ≤ ∑ i, (dL ω.2 Z i - y i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.2 (h.2.1 i)
    have h2 : (0 : ℤ) ≤ ∑ i, (if c.1 i = none then 0 else 1) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> omega
    unfold potAt at hn
    omega
  | succ n ih =>
    by_cases hs : Stable c.1
    · exact ⟨0, hs⟩
    · obtain ⟨y', h', hlt⟩ := step c y h hs
      obtain ⟨m, hm⟩ := ih _ y' h' (by omega)
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma eventually_stable (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ)
    (step : ∀ c y, InvAt net ω t Z c y → ¬Stable c.1 →
      ∃ y', InvAt net ω t Z (Chain.next net c) y' ∧
        potAt ω Z (Chain.next net c).1 y' < potAt ω Z c.1 y)
    (c : Conf V × Chain.Fwd A) (h : InvAt net ω t Z c 0) :
    ∀ᶠ n in atTop, Stable ((Chain.next net)^[n] c).1 := by
  obtain ⟨m, hm⟩ := reaches_stable net ω t Z step ((potAt ω Z c.1 0).toNat + 1) c 0 h (by omega)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply,
    Function.iterate_fixed (Chain.next_stable net _ hm)]
  exact hm

/-- A stable state which is reached shows the bits at the least solution. -/
private lemma stable_solves (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ)
    (hZ : IsLeast {z | (fun j => (t j : ℤ)) ≤ net.H ω z} Z)
    (c : Conf V × Chain.Fwd A) (y : V → ℤ) (h : InvAt net ω t Z c y) (hs : Stable c.1) :
    pattern c.1 = fun i => ω.2 i (Z i) := by
  obtain ⟨-, hyZ, -, -, hconf⟩ := h
  set z : V → ℤ := fun i => t i + net.arr ω.1 y i with hz
  have hfin : ∀ i, dL ω.2 z i = y i ∧ pattern c.1 i = ω.2 i (z i) := by
    intro i
    have hd : dL ω.2 z i = (z i - if ω.2 i (z i) then 1 else 0) - (0 - bit ω.2 0 i) := rfl
    have hzi : z i = t i + net.arr ω.1 y i := rfl
    cases hc : c.1 i with
    | none =>
      obtain ⟨h1, h2⟩ := (hconf i).1 hc
      rw [← hzi] at h2
      rw [h2, ite_eq_left rfl] at hd
      exact ⟨by omega, by simp [pattern, hc, h2]⟩
    | some k =>
      have hk : k = 0 := by
        have := hs i
        simpa [hc, actives] using this
      obtain ⟨h1, h2⟩ := (hconf i).2 k hc
      have h3 := h2 hk
      rw [← hzi] at h3
      rw [h3, ite_eq_right Bool.false_ne_true] at hd
      exact ⟨by omega, by simp [pattern, hc, h3]⟩
  have hdz : dL ω.2 z = y := funext fun i => (hfin i).1
  have hmem : (fun j => (t j : ℤ)) ≤ net.H ω z := by
    intro j
    have h1 : net.H ω z j = z j - net.arr ω.1 (dL ω.2 z) j := rfl
    have hzj : z j = t j + net.arr ω.1 y j := rfl
    rw [hdz] at h1
    show (t j : ℤ) ≤ net.H ω z j
    omega
  have hzZ : z = Z := by
    refine le_antisymm (fun j => ?_) (hZ.2 hmem)
    have h1 : net.arr ω.1 y j ≤ net.arr ω.1 (dL ω.2 Z) j := Least.arr_mono net ω.1 hyZ j
    have h2 : (t j : ℤ) ≤ Z j - net.arr ω.1 (dL ω.2 Z) j := hZ.1 j
    have hzj : z j = t j + net.arr ω.1 y j := rfl
    show z j ≤ Z j
    omega
  funext i
  rw [(hfin i).2, hzZ]

theorem PieceRunEnd_holds : PieceRunEnd.{u, v} := by
  intro hstep hzero V _ _ A _ _ _ net ω t hG hex
  obtain ⟨Z, hZ⟩ := hex
  have hzL : net.zL ω (fun j => (t j : ℤ)) = Z := by
    have hex : ∃ w, IsLeast {z | (fun j => (t j : ℤ)) ≤ net.H ω z} w := ⟨Z, hZ⟩
    unfold Net.zL least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hZ
  have h0 : 0 ≤ Z :=
    (hzero V A net ω hG).2 fun j => le_trans (Int.natCast_nonneg (t j)) (hZ.1 j)
  obtain ⟨hstart, hnext⟩ :=
    hstep V A net ω t Z (fun j => hZ.1 j) (sub_nonneg.2 (Compare.dep_mono _ h0))
  filter_upwards [eventually_stable net ω t Z hnext _ hstart] with n hn
  obtain ⟨y, hy⟩ := inv_run net ω t Z hnext n _ _ hstart
  refine ⟨hn, ?_⟩
  rw [hzL]
  exact stable_solves net ω t Z hZ _ y hy hn

end Rest

end ArwStacks
