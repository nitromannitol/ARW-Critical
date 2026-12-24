/-
Lines 399-405 and 747-749: monotonicity of the responses and the
balance of the particles, for almost every input and all integer inputs at once.

Least solutions exist almost surely: `Limit/LeastAE.lean`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LeastExistence
import ArwDensity.DensityConjectureFinal

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal Matrix

namespace ArwHyper

namespace L1aAux

variable {m : ℕ}

lemma count_mono (s : ℤ → Bool) (S : Set Bool) : Monotone (count s S) := by
  classical
  refine monotone_int_of_le_succ fun n => ?_
  unfold ArwStacks.count
  rcases le_or_gt 0 n with h | h
  · rw [Finset.Ioc_eq_empty (by omega : ¬ n < 0), Finset.Ioc_eq_empty (by omega : ¬ n + 1 < 0),
      ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp)]
    split_ifs <;> simp
  · rw [Finset.Ioc_eq_empty (by omega : ¬ 0 < n), Finset.Ioc_eq_empty (by omega : ¬ 0 < n + 1),
      ← Finset.insert_Ioc_add_one_left_eq_Ioc h, Finset.sum_insert (by simp)]
    split_ifs <;> omega

/-! ### Particles leave through the two ends -/

/-- The source of the sites `u+1, ..., u+m` with the inputs `a` and `c`. -/
noncomputable def src (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) : Fin m → ℤ := fun i =>
  balanced (lam.rho) θ (u + 1 + i.1) + (if i.1 = 0 then a else 0)
    + (if i.1 + 1 = m then c else 0)

lemma sol_eq (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    sol lam θ ω u m a c = (lineZ m).ysol (restr u m ω) (src lam θ u m a c) := rfl

lemma count_bool (s : ℤ → Bool) (S : Set Bool) [DecidablePred (· ∈ S)] (ℓ : ℤ) :
    count s S ℓ = (if true ∈ S then count s {true} ℓ else 0)
      + (if false ∈ S then count s {false} ℓ else 0) := by
  classical
  have h : ∀ t : Finset ℤ, (∑ k ∈ t, if s k ∈ S then (1 : ℤ) else 0)
      = (∑ k ∈ t, if true ∈ S then (if s k ∈ ({true} : Set Bool) then 1 else 0) else 0)
        + ∑ k ∈ t, if false ∈ S then (if s k ∈ ({false} : Set Bool) then 1 else 0) else 0 := by
    intro t
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by cases h : s k <;> simp
  have e : ∀ b : Bool, (if b ∈ S then count s {b} ℓ else 0)
      = (∑ k ∈ Finset.Ioc 0 ℓ, if b ∈ S then (if s k ∈ ({b} : Set Bool) then 1 else 0) else 0)
        - ∑ k ∈ Finset.Ioc ℓ 0, if b ∈ S then (if s k ∈ ({b} : Set Bool) then 1 else 0) else 0 := by
    intro b
    unfold ArwStacks.count
    by_cases hb : b ∈ S <;> simp [hb]
  rw [e, e, sub_add_sub_comm, ← h, ← h]
  unfold ArwStacks.count
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by congr

lemma count_univ_bool (s : ℤ → Bool) (ℓ : ℤ) : count s {true} ℓ + count s {false} ℓ = ℓ := by
  unfold ArwStacks.count
  simp only [Set.mem_singleton_iff]
  have h : ∀ t : Finset ℤ, ((∑ k ∈ t, if s k = true then (1 : ℤ) else 0)
      + ∑ k ∈ t, if s k = false then (1 : ℤ) else 0) = t.card := by
    intro t
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by cases h : s k <;> simp
  rw [sub_add_sub_comm, h, h, Int.card_Ioc, Int.card_Ioc]
  omega

lemma sum_ite_head {m : ℕ} (o : Option (Fin m)) (x : ℤ) :
    (∑ j : Fin m, if o = some j then x else 0) = x - (if o = none then x else 0) := by
  cases o with
  | none => simp
  | some k => simp

/-- Arrivals summed over the interval: all jumps but those through the two ends. -/
lemma sum_arr (e : Dirs (fun _ : Fin m => Bool)) (y : Fin m → ℤ) (h : 0 < m) :
    ∑ j, (lineZ m).arr e y j = (∑ i, y i)
      - count (e ⟨0, h⟩) {false} (y ⟨0, h⟩)
      - count (e ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩) {true}
        (y ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩) := by
  classical
  have h1 : ∀ i : Fin m, ∑ j, count (e i) {a | (lineZ m).head i a = some j} (y i)
      = y i - (if i = ⟨0, h⟩ then count (e i) {false} (y i) else 0)
        - (if i = ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ then count (e i) {true} (y i) else 0) := by
    intro i
    have ht : ((lineZ m).head i true = none) ↔ i = ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ := by
      have := i.2
      simp only [lineZ, Bool.cond_true, Fin.ext_iff]
      split
      · simp only [reduceCtorEq, false_iff]; omega
      · simp only [true_iff]; omega
    have hf : ((lineZ m).head i false = none) ↔ i = ⟨0, h⟩ := by
      simp only [lineZ, Bool.cond_false, Fin.ext_iff]
      split <;> simp_all
    simp only [count_bool (e i) {a | (lineZ m).head i a = _}, Set.mem_ofPred_eq,
      Finset.sum_add_distrib]
    rw [sum_ite_head, sum_ite_head]
    simp only [ht, hf]
    have := count_univ_bool (e i) (y i)
    omega
  unfold Net.arr
  rw [Finset.sum_comm]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma sum_balanced {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) (u : ℤ) (m : ℕ) :
    0 ≤ ∑ i : Fin m, balanced ρ θ (u + 1 + i.1) ∧
      ∑ i : Fin m, balanced ρ θ (u + 1 + i.1) ≤ m := by
  set g : ℕ → ℤ := fun k => ⌊((u + k : ℤ) : ℝ) * ρ + θ⌋ with hg
  have h : ∑ i : Fin m, balanced ρ θ (u + 1 + i.1) = g m - g 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => balanced ρ θ (u + 1 + (k : ℤ))),
      ← Finset.sum_range_sub g]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [balanced, hg]
    congr 3 <;> push_cast <;> ring
  have h0 : g 0 = ⌊(u : ℝ) * ρ + θ⌋ := by simp [hg]
  have hm : g m = ⌊(u : ℝ) * ρ + θ + m * ρ⌋ := by
    simp only [hg]; congr 1; push_cast; ring
  have hmρ : (0 : ℝ) ≤ m * ρ := mul_nonneg (Nat.cast_nonneg _) hρ0
  have hmρ' : (m : ℝ) * ρ ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1
  have h1 : g 0 ≤ g m := by
    rw [h0, hm]; exact Int.floor_le_floor (by linarith)
  have h2 : g m ≤ g 0 + m := by
    rw [h0, hm, ← Int.floor_add_natCast]; exact Int.floor_le_floor (by linarith)
  omega

end L1aAux

open L1aAux in
theorem L1a_holds (𝓜 : Set Model) : L1a 𝓜 := by
  intro hL lam hlam
  have hρ1 : lam.rho ≤ 1 := by
    exact_mod_cast lam.le_one
  filter_upwards [ae_zsol 𝓜 hL hlam] with ω hω θ u m
  obtain ⟨-, hsolve, hmono, -⟩ := hL lam hlam m
  have hex := hω u m
  have h1 : ∀ a c a' c' : ℤ, a ≤ a' → c ≤ c' →
      (a : ℝ) - (resp lam θ ω u m a c).1 ≤ a' - (resp lam θ ω u m a' c').1 ∧
      (c : ℝ) - (resp lam θ ω u m a c).2 ≤ c' - (resp lam θ ω u m a' c').2 := by
    intro a c a' c' ha hc
    by_cases h : 0 < m
    · have hsrc : src lam θ u m a c ≤ src lam θ u m a' c' := by
        intro i
        unfold src
        exact add_le_add (add_le_add le_rfl (by split_ifs <;> first | exact ha | exact le_rfl))
          (by split_ifs <;> first | exact hc | exact le_rfl)
      have hy : sol lam θ ω u m a c ≤ sol lam θ ω u m a' c' := by
        rw [sol_eq, sol_eq]
        exact ((hmono (restr u m ω) _ _ _ _ hsrc).1 (hex _) (hex _)).2
      simp only [resp, dite_eq_left h, Int.cast_sub, sub_sub_cancel, Int.cast_le]
      exact ⟨count_mono _ _ (hy _), count_mono _ _ (hy _)⟩
    · simp only [resp, dite_eq_right h, Int.cast_sub, sub_sub_cancel, Int.cast_le]
      exact ⟨hc, ha⟩
  refine ⟨h1, fun a c c' hc => ?_, fun c a a' ha => ?_, fun a c => ?_⟩
  · have := (h1 a c a c' le_rfl hc).1
    linarith
  · have := (h1 a c a' c ha le_rfl).2
    linarith
  · by_cases h : 0 < m
    swap
    · simp only [resp, dite_eq_right h, Int.cast_sub]
      rw [sub_add_sub_cancel, sub_self, abs_zero]
      exact Nat.cast_nonneg _
    set t := src lam θ u m a c with ht
    set z := (lineZ m).zsol (restr u m ω) t with hz
    set y := dep (restr u m ω).2 z with hy
    have hsol : sol lam θ ω u m a c = y := rfl
    have hbal : ∀ j, t j + (lineZ m).arr (restr u m ω).1 y j = z j :=
      (hsolve (restr u m ω) t z).1 (hex t)
    have hsum : ∑ j, (t j + (lineZ m).arr (restr u m ω).1 y j) = ∑ j, z j :=
      Finset.sum_congr rfl fun j _ => hbal j
    rw [Finset.sum_add_distrib, sum_arr _ _ h] at hsum
    have hbit : 0 ≤ ∑ i, z i - ∑ i, y i ∧ ∑ i, z i - ∑ i, y i ≤ m := by
      have e : ∑ i, z i - ∑ i, y i = ∑ i, bit (restr u m ω).2 z i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [hy, dep]
      rw [e]
      refine ⟨Finset.sum_nonneg fun i _ => ?_, ?_⟩
      · unfold bit; split_ifs <;> omega
      · refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => ?_).trans (by simp)
        unfold bit; split_ifs <;> omega
    have htot : ∑ i, t i = (∑ i : Fin m, balanced (lam.rho) θ (u + 1 + i.1)) + a + c := by
      have e : ∀ (k : Fin m) (x : ℤ), (∑ i : Fin m, if i.1 = k.1 then x else 0) = x := by
        intro k x
        simp only [← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have ea : (∑ i : Fin m, if i.1 = 0 then a else 0) = a := e ⟨0, h⟩ a
      have ec : (∑ i : Fin m, if i.1 + 1 = m then c else 0) = c := by
        have : ∀ i : Fin m, (i.1 + 1 = m) = (i.1 = m - 1) := fun i => propext (by omega)
        simp only [this]
        exact e ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ c
      simp only [ht, src, Finset.sum_add_distrib, ea, ec]
    have hb := sum_balanced lam.nonneg hρ1 θ u m
    have hl : (restr u m ω).1 ⟨0, h⟩ = ω.1 (u + 1) := by simp [restr]
    have hr : (restr u m ω).1 ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ = ω.1 (u + m) := by
      have : u + 1 + ((m - 1 : ℕ) : ℤ) = u + m := by omega
      simp [restr, this]
    rw [hl, hr] at hsum
    simp only [resp, dite_eq_left h, hsol]
    rw [← Int.cast_add, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ) m, Int.cast_le, abs_le]
    obtain ⟨hz1, hz2⟩ := hbit
    obtain ⟨hb1, hb2⟩ := hb
    constructor <;> linarith

end ArwHyper
