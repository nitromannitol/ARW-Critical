/-
l.1871-1876, 1884, 1886, 1899: the avalanche on fresh lists.

The least even departures and the order of the arrivals are deterministic. Whether there is an
arrival at `a` is decided by the sites left of `a`. The mean departures are those of the line
network after one more particle at the first site: the current bits and the directions not yet used
have, under the second conditioned law, the law `π_n` times fresh lists.
-/
import PairedD1.Avalanche.Statements
import PairedD1.Chain.LineTransient
import PairedD1.Chain.LineGreen
import ArwStacks.BitLawsStationary
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.FreshDirections
import ArwStacks.LeastExists
import ArwStacks.LeastMonotone
import ArwStacks.RestZero
import ArwStacks.RestMeanStat

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

namespace AvBasics

open Av ArwHyper

/-! ### The least stabilizing departures -/

lemma rights_mono {l : Lists} {u u' : ℤ → ℕ} {y : ℤ} (h : u y ≤ u' y) :
    rights l u y ≤ rights l u' y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma lefts_mono {l : Lists} {u u' : ℤ → ℕ} {y : ℤ} (h : u y ≤ u' y) :
    lefts l u y ≤ lefts l u' y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma rights_zero {l : Lists} {u : ℤ → ℕ} {y : ℤ} (h : u y = 0) : rights l u y = 0 := by
  simp [rights, h]

lemma lefts_zero {l : Lists} {u : ℤ → ℕ} {y : ℤ} (h : u y = 0) : lefts l u y = 0 := by
  simp [lefts, h]

lemma inflow_mono (N : ℤ) (l : Lists) {u u' : ℤ → ℕ} {x : ℤ} (h1 : u (x - 1) ≤ u' (x - 1))
    (h2 : u (x + 1) ≤ u' (x + 1)) : inflow N l u x ≤ inflow N l u' x := by
  unfold inflow
  refine add_le_add ?_ ?_
  · split_ifs
    exacts [rights_mono h1, le_rfl]
  · split_ifs
    exacts [lefts_mono h2, le_rfl]

lemma inflow_zero (N : ℤ) (l : Lists) {u : ℤ → ℕ} {x : ℤ} (h1 : u (x - 1) = 0)
    (h2 : u (x + 1) = 0) : inflow N l u x = 0 := by
  unfold inflow
  rw [rights_zero h1, lefts_zero h2]
  simp

lemma occ_le {n : ℕ} (η : Fin n → Bool) (x : ℤ) : occ η x ≤ 1 := by
  unfold occ
  split_ifs
  · cases η _ <;> simp
  · exact zero_le_one

lemma stab_inf {n : ℕ} {η : Fin n → Bool} {l : Lists} {u u' : ℤ → ℕ} (h : Stab n η l u)
    (h' : Stab n η l u') : Stab n η l (u ⊓ u') := by
  refine ⟨fun x hx => ?_, fun x => ?_, fun x hx1 hx2 => ?_⟩
  · simp [h.1 x hx]
  · rcases le_total (u x) (u' x) with hh | hh
    · rw [Pi.inf_apply, inf_eq_left.2 hh]; exact h.2.1 x
    · rw [Pi.inf_apply, inf_eq_right.2 hh]; exact h'.2.1 x
  · have key : ∀ w : ℤ → ℕ, (∀ y, (u ⊓ u') y ≤ w y) → (u ⊓ u') x = w x →
        final n η l w x ≤ 1 → final n η l (u ⊓ u') x ≤ 1 := by
      intro w hw hx h1
      have := inflow_mono (n : ℤ) l (x := x) (hw (x - 1)) (hw (x + 1))
      unfold final at h1 ⊢
      rw [hx]; omega
    rcases le_total (u x) (u' x) with hh | hh
    · exact key u (fun y => inf_le_left) (inf_eq_left.2 hh) (h.2.2 x hx1 hx2)
    · exact key u' (fun y => inf_le_right) (inf_eq_right.2 hh) (h'.2.2 x hx1 hx2)

lemma av_spec {n : ℕ} {η : Fin n → Bool} {l : Lists} (h : ∃ u, Stab n η l u) :
    Stab n η l (av n η l) ∧ ∀ u, Stab n η l u → av n η l ≤ u := by
  obtain ⟨u0, hu0⟩ := h
  have hle : ∀ u, Stab n η l u → av n η l ≤ u := fun u hu x => Nat.sInf_le ⟨u, hu, rfl⟩
  have hatt : ∀ x, ∃ u, Stab n η l u ∧ u x = av n η l x := fun x =>
    Nat.sInf_mem (s := {k | ∃ u, Stab n η l u ∧ u x = k}) ⟨u0 x, u0, hu0, rfl⟩
  choose f hf hfx using hatt
  have key : ∀ s : Finset ℤ, ∃ u, Stab n η l u ∧ ∀ x ∈ s, u x ≤ av n η l x := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨u0, hu0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨u, hu, hs⟩ := ih
      refine ⟨f a ⊓ u, stab_inf (hf a) hu, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact inf_le_left.trans (hfx x).le
      · exact inf_le_right.trans (hs x hx)
  obtain ⟨u, hu, hs⟩ := key (Finset.Icc 1 (n : ℤ))
  have e : u = av n η l := by
    funext x
    refine le_antisymm ?_ (hle u hu x)
    by_cases hx : 1 ≤ x ∧ x ≤ (n : ℤ)
    · exact hs x (Finset.mem_Icc.2 hx)
    · rw [hu.1 x hx]; exact Nat.zero_le _
  exact ⟨e ▸ hu, hle⟩

/-! ### Arrivals are ordered -/

lemma arr_step {n : ℕ} {η : Fin n → Bool} {l : Lists} (h : ∃ u, Stab n η l u) (x : ℤ)
    (hx1 : 1 ≤ x) (_hxn : x < n) (ha : Arr n η l (x + 1)) : Arr n η l x := by
  obtain ⟨hS, hle⟩ := av_spec h
  by_contra hno
  unfold Arr at hno ha
  have hxne : x ≠ 1 := fun e => hno (by rw [ite_eq_left e]; omega)
  have h0 : inflow n l (av n η l) x = 0 := by
    rw [ite_eq_right hxne] at hno; omega
  -- the site `x` does not send anything
  have hx0 : av n η l x = 0 := by
    have hu1 : Stab n η l (Function.update (av n η l) x 0) := by
      have hul : ∀ y, Function.update (av n η l) x 0 y ≤ av n η l y := by
        intro y
        rw [Function.update_apply]
        split_ifs
        exacts [Nat.zero_le _, le_rfl]
      refine ⟨fun y hy => ?_, fun y => ?_, fun y hy1 hy2 => ?_⟩
      · exact Nat.le_zero.1 ((hul y).trans (hS.1 y hy).le)
      · rw [Function.update_apply]
        split_ifs
        exacts [Even.zero, hS.2.1 y]
      · have hi := inflow_mono (n : ℤ) l (x := y) (hul (y - 1)) (hul (y + 1))
        by_cases hy : y = x
        · rw [hy] at hi ⊢
          unfold final
          rw [Function.update_self, ite_eq_right hxne]
          have := occ_le η x
          omega
        · have := hS.2.2 y hy1 hy2
          unfold final at this ⊢
          rw [Function.update_of_ne hy]
          omega
    have h5 : av n η l x ≤ Function.update (av n η l) x 0 x := hle _ hu1 x
    rw [Function.update_self] at h5
    exact Nat.le_zero.1 h5
  -- so nothing to the right of `x` need move
  set w : ℤ → ℕ := fun y => if y < x then av n η l y else 0 with hw
  have hwle : ∀ y, w y ≤ av n η l y := by
    intro y
    simp only [hw]
    split_ifs
    exacts [le_rfl, Nat.zero_le _]
  have hwS : Stab n η l w := by
    refine ⟨fun y hy => ?_, fun y => ?_, fun y hy1 hy2 => ?_⟩
    · exact Nat.le_zero.1 ((hwle y).trans (hS.1 y hy).le)
    · simp only [hw]
      split_ifs
      exacts [hS.2.1 y, Even.zero]
    · have hocc := occ_le η y
      by_cases hy : y < x
      · have hi := inflow_mono (n : ℤ) l (x := y) (hwle (y - 1)) (hwle (y + 1))
        have := hS.2.2 y hy1 hy2
        have e : w y = av n η l y := ite_eq_left hy
        unfold final at this ⊢
        rw [e]; omega
      · have e : w y = 0 := ite_eq_right hy
        rcases eq_or_lt_of_le (not_lt.1 hy) with rfl | hy'
        · have hi := inflow_mono (n : ℤ) l (x := x) (hwle (x - 1)) (hwle (x + 1))
          unfold final
          rw [e, ite_eq_right hxne]; omega
        · have hi : inflow n l w y = 0 :=
            inflow_zero _ _ (ite_eq_right (by omega)) (ite_eq_right (by omega))
          have hy1' : y ≠ 1 := by omega
          unfold final
          rw [e, hi, ite_eq_right hy1']; omega
  have hav := hle w hwS
  have h2 : av n η l (x + 1 + 1) = 0 := by
    have : w (x + 1 + 1) = 0 := ite_eq_right (by omega)
    exact Nat.le_zero.1 ((hav _).trans this.le)
  have h3 : inflow n l (av n η l) (x + 1) = 0 := by
    unfold inflow
    rw [add_sub_cancel_right, rights_zero hx0, lefts_zero h2]
    simp
  rw [ite_eq_right (by omega : x + 1 ≠ 1), h3] at ha
  omega

/-! ### An arrival at `a` is decided left of `a` -/

/-- Departures which stabilize the sites `1, ..., a - 1`. -/
def Pre {n : ℕ} (a : ℤ) (η : Fin n → Bool) (l : Lists) (v : ℤ → ℕ) : Prop :=
  (∀ y, ¬ (1 ≤ y ∧ y < a) → v y = 0) ∧ (∀ y, Even (v y)) ∧
    ∀ y, 1 ≤ y → y < a → final (a - 1) η l v y ≤ 1

lemma arr_iff_pre {n : ℕ} {η : Fin n → Bool} {l : Lists} (h : ∃ u, Stab n η l u) (a : ℤ)
    (ha2 : 2 ≤ a) (han : a ≤ n) :
    Arr n η l a ↔ ∀ v, Pre a η l v → 1 ≤ rights l v (a - 1) := by
  obtain ⟨hS, hle⟩ := av_spec h
  have ha1 : a ≠ 1 := by omega
  unfold Arr
  rw [ite_eq_right ha1, zero_add]
  constructor
  · intro harr v hv
    by_contra hcon
    have hr : rights l v (a - 1) = 0 := by omega
    have hvS : Stab n η l v := by
      refine ⟨fun y hy => hv.1 y (by omega), hv.2.1, fun y hy1 hy2 => ?_⟩
      have hocc := occ_le η y
      by_cases hy : y < a
      · have e : inflow n l v y = inflow (a - 1) l v y := by
          unfold inflow
          congr 1
          · exact if_congr (by omega) rfl rfl
          · by_cases hy' : y + 1 < a
            · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
            · rw [lefts_zero (hv.1 (y + 1) (by omega))]
              simp
        have := hv.2.2 y hy1 hy
        unfold final at this ⊢
        rw [e]; exact this
      · have hvy : v y = 0 := hv.1 y (by omega)
        have hl : lefts l v (y + 1) = 0 := lefts_zero (hv.1 (y + 1) (by omega))
        have hr' : rights l v (y - 1) = 0 := by
          rcases eq_or_lt_of_le (not_lt.1 hy) with rfl | hy'
          · exact hr
          · exact rights_zero (hv.1 (y - 1) (by omega))
        have hi : inflow n l v y = 0 := by
          unfold inflow
          rw [hl, hr']
          simp
        have hy1' : y ≠ 1 := by omega
        unfold final
        rw [hvy, hi, ite_eq_right hy1']; omega
    have hav := hle v hvS
    have h1 : rights l (av n η l) (a - 1) = 0 :=
      Nat.le_zero.1 ((rights_mono (hav _)).trans hr.le)
    have h2 : lefts l (av n η l) (a + 1) = 0 :=
      lefts_zero (Nat.le_zero.1 ((hav _).trans (hv.1 (a + 1) (by omega)).le))
    unfold inflow at harr
    rw [h1, h2] at harr
    simp at harr
  · intro hall
    set v : ℤ → ℕ := fun y => if y < a then av n η l y else 0 with hv
    have hvle : ∀ y, v y ≤ av n η l y := by
      intro y
      simp only [hv]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    have hP : Pre a η l v := by
      refine ⟨fun y hy => ?_, fun y => ?_, fun y hy1 hy2 => ?_⟩
      · simp only [hv]
        split_ifs with h'
        · exact hS.1 y (by omega)
        · rfl
      · simp only [hv]
        split_ifs
        exacts [hS.2.1 y, Even.zero]
      · have hi : inflow (a - 1) l v y ≤ inflow n l (av n η l) y := by
          unfold inflow
          refine add_le_add ?_ ?_
          · by_cases h' : 1 ≤ y - 1 ∧ y - 1 ≤ a - 1
            · rw [ite_eq_left h', ite_eq_left (by omega : 1 ≤ y - 1 ∧ y - 1 ≤ (n : ℤ))]
              exact rights_mono (hvle _)
            · rw [ite_eq_right h']; exact Nat.zero_le _
          · by_cases h' : 1 ≤ y + 1 ∧ y + 1 ≤ a - 1
            · rw [ite_eq_left h', ite_eq_left (by omega : 1 ≤ y + 1 ∧ y + 1 ≤ (n : ℤ))]
              exact lefts_mono (hvle _)
            · rw [ite_eq_right h']; exact Nat.zero_le _
        have e : v y = av n η l y := ite_eq_left hy2
        have := hS.2.2 y hy1 (by omega)
        unfold final at this ⊢
        rw [e]; omega
    have h1 := hall v hP
    have e : rights l v (a - 1) = rights l (av n η l) (a - 1) := by
      have : v (a - 1) = av n η l (a - 1) := ite_eq_left (by omega)
      unfold rights
      rw [this]
    rw [e] at h1
    unfold inflow
    rw [ite_eq_left (by omega : 1 ≤ a - 1 ∧ a - 1 ≤ (n : ℤ))]
    omega

lemma rights_splice {a y : ℤ} (hy : y < a) (L r : Lists) (v : ℤ → ℕ) :
    rights (Av.splice a L r) v y = rights L v y := by
  unfold rights Av.splice
  rw [ite_eq_left hy]

lemma lefts_splice {a y : ℤ} (hy : y < a) (L r : Lists) (v : ℤ → ℕ) :
    lefts (Av.splice a L r) v y = lefts L v y := by
  unfold lefts Av.splice
  rw [ite_eq_left hy]

lemma pre_splice {n : ℕ} (a : ℤ) (η : Fin n → Bool) (L r : Lists) (v : ℤ → ℕ) :
    Pre a η (Av.splice a L r) v ↔ Pre a η L v := by
  have key : ∀ y, final (a - 1) η (Av.splice a L r) v y = final (a - 1) η L v y := by
    intro y
    have hi : inflow (a - 1) (Av.splice a L r) v y = inflow (a - 1) L v y := by
      unfold inflow
      congr 1
      · split_ifs with h
        · exact rights_splice (by omega) _ _ _
        · rfl
      · split_ifs with h
        · exact lefts_splice (by omega) _ _ _
        · rfl
    unfold final
    rw [hi]
  unfold Pre
  simp only [key]

/-! ### Fair lists stabilize -/

/-- The density of right steps at every site is one half. -/
def Nice (l : Lists) : Prop :=
  ∀ y : ℤ, Tendsto (fun m : ℕ => (rights l (fun _ => m) y : ℝ) / m) atTop (𝓝 (1 / 2))

lemma nice_splice (a : ℤ) {L r : Lists} (hL : Nice L) (hr : Nice r) : Nice (Av.splice a L r) := by
  intro y
  by_cases hy : y < a
  · simp only [rights_splice hy]
    exact hL y
  · have e : ∀ m : ℕ, rights (Av.splice a L r) (fun _ => m) y = rights r (fun _ => m) y := by
      intro m
      unfold rights Av.splice
      rw [ite_eq_right hy]
    simp only [e]
    exact hr y

noncomputable def coins : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => (coin (1 / 2)).toMeasure

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

instance : IsProbabilityMeasure fair :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ => coins))

lemma fair_eq : fair = Measure.infinitePi fun _ : ℤ => coins := rfl

lemma coins_nice :
    ∀ᵐ s ∂coins, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m,
      if s k = true then (1 : ℝ) else 0) / m) atTop (𝓝 (1 / 2)) := by
  set f : Bool → ℝ := fun b => if b = true then 1 else 0 with hf
  have hfm : Measurable f := measurable_of_finite _
  have hev : ∀ k : ℕ, MeasurePreserving (fun s : ℕ → Bool => s k) coins (coin (1 / 2)).toMeasure :=
    fun k => measurePreserving_eval_infinitePi (fun _ : ℕ => (coin (1 / 2)).toMeasure) k
  have hind : iIndepFun (fun k (s : ℕ → Bool) => f (s k)) coins :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (coin (1 / 2)).toMeasure) (X := fun _ => f)
      (fun _ => hfm)
  have hmap : ∀ k : ℕ, coins.map (fun s => f (s k)) = (coin (1 / 2)).toMeasure.map f := by
    intro k
    rw [← (hev k).map_eq, Measure.map_map hfm (hev k).measurable]
    rfl
  have hint : Integrable (fun s : ℕ → Bool => f (s 0)) coins := by
    refine Integrable.of_bound (hfm.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun s => ?_)
    simp only [hf]
    split_ifs <;> simp
  have hmean : ∫ s, f (s 0) ∂coins = 1 / 2 := by
    have h1 : ∫ b, f b ∂(coin (1 / 2)).toMeasure = ∫ s, f (s 0) ∂coins := by
      rw [← (hev 0).map_eq, integral_map (hev 0).measurable.aemeasurable
        hfm.aestronglyMeasurable]
    rw [← h1, PMF.integral_eq_sum, Fintype.sum_bool, LineAux.coin_half, LineAux.coin_half]
    simp [hf]
  have h := strong_law_ae_real (fun k (s : ℕ → Bool) => f (s k)) hint
    (fun i j hij => hind.indepFun hij)
    (fun k => ⟨(hfm.comp (measurable_pi_apply k)).aemeasurable,
      (hfm.comp (measurable_pi_apply 0)).aemeasurable, (hmap k).trans (hmap 0).symm⟩)
  rw [hmean] at h
  exact h

lemma fair_nice : ∀ᵐ l ∂fair, Nice l := by
  unfold Nice
  rw [ae_all_iff]
  intro y
  have hev : MeasurePreserving (fun l : Lists => l y) fair coins := by
    rw [fair_eq]
    exact measurePreserving_eval_infinitePi (fun _ : ℤ => coins) y
  refine (hev.quasiMeasurePreserving.ae coins_nice).mono fun l hl => ?_
  have e : ∀ m : ℕ, (rights l (fun _ => m) y : ℝ)
      = ∑ k ∈ Finset.range m, if l y k = true then (1 : ℝ) else 0 := by
    intro m
    unfold rights
    rw [Finset.card_filter]
    push_cast
    rfl
  simp only [e]
  exact hl

lemma stab_exists {n : ℕ} (η : Fin n → Bool) {l : Lists} (hl : Nice l) : ∃ u, Stab n η l u := by
  set ε : ℝ := 1 / (4 * ((n : ℝ) + 1) ^ 2) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hev : ∀ y : ℤ, ∀ᶠ m : ℕ in atTop,
      (rights l (fun _ => m) y : ℝ) ≤ (1 / 2 + ε) * m ∧
        (lefts l (fun _ => m) y : ℝ) ≤ (1 / 2 + ε) * m := by
    intro y
    have h1 := (hl y).eventually_lt_const (u := 1 / 2 + ε) (by linarith)
    have h2 := (hl y).eventually_const_lt (u := 1 / 2 - ε) (by linarith)
    filter_upwards [h1, h2, eventually_ge_atTop 1] with m h1 h2 hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_lt_iff₀ hm0] at h1
    rw [lt_div_iff₀ hm0] at h2
    have hsum : rights l (fun _ => m) y + lefts l (fun _ => m) y = m := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range m)
        (fun k => l y k = true)
      simp only [Bool.not_eq_true, Finset.card_range] at h
      exact h
    have hsum' : (rights l (fun _ => m) y : ℝ) + (lefts l (fun _ => m) y : ℝ) = m := by
      exact_mod_cast hsum
    exact ⟨h1.le, by linarith⟩
  have hall : ∀ᶠ m : ℕ in atTop, ∀ y ∈ Finset.Icc 1 (n : ℤ),
      (rights l (fun _ => m) y : ℝ) ≤ (1 / 2 + ε) * m ∧
        (lefts l (fun _ => m) y : ℝ) ≤ (1 / 2 + ε) * m :=
    (Finset.eventually_all _).2 fun y _ => hev y
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  set K : ℕ := N + 2 with hK
  set u : ℤ → ℕ := fun y => 2 * ((K : ℤ) * (y * ((n : ℤ) + 1 - y))).toNat with hu
  have hK0 : (0 : ℤ) ≤ K := Int.natCast_nonneg _
  have huval : ∀ y : ℤ, 0 ≤ y → y ≤ (n : ℤ) + 1 →
      (u y : ℝ) = 2 * K * ((y : ℝ) * ((n : ℝ) + 1 - y)) := by
    intro y h0 h1
    have h2 : (0 : ℤ) ≤ (K : ℤ) * (y * ((n : ℤ) + 1 - y)) :=
      mul_nonneg hK0 (mul_nonneg h0 (by omega))
    have h3 : (u y : ℤ) = 2 * ((K : ℤ) * (y * ((n : ℤ) + 1 - y))) := by
      simp only [hu]
      rw [Nat.cast_mul, Int.toNat_of_nonneg h2]
      rfl
    have h4 : ((u y : ℤ) : ℝ) = ((2 * ((K : ℤ) * (y * ((n : ℤ) + 1 - y))) : ℤ) : ℝ) := by
      rw [h3]
    push_cast at h4
    rw [h4]; ring
  have husupp : ∀ y, ¬ (1 ≤ y ∧ y ≤ (n : ℤ)) → u y = 0 := by
    intro y hy
    have h1 : y * ((n : ℤ) + 1 - y) ≤ 0 := by
      rcases le_or_gt y 0 with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h (by omega)
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (by omega)
    have h2 : (K : ℤ) * (y * ((n : ℤ) + 1 - y)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK0 h1
    simp only [hu, Int.toNat_of_nonpos h2, mul_zero]
  have huN : ∀ y, 1 ≤ y → y ≤ (n : ℤ) → N ≤ u y := by
    intro y h1 h2
    have h3 : (1 : ℤ) ≤ y * ((n : ℤ) + 1 - y) := one_le_mul_of_one_le_of_one_le h1 (by omega)
    have h4 : (K : ℤ) ≤ (K : ℤ) * (y * ((n : ℤ) + 1 - y)) := le_mul_of_one_le_right hK0 h3
    have h5 : K ≤ ((K : ℤ) * (y * ((n : ℤ) + 1 - y))).toNat := by omega
    simp only [hu]
    omega
  refine ⟨u, husupp, fun y => ⟨_, two_mul _⟩, fun x hx1 hxn => ?_⟩
  -- the particles which enter `x`
  have hin : (inflow n l u x : ℝ) ≤ (1 / 2 + ε) * ((u (x - 1) : ℝ) + u (x + 1)) := by
    have h0 : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
    have hr : ((if 1 ≤ x - 1 ∧ x - 1 ≤ (n : ℤ) then rights l u (x - 1) else 0 : ℕ) : ℝ)
        ≤ (1 / 2 + ε) * u (x - 1) := by
      split_ifs with h
      · exact ((hN _ (huN _ h.1 h.2)) (x - 1) (Finset.mem_Icc.2 h)).1
      · rw [Nat.cast_zero]; exact mul_nonneg h0 (Nat.cast_nonneg _)
    have hl' : ((if 1 ≤ x + 1 ∧ x + 1 ≤ (n : ℤ) then lefts l u (x + 1) else 0 : ℕ) : ℝ)
        ≤ (1 / 2 + ε) * u (x + 1) := by
      split_ifs with h
      · exact ((hN _ (huN _ h.1 h.2)) (x + 1) (Finset.mem_Icc.2 h)).2
      · rw [Nat.cast_zero]; exact mul_nonneg h0 (Nat.cast_nonneg _)
    unfold inflow
    rw [Nat.cast_add, mul_add]
    exact add_le_add hr hl'
  have hgap : (inflow n l u x : ℝ) + 2 ≤ u x := by
    rw [huval (x - 1) (by omega) (by omega), huval (x + 1) (by omega) (by omega)] at hin
    rw [huval x (by omega) (by omega)]
    set F : ℝ := (x : ℝ) * ((n : ℝ) + 1 - x) with hF
    have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    have hxn' : (x : ℝ) ≤ n := by exact_mod_cast hxn
    have hF1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hx1' (by linarith)
    have hFn : F ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have hεF : 4 * ε * F ≤ 1 := by
      have : 4 * ε * ((n : ℝ) + 1) ^ 2 = 1 := by
        rw [hε]; field_simp
      calc 4 * ε * F ≤ 4 * ε * ((n : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hFn (by positivity)
        _ = 1 := this
    have e : 2 * (K : ℝ) * (((x - 1 : ℤ) : ℝ) * ((n : ℝ) + 1 - ((x - 1 : ℤ) : ℝ)))
        + 2 * K * (((x + 1 : ℤ) : ℝ) * ((n : ℝ) + 1 - ((x + 1 : ℤ) : ℝ)))
        = 2 * K * (2 * F - 2) := by
      rw [hF]; push_cast; ring
    rw [e] at hin
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
    have hK0' : (0 : ℝ) ≤ K := by positivity
    have h5 := mul_le_mul_of_nonneg_left hεF hK0'
    have h6 : 0 ≤ (K : ℝ) * ε := mul_nonneg hK0' hε0.le
    have h7 : (1 / 2 + ε) * (2 * K * (2 * F - 2)) ≤ 2 * K * F - 2 := by
      nlinarith
    linarith
  have hgapN : inflow n l u x + 2 ≤ u x := by exact_mod_cast hgap
  have hocc := occ_le η x
  unfold final
  split_ifs <;> omega

/-! ### The law of the terminal configuration -/

lemma stat_bits (n : ℕ) : Stationary (parityBits (V := Fin n)) :=
  (BitLawsStationary_holds (Fin n)).2

lemma measurable_eta (n : ℕ) :
    Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).eta ω 1 := by
  have hz : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).zsol ω 1 :=
    (AllMeasurable_holds (lineZ n)).2.2.1 1
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun b => ?_
  have e : (fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).eta ω 1 i) ⁻¹' {b}
      = ⋃ k : ℤ, {ω | (lineZ n).zsol ω 1 i = k} ∩ {ω | ω.2 i k = b} := by
    ext ω
    simp [Net.eta]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact ((measurable_pi_apply i).comp hz) (measurableSet_singleton k)
  · have h : Measurable fun ω : Env (fun _ : Fin n => Bool) => (ω.2 i k : Bool) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
    exact h (measurableSet_singleton b)

lemma lawF_prob (n : ℕ) : IsProbabilityMeasure ((lineZ n).lawF parityBits) := by
  obtain ⟨hdet, hF, -⟩ := (SelectionProb_holds (net := lineZ n) (ν := parityBits))
    (stat_bits n) (LineAux.transient_lineZ n)
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := (stat_bits n).prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((lineZ n).law parityBits) := by unfold Net.law; infer_instance
  unfold Net.lawF
  refine cond_isProbabilityMeasure ?_
  rw [hF]
  exact (ENNReal.ofReal_pos.2 hdet).ne'

lemma pile_prob (n : ℕ) : IsProbabilityMeasure (pile n) := by
  have := lawF_prob n
  unfold pile Net.stat
  exact (Measure.isProbabilityMeasure_map_iff (measurable_eta n).aemeasurable).2 this

/-! ### The current bits and the unused directions -/

/-- The directions not yet used by the network. -/
def future {n : ℕ} (ω : Env fun _ : Fin n => Bool) : Fin n → ℕ → Bool := fun i k => ω.1 i (k + 1)

/-- The current occupation. -/
def now {n : ℕ} (ω : Env fun _ : Fin n => Bool) : Fin n → Bool := fun i => ω.2 i 0

lemma measurable_future (n : ℕ) : Measurable (future (n := n)) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)

lemma measurable_now (n : ℕ) : Measurable (now (n := n)) :=
  measurable_pi_iff.2 fun i =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)

/-- A part of a family of independent coins. -/
lemma coins_shift :
    (Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure).map
      (fun s (k : ℕ) => s (k + 1)) = coins := by
  set μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure with hμ
  have h1 : iIndepFun (fun (k : ℤ) (s : ℤ → Bool) => s k) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ => (coin (1 / 2)).toMeasure) (X := fun _ b => b)
      (fun _ => measurable_id)
  have h2 := h1.precomp (g := fun k : ℕ => (k : ℤ) + 1) (fun a b h => by simpa using h)
  have h3 := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun (k : ℕ) (s : ℤ → Bool) => s (k + 1)) (P := μ)
    (fun k => measurable_pi_apply _)).1 h2
  rw [h3]
  unfold coins
  congr 1
  funext k
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => (coin (1 / 2)).toMeasure)
    ((k : ℤ) + 1)).map_eq

lemma law_future (n : ℕ) :
    ((lineZ n).law parityBits).map future = Measure.pi fun _ : Fin n => coins := by
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := (stat_bits n).prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  set g : (Fin n → ℤ → Bool) → (Fin n → ℕ → Bool) := fun e i k => e i (k + 1) with hg
  have hgm : Measurable g := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have e : future (n := n) = g ∘ Prod.fst := rfl
  have hfst : ((lineZ n).law parityBits).map Prod.fst = (lineZ n).dirLaw := by
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [e, ← Measure.map_map hgm measurable_fst, hfst]
  have hd : (lineZ n).dirLaw = Measure.pi fun _ : Fin n =>
      Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure := by
    unfold Net.dirLaw
    rw [Measure.infinitePi_eq_pi]
    rfl
  rw [hd]
  have hsm : Measurable fun (s : ℤ → Bool) (k : ℕ) => s (k + 1) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  have : ∀ _ : Fin n, SigmaFinite
      ((Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure).map
        fun (s : ℤ → Bool) (k : ℕ) => s (k + 1)) := fun _ => by
    rw [coins_shift]; infer_instance
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin n => Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure)
    (f := fun _ (s : ℤ → Bool) (k : ℕ) => s (k + 1)) (fun _ => hsm.aemeasurable)
  simp only [coins_shift] at h
  exact h

/-- Under the second conditioned law the current occupation has the law `π_n` and is independent of
the unused directions, which are fair. -/
lemma law_now_future (n : ℕ) :
    ((lineZ n).lawG parityBits).map (fun ω => (now ω, future ω))
      = (pile n).prod (Measure.pi fun _ : Fin n => coins) := by
  have hstat := stat_bits n
  have htr := LineAux.transient_lineZ n
  have hmeas : AllMeasurable (lineZ n) := AllMeasurable_holds (lineZ n)
  have hsel : SelectionProb (lineZ n) parityBits := SelectionProb_holds
  have hFprob := lawF_prob n
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := hstat.prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((lineZ n).law parityBits) := by unfold Net.law; infer_instance
  have hshift : ((lineZ n).lawF parityBits).map ((lineZ n).Phi 1) = (lineZ n).lawG parityBits :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (lineZ n) parityBits) hmeas
      hstat htr 1
  have hGprob : IsProbabilityMeasure ((lineZ n).lawG parityBits) := by
    obtain ⟨hdet, -, hG⟩ := hsel hstat htr
    unfold Net.lawG
    refine cond_isProbabilityMeasure ?_
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  obtain ⟨hind, hmap⟩ := FreshDirections_holds (lineZ n) parityBits hsel hmeas hstat htr
    (lineZ n).Gev (by simp)
  have hind' : IndepFun (now (n := n)) future ((lineZ n).lawG parityBits) := by
    have hm : Measurable fun q : (Fin n → ℕ → Bool) × Bits (Fin n) => fun i => q.2 i 0 :=
      measurable_pi_iff.2 fun i =>
        (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (hind.comp measurable_id hm).symm
  have hfut : ((lineZ n).lawG parityBits).map future = Measure.pi fun _ : Fin n => coins := by
    rw [← law_future n]
    exact hmap
  have hnow : ((lineZ n).lawG parityBits).map now = pile n := by
    have hPhi : Measurable ((lineZ n).Phi 1) :=
      (Bij.measure_inter_preimage_Phi (net := lineZ n) (ν := parityBits) CountCocycle_holds
        (ShiftsPreserve_holds (lineZ n) parityBits) hmeas hstat htr 1).1
    rw [← hshift, Measure.map_map (measurable_now n) hPhi]
    have e : now ∘ (lineZ n).Phi 1 = fun ω => (lineZ n).eta ω 1 := by
      funext ω i
      show ω.2 i ((lineZ n).zsol ω 1 i + 0) = ω.2 i ((lineZ n).zsol ω 1 i)
      rw [add_zero]
    rw [e]
    rfl
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_now n).aemeasurable
    (measurable_future n).aemeasurable).1 hind', hnow, hfut]

/-! ### The avalanche as departures of the network -/

/-- Lists on `ℤ` from lists on the sites `1, ..., n`. -/
def ext {n : ℕ} (m : Fin n → ℕ → Bool) : Lists := fun x k =>
  if h : 1 ≤ x ∧ x ≤ (n : ℤ) then m ⟨(x - 1).toNat, by omega⟩ k else false

/-- The lists on the sites `1, ..., n`. -/
def restr (n : ℕ) (l : Lists) : Fin n → ℕ → Bool := fun i k => l ((i.1 : ℤ) + 1) k

lemma ext_apply {n : ℕ} (m : Fin n → ℕ → Bool) (i : Fin n) (k : ℕ) :
    ext m ((i.1 : ℤ) + 1) k = m i k := by
  have h : 1 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 ≤ (n : ℤ) := by have := i.2; omega
  unfold ext
  rw [dite_eq_left h]
  congr
  omega

lemma stab_congr {n : ℕ} (η : Fin n → Bool) {l l' : Lists}
    (h : ∀ y : ℤ, 1 ≤ y → y ≤ (n : ℤ) → l y = l' y) (u : ℤ → ℕ) :
    Stab n η l u ↔ Stab n η l' u := by
  have key : ∀ x, final n η l u x = final n η l' u x := by
    intro x
    have hi : inflow n l u x = inflow n l' u x := by
      unfold inflow
      congr 1
      · split_ifs with h1
        · unfold rights; rw [h _ h1.1 h1.2]
        · rfl
      · split_ifs with h1
        · unfold lefts; rw [h _ h1.1 h1.2]
        · rfl
    unfold final
    rw [hi]
  unfold Stab
  simp only [key]

lemma av_ext {n : ℕ} (η : Fin n → Bool) (l : Lists) : av n η (ext (restr n l)) = av n η l := by
  have h : ∀ y : ℤ, 1 ≤ y → y ≤ (n : ℤ) → ext (restr n l) y = l y := by
    intro y h1 h2
    funext k
    unfold ext restr
    rw [dite_eq_left ⟨h1, h2⟩]
    congr 1
    simp only
    omega
  funext x
  unfold av
  simp only [stab_congr η h]

lemma measurable_av_ext {n : ℕ} (x : ℤ) :
    Measurable fun q : (Fin n → Bool) × (Fin n → ℕ → Bool) => av n q.1 (ext q.2) x := by
  -- departures vectors supported on the interval
  set vec : (Fin n → ℕ) → ℤ → ℕ := fun v y =>
    if h : 1 ≤ y ∧ y ≤ (n : ℤ) then v ⟨(y - 1).toNat, by omega⟩ else 0 with hvec
  have hsur : ∀ (η : Fin n → Bool) (l : Lists) u, Stab n η l u → ∃ v, vec v = u := by
    intro η l u hu
    refine ⟨fun i => u ((i.1 : ℤ) + 1), funext fun y => ?_⟩
    by_cases h : 1 ≤ y ∧ y ≤ (n : ℤ)
    · simp only [hvec, dite_eq_left h]
      congr 1
      omega
    · simp only [hvec, dite_eq_right h]
      exact (hu.1 y h).symm
  have hext : ∀ (y : ℤ) (k : ℕ), Measurable fun m : Fin n → ℕ → Bool => ext m y k := by
    intro y k
    by_cases h : 1 ≤ y ∧ y ≤ (n : ℤ)
    · simp only [ext, dite_eq_left h]
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · simp only [ext, dite_eq_right h]
      exact measurable_const
  have hcount : ∀ (b : Bool) (u : ℤ → ℕ) (y : ℤ), Measurable fun m : Fin n → ℕ → Bool =>
      ((Finset.range (u y)).filter fun k => ext m y k = b).card := by
    intro b u y
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
    exact (hext y k) (measurableSet_singleton b)
  have hin : ∀ (u : ℤ → ℕ) (y : ℤ), Measurable fun m : Fin n → ℕ → Bool =>
      inflow n (ext m) u y := by
    intro u y
    unfold inflow rights lefts
    refine Measurable.add ?_ ?_
    · split_ifs
      exacts [hcount true u _, measurable_const]
    · split_ifs
      exacts [hcount false u _, measurable_const]
  have hstab : ∀ (η : Fin n → Bool) (u : ℤ → ℕ),
      MeasurableSet {m : Fin n → ℕ → Bool | Stab n η (ext m) u} := by
    intro η u
    have h3 : MeasurableSet (⋂ y : ℤ, ⋂ _ : 1 ≤ y, ⋂ _ : y ≤ (n : ℤ),
        {m : Fin n → ℕ → Bool | final n η (ext m) u y ≤ 1}) := by
      refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => ?_
      have hf : Measurable fun m : Fin n → ℕ → Bool => final n η (ext m) u y := by
        unfold final
        exact ((measurable_const.add ((measurable_of_countable (fun k : ℕ => (k : ℤ))).comp
          (hin u y))).sub measurable_const)
      exact hf measurableSet_Iic
    have e : {m : Fin n → ℕ → Bool | Stab n η (ext m) u}
        = {_m | (∀ x, ¬ (1 ≤ x ∧ x ≤ (n : ℤ)) → u x = 0) ∧ ∀ x, Even (u x)}
          ∩ ⋂ y : ℤ, ⋂ _ : 1 ≤ y, ⋂ _ : y ≤ (n : ℤ),
              {m : Fin n → ℕ → Bool | final n η (ext m) u y ≤ 1} := by
      ext m
      simp only [Stab, Set.mem_inter_iff, Set.mem_iInter]
      exact and_assoc.symm
    rw [e]
    exact (MeasurableSet.const _).inter h3
  have hP : ∀ (η : Fin n → Bool) (k : ℕ),
      MeasurableSet {m : Fin n → ℕ → Bool | ∃ u, Stab n η (ext m) u ∧ u x = k} := by
    intro η k
    have e : {m : Fin n → ℕ → Bool | ∃ u, Stab n η (ext m) u ∧ u x = k}
        = ⋃ v : Fin n → ℕ, {m | Stab n η (ext m) (vec v)} ∩ {_m | vec v x = k} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨u, hu, hk⟩
        obtain ⟨v, rfl⟩ := hsur η _ u hu
        exact ⟨v, hu, hk⟩
      · rintro ⟨v, hv, hk⟩
        exact ⟨_, hv, hk⟩
    rw [e]
    exact MeasurableSet.iUnion fun v => (hstab η _).inter (MeasurableSet.const _)
  have hav : ∀ η : Fin n → Bool, Measurable fun m : Fin n → ℕ → Bool => av n η (ext m) x := by
    intro η
    refine measurable_to_countable' fun k => ?_
    have e : (fun m : Fin n → ℕ → Bool => av n η (ext m) x) ⁻¹' {k}
        = ({m | ∃ u, Stab n η (ext m) u ∧ u x = k}
              ∩ ⋂ j : ℕ, ⋂ _ : j < k, {m | ∃ u, Stab n η (ext m) u ∧ u x = j}ᶜ)
          ∪ ({_m | k = 0} ∩ ⋂ j : ℕ, {m | ∃ u, Stab n η (ext m) u ∧ u x = j}ᶜ) := by
      ext m
      set S : Set ℕ := {j | ∃ u, Stab n η (ext m) u ∧ u x = j} with hS
      have h1 : av n η (ext m) x = sInf S := rfl
      have h2 : ∀ j, (∃ u, Stab n η (ext m) u ∧ u x = j) ↔ j ∈ S := fun j => Iff.rfl
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, h1, h2]
      constructor
      · intro h
        rcases S.eq_empty_or_nonempty with h0 | h0
        · right
          rw [h0, Nat.sInf_empty] at h
          exact ⟨h.symm, fun j => by rw [h0]; exact Set.notMem_empty j⟩
        · left
          subst h
          exact ⟨Nat.sInf_mem h0, fun j hj => Nat.notMem_of_lt_sInf hj⟩
      · rintro (⟨hk, hlt⟩ | ⟨hk, hno⟩)
        · refine le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k, hk⟩ fun j hj => ?_)
          exact not_lt.1 fun h => hlt j h hj
        · have h0 : S = ∅ := Set.eq_empty_of_forall_notMem hno
          rw [h0, Nat.sInf_empty, hk]
    rw [e]
    refine MeasurableSet.union (MeasurableSet.inter (hP η k) ?_)
      (MeasurableSet.inter (MeasurableSet.const _) ?_)
    · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hP η j).compl
    · exact MeasurableSet.iInter fun j => (hP η j).compl
  refine measurable_to_countable' fun k => ?_
  have e : (fun q : (Fin n → Bool) × (Fin n → ℕ → Bool) => av n q.1 (ext q.2) x) ⁻¹' {k}
      = ⋃ η : Fin n → Bool, {η} ×ˢ ((fun m => av n η (ext m) x) ⁻¹' {k}) := by
    ext ⟨η, m⟩
    simp
  rw [e]
  exact MeasurableSet.iUnion fun η =>
    (measurableSet_singleton η).prod (hav η (measurableSet_singleton k))

lemma count_nat {α : Type*} (s : ℤ → α) (S : Set α) (m : ℕ) :
    ArwStacks.count s S m = ((Finset.range m).filter fun k : ℕ => s (k + 1) ∈ S).card := by
  have h0 : Finset.Ioc (m : ℤ) 0 = ∅ := Finset.Ioc_eq_empty (by omega)
  unfold ArwStacks.count
  rw [h0, Finset.sum_empty, sub_zero, Finset.card_filter]
  push_cast
  refine Finset.sum_nbij' (fun k : ℤ => (k - 1).toNat) (fun k : ℕ => (k : ℤ) + 1)
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k _ => ?_) (fun k hk => ?_)
  · rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hk
    rw [Finset.mem_Ioc]; omega
  · rw [Finset.mem_Ioc] at hk
    omega
  · omega
  · rw [Finset.mem_Ioc] at hk
    have : (((k - 1).toNat : ℕ) : ℤ) + 1 = k := by omega
    rw [this]

/-- A vector on the sites of the network as departures on `ℤ`. -/
def onZ {n : ℕ} (y : Fin n → ℤ) : ℤ → ℕ := fun x =>
  if h : 1 ≤ x ∧ x ≤ (n : ℤ) then (y ⟨(x - 1).toNat, by omega⟩).toNat else 0

lemma onZ_apply {n : ℕ} (y : Fin n → ℤ) (i : Fin n) : onZ y ((i.1 : ℤ) + 1) = (y i).toNat := by
  have h : 1 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 ≤ (n : ℤ) := by have := i.2; omega
  unfold onZ
  rw [dite_eq_left h]
  congr
  omega

lemma onZ_out {n : ℕ} (y : Fin n → ℤ) (x : ℤ) (h : ¬ (1 ≤ x ∧ x ≤ (n : ℤ))) : onZ y x = 0 :=
  dite_eq_right h

/-- The particles which the network moves to `j`. -/
lemma arr_eq {n : ℕ} (e : Fin n → ℤ → Bool) (m : Fin n → ℕ → Bool)
    (hm : ∀ i k, m i k = e i (k + 1)) (y : Fin n → ℤ) (hy : ∀ i, 0 ≤ y i) (j : Fin n) :
    (lineZ n).arr e y j = (inflow n (ext m) (onZ y) ((j.1 : ℤ) + 1) : ℤ) := by
  have hcount : ∀ (b : Bool) (i : Fin n), ArwStacks.count (e i) {b} (y i)
      = (((Finset.range (onZ y ((i.1 : ℤ) + 1))).filter
          fun k => ext m ((i.1 : ℤ) + 1) k = b).card : ℤ) := by
    intro b i
    have h1 : y i = (((y i).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (hy i)).symm
    conv_lhs => rw [h1, count_nat]
    rw [onZ_apply]
    simp only [ext_apply, hm, Set.mem_singleton_iff]
  have hterm : ∀ i : Fin n, ArwStacks.count (e i) {a | (lineZ n).head i a = some j} (y i)
      = (if i.1 + 1 = j.1 then (rights (ext m) (onZ y) ((i.1 : ℤ) + 1) : ℤ) else 0)
        + (if i.1 = j.1 + 1 then (lefts (ext m) (onZ y) ((i.1 : ℤ) + 1) : ℤ) else 0) := by
    intro i
    have ht : ((lineZ n).head i true = some j) ↔ i.1 + 1 = j.1 := by
      simp only [lineZ, Bool.cond_true]
      split
      · rw [Option.some_inj, Fin.ext_iff]
      · have := j.2
        simp only [reduceCtorEq, false_iff]; omega
    have hf : ((lineZ n).head i false = some j) ↔ i.1 = j.1 + 1 := by
      simp only [lineZ, Bool.cond_false]
      split
      · simp only [reduceCtorEq, false_iff]; omega
      · rw [Option.some_inj, Fin.ext_iff]; simp only []; omega
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ i.1 = j.1 + 1 := by omega
      have hs : {a | (lineZ n).head i a = some j} = {true} := by
        ext a
        cases a
        · simp [hf, h2]
        · simp [ht, h1]
      rw [hs, ite_eq_left h1, ite_eq_right h2, add_zero, hcount]
      rfl
    · by_cases h2 : i.1 = j.1 + 1
      · have hs : {a | (lineZ n).head i a = some j} = {false} := by
          ext a
          cases a
          · simp [hf, h2]
          · simp [ht, h1]
        rw [hs, ite_eq_right h1, ite_eq_left h2, zero_add, hcount]
        rfl
      · have hs : {a | (lineZ n).head i a = some j} = ∅ := by
          ext a
          cases a
          · simp [hf, h2]
          · simp [ht, h1]
        rw [hs, ite_eq_right h1, ite_eq_right h2, add_zero]
        unfold ArwStacks.count
        simp
  unfold Net.arr
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
  unfold inflow
  rw [Nat.cast_add]
  have hj := j.2
  congr 1
  · by_cases h : 1 ≤ j.1
    · have e1 : ∀ i : Fin n, (i.1 + 1 = j.1) = (i.1 = j.1 - 1) := fun i =>
        propext (by omega)
      simp only [e1]
      have h3 := LineAux.sum_ite_val (m := n)
        (fun k => ((rights (ext m) (onZ y) ((k : ℤ) + 1) : ℕ) : ℝ)) (j.1 - 1)
      rw [ite_eq_left (by omega : j.1 - 1 < n)] at h3
      rw [ite_eq_left (by omega : 1 ≤ (j.1 : ℤ) + 1 - 1 ∧ (j.1 : ℤ) + 1 - 1 ≤ (n : ℤ))]
      have h4 : (((j.1 - 1 : ℕ) : ℤ) + 1) = (j.1 : ℤ) + 1 - 1 := by omega
      rw [h4] at h3
      exact_mod_cast h3
    · rw [ite_eq_right (by omega : ¬ (1 ≤ (j.1 : ℤ) + 1 - 1 ∧ (j.1 : ℤ) + 1 - 1 ≤ (n : ℤ))),
        Nat.cast_zero]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  · have h3 := LineAux.sum_ite_val (m := n)
      (fun k => ((lefts (ext m) (onZ y) ((k : ℤ) + 1) : ℕ) : ℝ)) (j.1 + 1)
    have h4 : (((j.1 + 1 : ℕ) : ℤ) + 1) = (j.1 : ℤ) + 1 + 1 := by push_cast; ring
    rw [h4] at h3
    by_cases h : j.1 + 1 < n
    · rw [ite_eq_left h] at h3
      rw [ite_eq_left (by omega : 1 ≤ (j.1 : ℤ) + 1 + 1 ∧ (j.1 : ℤ) + 1 + 1 ≤ (n : ℤ))]
      exact_mod_cast h3
    · rw [ite_eq_right h] at h3
      rw [ite_eq_right (by omega : ¬ (1 ≤ (j.1 : ℤ) + 1 + 1 ∧ (j.1 : ℤ) + 1 + 1 ≤ (n : ℤ))),
        Nat.cast_zero]
      exact_mod_cast h3

lemma occ_apply {n : ℕ} (η : Fin n → Bool) (i : Fin n) :
    occ η ((i.1 : ℤ) + 1) = cond (η i) 1 0 := by
  have h : 1 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 ≤ (n : ℤ) := by have := i.2; omega
  unfold occ
  rw [dite_eq_left h]
  congr
  omega

/-- For alternating bits the departures after `w` arrivals are the even part of `w` plus the current
occupation. -/
lemma dL_parity {n : ℕ} (b : Bits (Fin n)) (hb : ∀ i k, b i k = xor (b i 0) (decide (Odd k)))
    (w : Fin n → ℤ) (i : Fin n) : dL b w i = 2 * ((w i + cond (b i 0) 1 0) / 2) := by
  have e : dL b w i = w i - (if b i (w i) then 1 else 0) + (if b i 0 then 1 else 0) := by
    simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
    ring
  rw [e, hb i (w i)]
  rcases Int.even_or_odd (w i) with h | h
  · have h' : ¬ Odd (w i) := Int.not_odd_iff_even.2 h
    rw [Int.even_iff] at h
    cases b i 0 <;> simp [h'] <;> omega
  · have h' := h
    rw [Int.odd_iff] at h
    cases b i 0 <;> simp [h'] <;> omega

/-- The avalanche from the current occupation on the unused directions is the vector of departures
of the network after one more particle at the first site. -/
lemma av_eq_dL {n : ℕ} (ω : Env fun _ : Fin n => Bool)
    (hb : ∀ i k, ω.2 i k = xor (ω.2 i 0) (decide (Odd k)))
    (hex : ∃ z, IsLeast {z | src n 1 ≤ (lineZ n).H ω z} z) (hG : ω ∈ (lineZ n).Gev)
    (i : Fin n) :
    (av n (now ω) (ext (future ω)) ((i.1 : ℤ) + 1) : ℤ)
      = dL ω.2 ((lineZ n).zL ω (src n 1)) i := by
  set t : Fin n → ℤ := src n 1 with ht
  set z := (lineZ n).zL ω t with hz
  set l := ext (future ω) with hl
  have hzl : IsLeast {z | t ≤ (lineZ n).H ω z} z := by
    have e : z = hex.choose := by
      rw [hz]
      exact dite_eq_left hex
    rw [e]
    exact hex.choose_spec
  have ht0 : (0 : Fin n → ℤ) ≤ t := by
    intro j
    simp only [ht, src, Pi.zero_apply]
    split_ifs <;> omega
  have hz0 : 0 ≤ z :=
    (LeastMonotone_holds (lineZ n) ω 0 t 0 z ht0).2.2 (ZeroAtZero_holds (lineZ n) ω hG) hzl
  have hdL : ∀ (w : Fin n → ℤ), 0 ≤ w → ∀ j, 0 ≤ dL ω.2 w j := by
    intro w hw j
    rw [dL_parity ω.2 hb]
    have := hw j
    simp only [Pi.zero_apply] at this
    cases ω.2 j 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  have hsrc : ∀ j : Fin n, (if (j.1 : ℤ) + 1 = 1 then 1 else 0) = t j := by
    intro j
    simp only [ht, src]
    exact if_congr (by omega) rfl rfl
  have harr : ∀ w : Fin n → ℤ, 0 ≤ w → ∀ j : Fin n,
      (lineZ n).arr ω.1 (dL ω.2 w) j
        = (inflow n l (onZ (dL ω.2 w)) ((j.1 : ℤ) + 1) : ℤ) :=
    fun w hw j => arr_eq ω.1 (future ω) (fun _ _ => rfl) _ (hdL w hw) j
  -- the departures of the least solution stabilize
  have hstar : Stab n (now ω) l (onZ (dL ω.2 z)) := by
    refine ⟨onZ_out _, fun x => ?_, fun x hx1 hxn => ?_⟩
    · unfold onZ
      split_ifs with h
      · rw [dL_parity ω.2 hb]
        refine ⟨((z ⟨(x - 1).toNat, by omega⟩ + cond (ω.2 ⟨(x - 1).toNat, by omega⟩ 0) 1 0)
          / 2).toNat, ?_⟩
        have := hz0 ⟨(x - 1).toNat, by omega⟩
        simp only [Pi.zero_apply] at this
        cases ω.2 ⟨(x - 1).toNat, by omega⟩ 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
      · exact Even.zero
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, x = (j.1 : ℤ) + 1 :=
        ⟨⟨(x - 1).toNat, by omega⟩, by simp only; omega⟩
      have h1 := hzl.1 j
      simp only [Net.H, Pi.sub_apply] at h1
      rw [harr z hz0 j] at h1
      have h2 := hdL z hz0 j
      unfold final
      rw [occ_apply, hsrc, onZ_apply, Int.toNat_of_nonneg h2, dL_parity ω.2 hb]
      unfold now
      cases ω.2 j 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  -- and they are below any other stabilizing vector
  have hmin : ∀ u, Stab n (now ω) l u → onZ (dL ω.2 z) ≤ u := by
    intro u hu x
    set w : Fin n → ℤ := fun j => t j + (inflow n l u ((j.1 : ℤ) + 1) : ℤ) with hw
    have hw0 : 0 ≤ w := fun j => by
      have := ht0 j
      simp only [Pi.zero_apply] at this ⊢
      simp only [hw]
      omega
    have hwu : ∀ j : Fin n, dL ω.2 w j ≤ (u ((j.1 : ℤ) + 1) : ℤ) := by
      intro j
      have hj := j.2
      have h1 := hu.2.2 ((j.1 : ℤ) + 1) (by omega) (by omega)
      unfold final at h1
      rw [occ_apply, hsrc] at h1
      obtain ⟨r, hr⟩ := hu.2.1 ((j.1 : ℤ) + 1)
      have h2 : w j = t j + (inflow n l u ((j.1 : ℤ) + 1) : ℤ) := rfl
      rw [dL_parity ω.2 hb]
      unfold now at h1
      revert h1
      cases ω.2 j 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> intro h1 <;> omega
    have huw : ∀ y, onZ (dL ω.2 w) y ≤ u y := by
      intro y
      by_cases h : 1 ≤ y ∧ y ≤ (n : ℤ)
      · obtain ⟨j, rfl⟩ : ∃ j : Fin n, y = (j.1 : ℤ) + 1 :=
          ⟨⟨(y - 1).toNat, by omega⟩, by simp only; omega⟩
        rw [onZ_apply]
        have := hwu j
        omega
      · rw [onZ_out _ _ h]; exact Nat.zero_le _
    have htw : t ≤ (lineZ n).H ω w := by
      intro j
      simp only [Net.H, Pi.sub_apply]
      rw [harr w hw0 j]
      have h1 := inflow_mono (n : ℤ) l (x := (j.1 : ℤ) + 1) (huw _) (huw _)
      have h2 : w j = t j + (inflow n l u ((j.1 : ℤ) + 1) : ℤ) := rfl
      omega
    have hzw : z ≤ w := hzl.2 htw
    by_cases h : 1 ≤ x ∧ x ≤ (n : ℤ)
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, x = (j.1 : ℤ) + 1 :=
        ⟨⟨(x - 1).toNat, by omega⟩, by simp only; omega⟩
      rw [onZ_apply]
      have h1 : dL ω.2 z j ≤ dL ω.2 w j := by
        rw [dL_parity ω.2 hb, dL_parity ω.2 hb]
        have h6 : z j ≤ w j := hzw j
        omega
      exact Int.toNat_le.2 (le_trans h1 (hwu j))
    · rw [onZ_out _ _ h]; exact Nat.zero_le _
  obtain ⟨hS, hle⟩ := av_spec ⟨_, hstar⟩
  have e : av n (now ω) l = onZ (dL ω.2 z) := le_antisymm (hle _ hstar) (hmin _ hS)
  rw [e, onZ_apply, Int.toNat_of_nonneg (hdL z hz0 i)]

/-! ### The mean -/

lemma ae_bits (n : ℕ) :
    ∀ᵐ b ∂parityBits (V := Fin n), ∀ i k, b i k = xor (b i 0) (decide (Odd k)) := by
  have hf : Measurable fun h : Fin n → Bool => fun i (k : ℤ) => xor (h i) (decide (Odd k)) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
      (measurable_of_finite fun c : Bool => xor c (decide (Odd k))).comp (measurable_pi_apply i)
  have hs : MeasurableSet
      {b : Bits (Fin n) | ∀ i k, b i k = xor (b i 0) (decide (Odd k))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
    have h1 : Measurable fun b : Bits (Fin n) => b i k :=
      (measurable_pi_apply k).comp (measurable_pi_apply i)
    have h2 : Measurable fun b : Bits (Fin n) => xor (b i 0) (decide (Odd k)) :=
      (measurable_of_finite fun c : Bool => xor c (decide (Odd k))).comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply i))
    exact measurableSet_eq_fun h1 h2
  unfold parityBits
  rw [ae_map_iff hf.aemeasurable hs]
  refine Eventually.of_forall fun h i k => ?_
  simp

lemma mean {n : ℕ} (x : ℤ) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    Integrable (fun p => (av n p.1 p.2 x : ℝ)) ((pile n).prod fair) ∧
    ∫ p, (av n p.1 p.2 x : ℝ) ∂(pile n).prod fair = 2 * ((n : ℝ) + 1 - x) / (n + 1) := by
  have hstat := stat_bits n
  have htr := LineAux.transient_lineZ n
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := hstat.prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((lineZ n).law parityBits) := by unfold Net.law; infer_instance
  have := pile_prob n
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, x = (i.1 : ℤ) + 1 :=
    ⟨⟨(x - 1).toNat, by omega⟩, by simp only; omega⟩
  set G : (Fin n → Bool) × (Fin n → ℕ → Bool) → ℝ :=
    fun q => (av n q.1 (ext q.2) ((i.1 : ℤ) + 1) : ℝ) with hG
  have hGm : Measurable G :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_av_ext _)
  -- restriction of the lists to the interval
  have hrm : Measurable (restr n) := measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hrestr : fair.map (restr n) = Measure.pi fun _ : Fin n => coins := by
    have h1 : iIndepFun (fun (y : ℤ) (l : Lists) => l y) fair := by
      rw [fair_eq]
      exact iIndepFun_infinitePi (P := fun _ : ℤ => coins) (X := fun _ s => s)
        (fun _ => measurable_id)
    have h2 := h1.precomp (g := fun j : Fin n => (j.1 : ℤ) + 1)
      (fun a b h => Fin.ext (by simpa using h))
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun (j : Fin n) (l : Lists) => l ((j.1 : ℤ) + 1))
      (μ := fair) (fun j => (measurable_pi_apply _).aemeasurable)).1 h2
    have h4 : restr n = fun l (j : Fin n) => l ((j.1 : ℤ) + 1) := rfl
    rw [h4, h3]
    congr 1
    funext j
    rw [fair_eq]
    exact (measurePreserving_eval_infinitePi (fun _ : ℤ => coins) ((j.1 : ℤ) + 1)).map_eq
  have hpair : Measurable (Prod.map (id : (Fin n → Bool) → _) (restr n)) :=
    measurable_id.prodMap hrm
  have hmap1 : ((pile n).prod fair).map (Prod.map id (restr n))
      = (pile n).prod (Measure.pi fun _ : Fin n => coins) := by
    rw [← Measure.map_prod_map _ _ measurable_id hrm, Measure.map_id, hrestr]
  have hmap2 := law_now_future n
  have hJm : Measurable fun ω : Env (fun _ : Fin n => Bool) => (now ω, future ω) :=
    (measurable_now n).prodMk (measurable_future n)
  -- the identity for almost every environment
  have hae : ∀ᵐ ω ∂(lineZ n).lawG parityBits,
      G (now ω, future ω) = (dL ω.2 ((lineZ n).zL ω (src n 1)) i : ℝ) := by
    have hac : (lineZ n).lawG parityBits ≪ (lineZ n).law parityBits := by
      unfold Net.lawG
      exact cond_absolutelyContinuous
    have h1 : ∀ᵐ ω ∂(lineZ n).law parityBits,
        ∀ i k, ω.2 i k = xor (ω.2 i 0) (decide (Odd k)) := by
      unfold Net.law
      exact Measure.quasiMeasurePreserving_snd.ae (ae_bits n)
    have h2 := (LeastExists_holds (net := lineZ n) (ν := parityBits)) hstat htr
    have h3 : ∀ᵐ ω ∂(lineZ n).lawG parityBits, ω ∈ (lineZ n).Gev := by
      unfold Net.lawG
      exact ae_cond_mem (AllMeasurable_holds (lineZ n)).2.1
    filter_upwards [hac.ae_le h1, hac.ae_le h2, h3] with ω hb hex hGev
    have h := av_eq_dL ω hb (hex (src n 1)).2.2 hGev i
    simp only [hG]
    exact_mod_cast h
  have hMJ := MeanJumpsStationary_holds (lineZ n) parityBits hstat htr (src n 1) i
  have hGint : Integrable G ((pile n).prod (Measure.pi fun _ : Fin n => coins)) := by
    rw [← hmap2, integrable_map_measure hGm.aestronglyMeasurable hJm.aemeasurable]
    exact hMJ.1.congr (hae.mono fun ω h => h.symm)
  have hfun : (fun p : (Fin n → Bool) × Lists => (av n p.1 p.2 ((i.1 : ℤ) + 1) : ℝ))
      = G ∘ Prod.map id (restr n) := by
    funext p
    simp only [hG, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, av_ext]
  constructor
  · rw [hfun, ← integrable_map_measure hGm.aestronglyMeasurable hpair.aemeasurable, hmap1]
    exact hGint
  · have h1 : ∫ p, (av n p.1 p.2 ((i.1 : ℤ) + 1) : ℝ) ∂(pile n).prod fair
        = ∫ q, G q ∂(pile n).prod (Measure.pi fun _ : Fin n => coins) := by
      rw [← hmap1, integral_map hpair.aemeasurable hGm.aestronglyMeasurable, hfun]
      rfl
    rw [h1, ← hmap2, integral_map hJm.aemeasurable hGm.aestronglyMeasurable,
      integral_congr_ae hae, hMJ.2]
    have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h2 : ∑ j, (lineZ n).green j i * (src n 1 j : ℝ) = (lineZ n).green ⟨0, h0⟩ i := by
      rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin n)]
      · simp [src]
      · intro j _ hj
        have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [src, this]
      · simp
    rw [h2, (LineGreen_holds n).1]
    have e1 : min 0 i.1 = 0 := Nat.zero_min _
    have e2 : max 0 i.1 = i.1 := Nat.zero_max _
    rw [show ((⟨0, h0⟩ : Fin n) : ℕ) = 0 from rfl, e1, e2]
    push_cast
    ring

end AvBasics

open Av AvBasics in
theorem AvalancheBasics_holds : AvalancheBasics := by
  intro n _
  refine ⟨pile_prob n, fun η => ?_, fun η => ?_, fun η a ha2 han => ?_, fun x hx1 hxn =>
    mean x hx1 hxn⟩
  · filter_upwards [fair_nice] with l hl
    exact av_spec (stab_exists η hl)
  · filter_upwards [fair_nice] with l hl x hx1 hxn harr
    exact arr_step (stab_exists η hl) x hx1 hxn harr
  · filter_upwards [fair_nice] with L hL
    filter_upwards [fair_nice] with r hr
    filter_upwards [fair_nice] with r' hr'
    rw [arr_iff_pre (stab_exists η (nice_splice a hL hr)) a ha2 han,
      arr_iff_pre (stab_exists η (nice_splice a hL hr')) a ha2 han]
    refine forall_congr' fun v => ?_
    rw [pre_splice, pre_splice, rights_splice (by omega), rights_splice (by omega)]

end ArwPaired
