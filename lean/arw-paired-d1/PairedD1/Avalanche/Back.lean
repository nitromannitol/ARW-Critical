/-
Failure of arrival at the end of the block, and prepending one or two excursions: `BackPiece`. With `k = 1` or `2` walks from `v - 1` before an even vector which sends nothing to
`v`, prescribed pairs of directions from `v` on give an even stable vector which never reaches the
end of the block. By minimality of the true departures there is then no arrival there.
-/
import PairedD1.Avalanche.AvalancheBasics
import PairedD1.Common.CoinHalf
import PairedD1.Avalanche.ExcShared

open MeasureTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av Xc

/-! ### Occupation, jumps and measurability of the departures -/

private theorem back_rights_mono (l : Lists) (u u' : ℤ → ℕ) (y : ℤ) (h : u y ≤ u' y) :
    rights l u y ≤ rights l u' y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

private theorem back_lefts_mono (l : Lists) (u u' : ℤ → ℕ) (y : ℤ) (h : u y ≤ u' y) :
    lefts l u y ≤ lefts l u' y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

private theorem back_two (l : Lists) (u : ℤ → ℕ) (y : ℤ) (h : u y = 2) (h01 : l y 0 ≠ l y 1) :
    rights l u y = 1 ∧ lefts l u y = 1 := by
  unfold rights lefts
  rw [h]
  cases h0 : l y 0 <;> cases h1 : l y 1 <;>
    simp_all [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton]

private theorem back_left_two (l : Lists) (u : ℤ → ℕ) (y : ℤ) (h : u y = 2) (h0 : l y 0 = false)
    (h1 : l y 1 = false) : rights l u y = 0 ∧ lefts l u y = 2 := by
  unfold rights lefts
  rw [h]
  simp [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton, h0, h1]

private theorem back_meas_av (n : ℕ) (η : Fin n → Bool) (x : ℤ) :
    Measurable fun l => av n η l x := by
  unfold av
  refine meas_sInf _ fun k => ?_
  set W : Set (ℤ → ℕ) := {u | ∀ y ∉ Finset.Icc 1 (n : ℤ), u y = 0} with hW
  set P : (ℤ → ℕ) → Prop := fun u => (∀ y, Even (u y)) ∧ u x = k with hP
  have e : {l : Lists | k ∈ {k | ∃ u, Stab n η l u ∧ u x = k}} = ⋃ u ∈ W, ({_l | P u} ∩
      ⋂ y, ⋂ (_ : 1 ≤ y), ⋂ (_ : y ≤ (n : ℤ)), {l | Av.final n η l u y ≤ 1}) := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop,
      hW, hP, Finset.mem_Icc, Stab]
    constructor
    · rintro ⟨u, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨u, h1, ⟨h2, h4⟩, h3⟩
    · rintro ⟨u, h1, ⟨h2, h4⟩, h3⟩
      exact ⟨u, ⟨h1, h2, h3⟩, h4⟩
  rw [e]
  refine MeasurableSet.biUnion (countable_supp _) fun u _ => (MeasurableSet.const _).inter ?_
  exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (meas_final n y η u) (MeasurableSet.of_discrete (s := Set.Iic 1))

private theorem back_meas_arr (n : ℕ) (η : Fin n → Bool) (x : ℤ) :
    MeasurableSet {l : Lists | Arr n η l x} := by
  have h : Measurable fun l : Lists => (if x = 1 then 1 else 0) + inflow n l (av n η l) x :=
    measurable_const.add (meas_inflow n x (av n η) (back_meas_av n η))
  exact h (MeasurableSet.of_discrete (s := Set.Ici 1))

/-! ### The independent directions -/

private noncomputable abbrev back_nu : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => (coin (1 / 2)).toMeasure

private theorem back_pair (b c : Bool) :
    back_nu {f | f 0 = b ∧ f 1 = c} = 2⁻¹ * 2⁻¹ := by
  have e : {f : ℕ → Bool | f 0 = b ∧ f 1 = c}
      = Set.pi ({0, 1} : Finset ℕ) (fun k => if k = 0 then {b} else {c}) := by
    ext f
    simp
  rw [e, back_nu, Measure.infinitePi_pi _ fun k _ => MeasurableSet.of_discrete,
    Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [ite_eq_left, ite_eq_right (show (1 : ℕ) ≠ 0 by decide), coin_apply_half]

private theorem back_meas_pair (b c : Bool) :
    MeasurableSet {f : ℕ → Bool | f 0 = b ∧ f 1 = c} :=
  (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)

private theorem back_split :
    back_nu {f | f 0 ≠ f 1} = 2⁻¹ := by
  have e : {f : ℕ → Bool | f 0 ≠ f 1}
      = {f | f 0 = true ∧ f 1 = false} ∪ {f | f 0 = false ∧ f 1 = true} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases f 0 <;> cases f 1 <;> simp
  have hd : Disjoint {f : ℕ → Bool | f 0 = true ∧ f 1 = false}
      {f | f 0 = false ∧ f 1 = true} := by
    refine Set.disjoint_left.2 fun f h h' => ?_
    have h1 : f 0 = true := h.1
    have h2 : f 0 = false := h'.1
    rw [h1] at h2
    exact Bool.noConfusion h2
  have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  rw [e, measure_union hd (back_meas_pair _ _), back_pair, back_pair, h4]

/-! ### The vector with prescribed pairs from `v` on -/

/-- `u` agrees with walkers and `w` before `v`, sends two particles from each site of `[v, z)`
and nothing from farther right. It is stable, and nothing gets past `z`. -/
private theorem back_vector {n : ℕ} (a v z b : ℤ) (k : ℕ) (η : Fin n → Bool) (l : Lists)
    (ha : 2 ≤ a) (hav : a < v) (hvz : v < z) (hzb : z < b) (hbn : b ≤ (n : ℤ))
    (hk : k = 1 ∨ k = 2) (hk1 : k = 1 → occ η z = 0) (hk2 : k = 2 → z = v + 1)
    (u : ℤ → ℕ) (h0 : ∀ y, y < 1 → u y = 0) (heven : ∀ y, y < v → Even (u y))
    (hmid : ∀ y, v ≤ y → y < z → u y = 2) (hfar : ∀ y, z ≤ y → u y = 0)
    (hprefix : ∀ x, 1 ≤ x → x < v →
      lefts l u v = k → Av.final n η l u x ≤ 1)
    (hin : rights l u (v - 1) = k)
    (hvr : rights l u v + k = 2) (hvl : lefts l u v = k)
    (hsp : ∀ y, v < y → y < z → rights l u y = 1 ∧ lefts l u y = 1) :
    Stab n η l u ∧ rights l u (b - 1) = 0 ∧ lefts l u (b + 1) = 0 := by
  have hr1 : ∀ y, v ≤ y → rights l u y ≤ 1 := by
    intro y hy
    by_cases h : y = v
    · subst h
      omega
    by_cases hz : y < z
    · have := (hsp y (by omega) hz).1
      omega
    · have := (inflow_zero l u y (hfar y (by omega))).1
      omega
  have hl1 : ∀ y, v < y → lefts l u y ≤ 1 := by
    intro y hy
    by_cases hz : y < z
    · have := (hsp y hy hz).2
      omega
    · have := (inflow_zero l u y (hfar y (by omega))).2
      omega
  refine ⟨⟨fun x hx => ?_, fun x => ?_, fun x h1 h2 => ?_⟩,
    (inflow_zero l u (b - 1) (hfar _ (by omega))).1,
    (inflow_zero l u (b + 1) (hfar _ (by omega))).2⟩
  · by_cases h : x < 1
    · exact h0 x h
    · exact hfar x (by omega)
  · by_cases h : x < v
    · exact heven x h
    by_cases h' : x < z
    · rw [hmid x (by omega) h']
      exact even_two
    · rw [hfar x (by omega)]
      exact ⟨0, rfl⟩
  by_cases hxv : x < v
  · exact hprefix x h1 hxv hvl
  have hocc := AvBasics.occ_le η x
  have hR : (if 1 ≤ x - 1 ∧ x - 1 ≤ (n : ℤ) then rights l u (x - 1) else 0)
      = rights l u (x - 1) := ite_eq_left (by omega)
  have hL : (if 1 ≤ x + 1 ∧ x + 1 ≤ (n : ℤ) then lefts l u (x + 1) else 0)
      ≤ lefts l u (x + 1) := by
    split <;> omega
  have key : occ η x + rights l u (x - 1) + lefts l u (x + 1) - u x ≤ 1 := by
    by_cases hv : x = v
    · subst hv
      rw [hin, hmid x le_rfl hvz]
      by_cases hz : x + 1 < z
      · have := hl1 (x + 1) (by omega)
        omega
      · rw [(inflow_zero l u (x + 1) (hfar _ (by omega))).2]
        omega
    have hpr := hr1 (x - 1) (by omega)
    have hpl := hl1 (x + 1) (by omega)
    by_cases hz : x < z
    · rw [hmid x (by omega) hz]
      omega
    rw [hfar x (by omega), (inflow_zero l u (x + 1) (hfar _ (by omega))).2]
    by_cases hxz : x = z
    · rcases hk with hk | hk
      · have := hk1 hk
        rw [← hxz] at this
        omega
      · have hz1 := hk2 hk
        have : x - 1 = v := by omega
        rw [this]
        omega
    · rw [(inflow_zero l u (x - 1) (hfar _ (by omega))).1]
      omega
  unfold Av.final inflow
  rw [ite_eq_right (show x ≠ 1 by omega), hR]
  omega

/-! ### The proof -/

private theorem back_eventE_congr {n : ℕ} (a v : ℤ) (η : Fin n → Bool) (l l' : Lists)
    (σ : Fin (v - a).toNat → Bool) (h : ∀ y, y < v → l y = l' y) (hE : EventE a v η l σ) :
    EventE a v η l' σ := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := hE
  have hr : ∀ y, y < v → rights l' w y = rights l w y := fun y hy => by
    simp only [rights, h y hy]
  have hlf : ∀ y, y < v → lefts l' w y = lefts l w y := fun y hy => by
    simp only [lefts, h y hy]
  refine ⟨w, h1, h2, h3, by rw [hr _ (by omega)]; exact h4, fun x hx1 hx2 => ?_⟩
  have h6 := h5 x hx1 hx2
  have e : inflow (v - 1) l' w x = inflow (v - 1) l w x := by
    unfold inflow
    congr 1
    · split
      · exact hr _ (by omega)
      · rfl
    · split
      · exact hlf _ (by omega)
      · rfl
  unfold Av.final at h6 ⊢
  rw [e]
  exact h6

theorem BackPiece_holds : BackPiece := by
  intro h1 h2 n m g a η ha ham hgood hg h8
  have hn : 1 ≤ n := by omega
  have hae : ∀ᵐ L ∂fair, ∀ᵐ r ∂fair, Stab n η (splice a L r) (av n η (splice a L r)) ∧
      ∀ u, Stab n η (splice a L r) u → av n η (splice a L r) ≤ u :=
    ae_splice a _ ((h1 n hn).2.1 η)
  filter_upwards [hae] with L hL
  intro v hav hvm
  set b : ℤ := a + m - 1 with hb
  set A : Set Lists := {r | Arr n η (splice a L r) b} with hA
  have hAm : MeasurableSet A :=
    ((splice_meas a).comp (measurable_const.prodMk measurable_id)) (back_meas_arr n η b)
  have hcompl : fair.real Aᶜ = 1 - pb n m a η L := by
    rw [measureReal_compl hAm, probReal_univ]
    rfl
  -- no arrival at `b` when nothing is sent to `b - 1` and `b + 1` in the direction of `b`
  have hnoarr : ∀ r : Lists, rights (splice a L r) (av n η (splice a L r)) (b - 1) = 0 →
      lefts (splice a L r) (av n η (splice a L r)) (b + 1) = 0 → r ∈ Aᶜ := by
    intro r hr hl h
    have h' : 1 ≤ (if b = 1 then 1 else 0)
        + inflow n (splice a L r) (av n η (splice a L r)) b := h
    have hin : inflow n (splice a L r) (av n η (splice a L r)) b = 0 := by
      unfold inflow
      rw [hr, hl]
      simp
    rw [hin, ite_eq_right (show b ≠ 1 by omega)] at h'
    omega
  refine ⟨?_, fun hav' k hk => ?_⟩
  · -- nothing crosses from `v - 1` to `v`
    rw [← hcompl]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hL] with r hr
    intro h0
    have h0' : rights (splice a L r) (av n η (splice a L r)) (v - 1) = 0 := h0
    set l : Lists := splice a L r with hl
    set u : ℤ → ℕ := av n η l with hu
    set u' : ℤ → ℕ := fun y => if y < v then u y else 0 with hu'
    have hle : ∀ y, u' y ≤ u y := fun y => by
      simp only [hu']
      split <;> omega
    have hlo : ∀ y, y < v → u' y = u y := fun y hy => by simp only [hu', ite_eq_left hy]
    have hhi : ∀ y, v ≤ y → u' y = 0 := fun y hy => by
      simp only [hu', ite_eq_right (not_lt.mpr hy)]
    have hstab : Stab n η l u' := by
      refine ⟨fun x hx => ?_, fun x => ?_, fun x h1x h2x => ?_⟩
      · have := hr.1.1 x hx
        have := hle x
        omega
      · simp only [hu']
        split
        · exact hr.1.2.1 x
        · exact ⟨0, rfl⟩
      by_cases hx : x < v
      · have h := hr.1.2.2 x h1x h2x
        have hin : inflow n l u' x ≤ inflow n l u x := by
          unfold inflow
          refine Nat.add_le_add ?_ ?_
          · split
            · exact back_rights_mono _ _ _ _ (hle _)
            · exact le_rfl
          · split
            · exact back_lefts_mono _ _ _ _ (hle _)
            · exact le_rfl
        unfold Av.final at h ⊢
        rw [hlo x hx]
        omega
      · have hr0 : rights l u' (x - 1) = 0 := by
          by_cases hxv : x = v
          · have e : rights l u' (x - 1) = rights l u (v - 1) := by
              rw [hxv]
              simp only [rights, hlo (v - 1) (by omega)]
            rw [e, h0']
          · exact (inflow_zero l u' (x - 1) (hhi _ (by omega))).1
        have hl0 : lefts l u' (x + 1) = 0 := (inflow_zero l u' (x + 1) (hhi _ (by omega))).2
        have hin : inflow n l u' x = 0 := by
          unfold inflow
          rw [hr0, hl0]
          simp
        have hocc := AvBasics.occ_le η x
        unfold Av.final
        rw [hin, hhi x (by omega), ite_eq_right (show x ≠ 1 by omega)]
        omega
    have hmin := hr.2 u' hstab
    have hz : ∀ y, v ≤ y → u y = 0 := fun y hy => by
      have h1 : u y ≤ u' y := hmin y
      have h2 := hhi y hy
      omega
    exact hnoarr r (inflow_zero l u (b - 1) (hz _ (by omega))).1
      (inflow_zero l u (b + 1) (hz _ (by omega))).2
  -- one or two excursions before the vectors of `E(σ)`
  have hvn : v ≤ (n : ℤ) := by omega
  obtain ⟨z, hvz, hzg, hk1, hk2⟩ : ∃ z : ℤ, v < z ∧ z ≤ v + g ∧ (k = 1 → occ η z = 0) ∧
      (k = 2 → z = v + 1) := by
    rcases hk with hk | hk
    · obtain ⟨z, hz1, hz2, hz3⟩ := hgood.2 (v + 1) (by omega) (by omega)
      exact ⟨z, by omega, by omega, fun _ => hz3, fun h => by omega⟩
    · exact ⟨v + 1, by omega, by omega, fun h => by omega, fun _ => rfl⟩
  set T : (Fin (v - a).toNat → Bool) → Set Lists :=
    fun σ => both a v k ⁻¹' (setA a v k σ ×ˢ setB a v η L σ) with hT
  set S : Set Lists := ⋃ σ ∈ Finset.univ, T σ with hS
  have hTm : ∀ σ, MeasurableSet (T σ) := fun σ =>
    (meas_both a v k) ((meas_setA a v k σ).prod (meas_setB a v η L σ))
  have hsum : ∑ σ, Lam a v k σ * eProb a v η L σ = fair.real S := by
    rw [hS, measureReal_biUnion_finset ?_ fun σ _ => hTm σ]
    · exact Finset.sum_congr rfl fun σ _ => (term_eq h2 a v k hav' η L σ).symm
    · intro σ _ τ _ hne
      refine Set.disjoint_left.2 fun r hσ hτ => hne ?_
      funext j
      exact (hσ.1.2 j).symm.trans (hτ.1.2 j)
  have hSm : MeasurableSet S := MeasurableSet.biUnion (Set.to_countable _) fun σ _ => hTm σ
  set Q : Set (ℕ → Bool) := if k = 1 then {f | f 0 ≠ f 1} else {f | f 0 = false ∧ f 1 = false}
    with hQ
  have hQm : MeasurableSet Q := by
    rw [hQ]
    split
    · exact (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
    · exact back_meas_pair _ _
  set P : Set Lists := Set.pi (Finset.Ico v z : Set ℤ) (fun _ => Q) with hP
  have hPm : MeasurableSet P :=
    MeasurableSet.pi (Finset.Ico v z).countable_toSet fun _ _ => hQm
  have hmemP : ∀ r : Lists, r ∈ P ↔ ∀ y, v ≤ y → y < z → r y ∈ Q := by
    intro r
    simp only [hP, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico, and_imp]
  have hPprob : (1 / 2 : ℝ) ^ (g + 2) ≤ fair.real P := by
    have hprod : fair P = ∏ _y ∈ Finset.Ico v z, back_nu Q := by
      rw [hP]
      unfold fair
      exact Measure.infinitePi_pi _ fun _ _ => hQm
    rw [Finset.prod_const] at hprod
    unfold Measure.real
    rw [hprod, ENNReal.toReal_pow]
    have hcard : (Finset.Ico v z).card = (z - v).toNat := Int.card_Ico _ _
    rcases hk with hk | hk
    · rw [hQ, ite_eq_left hk, back_split, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · have hz1 := hk2 hk
      have hc1 : (Finset.Ico v z).card = 1 := by
        rw [hcard]
        omega
      rw [hQ, ite_eq_right (show k ≠ 1 by omega), back_pair, hc1, pow_one, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div, ← pow_two]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- the two events are read on the two sides of `v`
  have hindep : fair (S ∩ P) = fair S * fair P := by
    refine fair_indep v S P hSm hPm (fun r r' h => ?_) (fun r r' h => ?_)
    · have hw : walks (a - 1) r (List.replicate k (v - 1, v)) (fun _ => 0)
          = walks (a - 1) r' (List.replicate k (v - 1, v)) fun _ => 0 := by
        refine walks_congr _ (fun w hw y _ hy => h y ?_) _
        rwa [List.eq_of_mem_replicate hw] at hy
      have hres : res a v k r = res a v k r' := by
        unfold res
        rw [hw]
      have hdep : Xc.dep a v k r = Xc.dep a v k r' := by
        unfold Xc.dep
        rw [hw]
      have hsp : ∀ y, y < v → splice a L (unused r (Xc.dep a v k r)) y
          = splice a L (unused r' (Xc.dep a v k r')) y := by
        intro y hy
        unfold splice unused
        rw [hdep, h y hy]
      have key : ∀ σ, r ∈ T σ ↔ r' ∈ T σ := by
        intro σ
        simp only [hT, Set.mem_preimage, Set.mem_prod, both, setB, Set.mem_ofPred_eq, hres]
        exact and_congr_right fun _ => ⟨back_eventE_congr a v η _ _ σ hsp,
          back_eventE_congr a v η _ _ σ fun y hy => (hsp y hy).symm⟩
      simp only [hS, Set.mem_iUnion, key]
    · simp only [hmemP]
      exact forall_congr' fun y => imp_congr_right fun hy => by rw [h y hy]
  -- on both events there is no arrival at `b`
  have hincl : ∀ᵐ r ∂fair, r ∈ S ∩ P → r ∈ Aᶜ := by
    filter_upwards [hL] with r hr hmem
    obtain ⟨hrS, hrP⟩ := hmem
    rw [hmemP] at hrP
    simp only [hS, Set.mem_iUnion] at hrS
    obtain ⟨σ, _, hσ⟩ := hrS
    obtain ⟨hσA, hσB⟩ := hσ
    set l : Lists := splice a L r with hl
    set d : ℤ → ℕ := Xc.dep a v k r with hd
    obtain ⟨hex, hpar⟩ := (mem_setA a v k r σ).1 hσA
    have hE : EventE a v η (splice a L (unused r d)) σ := hσB
    rw [hd, unused_splice a v k L r, ← hd, ← hl] at hE
    obtain ⟨w, hw0, hweven, hwpar, hwr, hwf⟩ := hE
    have hd0 : ∀ y, ¬ (a - 1 < y ∧ y < v) → d y = 0 := fun y hy => dep_supp a v k r y hy
    set u : ℤ → ℕ := fun y => if y < v then d y + w y else if y < z then 2 else 0 with hu
    have hulo : ∀ y, y < v → u y = d y + w y := fun y hy => by simp only [hu, ite_eq_left hy]
    have humid : ∀ y, v ≤ y → y < z → u y = 2 := fun y hy hy' => by
      simp only [hu, ite_eq_right (not_lt.mpr hy), ite_eq_left hy']
    have hufar : ∀ y, z ≤ y → u y = 0 := fun y hy => by
      simp only [hu, ite_eq_right (show ¬ y < v by omega), ite_eq_right (not_lt.mpr hy)]
    have hdir : ∀ y, v ≤ y → y < z → l y ∈ Q := fun y hy hy' => by
      have : l y = r y := by simp only [hl, splice, ite_eq_right (show ¬ y < a by omega)]
      rw [this]
      exact hrP y hy hy'
    have hdirv : rights l u v + k = 2 ∧ lefts l u v = k := by
      have hq := hdir v le_rfl hvz
      have h2u := humid v le_rfl hvz
      rcases hk with hk | hk
      · rw [hQ, ite_eq_left hk] at hq
        have := back_two l u v h2u hq
        omega
      · rw [hQ, ite_eq_right (show k ≠ 1 by omega)] at hq
        have := back_left_two l u v h2u hq.1 hq.2
        omega
    have hsp : ∀ y, v < y → y < z → rights l u y = 1 ∧ lefts l u y = 1 := by
      intro y hy hy'
      have hk' : k = 1 := by
        rcases hk with hk | hk
        · exact hk
        · have := hk2 hk
          omega
      have hq := hdir y (by omega) hy'
      rw [hQ, ite_eq_left hk'] at hq
      exact back_two l u y (humid y (by omega) hy') hq
    have hin : rights l u (v - 1) = k := by
      have h := right_exit a v k L r u w hav' hex (hulo (v - 1) (by omega))
      rw [← hl, ← hd, hwr] at h
      simpa using h
    have heven : ∀ y, y < v → Even (u y) := by
      intro y hy
      rw [hulo y hy]
      by_cases hya : y < a
      · rw [hd0 y (by omega), Nat.zero_add]
        by_cases hy1 : 1 ≤ y
        · exact hweven y hy1 hya
        · rw [hw0 y (by omega)]
          exact ⟨0, rfl⟩
      · have hj : (y - a).toNat < (v - a).toNat := by omega
        have e : a + ((y - a).toNat : ℤ) = y := by omega
        have hd1 := hpar ⟨_, hj⟩
        have hw1 := hwpar ⟨_, hj⟩
        simp only [e] at hd1 hw1
        have h := decide_eq_decide.mp (hd1.trans hw1.symm)
        rw [← hd, Nat.odd_iff, Nat.odd_iff] at h
        rw [Nat.even_iff]
        omega
    have hprefix : ∀ x, 1 ≤ x → x < v → lefts l u v = k → Av.final n η l u x ≤ 1 := by
      intro x h1x h2x hlv
      have h := final_eq a v k η L r u w ha hav' hvn hex (fun y _ hy => hulo y hy) x h1x h2x
      rw [← hl, ← hd, hlv] at h
      have := hwf x h1x h2x
      rw [h]
      split_ifs <;> omega
    have hu0 : ∀ y, y < 1 → u y = 0 := fun y hy => by
      rw [hulo y (by omega), hd0 y (by omega), hw0 y (by omega)]
    obtain ⟨hstab, hbr, hbl⟩ := back_vector a v z b k η l ha hav' hvz (by omega) (by omega) hk
      hk1 hk2 u hu0 heven humid hufar hprefix hin hdirv.1 hdirv.2 hsp
    have hmin := hr.2 u hstab
    refine hnoarr r ?_ ?_
    · have := back_rights_mono l (av n η l) u (b - 1) (hmin _)
      rw [← hl]
      omega
    · have := back_lefts_mono l (av n η l) u (b + 1) (hmin _)
      rw [← hl]
      omega
  have hle : fair.real S * fair.real P ≤ 1 - pb n m a η L := by
    have h : fair.real (S ∩ P) ≤ fair.real Aᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    rw [hcompl] at h
    unfold Measure.real at h ⊢
    rwa [hindep, ENNReal.toReal_mul] at h
  have h2pow : (1 / 2 : ℝ) ^ (g + 2) * 2 ^ (g + 2) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsum]
  calc fair.real S = fair.real S * (1 / 2) ^ (g + 2) * 2 ^ (g + 2) := by
        rw [mul_assoc, h2pow, mul_one]
    _ ≤ (1 - pb n m a η L) * 2 ^ (g + 2) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hPprob measureReal_nonneg).trans hle) (by positivity)
    _ = 2 ^ (g + 2) * (1 - pb n m a η L) := mul_comm _ _

end ArwPaired
