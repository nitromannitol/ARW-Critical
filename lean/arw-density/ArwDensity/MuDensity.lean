import ArwDensity.LossPieces
import ArwDensity.FamilyPoisson
import ArwDensity.Counting
/-
The one-site means of the laws from Poisson input are bounded by one number, and the averages
over boxes tend to it.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

namespace MuDensityAux

variable {d : ℕ} {p : (V : Finset (Site d)) → (V → Bool) → ℝ}

/-- One-site probabilities are translation invariant. -/
lemma oneSite_shift (hp : Family d p) (z : Site d) (V : Finset (Site d)) (x : V) :
    oneSite d p (shift d z V) ⟨(x : Site d) + z, Finset.mem_map_of_mem _ x.2⟩
      = oneSite d p V x := by
  let e : V ≃ shift d z V := (Equiv.addRight z).subtypeEquiv fun a => (Finset.mem_map' _).symm
  unfold oneSite
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun y => ?_
  have hc : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) y = y ∘ e := rfl
  rw [hc, Function.comp_apply]
  exact if_congr Iff.rfl (hp.cov z V y) rfl

lemma oneSite_nonneg (hp : Family d p) (V : Finset (Site d)) (x : V) :
    0 ≤ oneSite d p V x := by
  refine Finset.sum_nonneg fun y _ => ?_
  split
  · exact hp.nonneg _ _
  · exact le_rfl

lemma oneSite_le_one (hp : Family d p) (V : Finset (Site d)) (x : V) :
    oneSite d p V x ≤ 1 := by
  rw [← hp.sum_one V]
  refine Finset.sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  · exact hp.nonneg _ _

/-- Every one-site probability is at most one at the origin of a large box. -/
lemma oneSite_le_box (hp : Family d p) (V : Finset (Site d)) (x : V) :
    ∃ m : ℕ, oneSite d p V x ≤ oneSite d p (box d m) (origin d m) := by
  obtain ⟨m, hm⟩ := exists_subset_box (shift d (-(x : Site d)) V)
  refine ⟨m, ?_⟩
  rw [← oneSite_shift hp (-(x : Site d)) V x]
  refine le_trans (oneSite_mono p hp _ _ hm _) (le_of_eq ?_)
  congr 1
  exact Subtype.ext (show (x : Site d) + -(x : Site d) = 0 by abel)

/-- Around `x` there is room for the box of radius `R`, so `x` is at least as likely to be
occupied as the origin of that box. -/
lemma box_le_oneSite (hp : Family d p) (R : ℕ) (V : Finset (Site d)) (x : V)
    (hx : (x : Site d) ∈ inner d R V) :
    oneSite d p (box d R) (origin d R) ≤ oneSite d p V x := by
  have hsub : shift d (x : Site d) (box d R) ⊆ V := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    have h := (Finset.mem_filter.mp hx).2 y hy
    show y + (x : Site d) ∈ V
    rwa [add_comm]
  rw [← oneSite_shift hp (x : Site d) (box d R) (origin d R)]
  refine le_trans (oneSite_mono p hp _ _ hsub _) (le_of_eq ?_)
  congr 1
  exact Subtype.ext (show (0 : Site d) + (x : Site d) = x by abel)

/-- A monotone covariant family has a density, attained by the averages over boxes. -/
lemma exists_density (hp : Family d p) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ (∀ (V : Finset (Site d)) (x : V), oneSite d p V x ≤ ρ) ∧
      Tendsto (fun n => meanCount (p (box d n)) / ((box d n).card : ℝ)) atTop (𝓝 ρ) := by
  set a : ℕ → ℝ := fun m => oneSite d p (box d m) (origin d m) with ha
  have hbdd : BddAbove (Set.range a) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact oneSite_le_one hp _ _⟩
  set ρ := ⨆ m, a m with hρ
  have hρ0 : 0 ≤ ρ := (oneSite_nonneg hp _ _).trans (le_ciSup hbdd 0)
  have hρ1 : ρ ≤ 1 := ciSup_le fun m => oneSite_le_one hp _ _
  have hle : ∀ (V : Finset (Site d)) (x : V), oneSite d p V x ≤ ρ := fun V x => by
    obtain ⟨m, hm⟩ := oneSite_le_box hp V x
    exact hm.trans (le_ciSup hbdd m)
  refine ⟨ρ, hρ0, hρ1, hle, ?_⟩
  have hcard : ∀ n, (0 : ℝ) < ((box d n).card : ℝ) := fun n => by
    have : (box d n).Nonempty := ⟨_, (origin d n).2⟩
    exact_mod_cast this.card_pos
  have hup : ∀ n, meanCount (p (box d n)) / ((box d n).card : ℝ) ≤ ρ := fun n => by
    rw [div_le_iff₀ (hcard n), meanCount_eq_sum_oneSite]
    refine (Finset.sum_le_sum fun x _ => hle (box d n) x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have hlow : ∀ R n : ℕ, a R * (((inner d R (box d n)).card : ℝ) / ((box d n).card : ℝ))
      ≤ meanCount (p (box d n)) / ((box d n).card : ℝ) := by
    intro R n
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hcard n).le
    have hsub : inner d R (box d n) ⊆ box d n := Finset.filter_subset _ _
    have h1 : ∑ x : box d n, (if (x : Site d) ∈ inner d R (box d n) then a R else 0)
        = a R * ((inner d R (box d n)).card : ℝ) := by
      rw [Finset.sum_coe_sort (box d n)
        (fun x => if x ∈ inner d R (box d n) then a R else 0), Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [meanCount_eq_sum_oneSite, ← h1]
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · next hx => exact box_le_oneSite hp R _ x hx
    · exact oneSite_nonneg hp _ _
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨R, hR⟩ := exists_lt_of_lt_ciSup hb
    have h := (inner_share_box (d := d) R).const_mul (a R)
    rw [mul_one] at h
    filter_upwards [h.eventually_const_lt hR] with n hn
    exact hn.trans_le (hlow R n)
  · exact Eventually.of_forall fun n => (hup n).trans_lt hb

end MuDensityAux

theorem muDensity_holds : MuDensity := by
  intro d lam hd hlam r
  obtain ⟨ρ, h0, h1, hle, ht⟩ := MuDensityAux.exists_density (family_mu hd hlam r)
  refine ⟨ρ, h0, h1, ?_, hle, ht⟩
  refine le_of_tendsto' ht fun n => ?_
  have hcard : (0 : ℝ) < ((box d n).card : ℝ) := by
    have : (box d n).Nonempty := ⟨_, (origin d n).2⟩
    exact_mod_cast this.card_pos
  rw [div_le_iff₀ hcard]
  exact meanCount_mu_le hd hlam (box d n) r

end ArwDensity
