/-
The first release at one root: `D` at the root `v` is the error of the first release plus the
measure after one release, integrated against `D(v, v, B)`. Its leading part is on the empty set
and on the singletons, the rest is `O(eps^3)` in norm, and releasing a second site `i` costs at
most what `LowBound` says.

Text: lines 307-311.
-/
import LongRange.StageBReleaseFirst
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMonoAt
import LongRange.StepOne.ValMono
import LongRange.MarkLaws

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `Z_jx >= 0` with any held set. -/
lemma bigZ_held_nonneg {P : V → V → ℝ} {p lam r : ℝ} (hnet : Net P p lam)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (D : ℕ)
    (β : V → ℕ) (j : V) (S : Finset V) (x : V) : 0 ≤ bigZ P p lam D r β j S x := by
  obtain ⟨h0, -, -, hN⟩ := hnet
  have hs0 : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le (by linarith)
  have hs1 : lam / (1 + lam) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have pos : ∀ (θ : V → ℕ), (∀ i, 1 ≤ θ i) → ∀ (W : Finset V) (f : Conf V → ℝ),
      (∀ ζ, 0 ≤ f ζ) → ∀ η, 0 ≤ StepOne.stabAt (StepOne.chain P p lam) θ W f η :=
    fun θ hθ W f hf η =>
      le_of_eq_of_le (StepOne.stabAt_zero StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
        hN hθ η).symm (StepOne.StabMonoAt_holds V _ hN _ hθ W _ _ hf η)
  have hg : ∀ (a : V → Bool) (l : List (V × ℕ)),
      0 ≤ StepOne.gAt (StepOne.chain P p lam) (StepOne.two S) P x a l := by
    intro a l
    have hv : ∀ η, 0 ≤ StepOne.visAt (StepOne.chain P p lam) (StepOne.two S) x η := fun η =>
      pos _ (StepOne.two_pos _) _ _ (fun ζ => by split <;> norm_num) η
    have h := StepOne.landing_mono h0 (H := fun _ => 0) hv l (ofPattern a)
    have hz : ∀ (l : List (V × ℕ)) (η : Conf V),
        StepOne.landing P (fun _ => (0 : ℝ)) l η = 0 := by
      intro l
      induction l with
      | nil => intro η; rfl
      | cons e l ih => intro η; simp only [StepOne.landing, ih, mul_zero, Finset.sum_const_zero]
    rwa [hz] at h
  have hw : ∀ y b, 0 ≤ StepOne.wHeld (lam / (1 + lam)) S y b := by
    intro y b
    unfold StepOne.wHeld
    split_ifs
    exacts [inv_nonneg.2 hs0, le_rfl, zero_le_one]
  have hpat : ∀ a : V → Bool, 0 ≤ patWeight r a := fun a => Finset.prod_nonneg fun x _ => by
    split
    exacts [hr.1, sub_nonneg.2 hr.2]
  refine Finset.sum_nonneg fun a _ => mul_nonneg (hpat a) ?_
  refine pos _ (StepOne.two_pos _) _ _ (fun ζ => ?_) _
  split
  · refine mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) hp.1) ?_
    exact (StepOne.ValMono_holds V P _ p D h0 hs0 hs1 hp.1 hp.2 _ _ _ _
      (fun y b => ⟨hw y b, le_rfl⟩) (fun b l => ⟨hg b l, le_rfl⟩) _ _ _).1
  · exact le_rfl

/-- One release from a single root keeps the root as the only held and reached site. -/
lemma step_root_support (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (w : V) (τ' : Term V)
    (h : step P s p r D (∅, ∅, {w}) τ' ≠ 0) : τ'.1 = {w} ∧ τ'.2.1 = {w} := by
  by_contra hc
  apply h
  rw [step, ite_eq_right (Finset.singleton_ne_empty w), stepOne]
  dsimp only
  rw [Finset.sum_singleton, put, Finset.sum_eq_zero fun B _ => ?_, mul_zero]
  refine ite_eq_right fun e => hc ?_
  subst e
  simp

/-- One step from the root is the measure after one release. -/
lemma sum_step_root (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v : V) (F : Term V → ℝ) :
    ∑ τ' : Term V, step P s p r D (∅, ∅, {v}) τ' * F τ' =
      ∑ B : Finset V, mu P s p r D 1 ({v}, {v}, B) * F ({v}, {v}, B) := by
  have hmu : ∀ B : Finset V,
      mu P s p r D 1 ({v}, {v}, B) = step P s p r D (∅, ∅, {v}) ({v}, {v}, B) := by
    intro B
    have h0 : mu P s p r D 0 (∅, ∅, {v}) = 1 := by
      rw [mu]
      exact ite_eq_left ⟨v, rfl⟩
    rw [mu, Finset.sum_eq_single (∅, ∅, {v}), h0, one_mul]
    · intro τ _ hτ
      by_cases hw : ∃ w : V, τ = (∅, ∅, {w})
      · obtain ⟨w, rfl⟩ := hw
        have hs : step P s p r D (∅, ∅, {w}) ({v}, {v}, B) = 0 := by
          by_contra hc
          have e : v = w := Finset.singleton_inj.1 (step_root_support P s p r D w _ hc).1
          exact hτ (by rw [e])
        rw [hs, mul_zero]
      · rw [mu, ite_eq_right hw, zero_mul]
    · exact fun hx => (hx (Finset.mem_univ _)).elim
  simp only [hmu]
  have hinj : Function.Injective (fun B : Finset V => (({v}, {v}, B) : Term V)) := by
    intro a b hab
    exact (Prod.ext_iff.1 (Prod.ext_iff.1 hab).2).2
  rw [← Finset.sum_image (s := Finset.univ) (g := fun B : Finset V => (({v}, {v}, B) : Term V))
    (f := fun τ' => step P s p r D (∅, ∅, {v}) τ' * F τ') hinj.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) fun τ' _ hτ => ?_).symm
  have hs : step P s p r D (∅, ∅, {v}) τ' = 0 := by
    by_contra hc
    obtain ⟨h1, h2⟩ := step_root_support P s p r D v τ' hc
    refine hτ (Finset.mem_image.2 ⟨τ'.2.2, Finset.mem_univ _, ?_⟩)
    exact Prod.ext h1.symm (Prod.ext h2.symm rfl)
  rw [hs, zero_mul]

/-- The leading coefficients are on the empty set and on the singletons. -/
lemma sum_lead (s p r : ℝ) (P : V → V → ℝ) (v : V) (g : Finset V → ℝ) :
    ∑ B : Finset V, lead s p r P v B * g B =
      lead s p r P v ∅ * g ∅ + ∑ i, s * (1 - s) * p ^ 2 * P v i ^ 2 * g {i} := by
  have h0 : lead s p r P v ∅ = s - r + s * (1 - s) * p ^ 2 * (1 - s + r) * ∑ i, P v i ^ 2 := by
    have e : (∑ i, if (∅ : Finset V) = {i} then s * (1 - s) * p ^ 2 * P v i ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (Finset.singleton_ne_empty i).symm
    rw [lead, ite_eq_left rfl, e, add_zero]
  rw [h0]
  simp only [lead, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset V), ite_eq_left (Finset.mem_univ _),
    Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ ({i} : Finset V), ite_eq_left (Finset.mem_univ _)]

/-- `D(v, v, ∅) = Q(v)`. -/
lemma bigD_root_self (hR : RuleThreePiece) {P : V → V → ℝ} {p lam r : ℝ} (β : V → ℕ)
    (hnet : Net P p lam) (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (v : V) :
    bigD (StepOne.chain P p lam) r β {v} {v} ∅ = reach (StepOne.chain P p lam) r β {v} := by
  rw [hR V P p lam r β hnet hp0 hp1 hlam hr {v} (Finset.singleton_nonempty v),
    add_eq_left]
  refine Finset.sum_eq_zero fun E hE => Finset.sum_eq_zero fun E' hE' => ?_
  exfalso
  obtain ⟨hne, hss⟩ := Finset.mem_erase.1 hE'
  have h := Finset.mem_ssubsets.1 hss
  have h2 := Finset.card_lt_card h
  have h3 := Finset.card_le_card (Finset.mem_powerset.1 hE)
  have h4 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
  rw [Finset.card_singleton] at h3
  omega

theorem FirstRootPiece_holds : FirstRootPiece := by
  intro hFact hLevel hD hR hLow lam hlam q hq c hc
  obtain ⟨C1, hC1, HF⟩ := hFact lam hlam q hq c hc
  obtain ⟨C2, hC2, HL⟩ := hLow lam hlam q hq c hc
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro V _ _ _ P ε p r β hker hsup hnet hp hr hrε hrs v
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp.1
  have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp.2.le⟩
  have hs0 : 0 ≤ sOf lam := (div_pos hlam (by linarith)).le
  have hs1 : sOf lam ≤ 1 := (Short.MarkLaws.sOf_lt_one hlam).le
  set s := sOf lam with hs
  set D := fun B : Finset V => bigD (StepOne.chain P p lam) r β {v} {v} B with hDdef
  set Q := fun i : V => reach (StepOne.chain P p lam) r β {i} with hQdef
  set X := fun i : V => (P v i + ε ^ 2) * Q i +
    bigZ P p lam (2 * q) r β i {v} v + bigZ P p lam (2 * q) r β i {v} i with hXdef
  have hε : 0 ≤ ε := (hker.nonneg v v).trans (hker.le v v)
  -- the root
  have hroot : bigD (StepOne.chain P p lam) r β ∅ ∅ {v}
      = err P p lam r (2 * q) β (∅, ∅, {v})
        + ∑ B : Finset V, mu P s p r (2 * q) 1 ({v}, {v}, B) * D B := by
    have h := sum_step_root P s p r (2 * q) v (dval (StepOne.chain P p lam) r β)
    have hk : kept (StepOne.chain P p lam) r β (∅, ∅, {v}) = 0 := by
      rw [kept]
      exact ite_eq_right (Finset.singleton_ne_empty v)
    rw [err, hk, h]
    simp only [dval, hDdef]
    ring
  -- the measure after one release is `lead` up to `eps^3`
  have hQD : ∀ B : Finset V, v ∉ B → |D B| ≤ Q v := fun B hB =>
    hD V P p lam r β hnet hp0 hp.2 hlam hr {v} {v} B Finset.Subset.rfl
      (Finset.disjoint_singleton_left.2 hB) v (Finset.mem_singleton_self v)
  have hQ0 : ∀ i, 0 ≤ Q i := fun i =>
    (abs_nonneg _).trans (hD V P p lam r β hnet hp0 hp.2 hlam hr {i} {i} ∅ Finset.Subset.rfl
      (Finset.disjoint_empty_right _) i (Finset.mem_singleton_self i))
  have hzero : ∀ B : Finset V, v ∈ B →
      mu P s p r (2 * q) 1 ({v}, {v}, B) - lead s p r P v B = 0 := by
    intro B hB
    have h1 : mu P s p r (2 * q) 1 ({v}, {v}, B) = 0 := by
      by_contra hc'
      obtain ⟨w, hw, -, hnot⟩ := (hLevel V P s p r (2 * q)).2 _ hc'
      have e : v = w := Finset.singleton_inj.1 hw
      exact hnot (e ▸ hB)
    have h2 : lead s p r P v B = 0 := by
      rw [lead, ite_eq_right (Finset.ne_empty_of_mem hB), zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      swap
      · rfl
      have e : v = i := Finset.mem_singleton.1 (h ▸ hB)
      rw [← e, hker.diag]
      ring
    rw [h1, h2, sub_zero]
  have hdelta : -(C1 * ε ^ 3 * Q v)
      ≤ ∑ B : Finset V, (mu P s p r (2 * q) 1 ({v}, {v}, B) - lead s p r P v B) * D B := by
    have hsum := HF V P ε p r hker hsup hpI hr hrε v
    have h1 : |∑ B : Finset V, (mu P s p r (2 * q) 1 ({v}, {v}, B) - lead s p r P v B) * D B|
        ≤ ∑ B : Finset V, |mu P s p r (2 * q) 1 ({v}, {v}, B) - lead s p r P v B| * Q v := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
      rw [abs_mul]
      by_cases hB : v ∈ B
      · rw [hzero B hB, abs_zero, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hQD B hB) (abs_nonneg _)
    rw [← Finset.sum_mul] at h1
    exact (abs_le.1 (h1.trans (mul_le_mul_of_nonneg_right hsum (hQ0 v)))).1
  -- releasing one more site
  have hZ : ∀ i x, 0 ≤ bigZ P p lam (2 * q) r β i {v} x := fun i x =>
    bigZ_held_nonneg hnet hpI hlam hr _ β i {v} x
  have hX : ∀ i, 0 ≤ X i := fun i =>
    add_nonneg (add_nonneg (mul_nonneg (add_nonneg (hker.nonneg v i) (sq_nonneg ε)) (hQ0 i))
      (hZ i v)) (hZ i i)
  have hi : ∀ i, -(C2 * (P v i ^ 2 * X i)) ≤ s * (1 - s) * p ^ 2 * P v i ^ 2 * D {i} := by
    intro i
    by_cases hiv : v = i
    · rw [← hiv, hker.diag]
      simp
    have hlow := HL V P ε p r β hker hnet hp hr hrs v i hiv
    have hw0 : 0 ≤ s * (1 - s) * p ^ 2 := by
      have := sub_nonneg.2 hs1
      positivity
    have hw1 : s * (1 - s) * p ^ 2 ≤ 1 := by
      have h1 : s * (1 - s) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.2 hs1) hs1).trans (by linarith)
      have h2 : p ^ 2 ≤ 1 := pow_le_one₀ hpI.1 hpI.2
      exact (mul_le_of_le_one_left (sq_nonneg p) h1).trans h2
    have hb0 : 0 ≤ s * (1 - s) * p ^ 2 * P v i ^ 2 := mul_nonneg hw0 (sq_nonneg _)
    have hb1 : s * (1 - s) * p ^ 2 * P v i ^ 2 ≤ P v i ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hw1
    have h3 := mul_le_mul_of_nonneg_left (show -(C2 * X i) ≤ D {i} from hlow) hb0
    have h4 := mul_le_mul_of_nonneg_right hb1 (mul_nonneg hC2.le (hX i))
    nlinarith
  have hsecond : -(C2 * ∑ i, P v i ^ 2 * X i)
      ≤ ∑ i, s * (1 - s) * p ^ 2 * P v i ^ 2 * D {i} := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => hi i
  -- together
  have hDe : D ∅ = Q v := bigD_root_self hR β hnet hp0 hp.2 hlam hr v
  have hsplit : ∑ B : Finset V, mu P s p r (2 * q) 1 ({v}, {v}, B) * D B
      = lead s p r P v ∅ * Q v + ∑ i, s * (1 - s) * p ^ 2 * P v i ^ 2 * D {i}
        + ∑ B : Finset V, (mu P s p r (2 * q) 1 ({v}, {v}, B) - lead s p r P v B) * D B := by
    rw [← hDe, ← sum_lead, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ => by ring
  rw [hroot, hsplit]
  show err P p lam r (2 * q) β (∅, ∅, {v}) + lead s p r P v ∅ * Q v
      - (C1 + C2) * (ε ^ 3 * Q v + ∑ i, P v i ^ 2 * X i) ≤ _
  have h5 : 0 ≤ C1 * ∑ i, P v i ^ 2 * X i :=
    mul_nonneg hC1.le (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hX i))
  have h6 : 0 ≤ C2 * (ε ^ 3 * Q v) :=
    mul_nonneg hC2.le (mul_nonneg (pow_nonneg hε 3) (hQ0 v))
  nlinarith

end Release
end StageB
end ArwLongrange
