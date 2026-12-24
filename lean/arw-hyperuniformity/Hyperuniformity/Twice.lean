/-
`Q_i Q_j μ ≤ Q_i μ` on the cone at weight `z`, and `M_j(z) = I - s_j Q_j(z)` keeps the cone and
does not raise any entry (l.397-414).

Holding the site which receives the lost weight is the same as putting "that site is empty" into
the test, so the facts of `ArwMonotonicity` on the projections apply.
-/
import Hyperuniformity.Weight
import ArwMonotonicity.ProjTwice

open scoped ENNReal

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### The held site as part of the test -/

/-- The test with "the site which receives the lost weight is empty" put into it. -/
private noncomputable def held (g : Conf (Option S.V) → ℝ) (ζ : Conf (Option S.V)) : ℝ :=
  if ζ none = some 0 then g ζ else 0

private lemma proj_held (N : Data (Option S.V)) (W E : Finset (Option S.V)) (i : Option S.V)
    (g : Conf (Option S.V) → ℝ) :
    proj N W (insert none E) i g = proj N W E i (S.held g) := by
  have e : avoid N (W.erase i) (insert i (insert none E)) g
      = avoid N (W.erase i) (insert i E) (S.held g) := by
    unfold avoid
    refine congrArg (stab N (W.erase i)) (funext fun ζ => ?_)
    have h : (∀ d ∈ insert i (insert none E), ζ d = some 0)
        ↔ (∀ d ∈ insert i E, ζ d = some 0) ∧ ζ none = some 0 := by
      simp only [Finset.forall_mem_insert]
      tauto
    unfold held
    by_cases c : ∀ d ∈ insert i E, ζ d = some 0
    · by_cases z : ζ none = some 0
      · rw [ite_eq_left (h.2 ⟨c, z⟩), ite_eq_left c, ite_eq_left z]
      · rw [ite_eq_right fun x => z (h.1 x).2, ite_eq_left c, ite_eq_right z]
    · rw [ite_eq_right fun x => c (h.1 x).1, ite_eq_right c]
  funext η
  unfold proj
  rw [e]

private lemma proj_vanish {N : Data (Option S.V)} (hN : Admissible N)
    {W E : Finset (Option S.V)} (hE : none ∈ E) (hW : none ∉ W) (i : S.V)
    (g : Conf (Option S.V) → ℝ) {ζ : Conf (Option S.V)} (h : ζ none ≠ some 0) :
    proj N W E (some i) g ζ = 0 := by
  have hGz : ∀ θ : Conf (Option S.V), θ none ≠ some 0 →
      avoid N (W.erase (some i)) (insert (some i) E) g θ = 0 := fun θ hθ =>
    avoid_eq_zero hN g (Finset.mem_insert_of_mem hE)
      (fun c => hW (Finset.mem_of_mem_erase c)) hθ
  unfold proj
  split_ifs
  · exact hGz ζ h
  · rw [sendOut_eq_zero hGz (some i) (by rwa [emptyAt_apply_ne _ (Option.some_ne_none i).symm]),
      mul_zero]
  · rfl

/-- A test which vanishes unless the held site is empty does not need it to be held. -/
private lemma proj_of_vanish (N : Data (Option S.V)) (W E : Finset (Option S.V)) (i : Option S.V)
    {g : Conf (Option S.V) → ℝ} (hg : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → g ζ = 0) :
    proj N W (insert none E) i g = proj N W E i g := by
  have h : S.held g = g := by
    funext ζ
    unfold held
    split_ifs with c
    exacts [rfl, (hg ζ c).symm]
  rw [S.proj_held, h]

/-! ### The column as a functional -/

private lemma mem_onV (i : S.V) : (some i : Option S.V) ∈ S.onV := by simp [onV]

private lemma none_notMem_onV' : (none : Option S.V) ∉ S.onV := by simp [onV]

private lemma stable_lift (x : S.V → Bool) : StableOn S.onV (S.liftC (ofPattern x)) := by
  intro k hk
  cases k with
  | none => exact absurd hk S.none_notMem_onV'
  | some j =>
    change actives (if x j then none else some 0) = 0
    split_ifs <;> rfl

private lemma colF_mono {μ : (S.V → Bool) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {f g : Conf (Option S.V) → ℝ} (h : ∀ ζ, StableOn S.onV ζ → f ζ ≤ g ζ) :
    S.colF μ f ≤ S.colF μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _ (S.stable_lift x)) (hμ x)

private lemma colF_congr (μ : (S.V → Bool) → ℝ) {f g : Conf (Option S.V) → ℝ}
    (h : ∀ ζ, StableOn S.onV ζ → f ζ = g ζ) : S.colF μ f = S.colF μ g :=
  Finset.sum_congr rfl fun x _ => by rw [h _ (S.stable_lift x)]

private lemma colF_sub (μ : (S.V → Bool) → ℝ) (f g : Conf (Option S.V) → ℝ) :
    S.colF μ (fun ζ => f ζ - g ζ) = S.colF μ f - S.colF μ g := by
  unfold colF
  simp only [mul_sub, Finset.sum_sub_distrib]

/-! ### `Q_i Q_j ≤ Q_i` -/

private lemma colF_projTwice {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r))
    {μ : (S.V → Bool) → ℝ} (hμ : S.Kz r μ) (i j : S.V) {g : Conf (Option S.V) → ℝ}
    (hg : NonnegOn S.onV g) :
    S.colF μ (proj (S.aug r) S.onV S.cem (some j)
        (proj (S.aug r) S.onV S.cem (some i) g))
      ≤ S.colF μ (proj (S.aug r) S.onV S.cem (some i) g) := by
  set N := S.aug r with hNd
  set R := S.onV with hR
  set I : Option S.V := some i with hI
  set J : Option S.V := some j with hJ
  set k := S.held g with hk
  have hiR : I ∈ R := S.mem_onV i
  have hjR : J ∈ R := S.mem_onV j
  have hnR : none ∉ R := S.none_notMem_onV'
  have hk0 : NonnegOn R k := fun η hη => by
    rw [hk]; unfold held; split_ifs
    exacts [hg η hη, le_rfl]
  have hkg : ∀ η, StableOn R η → k η ≤ g η := fun η hη => by
    rw [hk]; unfold held; split_ifs
    exacts [le_rfl, hg η hη]
  have hD : ∀ (l : Option S.V) (f : Conf (Option S.V) → ℝ),
      proj N R S.cem l f = proj N R ∅ l (S.held f) := fun l f => S.proj_held N R ∅ l f
  set h := proj N R S.cem I g with hh
  have hhk : h = proj N R ∅ I k := hD I g
  have hv : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → h ζ = 0 := fun ζ hz =>
    S.proj_vanish hN (Finset.mem_singleton_self _) hnR i g hz
  have hdrop : ∀ (l : Option S.V) (f : Conf (Option S.V) → ℝ),
      (∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → f ζ = 0) →
      proj N R S.cem l f = proj N R ∅ l f := fun l f hf => S.proj_of_vanish N R ∅ l hf
  by_cases hij : i = j
  · have hIJ : J = I := by rw [hI, hJ, hij]
    rw [hIJ, hdrop I h hv]
    refine le_of_eq (S.colF_congr μ fun η hη => ?_)
    rw [hhk]
    exact proj_idem hN hiR k hη
  have hIJ : I ≠ J := fun c => hij (Option.some.inj c)
  set h' := proj N (R.erase J) {J} I k with hh'
  set m := proj N (R.erase I) {I} J k with hm
  have hv' : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → h' ζ = 0 := fun ζ hz => by
    rw [hh', hk, ← S.proj_held]
    exact S.proj_vanish hN (Finset.mem_insert_self _ _)
      (fun c => hnR (Finset.mem_of_mem_erase c)) i g hz
  have hvm : ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → m ζ = 0 := fun ζ hz => by
    rw [hm, hk, ← S.proj_held]
    exact S.proj_vanish hN (Finset.mem_insert_self _ _)
      (fun c => hnR (Finset.mem_of_mem_erase c)) j g hz
  have step1 : S.colF μ (proj N R S.cem J h) ≤ S.colF μ (proj N R S.cem J h') := by
    set F : Conf (Option S.V) → ℝ := fun η => if η J = some 0 then h' η - h η else 0 with hF
    have Fn : NonnegOn R F := fun η hs => by
      simp only [hF]
      split_ifs with c
      · rw [hhk]
        exact sub_nonneg.mpr (proj_le_avoiding hN hIJ hk0 hs hiR c)
      · exact le_rfl
    have pos : 0 ≤ S.colF μ (proj N R S.cem J F) := hμ.proj j F Fn
    have e : proj N R S.cem J F = proj N R S.cem J (fun η => h' η - h η) := by
      have a : avoid N (R.erase J) (insert J S.cem) F =
          avoid N (R.erase J) (insert J S.cem) (fun η => h' η - h η) := by
        unfold avoid
        refine congrArg (stab N (R.erase J)) (funext fun ζ => ?_)
        by_cases c : ∀ d ∈ insert J S.cem, ζ d = some 0
        · rw [ite_eq_left c, ite_eq_left c]
          exact ite_eq_left (c J (Finset.mem_insert_self _ _))
        · rw [ite_eq_right c, ite_eq_right c]
      funext η
      unfold proj
      rw [a]
    rw [e, proj_sub hN, S.colF_sub] at pos
    exact sub_nonneg.mp pos
  have step2 : S.colF μ (proj N R S.cem J h') = S.colF μ (proj N R S.cem I m) := by
    rw [hdrop J h' hv', hdrop I m hvm]
    exact S.colF_congr μ fun η hη =>
      projComm (Option S.V) N hN R I J hiR hjR hIJ k η hη
  have step3 : S.colF μ (proj N R S.cem I m) ≤ S.colF μ h := by
    have pos : 0 ≤ S.colF μ (proj N R S.cem I (fun η => g η - m η)) :=
      hμ.proj i _ fun η hs => sub_nonneg.mpr
        ((proj_avoiding_le hN hIJ.symm hk0 hs hjR).trans (hkg η hs))
    rw [proj_sub hN, S.colF_sub] at pos
    exact sub_nonneg.mp pos
  exact step1.trans (step2.le.trans step3)

/-! ### The two statements -/

private lemma colF_ind (μ : (S.V → Bool) → ℝ) (y : S.V → Bool) : S.colF μ (S.ind y) = μ y := by
  have h : ∀ x, pattern (fun i => S.liftC (ofPattern x) (some i)) = x := fun x => by
    funext i
    change (if x i then (none : Option ℕ) else some 0).isNone = x i
    cases x i <;> rfl
  unfold colF
  rw [Finset.sum_eq_single y]
  · rw [ind, ite_eq_left ⟨rfl, h y⟩, mul_one]
  · intro x _ hx
    rw [ind, ite_eq_right fun c => hx ((h x).symm.trans c.2), mul_zero]
  · exact fun c => absurd (Finset.mem_univ _) c

private lemma ind_nonneg (y : S.V → Bool) : NonnegOn S.onV (S.ind y) := fun ζ _ => by
  unfold ind
  split_ifs <;> norm_num

private lemma van_cem {r : ∀ i, S.A i → ℝ≥0∞} (hN : Admissible (S.aug r)) (i : S.V)
    (g : Conf (Option S.V) → ℝ) :
    ∀ ζ : Conf (Option S.V), ζ none ≠ some 0 → proj (S.aug r) S.onV S.cem (some i) g ζ = 0 :=
  fun _ h => S.proj_vanish hN (Finset.mem_singleton_self _) S.none_notMem_onV' i g h

private lemma projTwiceW (hA : AugAdmissible) (hD : ColumnDual) {r : ∀ i, S.A i → ℝ≥0∞}
    (hr : ∀ i a, r i a ≤ 1) {μ : (S.V → Bool) → ℝ} (hμ : S.Kz r μ) (i j : S.V)
    (y : S.V → Bool) : S.Qop r i (S.Qop r j μ) y ≤ S.Qop r i μ y := by
  have hN := hA S r hr
  change S.colF (S.Qop r j μ) (proj (S.aug r) S.onV S.cem (some i) (S.ind y))
    ≤ S.colF μ (proj (S.aug r) S.onV S.cem (some i) (S.ind y))
  rw [(hD S r hr μ j _ (S.van_cem hN i _)).2.2]
  exact S.colF_projTwice hN hμ i j (S.ind_nonneg y)

private lemma keepKeepsCone (hA : AugAdmissible) (hD : ColumnDual) {r : ∀ i, S.A i → ℝ≥0∞}
    (hr : ∀ i a, r i a ≤ 1) {μ : (S.V → Bool) → ℝ} (hμ : S.Kz r μ) (j : S.V) :
    S.Kz r (S.Mz r j μ) ∧ ∀ y, S.Mz r j μ y ≤ μ y := by
  have hN := hA S r hr
  have s0 := (S.s_pos j).le
  have s1 := (S.s_lt j).le
  have hQ : ∀ y, 0 ≤ S.Qop r j μ y := fun y => hμ.proj j _ (S.ind_nonneg y)
  have hQle : ∀ y, S.Qop r j μ y ≤ μ y := fun y => by
    refine (S.colF_mono hμ.nonneg (g := S.ind y) fun ζ hζ => ?_).trans_eq (S.colF_ind μ y)
    have e : proj (S.aug r) S.onV S.cem (some j) (S.ind y)
        = proj (S.aug r) S.onV ∅ (some j) (S.ind y) :=
      S.proj_of_vanish _ _ ∅ _ fun θ hθ => by rw [ind, ite_eq_right fun c => hθ c.1]
    rw [e]
    exact proj_le_self hN (S.mem_onV j) (S.ind_nonneg y) hζ
  refine ⟨⟨fun y => ?_, fun i g hg => ?_⟩, fun y => ?_⟩
  · exact sub_mul_nonneg_of_le s0 s1 (hQle y) (hμ.nonneg y)
  · set F := proj (S.aug r) S.onV S.cem (some i) g with hF
    have hlin : S.colF (S.Mz r j μ) F = S.colF μ F - S.s j * S.colF (S.Qop r j μ) F := by
      unfold colF Mz
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hlin, (hD S r hr μ j F (S.van_cem hN i g)).2.2]
    exact sub_mul_nonneg_of_le s0 s1 (S.colF_projTwice hN hμ i j hg) (hμ.proj i g hg)
  · exact sub_le_self _ (mul_nonneg s0 (hQ y))

end Sys

open Sys

/-- `Q_i Q_j ≤ Q_i` on the cone, and `M_j(z)` keeps the cone and raises no entry. -/
theorem PieceTwice_holds : PieceTwice := by
  intro hA hD
  exact ⟨fun S r hr μ hμ i j y => S.projTwiceW hA hD hr hμ i j y,
    fun S r hr μ hμ j => S.keepKeepsCone hA hD hr hμ j⟩

end ArwLower
