/-
The first release, seen from an adjacent site `w` (o.350-354, o.363-364): the coefficient of
`{w}` is `s u p^2 tau^2` up to `O(tau^3)`, and the other sets with `w` carry `O(tau^3)`.

For fixed initial bits the release is read as a tree. A set of bits has a nonzero coefficient only
if each of them matters, and then `PathDet.matters` gives paths in the tree. Up to two events of
probability `O(tau^3)` (`Long`: a path or a return path with two or more edges; `Extra`: the
two-step return together with one more closed walk) the only way is `v -> w -> v`, and there the
release is computed.
-/
import HighDimSeeded.Lower.Proofs.ExpansionPiece
import HighDimSeeded.Lower.Proofs.PathDet
import HighDimSeeded.Lower.Proofs.PathProb
import HighDimSeeded.Lower.Proofs.PathTransfer
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Lower.Proofs.Shared.TStep

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace AdjFirst

variable {d n : ℕ}

/-! ## The walk on the torus -/

private lemma walk_le (hn : 1 ≤ n) (x y : Torus d n) : walkT d n x y ≤ tauOf d := by
  have h : (Finset.univ.filter fun e : Fin d × Bool => tstep x e = y).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb =>
      tstep_injective hn x ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  unfold walkT tauOf
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private lemma walk_nonneg' (x y : Torus d n) : 0 ≤ walkT d n x y := by
  unfold walkT
  positivity

private lemma walk_symm (x y : Torus d n) : walkT d n x y = walkT d n y x := by
  have h : ∀ x y : Torus d n,
      (Finset.univ.filter fun e : Fin d × Bool => tstep x e = y).card
        ≤ (Finset.univ.filter fun e : Fin d × Bool => tstep y e = x).card := by
    intro x y
    refine Finset.card_le_card_of_injOn (fun e => (e.1, !e.2)) (fun e he => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, he.2 ▸ tstep_back x e⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq, Bool.not_inj_iff] at hab
      exact Prod.ext hab.1 hab.2
  unfold walkT
  rw [le_antisymm (h x y) (h y x)]

private lemma walk_col (hd : 0 < d) (y : Torus d n) : ∑ x, walkT d n x y = 1 := by
  simp only [walk_symm _ y]
  unfold walkT
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  field_simp

/-- A power of the walk is at most what bounds the previous one. -/
private lemma pow_le (hd : 0 < d) (v : Torus d n) (ℓ : ℕ) (M : ℝ)
    (h : ∀ u, (walkT d n ^ ℓ) v u ≤ M) (x : Torus d n) : (walkT d n ^ (ℓ + 1)) v x ≤ M := by
  rw [pow_succ, Matrix.mul_apply]
  refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (h u)
    (walk_nonneg' u x)).trans ?_
  rw [← Finset.mul_sum, walk_col hd, mul_one]

private lemma pow_mono (hd : 0 < d) (v : Torus d n) (ℓ : ℕ) (M : ℝ)
    (h : ∀ u, (walkT d n ^ ℓ) v u ≤ M) :
    ∀ m, ℓ ≤ m → ∀ x, (walkT d n ^ m) v x ≤ M := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact pow_le hd v m M ih

private lemma pow_one_le (hd : 0 < d) (hn : 1 ≤ n) (v x : Torus d n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (walkT d n ^ ℓ) v x ≤ tauOf d :=
  pow_mono hd v 1 _ (fun u => by rw [pow_one]; exact walk_le hn v u) ℓ hℓ x

private lemma two_le (hn : 1 ≤ n) (v x : Torus d n) (hx : x ≠ v) :
    (walkT d n ^ 2) v x ≤ 4 * tauOf d ^ 2 := by
  have hτ := tau_nonneg d
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  set U := Finset.univ.filter fun u => walkT d n v u ≠ 0 ∧ walkT d n u x ≠ 0 with hU
  have hstep : ∀ a b : Torus d n, walkT d n a b ≠ 0 → ∃ e, b = a + tvec e := by
    intro a b h
    unfold walkT at h
    have h' : (Finset.univ.filter fun e : Fin d × Bool => tstep a e = b) ≠ ∅ := by
      intro h'
      exact h (by rw [h']; simp)
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 h'
    exact ⟨e, by rw [← tstep_eq_add]; exact (Finset.mem_filter.1 he).2.symm⟩
  have hcard : U.card ≤ 4 := by
    have hsub : U ⊆ (Finset.univ.image fun c : Bool => v + tvec (k, c))
        ∪ (Finset.univ.image fun c : Bool => x - tvec (k, c)) := by
      intro u hu
      rw [hU, Finset.mem_filter] at hu
      obtain ⟨e, he⟩ := hstep _ _ hu.2.1
      obtain ⟨f, hf⟩ := hstep _ _ hu.2.2
      have : e.1 = k ∨ f.1 = k := by
        by_contra h
        rw [not_or] at h
        apply hk
        rw [hf, he]
        simp [tvec, tstep, Ne.symm h.1, Ne.symm h.2]
      rcases this with h | h
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, ?_⟩)
        rw [he, ← h]
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨f.2, Finset.mem_univ _, ?_⟩)
        rw [hf, ← h, add_sub_cancel_right]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp)
  rw [pow_two, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ U)]
  · refine (Finset.sum_le_card_nsmul _ _ (tauOf d ^ 2) fun u _ => ?_).trans ?_
    · rw [pow_two]
      exact mul_le_mul (walk_le hn _ _) (walk_le hn _ _) (walk_nonneg' _ _) hτ
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  · intro u _ hu
    rw [hU, Finset.mem_filter] at hu
    simp only [Finset.mem_univ, true_and, not_and_or, not_not] at hu
    rcases hu with h | h <;> simp [h]

/-- Two or more steps to another site cost `tau^2`. -/
private lemma long_le (hd : 0 < d) (hn : 1 ≤ n) (v x : Torus d n) (hx : x ≠ v) (ℓ : ℕ)
    (hℓ : 2 ≤ ℓ) : (walkT d n ^ ℓ) v x ≤ 5 * tauOf d ^ 2 := by
  have hτ := tau_nonneg d
  rcases hℓ.eq_or_lt with rfl | h3
  · exact (two_le hn v x hx).trans (by nlinarith [sq_nonneg (tauOf d)])
  refine pow_mono hd v 3 _ (fun y => ?_) ℓ h3 x
  rw [pow_succ, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have h1 : (walkT d n ^ 2) v v * walkT d n v y ≤ tauOf d ^ 2 := by
    rw [pow_two (tauOf d)]
    exact mul_le_mul (pow_one_le hd hn v v 2 one_le_two) (walk_le hn _ _) (walk_nonneg' _ _) hτ
  have h2 : ∑ u ∈ Finset.univ.erase v, (walkT d n ^ 2) v u * walkT d n u y
      ≤ 4 * tauOf d ^ 2 := by
    refine (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
      (two_le hn v u (Finset.ne_of_mem_erase hu)) (walk_nonneg' u y)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← walk_col hd y]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun u _ _ => walk_nonneg' _ _
  linarith

/-! ## Centred means over finitely many bits -/

/-- The mean of a function of one bit. -/
private lemma mean_one (r : ℝ) (w : Torus d n) (f : Bool → ℝ) :
    ∑ a : Torus d n → Bool, pathT_weight r a * f (a w) = r * f true + (1 - r) * f false := by
  have h : ∀ a : Torus d n → Bool, pathT_weight r a * f (a w)
      = ∏ x, ((if a x then r else 1 - r) * if x = w then f (a x) else 1) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ w (fun x => f (a x))]
    simp [pathT_weight]
  simp only [h]
  rw [← Fintype.prod_sum fun (x : Torus d n) (b : Bool) =>
    (if b then r else 1 - r) * if x = w then f b else 1]
  rw [Finset.prod_eq_single w]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-! ## One coefficient, for one tree -/

private noncomputable def occ (t : List (Fin 2) → TreeDatum d) (v : Torus d n) (b : ℕ)
    (a : Torus d n → Bool) : ℝ :=
  if occW (treeLevels t (hitState {v} a) v b).1 v = true then 1 else 0

private noncomputable def trCoef (r : ℝ) (v : Torus d n) (b : ℕ) (Cs : Finset (Torus d n))
    (t : List (Fin 2) → TreeDatum d) : ℝ :=
  (∑ a, pathT_weight r a * (pathT_centred r Cs a * (occ t v b a - r))) / (r * (1 - r)) ^ Cs.card

private lemma occ_sub {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : List (Fin 2) → TreeDatum d)
    (v : Torus d n) (b : ℕ) (a : Torus d n → Bool) : |occ t v b a - r| ≤ 1 := by
  have : occ t v b a = 0 ∨ occ t v b a = 1 := by
    unfold occ
    split_ifs <;> simp
  rcases this with h | h <;> rw [h, abs_le] <;> constructor <;> linarith [hr.1, hr.2]

private lemma trCoef_le {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (v : Torus d n) (b : ℕ)
    (Cs : Finset (Torus d n)) (t : List (Fin 2) → TreeDatum d) :
    |trCoef r v b Cs t| ≤ 2 ^ Cs.card := by
  have hD : 0 < r * (1 - r) := mul_pos hr.1 (sub_pos.2 hr.2)
  unfold trCoef
  rw [abs_div, abs_of_pos (pow_pos hD _), div_le_iff₀ (pow_pos hD _), ← mul_pow]
  exact pathT_bound hr Cs _ (occ_sub hr t v b)

private lemma trCoef_matters {r : ℝ} {v : Torus d n} {b : ℕ} {Cs : Finset (Torus d n)}
    {t : List (Fin 2) → TreeDatum d} (h : trCoef r v b Cs t ≠ 0) (x : Torus d n) (hx : x ∈ Cs) :
    ∃ a, Matters t v x a b := by
  by_contra h0
  apply h
  unfold trCoef
  rw [pathT_zero r Cs _ x hx fun a => ?_, zero_div]
  have h1 : (treeLevels t (hitState {v} a) v b).1 v
      = (treeLevels t (hitState {v} (Function.update a x (!a x))) v b).1 v :=
    not_not.1 fun h => h0 ⟨a, h⟩
  unfold occ occW
  rw [← h1]

/-- The coefficient of one set is the mean over the trees. -/
private lemma adj1_eq (read : TreeReadStmt) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (v : Torus d n) (b₀ : ℕ)
    (Cs : Finset (Torus d n)) :
    Integrable (trCoef r v b₀ Cs) (treeLaw d lam p) ∧
      adj1 lam r p b₀ v Cs = ∫ t, trCoef r v b₀ Cs t ∂treeLaw d lam p := by
  classical
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have := TreeLaw.isProbabilityMeasure_coin hr'
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := TreeLaw.isProbabilityMeasure_treeLaw (p := p) (d := d) hd hlam
  set μa := Measure.infinitePi fun _ : Torus d n => coin r with hμa
  set μI := Measure.infinitePi fun _ : Torus d n =>
    Measure.infinitePi fun _ : ℕ => instrLaw d lam with hμI
  set μc := Measure.infinitePi fun _ : Torus d n =>
    Measure.infinitePi fun _ : ℕ => coin01 p with hμc
  have hlaw : lawT d n lam r p = (μa.prod μI).prod μc := rfl
  have hassoc := measurePreserving_prodAssoc μa μI μc
  have hins : MeasurePreserving (insOf : KEnvV (Torus d n) d → Ins d n)
      (lawT d n lam r p) (μI.prod μc) := by
    rw [hlaw]
    exact (measurePreserving_snd (μ := μa) (ν := μI.prod μc)).comp hassoc
  set A : (Torus d n → Bool) → Set (Ins d n) := fun a =>
    {i | occW (runI i v (hitState {v} a) b₀).1.1 v = true} with hA
  set T : (Torus d n → Bool) → Set (List (Fin 2) → TreeDatum d) := fun a =>
    {t | occW (treeLevels t (hitState {v} a) v b₀).1 v = true} with hT
  have hAm : ∀ a, MeasurableSet (A a) := by
    intro a
    have e : A a = ⋃ q ∈ {q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) |
        occW q.1.1 v = true}, {i | runI i v (hitState {v} a) b₀ = q} := by
      ext i
      simp [hA]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _)
      fun q _ => (RunMeasStmt_holds d n v (hitState {v} a)).1 b₀ q
  have hTm : ∀ a, MeasurableSet (T a) := by
    intro a
    have e : T a = ⋃ q ∈ {q : Conf (Torus d n) × List (Torus d n × List (Fin 2)) |
        occW q.1 v = true}, {t | treeLevels t (hitState {v} a) v b₀ = q} := by
      ext t
      simp [hT]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _)
      fun q _ => (RunMeasStmt_holds d n v (hitState {v} a)).2.2 b₀ q
  have hread : ∀ a, (μI.prod μc).real (A a) = (treeLaw d lam p).real (T a) := by
    intro a
    have h1 : hitState {v} a v = some 1 := by simp [hitState]
    have h2 : ∀ x, x ≠ v → hitState {v} a x = some 0 ∨ hitState {v} a x = none := by
      intro x hx
      cases h : a x <;> simp [hitState, hx, h]
    have h3 := read d n lam r p hd hlam hr' hp (hitState {v} a) v h1 h2 b₀
      (fun η _ => if occW η v = true then 1 else 0)
    have h4 : ∫⁻ κ, (if occW (levelW tstep κ ∅ v (hitState {v} a, fun _ => 0) b₀).1.1 v = true
        then (1 : ℝ≥0∞) else 0) ∂lawT d n lam r p = (μI.prod μc) (A a) := by
      rw [← hins.measure_preimage (hAm a).nullMeasurableSet,
        ← lintegral_indicator_one (hins.measurable (hAm a))]
      refine lintegral_congr fun κ => ?_
      rw [pathT_run]
      by_cases h : κ ∈ insOf ⁻¹' A a
      · rw [Set.indicator_of_mem h]
        exact ite_eq_left_iff.2 fun h' => absurd h h'
      · rw [Set.indicator_of_notMem h]
        exact ite_eq_right_iff.2 fun h' => absurd h' h
    have h5 : ∫⁻ t, (if occW (treeLevels t (hitState {v} a) v b₀).1 v = true
        then (1 : ℝ≥0∞) else 0) ∂treeLaw d lam p = treeLaw d lam p (T a) := by
      rw [← lintegral_indicator_one (hTm a)]
      refine lintegral_congr fun t => ?_
      by_cases h : t ∈ T a
      · rw [Set.indicator_of_mem h]
        exact ite_eq_left_iff.2 fun h' => absurd h h'
      · rw [Set.indicator_of_notMem h]
        exact ite_eq_right_iff.2 fun h' => absurd h' h
    rw [h4, h5] at h3
    exact congrArg ENNReal.toReal h3
  have ho : ∀ a, (fun t => occ t v b₀ a) = (T a).indicator fun _ => (1 : ℝ) := by
    intro a
    funext t
    simp only [occ, Set.indicator_apply, hT, Set.mem_ofPred_eq]
  have hoint : ∀ a, Integrable (fun t => occ t v b₀ a) (treeLaw d lam p) := fun a => by
    rw [ho]
    exact (integrable_const (1 : ℝ)).indicator (hTm a)
  set D := r * (1 - r) with hD
  set c := fun (t : List (Fin 2) → TreeDatum d) =>
    ∑ a, pathT_weight r a * (pathT_centred r Cs a * (occ t v b₀ a - r)) with hc
  have hterm : ∀ a : Torus d n → Bool, Integrable
      (fun t => pathT_weight r a * (pathT_centred r Cs a * (occ t v b₀ a - r)))
      (treeLaw d lam p) :=
    fun a => (((hoint a).sub (integrable_const r)).const_mul _).const_mul _
  have hcint : Integrable c (treeLaw d lam p) := integrable_finsetSum _ fun a _ => hterm a
  have hmass : ∀ a, μa.real {a} = pathT_weight r a := by
    intro a
    rw [measureReal_def, hμa, Measure.infinitePi_eq_pi, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    cases a x <;> simp [coin, hr.1.le, hr.2.le]
  refine ⟨hcint.div_const _, ?_⟩
  have e0 : adj1 lam r p b₀ v Cs = (∫ t, c t ∂treeLaw d lam p) / D ^ Cs.card := by
    set F : KEnvV (Torus d n) d → ℝ := fun κ =>
      ((insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ - r) * pathT_centred r Cs κ.1.1 with hF
    have hG : ∀ κ, G1 r b₀ ∅ ∅ {v} v {v} κ * ∏ x ∈ Cs, ((if κ.1.1 x then 1 else 0) - r)
        = F κ := by
      intro κ
      have e : G1 r b₀ ∅ ∅ {v} v {v} κ
          = (insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ - r := by
        have hr2 : relE κ ∅ v {v} b₀ = runI (insOf κ) v (hitState {v} κ.1.1) b₀ := by
          unfold relE
          rw [Finset.coe_empty]
          exact pathT_run κ v _ b₀
        unfold G1
        simp only [Finset.mem_singleton_self, ite_true, Finset.prod_empty, one_mul,
          Finset.prod_singleton, hr2, Set.indicator_apply, hA, Set.mem_preimage,
          Set.mem_ofPred_eq]
      rw [e]
      rfl
    have hsum : coefM lam r p (G1 r b₀ ∅ ∅ {v} v) {v} Cs
        = (∫ κ, F κ ∂lawT d n lam r p) / D ^ Cs.card := by
      have h0 : G1 r b₀ ∅ ∅ {v} v (∅ : Finset (Torus d n)) = fun _ => 0 := by
        funext κ
        simp [G1]
      unfold coefM
      rw [Finset.sum_eq_single {v}]
      · simp only [Nat.sub_self, pow_zero, one_mul, hG, hD]
      · intro E hE hne
        rcases Finset.subset_singleton_iff.1 (Finset.mem_powerset.1 hE) with rfl | rfl
        · simp [h0]
        · exact absurd rfl hne
      · exact fun h => absurd (Finset.mem_powerset_self _) h
    rw [adj1, hsum]
    congr 1
    set H : (Torus d n → Bool) × Ins d n → ℝ := fun q =>
      ((A q.1).indicator (fun _ => (1 : ℝ)) q.2 - r) * pathT_centred r Cs q.1 with hH
    have hHm : MeasurableSet {q : (Torus d n → Bool) × Ins d n | q.2 ∈ A q.1} := by
      have e : {q : (Torus d n → Bool) × Ins d n | q.2 ∈ A q.1}
          = ⋃ a, ({a} : Set (Torus d n → Bool)) ×ˢ A a := by
        ext q
        simp
      rw [e]
      exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hAm a)
    have hHint : Integrable H (μa.prod (μI.prod μc)) := by
      have e : H = fun q => ({q : (Torus d n → Bool) × Ins d n | q.2 ∈ A q.1}.indicator
          (fun _ => (1 : ℝ)) q - r) * pathT_centred r Cs q.1 := by
        funext q
        simp only [hH, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [e]
      have h1 : Integrable (fun q : (Torus d n → Bool) × Ins d n => pathT_centred r Cs q.1)
          (μa.prod (μI.prod μc)) :=
        (Integrable.of_finite (μ := μa) (f := pathT_centred r Cs)).comp_fst _
      refine h1.bdd_mul (c := 1 + |r|) ?_ (ae_of_all _ fun q => ?_)
      · exact (((integrable_const (1 : ℝ)).indicator hHm).sub
          (integrable_const r)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        simp only [Set.indicator_apply]
        split_ifs <;> simp
    have hHae : AEStronglyMeasurable H (μa.prod (μI.prod μc)) := hHint.aestronglyMeasurable
    have hFH : ∫ κ, F κ ∂lawT d n lam r p = ∫ q, H q ∂μa.prod (μI.prod μc) := by
      have e : F = fun κ => H (MeasurableEquiv.prodAssoc κ) := rfl
      rw [e, hlaw]
      exact hassoc.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding H
    rw [hFH, integral_prod _ hHint, integral_fintype .of_finite]
    rw [show (∫ t, c t ∂treeLaw d lam p)
        = ∑ a, ∫ t, pathT_weight r a * (pathT_centred r Cs a * (occ t v b₀ a - r))
          ∂treeLaw d lam p
        from integral_finsetSum _ fun a _ => hterm a]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∫ i, H (a, i) ∂μI.prod μc
        = ((μI.prod μc).real (A a) - r) * pathT_centred r Cs a := by
      simp only [hH]
      rw [integral_mul_const, integral_sub ((integrable_const (1 : ℝ)).indicator (hAm a))
        (integrable_const r), integral_indicator_const _ (hAm a), integral_const, probReal_univ,
        one_smul, smul_eq_mul, mul_one]
    have h2 : ∫ t, occ t v b₀ a ∂treeLaw d lam p = (treeLaw d lam p).real (T a) := by
      rw [ho, integral_indicator_const _ (hTm a), smul_eq_mul, mul_one]
    rw [h1, hmass, hread, smul_eq_mul, integral_const_mul, integral_const_mul,
      integral_sub (hoint a) (integrable_const r), h2, integral_const, probReal_univ, one_smul]
    ring
  rw [e0, ← integral_div]
  rfl

/-! ## The release along the two-step return -/

private lemma fold_at (t : List (Fin 2) → TreeDatum d) (y : Torus d n)
    (l : List (Torus d n × List (Fin 2))) :
    ∀ q : Conf (Torus d n) × List (Torus d n × List (Fin 2)), (∀ e ∈ l, e.1 ≠ y) →
      (l.foldl (treeDeliver t) q).1 y = q.1 y := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons z l ih =>
    intro q h
    rw [List.foldl_cons, ih _ fun e he => h e (List.mem_cons_of_mem _ he)]
    exact Function.update_of_ne (h z List.mem_cons_self).symm _ _

private lemma fold_head (t : List (Fin 2) → TreeDatum d)
    (l : List (Torus d n × List (Fin 2))) :
    ∀ q : Conf (Torus d n) × List (Torus d n × List (Fin 2)),
      (∀ e ∈ l, e.2.head? = some 0) → (∀ e ∈ q.2, e.2.head? = some 0) →
      ∀ e ∈ (l.foldl (treeDeliver t) q).2, e.2.head? = some 0 := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons z l ih =>
    intro q hl hq
    rw [List.foldl_cons]
    refine ih _ (fun e he => hl e (List.mem_cons_of_mem _ he)) fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact hq e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    simp only [List.head?_append, hl z List.mem_cons_self]
    rfl

private lemma levels_head (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n))
    (v : Torus d n) : ∀ k, ∀ e ∈ (treeLevels t st v k).2, e.2.head? = some 0 := by
  intro k
  induction k with
  | zero =>
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have h1 := (List.mem_filter.1 hi).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have : i.val < 1 := lt_of_lt_of_le h1.1 (by split <;> omega)
    have : i = 0 := by omega
    simp [this]
  | succ k ih => exact fold_head t _ _ ih (by simp)

/-- The release when `w` is the first site proposed and the only return is from there. -/
private lemma occ_path (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (hwv : w ≠ v)
    (j : Fin 2) (h0 : tstep v ((t []).2 0).1 = w) (h1 : tstep w ((t [0]).2 j).1 = v) (b : ℕ)
    (hb : 2 ≤ b)
    (hfree : ∀ y : List (Fin 2), y.length ≤ b → y.head? = some 0 → 2 ≤ y.length → y ≠ [0, j] →
      propSite t v y ≠ v) (a : Torus d n → Bool) :
    occ t v b a =
      if (t []).1 = false ∧ ((t []).2 0).2 = true ∧
          j.val < 1 + (if a w = true then 1 else 0) - (if (t [0]).1 = true then 1 else 0) ∧
          ((t [0]).2 j).2 = true
      then (if (t [0, j]).1 = true then 1 else 0)
      else (if (t []).1 = true then 1 else 0) := by
  have hocc : ∀ (η : Conf (Torus d n)) (β : Bool), η v = (if β then none else some 0) →
      (if occW η v = true then (1 : ℝ) else 0) = if β = true then 1 else 0 := by
    intro η β h
    cases β <;> simp [occW, h]
  set st := hitState {v} a with hst
  set st0 := Function.update st v (if (t []).1 then none else some 0) with hst0
  have hL0 : treeLevels t st v 0
      = (st0, treeKids v [] (t []) (if (t []).1 then 0 else 1)) := rfl
  have hstop : treeKids v [] (t []) (if (t []).1 then 0 else 1) = [] →
      ∀ k, treeLevels t st v k = (st0, []) := by
    intro h k
    induction k with
    | zero => rw [hL0, h]
    | succ k ih => simp [treeLevels, ih]
  have hroot : st0 v = if (t []).1 then none else some 0 := by rw [hst0, Function.update_self]
  by_cases hgo : (t []).1 = false ∧ ((t []).2 0).2 = true
  swap
  · have hk : treeKids v [] (t []) (if (t []).1 then 0 else 1) = [] := by
      unfold treeKids
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro i _ hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      cases hβ : (t []).1
      · rw [hβ] at hi
        have : i = 0 := by
          have : i.val < 1 := hi.1
          omega
        exact hgo ⟨hβ, this ▸ hi.2⟩
      · rw [hβ] at hi
        exact Nat.not_lt_zero _ hi.1
    rw [ite_eq_right fun h => hgo ⟨h.1, h.2.1⟩]
    unfold occ
    rw [← hst, hstop hk]
    exact hocc _ _ hroot
  obtain ⟨hβ, hret⟩ := hgo
  have hk : treeKids v [] (t []) (if (t []).1 then 0 else 1) = [(w, [0])] := by
    simp [treeKids, hβ, List.finRange_succ, hret, h0]
  set β0 := (t [0]).1 with hβ0
  set m : ℕ := 1 + (if a w = true then 1 else 0) - (if β0 = true then 1 else 0) with hm
  set st1 := Function.update st0 w (if β0 then none else some 0) with hst1
  have hstw : (if st0 w = none then 1 else 0 : ℕ) = if a w = true then 1 else 0 := by
    have : st0 w = if a w = true then none else some 0 := by
      simp [hst0, hst, hitState, hwv]
    rw [this]
    cases a w <;> simp
  have hL1 : treeLevels t st v 1 = (st1, treeKids w [0] (t [0]) m) := by
    show (treeLevels t st v 0).2.foldl (treeDeliver t) ((treeLevels t st v 0).1, []) = _
    rw [hL0, hk]
    simp only [List.foldl_cons, List.foldl_nil, treeDeliver, List.nil_append, ← hβ0, hstw, ← hm,
      ← hst1]
  have h2 : (treeLevels t st v 2).1 v
      = if j.val < m ∧ ((t [0]).2 j).2 = true then (if (t [0, j]).1 then none else some 0)
        else some 0 := by
    have hv1 : st1 v = some 0 := by
      rw [hst1, Function.update_of_ne hwv.symm, hroot, hβ]
      rfl
    have hother : ∀ i : Fin 2, i ≠ j → tstep w ((t [0]).2 i).1 ≠ v := by
      intro i hi h
      refine hfree [0, i] (by simpa using hb) rfl le_rfl (by simpa using hi) ?_
      show tstep (tstep v ((t []).2 0).1) ((t [0]).2 i).1 = v
      rw [h0, h]
    have h2' : treeLevels t st v 2
        = (treeKids w [0] (t [0]) m).foldl (treeDeliver t) (st1, []) := by
      show (treeLevels t st v 1).2.foldl (treeDeliver t) ((treeLevels t st v 1).1, []) = _
      rw [hL1]
    have hkids : treeKids w [0] (t [0]) m
        = (if 0 < m ∧ ((t [0]).2 0).2 = true then [(tstep w ((t [0]).2 0).1, [0, 0])] else [])
          ++ (if 1 < m ∧ ((t [0]).2 1).2 = true then [(tstep w ((t [0]).2 1).1, [0, 1])]
              else []) := by
      have e : (List.finRange 2) = [0, 1] := rfl
      unfold treeKids
      rw [e]
      simp only [List.filter_cons, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq,
        Fin.val_zero, Fin.val_one]
      split_ifs <;> simp
    rw [h2', hkids, List.foldl_append]
    have one : ∀ (q : Conf (Torus d n) × List (Torus d n × List (Fin 2))) (i : Fin 2) (c : Prop)
        [Decidable c],
        ((if c then [(tstep w ((t [0]).2 i).1, [0, i])] else []).foldl (treeDeliver t) q).1 v
          = if c ∧ i = j then (if (t [0, i]).1 then none else some 0) else q.1 v := by
      intro q i c _
      by_cases hc : c
      swap
      · simp [hc]
      by_cases hi : i = j
      · subst hi
        simp [hc, treeDeliver, h1]
      · simp [hc, hi, treeDeliver, Function.update_of_ne (hother i hi).symm]
    rw [one, one]
    simp only [hv1]
    fin_cases j <;> simp
  have hlater : ∀ k, 2 ≤ k → k ≤ b → (treeLevels t st v k).1 v = (treeLevels t st v 2).1 v := by
    intro k hk2
    induction k, hk2 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk2 ih =>
      intro hkb
      rw [← ih (by omega)]
      refine fold_at t v _ _ fun e he => ?_
      rw [levels_site t st v k e he, ← pathT_site]
      have hl := levels_length t st v k e he
      refine hfree e.2 (by omega) (levels_head t st v k e he) (by omega) fun h => ?_
      rw [h] at hl
      simp at hl
      omega
  unfold occ
  rw [← hst]
  have hfin := (hlater b hb le_rfl).trans h2
  by_cases hc : j.val < m ∧ ((t [0]).2 j).2 = true
  · rw [ite_eq_left hc] at hfin
    rw [hocc _ _ hfin]
    exact (ite_eq_left ⟨hβ, hret, hc.1, hc.2⟩).symm
  · rw [ite_eq_right hc] at hfin
    rw [hocc _ false (by simpa using hfin), hβ]
    exact (ite_eq_right fun h => hc ⟨h.2.2.1, h.2.2.2⟩).symm

/-! ## The two rare events -/

/-- The edges whose parents have length below `b`. -/
private def edges (b : ℕ) : Finset (List (Fin 2) × Fin 2) := PathProb.short (b - 1) ×ˢ Finset.univ

private lemma mem_edges {b : ℕ} {g : List (Fin 2) × Fin 2} (h : g.1.length < b) : g ∈ edges b :=
  Finset.mem_product.2 ⟨PathProb.mem_short _ _ (by omega), Finset.mem_univ _⟩

/-- A path and a return with two or more edges in one of them. -/
private def Long (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (b : ℕ) : Prop :=
  ∃ x : List (Fin 2), x.length ≤ b ∧ ∃ es : List (List (Fin 2) × Fin 2), es.Nodup ∧
    (∀ g ∈ es, g.1.length < b ∧ ¬(g.1 ++ [g.2]) <+: x) ∧ 1 ≤ x.length ∧ 1 ≤ es.length ∧
    (2 ≤ x.length ∨ 2 ≤ es.length) ∧ propSite t v x = w ∧
    es.foldl (fun y g => tstep y ((t g.1).2 g.2).1) w = v

/-- The direction of the edge `g`. -/
private abbrev dir (t : List (Fin 2) → TreeDatum d) (g : List (Fin 2) × Fin 2) :
    Fin d × Bool := ((t g.1).2 g.2).1

/-- The two-step return in the direction `e` and one more closed walk. -/
private def Extra (n : ℕ) (e : Fin d × Bool) (b : ℕ) (t : List (Fin 2) → TreeDatum d) : Prop :=
  ∃ j : Fin 2, dir t ([], 0) = e ∧ dir t ([0], j) = (e.1, !e.2) ∧
    ∃ S ∈ (edges b).powerset, ∃ f ∈ S, f ≠ ([], 0) ∧ f ≠ ([0], j) ∧
      ∑ g ∈ S, (tvec (dir t g) : Torus d n) = 0

private lemma long_prob (b : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ) (lam p : ℝ), 0 < d → 1 ≤ n →
    0 < lam → ∀ v w : Torus d n, w ≠ v →
      (treeLaw d lam p).real {t | Long t v w b} ≤ K * tauOf d ^ 3 := by
  classical
  set Y : Finset (List (List (Fin 2) × Fin 2)) :=
    (List.finite_length_le ↥(edges b) (edges b).card).toFinset.image (List.map Subtype.val) with hY
  set I := (PathProb.short b ×ˢ Y).filter fun c => c.2.Nodup ∧
    (∀ g ∈ c.2, ¬(g.1 ++ [g.2]) <+: c.1) ∧ 1 ≤ c.1.length ∧ 1 ≤ c.2.length ∧
    (2 ≤ c.1.length ∨ 2 ≤ c.2.length) with hI
  refine ⟨5 * I.card, by positivity, ?_⟩
  intro d n lam p hd hn hlam v w hwv
  have := TreeLaw.isProbabilityMeasure_treeLaw (p := p) (d := d) hd hlam
  have hτ := tau_nonneg d
  set E := fun c : List (Fin 2) × List (List (Fin 2) × Fin 2) =>
    {t : List (Fin 2) → TreeDatum d | propSite t v c.1 = w ∧
      c.2.foldl (fun y g => tstep y ((t g.1).2 g.2).1) w = v} with hE
  have sub : {t : List (Fin 2) → TreeDatum d | Long t v w b} ⊆ ⋃ c ∈ I, E c := by
    rintro t ⟨x, hx, es, hnd, ho, h1, h2, h3, hp, hf⟩
    have hm : ∀ g ∈ es, g ∈ edges b := fun g hg => mem_edges (ho g hg).1
    refine Set.mem_iUnion₂.2 ⟨(x, es), ?_, hp, hf⟩
    rw [hI, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨PathProb.mem_short _ _ hx, ?_⟩, hnd, fun g hg => (ho g hg).2, h1, h2, h3⟩
    refine Finset.mem_image.2
      ⟨es.attachWith (· ∈ edges b) hm, ?_, List.attachWith_map_subtype_val _⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, List.length_attachWith,
      ← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun g hg => hm g (List.mem_toFinset.1 hg)
  have each : ∀ c ∈ I, (treeLaw d lam p).real (E c) ≤ 5 * tauOf d ^ 3 := by
    rintro ⟨x, es⟩ hc
    rw [hI, Finset.mem_filter] at hc
    obtain ⟨-, hnd, ho, h1, h2, h3⟩ := hc
    refine (PathProb.witness_le hd hlam v w x es hnd ho).trans ?_
    rcases h3 with h | h
    · exact (mul_le_mul (long_le hd hn v w hwv _ h) (pow_one_le hd hn w v _ h2)
        (PathProb.walk_nonneg _ _ _) (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul (pow_one_le hd hn v w _ h1) (long_le hd hn w v hwv.symm _ h)
        (PathProb.walk_nonneg _ _ _) hτ).trans_eq (by ring)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum each).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Two prescribed edges and one linear relation through a third cost `tau^3`. -/
private lemma three_prob {lam p : ℝ} (hd : 0 < d) (hn : 1 ≤ n) (hlam : 0 < lam)
    (g0 g1 f : List (Fin 2) × Fin 2) (e0 e1 : Fin d × Bool) (S : Finset (List (Fin 2) × Fin 2))
    (h01 : g0 ≠ g1) (hf : f ∈ S) (hf0 : f ≠ g0) (hf1 : f ≠ g1) :
    (treeLaw d lam p).real {t | dir t g0 = e0 ∧ dir t g1 = e1 ∧
      ∑ g ∈ S, (tvec (dir t g) : Torus d n) = 0} ≤ tauOf d ^ 3 := by
  classical
  have := TreeLaw.isProbabilityMeasure_treeLaw (p := p) (d := d) hd hlam
  set T := insert g0 (insert g1 S) with hT
  have m0 : g0 ∈ T := Finset.mem_insert_self _ _
  have m1 : g1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mS : ∀ g ∈ S, g ∈ T := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)
  -- a direction on each edge of `T`, extended
  set ext' : (↥T → Fin d × Bool) → List (Fin 2) × Fin 2 → Fin d × Bool :=
    fun h g => if hg : g ∈ T then h ⟨g, hg⟩ else e0 with hext
  have eext : ∀ (h : ↥T → Fin d × Bool) g (hg : g ∈ T), ext' h g = h ⟨g, hg⟩ := by
    intro h g hg
    simp only [hext, dite_eq_left hg]
  set G := Finset.univ.filter fun h : ↥T → Fin d × Bool =>
    ext' h g0 = e0 ∧ ext' h g1 = e1 ∧ ∑ g ∈ S, (tvec (ext' h g) : Torus d n) = 0 with hG
  have sub : {t : List (Fin 2) → TreeDatum d | dir t g0 = e0 ∧ dir t g1 = e1 ∧
      ∑ g ∈ S, (tvec (dir t g) : Torus d n) = 0}
      ⊆ ⋃ h ∈ G, {t | ∀ g : ↥T,
          ((t (g : List (Fin 2) × Fin 2).1).2 (g : List (Fin 2) × Fin 2).2).1 = h g} := by
    rintro t ⟨h0, h1, hs⟩
    refine Set.mem_iUnion₂.2 ⟨fun g => dir t g.1, ?_, fun g => rfl⟩
    have e : ∀ g ∈ T, ext' (fun g => dir t g.1) g = dir t g := fun g hg =>
      eext (fun g : ↥T => dir t g.1) g hg
    rw [hG, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (e _ m0).trans h0, (e _ m1).trans h1, ?_⟩
    rw [← hs]
    exact Finset.sum_congr rfl fun g hg => by rw [e g (mS g hg)]
  set T' := ((T.erase g0).erase g1).erase f with hT'
  have hcardT : T'.card + 3 = T.card := by
    have a1 : g1 ∈ T.erase g0 := Finset.mem_erase.2 ⟨h01.symm, m1⟩
    have a2 : f ∈ (T.erase g0).erase g1 :=
      Finset.mem_erase.2 ⟨hf1, Finset.mem_erase.2 ⟨hf0, mS f hf⟩⟩
    have b1 := Finset.card_erase_add_one m0
    have b2 := Finset.card_erase_add_one a1
    have b3 := Finset.card_erase_add_one a2
    rw [hT']
    omega
  have hGcard : G.card ≤ (2 * d) ^ T'.card := by
    have hsub : ∀ g ∈ T', g ∈ T := fun g hg =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (↥T' → Fin d × Bool)))
      (fun h g => h ⟨g.1, hsub g.1 g.2⟩) (fun _ _ => Finset.mem_univ _) ?_).trans
      (le_of_eq (by simp [mul_comm]))
    intro h hh h' hh' heq
    rw [hG, Finset.mem_coe, Finset.mem_filter] at hh hh'
    have same : ∀ g ∈ T, g ≠ f → ext' h g = ext' h' g := by
      intro g hg hgf
      rcases eq_or_ne g g0 with rfl | h0
      · rw [hh.2.1, hh'.2.1]
      rcases eq_or_ne g g1 with rfl | h1
      · rw [hh.2.2.1, hh'.2.2.1]
      have : g ∈ T' := by
        rw [hT']
        exact Finset.mem_erase.2 ⟨hgf, Finset.mem_erase.2 ⟨h1, Finset.mem_erase.2 ⟨h0, hg⟩⟩⟩
      rw [eext h g hg, eext h' g hg]
      exact congrFun heq ⟨g, this⟩
    have atf : ext' h f = ext' h' f := by
      apply tvec_injective (n := n) hn
      have a := hh.2.2.2
      have a' := hh'.2.2.2
      rw [← Finset.add_sum_erase _ _ hf] at a a'
      have : ∑ g ∈ S.erase f, (tvec (ext' h g) : Torus d n)
          = ∑ g ∈ S.erase f, (tvec (ext' h' g) : Torus d n) :=
        Finset.sum_congr rfl fun g hg => by
          rw [same g (mS g (Finset.mem_of_mem_erase hg)) (Finset.ne_of_mem_erase hg)]
      rw [this] at a
      exact add_right_cancel (a.trans a'.symm)
    funext g
    rw [← eext h g.1 g.2, ← eext h' g.1 g.2]
    rcases eq_or_ne g.1 f with h1 | h1
    · rw [h1, atf]
    · exact same g.1 g.2 h1
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hcyl : ∀ h : ↥T → Fin d × Bool, (treeLaw d lam p).real
      {t | ∀ g : ↥T, ((t (g : List (Fin 2) × Fin 2).1).2 (g : List (Fin 2) × Fin 2).2).1 = h g}
        = tauOf d ^ T.card := by
    intro h
    rw [TreeLaw.treeLaw_dirs hd hlam (fun g : ↥T => (g : List (Fin 2) × Fin 2))
      Subtype.val_injective h, Fintype.card_coe]
  rw [Finset.sum_congr rfl fun h _ => hcyl h, Finset.sum_const, nsmul_eq_mul, ← hcardT, pow_add,
    ← mul_assoc]
  refine mul_le_of_le_one_left (pow_nonneg (tau_nonneg d) 3) ?_
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have h1 : (G.card : ℝ) ≤ (2 * d : ℝ) ^ T'.card := by exact_mod_cast hGcard
  unfold tauOf
  rw [div_pow, one_pow, mul_one_div, div_le_one (pow_pos hd0 _)]
  exact h1

private lemma extra_prob (b : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ) (lam p : ℝ), 0 < d → 1 ≤ n →
    0 < lam → ∀ e : Fin d × Bool,
      (treeLaw d lam p).real {t | Extra n e b t} ≤ K * tauOf d ^ 3 := by
  classical
  refine ⟨2 * (2 ^ (edges b).card * (edges b).card), by positivity, ?_⟩
  intro d n lam p hd hn hlam e
  have := TreeLaw.isProbabilityMeasure_treeLaw (p := p) (d := d) hd hlam
  have hτ := tau_nonneg d
  set E := fun (j : Fin 2) (S : Finset (List (Fin 2) × Fin 2)) (f : List (Fin 2) × Fin 2) =>
    {t : List (Fin 2) → TreeDatum d | f ≠ ([], 0) ∧ f ≠ ([0], j) ∧ dir t ([], 0) = e ∧
      dir t ([0], j) = (e.1, !e.2) ∧ ∑ g ∈ S, (tvec (dir t g) : Torus d n) = 0} with hE
  have sub : {t : List (Fin 2) → TreeDatum d | Extra n e b t}
      ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin 2)), ⋃ S ∈ (edges b).powerset, ⋃ f ∈ S, E j S f := by
    rintro t ⟨j, h0, h1, S, hS, f, hf, a, b', hs⟩
    exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_univ _, Set.mem_iUnion₂.2 ⟨S, hS,
      Set.mem_iUnion₂.2 ⟨f, hf, a, b', h0, h1, hs⟩⟩⟩
  have each : ∀ j S, ∀ f ∈ S, (treeLaw d lam p).real (E j S f) ≤ tauOf d ^ 3 := by
    intro j S f hf
    by_cases h : f ≠ ([], 0) ∧ f ≠ ([0], j)
    swap
    · have : E j S f = ∅ := by
        ext t
        exact ⟨fun ht => absurd ⟨ht.1, ht.2.1⟩ h, fun h => h.elim⟩
      rw [this, measureReal_empty]
      positivity
    refine (measureReal_mono (s₂ := {t | dir t ([], 0) = e ∧ dir t ([0], j) = (e.1, !e.2) ∧
      ∑ g ∈ S, (tvec (dir t g) : Torus d n) = 0}) (fun t ht => ht.2.2) (measure_ne_top _ _)).trans
      (three_prob hd hn hlam ([], 0) ([0], j) f e (e.1, !e.2) S (by simp) hf h.1 h.2)
  have hS : ∀ j, ∀ S ∈ (edges b).powerset,
      (treeLaw d lam p).real (⋃ f ∈ S, E j S f) ≤ (edges b).card * tauOf d ^ 3 := by
    intro j S hS
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun f hf => each j S f hf).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hS)) (by positivity)
  have hj : ∀ j : Fin 2, (treeLaw d lam p).real (⋃ S ∈ (edges b).powerset, ⋃ f ∈ S, E j S f)
      ≤ 2 ^ (edges b).card * ((edges b).card * tauOf d ^ 3) := by
    intro j
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hS j)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
    norm_num
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

/-! ## What matters is the two-step return -/

private lemma foldl_sum (l : List (Fin d × Bool)) (y : Torus d n) :
    l.foldl tstep y = y + (l.map tvec).sum := by
  induction l generalizing y with
  | nil => simp
  | cons e l ih => rw [List.foldl_cons, ih, tstep_eq_add, List.map_cons, List.sum_cons, add_assoc]

/-- A path of the tree and edges off it which lead to `v` close a walk. -/
private lemma extra_of (t : List (Fin 2) → TreeDatum d) (v : Torus d n) (e : Fin d × Bool)
    (b : ℕ) (j k : Fin 2) (h0 : dir t ([], 0) = e) (h1 : dir t ([0], j) = (e.1, !e.2))
    (y : List (Fin 2)) (hy : y.length ≤ b) (hyk : ∃ y', y = 0 :: k :: y') (hyj : y ≠ [0, j])
    (es : List (List (Fin 2) × Fin 2)) (hnd : es.Nodup)
    (ho : ∀ g ∈ es, g.1.length < b ∧ ¬(g.1 ++ [g.2]) <+: y)
    (hf : es.foldl (fun z g => tstep z ((t g.1).2 g.2).1) (propSite t v y) = v) :
    Extra n e b t := by
  classical
  set P : List (List (Fin 2) × Fin 2) :=
    List.ofFn fun i : Fin y.length => (y.take i, y[(i : ℕ)]) with hP
  have hPn : P.Nodup := by
    rw [hP, List.nodup_ofFn]
    intro a a' h
    have := congrArg (fun g => g.1.length) h
    simp only [List.length_take] at this
    have := a.2
    have := a'.2
    exact Fin.ext (by omega)
  have hdis : List.Disjoint P es := by
    intro g hg hg'
    rw [hP, List.mem_ofFn] at hg
    obtain ⟨i, rfl⟩ := hg
    apply (ho _ hg').2
    dsimp only
    rw [← List.take_succ_eq_append_getElem i.2]
    exact List.take_prefix _ _
  have hPe : ∀ g ∈ P, g.1.length < b := by
    intro g hg
    rw [hP, List.mem_ofFn] at hg
    obtain ⟨i, rfl⟩ := hg
    simp only [List.length_take]
    have := i.2
    omega
  have hsum : ((P ++ es).map fun g => (tvec (dir t g) : Torus d n)).sum = 0 := by
    have h2 : propSite t v y = v + (P.map fun g => (tvec (dir t g) : Torus d n)).sum := by
      rw [PathProb.propSite_eq, foldl_sum, hP, List.map_ofFn, List.map_ofFn]
      rfl
    have h3 : es.foldl (fun z g => tstep z ((t g.1).2 g.2).1) (propSite t v y)
        = propSite t v y + (es.map fun g => (tvec (dir t g) : Torus d n)).sum := by
      rw [show es.foldl (fun z g => tstep z ((t g.1).2 g.2).1) (propSite t v y)
          = (es.map (dir t)).foldl tstep (propSite t v y) from (List.foldl_map ..).symm,
        foldl_sum, List.map_map]
      rfl
    rw [h3, h2, add_assoc] at hf
    rw [List.map_append, List.sum_append]
    exact add_left_cancel (a := v) (by rw [add_zero]; exact hf)
  have hnd' : (P ++ es).Nodup := List.nodup_append'.2 ⟨hPn, hnd, hdis⟩
  refine ⟨j, h0, h1, (P ++ es).toFinset, ?_, ?_⟩
  · rw [Finset.mem_powerset]
    intro g hg
    rw [List.mem_toFinset, List.mem_append] at hg
    exact mem_edges (hg.elim (hPe g) fun h => (ho g h).1)
  have hmem : ∀ i (hi : i < y.length), (y.take i, y[i]) ∈ (P ++ es).toFinset := by
    intro i hi
    rw [List.mem_toFinset, List.mem_append, hP, List.mem_ofFn]
    exact Or.inl ⟨⟨i, hi⟩, rfl⟩
  have hs : ∑ g ∈ (P ++ es).toFinset, (tvec (dir t g) : Torus d n) = 0 := by
    rw [List.sum_toFinset _ hnd', hsum]
  obtain ⟨y', rfl⟩ := hyk
  by_cases hk : k = j
  swap
  · exact ⟨([0], k), hmem 1 (by simp), by simp, by simp [hk], hs⟩
  rcases y' with _ | ⟨l, y'⟩
  · exact (hyj (by rw [hk])).elim
  · exact ⟨([0, k], l), hmem 2 (by simp), by simp, by simp, hs⟩

/-- Unless `Long`, the bit at `w` matters only along `v → w → v`. -/
private lemma pattern {t : List (Fin 2) → TreeDatum d} {v : Torus d n} {e : Fin d × Bool}
    {b : ℕ} (hn : 1 ≤ n) (hwv : tstep v e ≠ v) {a : Torus d n → Bool}
    (hm : Matters t v (tstep v e) a b) (hL : ¬Long t v (tstep v e) b) :
    ∃ j : Fin 2, dir t ([], 0) = e ∧ dir t ([0], j) = (e.1, !e.2) := by
  obtain ⟨x, hx0, hx, hp, es, hnd, ho, hf, h1⟩ := PathDet.matters t v _ a b hwv hm
  have hx1 : 1 ≤ x.length := by
    rcases x with _ | ⟨i, x⟩
    · simp at hx0
    · simp
  have hes1 : 1 ≤ es.length := by
    rcases es with _ | ⟨g, es⟩
    · exact (hwv hf).elim
    · simp
  have hx2 : ¬2 ≤ x.length := fun h =>
    hL ⟨x, hx, es, hnd, ho, hx1, hes1, Or.inl h, hp, hf⟩
  have hes2 : ¬2 ≤ es.length := fun h =>
    hL ⟨x, hx, es, hnd, ho, hx1, hes1, Or.inr h, hp, hf⟩
  have hx' : x = [0] := by
    rcases x with _ | ⟨i, _ | ⟨i', x⟩⟩
    · simp at hx1
    · simp only [List.head?_cons, Option.some.injEq] at hx0
      rw [hx0]
    · exact (hx2 (by simp)).elim
  obtain ⟨g, hg⟩ := List.length_eq_one_iff.1 (by omega : es.length = 1)
  obtain ⟨hg0, hgs⟩ := h1 g hg
  have hgb : g.1.length < b := (ho g (by simp [hg])).1
  have hu : g.1 = [0] := by
    by_contra hu
    have hu2 : 2 ≤ g.1.length := by
      rcases hh : g.1 with _ | ⟨i, _ | ⟨i', u⟩⟩
      · simp [hh] at hg0
      · rw [hh] at hg0 hu
        simp only [List.head?_cons, Option.some.injEq] at hg0
        exact (hu (by rw [hg0])).elim
      · simp
    refine hL ⟨g.1, hgb.le, es, hnd, fun g' hg' => ?_, by omega, hes1, Or.inl hu2, hgs, hf⟩
    rw [hg, List.mem_singleton] at hg'
    subst hg'
    refine ⟨hgb, fun h => ?_⟩
    have := h.length_le
    simp at this
  have e0 : dir t ([], 0) = e := by
    rw [hx'] at hp
    exact tstep_injective hn v hp
  refine ⟨g.2, e0, ?_⟩
  rw [hg] at hf
  simp only [List.foldl_cons, List.foldl_nil, hu] at hf
  exact tstep_injective hn (tstep v e) (hf.trans (tstep_back v e).symm)

/-- With the two-step return, another bit which matters gives one more closed walk. -/
private lemma other {t : List (Fin 2) → TreeDatum d} {v z : Torus d n} {e : Fin d × Bool}
    {b : ℕ} {j : Fin 2} (h0 : dir t ([], 0) = e) (h1 : dir t ([0], j) = (e.1, !e.2))
    (hzv : z ≠ v) (hzw : z ≠ tstep v e) {a : Torus d n → Bool} (hm : Matters t v z a b) :
    Extra n e b t := by
  obtain ⟨y, hy0, hy, hp, es, hnd, ho, hf, -⟩ := PathDet.matters t v z a b hzv hm
  have h0' : propSite t v [0] = tstep v e := by
    show tstep v (dir t ([], 0)) = _
    rw [h0]
  rcases y with _ | ⟨i, y⟩
  · simp at hy0
  simp only [List.head?_cons, Option.some.injEq] at hy0
  subst hy0
  rcases y with _ | ⟨k, y⟩
  · exact (hzw (hp.symm.trans h0')).elim
  refine extra_of t v e b j k h0 h1 (0 :: k :: y) hy ⟨y, rfl⟩ (fun h => hzv ?_) es hnd ho
    (by rw [hp]; exact hf)
  rw [← hp, h]
  show tstep (tstep v (dir t ([], 0))) (dir t ([0], j)) = v
  rw [h0, h1, tstep_back]

/-! ## The leading term -/

/-- The data of the leading event at the three addresses `[]`, `[0]`, `[0, j]`. -/
private def box (e : Fin d × Bool) (j : Fin 2) (u : List (Fin 2)) : Set (TreeDatum d) :=
  if u = [] then
    {false} ×ˢ Set.univ.pi fun i => if i = 0 then {e} ×ˢ {true} else Set.univ
  else if u = [0] then
    {decide (j = 0)} ×ˢ Set.univ.pi fun i =>
      if i = j then {((e.1, !e.2) : Fin d × Bool)} ×ˢ {true} else Set.univ
  else {true} ×ˢ Set.univ

private def lead (e : Fin d × Bool) (j : Fin 2) : Set (List (Fin 2) → TreeDatum d) :=
  {t | ∀ u ∈ ({[], [0], [0, j]} : Finset (List (Fin 2))), t u ∈ box e j u}

private lemma mem_lead (e : Fin d × Bool) (j : Fin 2) (t : List (Fin 2) → TreeDatum d) :
    t ∈ lead e j ↔ ((t []).1 = false ∧ dir t ([], 0) = e ∧ ((t []).2 0).2 = true) ∧
      ((t [0]).1 = decide (j = 0) ∧ dir t ([0], j) = (e.1, !e.2) ∧ ((t [0]).2 j).2 = true) ∧
      (t [0, j]).1 = true := by
  have key : ∀ (i : Fin 2) (c : (Fin d × Bool) × Bool) (f : Fin 2 → (Fin d × Bool) × Bool),
      (f ∈ Set.univ.pi fun k => if k = i then ({c.1} : Set (Fin d × Bool)) ×ˢ ({c.2} : Set Bool)
        else Set.univ) ↔ (f i).1 = c.1 ∧ (f i).2 = c.2 := by
    intro i c f
    constructor
    · intro h
      have := h i (Set.mem_univ _)
      simpa [Prod.ext_iff] using this
    · intro h k _
      by_cases hk : k = i
      · subst hk
        simpa [Prod.ext_iff] using h
      · simp [hk]
  simp only [lead, Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    box]
  have a0 := key 0 (e, true) (t []).2
  have a1 := key j ((e.1, !e.2), true) (t [0]).2
  simp only at a0 a1
  simp only [reduceCtorEq, ite_true, ite_false, List.cons.injEq, and_false, and_true,
    Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, a0, a1, dir]

private lemma lead_prob {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (e : Fin d × Bool) (j : Fin 2) :
    (treeLaw d lam p).real (lead e j)
      = uOf lam * (p * tauOf d) ^ 2 * sOf lam * if j = 0 then sOf lam else uOf lam := by
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hp
  have hs := TreeLaw.sOf_mem_Icc hlam
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have := TreeLaw.isProbabilityMeasure_coin hp'
  have : IsProbabilityMeasure (coin01 p) := by
    rw [← TreeLaw.coin_eq_coin01 hp']
    infer_instance
  have : IsProbabilityMeasure (PointBound.unif d) := PointBound.unif_prob hd
  have hchild : ∀ (i : Fin 2) (f : Fin d × Bool),
      (Measure.pi fun _ : Fin 2 => (PointBound.unif d).prod (coin01 p)).real
          (Set.univ.pi fun k => if k = i then ({f} : Set (Fin d × Bool)) ×ˢ ({true} : Set Bool)
            else Set.univ) = p * tauOf d := by
    intro i f
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_eq_single i]
    · rw [ite_eq_left rfl, ← measureReal_def, measureReal_prod_prod, TreeLaw.unif_real,
        TreeLaw.coin01_real hp']
      simp [mul_comm]
    · intro k _ hk
      simp [hk]
    · simp
  have e0 : (TreeLaw.addrLaw d lam p).real (box e j []) = uOf lam * (p * tauOf d) := by
    have : box e j [] = {false} ×ˢ Set.univ.pi fun i =>
        if i = 0 then ({e} : Set (Fin d × Bool)) ×ˢ ({true} : Set Bool) else Set.univ := rfl
    rw [this, TreeLaw.addrLaw, measureReal_prod_prod, TreeLaw.coin_real hs, hchild]
    simp [uOf]
  have e1 : (TreeLaw.addrLaw d lam p).real (box e j [0])
      = (if j = 0 then sOf lam else uOf lam) * (p * tauOf d) := by
    have : box e j [0] = {decide (j = 0)} ×ˢ Set.univ.pi fun i =>
        if i = j then ({(e.1, !e.2)} : Set (Fin d × Bool)) ×ˢ ({true} : Set Bool)
        else Set.univ := rfl
    rw [this, TreeLaw.addrLaw, measureReal_prod_prod, TreeLaw.coin_real hs, hchild]
    by_cases h : j = 0 <;> simp [h, uOf]
  have e2 : (TreeLaw.addrLaw d lam p).real (box e j [0, j]) = sOf lam := by
    have : box e j [0, j] = {true} ×ˢ Set.univ := by
      unfold box
      rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    rw [this, TreeLaw.addrLaw, measureReal_prod_prod, TreeLaw.coin_real hs, probReal_univ]
    simp
  unfold lead
  rw [TreeLaw.treeLaw_real_forall hd hlam, Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_singleton, e0, e1, e2]
  ring

private lemma lead_meas (e : Fin d × Bool) (j : Fin 2) : MeasurableSet (lead e j) := by
  have : lead e j
      = Set.pi ↑({[], [0], [0, j]} : Finset (List (Fin 2))) (box e j) := rfl
  rw [this]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete

end AdjFirst

open AdjFirst in
theorem AdjFirstPiece_holds : AdjFirstPiece := by
  intro _ read lam hlam b₀ hb₀ p₀ hp₀
  classical
  obtain ⟨K2, hK2, long⟩ := long_prob b₀
  obtain ⟨K3, hK3, extra⟩ := extra_prob b₀
  set N := (PathProb.short b₀).card with hN
  refine ⟨(4 + 4 ^ N) * (K2 + K3), ?_⟩
  have hs : sOf lam ∈ Set.Ioo (0 : ℝ) 1 := TreeLaw.sOf_mem hlam
  set μ := min (sOf lam) (1 - sOf lam) with hμ
  have hμ0 : 0 < μ := lt_min hs.1 (sub_pos.2 hs.2)
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (1 / μ)
  refine ⟨d₀ + 1, fun d hd => ⟨1, fun n hn z p hz hp v e => ?_⟩⟩
  intro r w
  have hd0 : 0 < d := by omega
  have hdμ : 1 / μ < d := lt_of_lt_of_le hd₀ (by exact_mod_cast (by omega : d₀ ≤ d))
  have hτ0 : 0 ≤ tauOf d := tau_nonneg d
  have hτ : 2 * tauOf d < μ := by
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    have h1 : 2 * tauOf d = 1 / d := by
      unfold tauOf
      field_simp
    rw [h1, div_lt_iff₀ hdr]
    rw [div_lt_iff₀ hμ0, mul_comm] at hdμ
    exact hdμ
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : |z * tauOf d| < μ := by
      rw [abs_mul, abs_of_nonneg hτ0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz hτ0) hτ
    rw [abs_lt] at h1
    have a := min_le_left (sOf lam) (1 - sOf lam)
    have b := min_le_right (sOf lam) (1 - sOf lam)
    rw [← hμ] at a b
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have := TreeLaw.isProbabilityMeasure_treeLaw (p := p) (d := d) hd0 hlam
  have hwv : w ≠ v := by
    intro h
    have h1 : (tvec e : Torus d n) = 0 := by
      have : v + tvec e = v := by rw [← tstep_eq_add]; exact h
      exact add_left_cancel (a := v) (by rw [add_zero]; exact this)
    have h2 : (tvec (e.1, !e.2) : Torus d n) = tvec e := by rw [tvec_flip, h1, neg_zero]
    have := congrArg Prod.snd (tvec_injective hn h2)
    simp at this
  set B : Set (List (Fin 2) → TreeDatum d) := {t | Long t v w b₀} ∪ {t | Extra n e b₀ t} with hB
  have hBprob : (treeLaw d lam p).real B ≤ (K2 + K3) * tauOf d ^ 3 := by
    refine (measureReal_union_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (long d n lam p hd0 hn hlam v w hwv) (extra d n lam p hd0 hn hlam e)
  have hint := fun Cs => (adj1_eq read hd0 hlam hr hp' v b₀ Cs).1
  have heq := fun Cs => (adj1_eq read hd0 hlam hr hp' v b₀ Cs).2
  constructor
  · set M : (List (Fin 2) → TreeDatum d) → ℝ := fun t =>
      ∑ j : Fin 2, (lead e j).indicator (fun _ => (1 : ℝ)) t with hM
    have hMint : ∀ j : Fin 2, Integrable ((lead e j).indicator fun _ => (1 : ℝ))
        (treeLaw d lam p) := fun j => (integrable_const (1 : ℝ)).indicator (lead_meas e j)
    have hMi : Integrable M (treeLaw d lam p) := integrable_finsetSum _ fun j _ => hMint j
    have hMv : ∫ t, M t ∂treeLaw d lam p = sOf lam * uOf lam * p ^ 2 * tauOf d ^ 2 := by
      simp only [hM]
      rw [integral_finsetSum _ fun j _ => hMint j]
      simp only [integral_indicator_const _ (lead_meas e _), smul_eq_mul, mul_one,
        lead_prob hd0 hlam hp']
      rw [Fin.sum_univ_two]
      simp only [ite_true, one_ne_zero, ite_false, uOf]
      ring
    -- outside `B` the coefficient is the leading term
    have hmain : ∀ t, t ∉ B → trCoef r v b₀ {w} t = M t := by
      intro t ht
      rw [hB, Set.mem_union, not_or] at ht
      obtain ⟨hL, hE⟩ := ht
      change ¬Long t v w b₀ at hL
      change ¬Extra n e b₀ t at hE
      by_cases hP : ∃ j : Fin 2, dir t ([], 0) = e ∧ dir t ([0], j) = (e.1, !e.2)
      swap
      · have h1 : trCoef r v b₀ {w} t = 0 := by
          by_contra h
          obtain ⟨a, ha⟩ := trCoef_matters h w (Finset.mem_singleton_self _)
          exact hP (pattern hn hwv ha hL)
        have h2 : M t = 0 := Finset.sum_eq_zero fun j _ => by
          refine Set.indicator_of_notMem (fun h => hP ⟨j, ?_⟩) _
          rw [mem_lead] at h
          exact ⟨h.1.2.1, h.2.1.2.1⟩
        rw [h1, h2]
      obtain ⟨j, h0, h1⟩ := hP
      have huniq : ∀ k : Fin 2, k ≠ j → dir t ([0], k) ≠ (e.1, !e.2) := by
        intro k hk h
        apply hE
        refine ⟨j, h0, h1, {([], 0), ([0], k)}, ?_, ([0], k), by simp, by simp, by simp [hk], ?_⟩
        · rw [Finset.mem_powerset]
          intro g hg
          rw [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl <;> exact mem_edges (by simp; omega)
        · rw [Finset.sum_pair (by simp), h0, h, tvec_flip, add_neg_cancel]
      have h2 : M t = (lead e j).indicator (fun _ => (1 : ℝ)) t := by
        refine Finset.sum_eq_single j (fun k _ hk => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        refine Set.indicator_of_notMem (fun h => huniq k hk ?_) _
        rw [mem_lead] at h
        exact h.2.1.2.1
      have hfree : ∀ y : List (Fin 2), y.length ≤ b₀ → y.head? = some 0 → 2 ≤ y.length →
          y ≠ [0, j] → propSite t v y ≠ v := by
        intro y hy hy0 hy2 hyj h
        rcases y with _ | ⟨i, _ | ⟨k, y⟩⟩
        · simp at hy2
        · simp at hy2
        simp only [List.head?_cons, Option.some.injEq] at hy0
        subst hy0
        exact hE (extra_of t v e b₀ j k h0 h1 _ hy ⟨y, rfl⟩ hyj [] List.nodup_nil (by simp) h)
      have hstep0 : tstep v ((t []).2 0).1 = w := by
        change tstep v (dir t ([], 0)) = w
        rw [h0]
      have hstep1 : tstep w ((t [0]).2 j).1 = v := by
        change tstep (tstep v e) (dir t ([0], j)) = v
        rw [h1, tstep_back]
      have hocc := occ_path t v w hwv j hstep0 hstep1 b₀ (by omega) hfree
      set f : Bool → ℝ := fun c =>
        if (t []).1 = false ∧ ((t []).2 0).2 = true ∧
            j.val < 1 + (if c = true then 1 else 0) - (if (t [0]).1 = true then 1 else 0) ∧
            ((t [0]).2 j).2 = true
        then (if (t [0, j]).1 = true then 1 else 0)
        else (if (t []).1 = true then 1 else 0) with hf
      have hD : 0 < r * (1 - r) := mul_pos hr.1 (sub_pos.2 hr.2)
      have h3 : trCoef r v b₀ {w} t = f true - f false := by
        have e1 : ∀ a : Torus d n → Bool,
            pathT_weight r a * (pathT_centred r {w} a * (occ t v b₀ a - r))
              = pathT_weight r a * (((if a w then (1 : ℝ) else 0) - r) * (f (a w) - r)) := by
          intro a
          rw [hocc a]
          simp only [pathT_centred, Finset.prod_singleton, hf]
        unfold trCoef
        rw [Finset.sum_congr rfl fun a _ => e1 a,
          mean_one r w fun c => ((if c then (1 : ℝ) else 0) - r) * (f c - r),
          Finset.card_singleton, pow_one, div_eq_iff hD.ne']
        simp only [ite_true, Bool.false_eq_true, ite_false]
        ring
      rw [h3, h2, Set.indicator_apply]
      have h4 : t ∈ lead e j ↔ (t []).1 = false ∧ ((t []).2 0).2 = true ∧
          (t [0]).1 = decide (j = 0) ∧ ((t [0]).2 j).2 = true ∧ (t [0, j]).1 = true := by
        rw [mem_lead]
        tauto
      simp only [h4, hf]
      fin_cases j <;> cases (t []).1 <;> cases ((t []).2 0).2 <;> cases (t [0]).1 <;>
        simp [ite_and]
    have hM4 : ∀ t, |M t| ≤ 2 := by
      intro t
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))
      rw [Set.indicator_apply]
      split_ifs <;> simp
    have hdiff : Integrable (fun t => |trCoef r v b₀ {w} t - M t|) (treeLaw d lam p) :=
      ((hint {w}).sub hMi).abs
    set B' := {t | trCoef r v b₀ {w} t ≠ M t} with hB'
    have hB'sub : B' ⊆ B := fun t ht => by
      by_contra h
      exact ht (hmain t h)
    have hB'm : NullMeasurableSet B' (treeLaw d lam p) := by
      have h1 := ((hint {w}).sub hMi).aemeasurable
      have : B' = ((trCoef r v b₀ {w}) - M) ⁻¹' {0}ᶜ := by
        ext t
        simp [hB', sub_eq_zero]
      rw [this]
      exact h1.nullMeasurableSet_preimage (measurableSet_singleton 0).compl
    have hbound : ∫ t, |trCoef r v b₀ {w} t - M t| ∂treeLaw d lam p
        ≤ 4 * (treeLaw d lam p).real B' := by
      have h1 : ∀ t, |trCoef r v b₀ {w} t - M t| ≤ B'.indicator (fun _ => (4 : ℝ)) t := by
        intro t
        rw [Set.indicator_apply]
        split_ifs with h
        · have a := trCoef_le hr v b₀ {w} t
          rw [Finset.card_singleton, pow_one] at a
          exact (abs_sub _ _).trans ((add_le_add a (hM4 t)).trans (by norm_num))
        · rw [show trCoef r v b₀ {w} t = M t from not_not.1 h]
          simp
      refine (integral_mono hdiff ((integrable_const (4 : ℝ)).indicator₀ hB'm) h1).trans ?_
      rw [integral_indicator₀ hB'm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [heq, ← hMv, ← integral_sub (hint {w}) hMi]
    refine (abs_integral_le_integral_abs).trans (hbound.trans ?_)
    refine (mul_le_mul_of_nonneg_left ((measureReal_mono hB'sub (measure_ne_top _ _)).trans
      hBprob) (by norm_num)).trans ?_
    have : 0 ≤ (4 : ℝ) ^ N * (K2 + K3) * tauOf d ^ 3 := by positivity
    linarith
  · set F := Finset.univ.filter
      (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs ∧ Cs ≠ {w}) with hF
    have habs : Integrable (fun t => ∑ Cs ∈ F, |trCoef r v b₀ Cs t|) (treeLaw d lam p) :=
      integrable_finsetSum _ fun Cs _ => (hint Cs).abs
    set B' := {t | ∑ Cs ∈ F, |trCoef r v b₀ Cs t| ≠ 0} with hB'
    have hB'm : NullMeasurableSet B' (treeLaw d lam p) :=
      habs.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0).compl
    have hB'sub : B' ⊆ B := by
      intro t ht
      obtain ⟨Cs, hCs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      have h' : trCoef r v b₀ Cs t ≠ 0 := fun h0 => h (by rw [h0, abs_zero])
      rw [hF, Finset.mem_filter] at hCs
      obtain ⟨-, hw, hv, hne⟩ := hCs
      by_contra hc
      rw [hB, Set.mem_union, not_or] at hc
      obtain ⟨a, ha⟩ := trCoef_matters h' w hw
      obtain ⟨j, h0, h1⟩ := pattern hn hwv ha hc.1
      have : ∃ z ∈ Cs, z ≠ w := by
        by_contra hz
        exact hne (Finset.eq_singleton_iff_unique_mem.2
          ⟨hw, fun z hz' => not_not.1 fun h => hz ⟨z, hz', h⟩⟩)
      obtain ⟨z', hz', hzw⟩ := this
      obtain ⟨a', ha'⟩ := trCoef_matters h' z' hz'
      exact hc.2 (other h0 h1 (fun h => hv (by rw [← h]; exact hz')) hzw ha')
    have hsum : ∀ t, ∑ Cs ∈ F, |trCoef r v b₀ Cs t| ≤ 4 ^ N := by
      intro t
      set Y := (PathProb.short b₀).image (siteOf t v) with hY
      have hYc : Y.card ≤ N := Finset.card_image_le
      have h0 : ∀ Cs ∈ F, |trCoef r v b₀ Cs t| ≠ 0 → Cs ⊆ Y := by
        intro Cs hCs h x hx
        rw [hF, Finset.mem_filter] at hCs
        have h' : trCoef r v b₀ Cs t ≠ 0 := fun h0 => h (by rw [h0, abs_zero])
        obtain ⟨a, ha⟩ := trCoef_matters h' x hx
        obtain ⟨u, -, hu, hus, -⟩ :=
          PathDet.matters t v x a b₀ (fun h => hCs.2.2.1 (h ▸ hx)) ha
        exact Finset.mem_image.2 ⟨u, PathProb.mem_short _ _ hu, by rw [← pathT_site]; exact hus⟩
      rw [← Finset.sum_filter_ne_zero]
      have hsub : F.filter (fun Cs => |trCoef r v b₀ Cs t| ≠ 0) ⊆ Y.powerset := fun Cs hCs =>
        Finset.mem_powerset.2 (h0 Cs (Finset.mem_filter.1 hCs).1 (Finset.mem_filter.1 hCs).2)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 ^ Y.card) fun Cs hCs => ?_).trans ?_
      · exact (trCoef_le hr v b₀ Cs t).trans
          (pow_le_pow_right₀ one_le_two (Finset.card_le_card (Finset.mem_powerset.1 hCs)))
      · rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
        exact (pow_le_pow_right₀ (by norm_num) hYc).trans_eq (by norm_num)
    have hbound : ∫ t, ∑ Cs ∈ F, |trCoef r v b₀ Cs t| ∂treeLaw d lam p
        ≤ 4 ^ N * (treeLaw d lam p).real B' := by
      have h1 : ∀ t, ∑ Cs ∈ F, |trCoef r v b₀ Cs t| ≤ B'.indicator (fun _ => (4 : ℝ) ^ N) t := by
        intro t
        rw [Set.indicator_apply]
        split_ifs with h
        · exact hsum t
        · exact (not_not.1 h).le
      refine (integral_mono habs ((integrable_const ((4 : ℝ) ^ N)).indicator₀ hB'm) h1).trans ?_
      rw [integral_indicator₀ hB'm, setIntegral_const, smul_eq_mul, mul_comm]
    calc ∑ Cs ∈ F, |adj1 lam r p b₀ v Cs|
        ≤ ∑ Cs ∈ F, ∫ t, |trCoef r v b₀ Cs t| ∂treeLaw d lam p :=
          Finset.sum_le_sum fun Cs _ => by
            rw [heq]
            exact abs_integral_le_integral_abs
      _ = ∫ t, ∑ Cs ∈ F, |trCoef r v b₀ Cs t| ∂treeLaw d lam p :=
          (integral_finsetSum _ fun Cs _ => (hint Cs).abs).symm
      _ ≤ 4 ^ N * (treeLaw d lam p).real B' := hbound
      _ ≤ 4 ^ N * ((K2 + K3) * tauOf d ^ 3) :=
          mul_le_mul_of_nonneg_left ((measureReal_mono hB'sub (measure_ne_top _ _)).trans hBprob)
            (by positivity)
      _ ≤ (4 + 4 ^ N) * (K2 + K3) * tauOf d ^ 3 := by
          have : 0 ≤ (K2 + K3) * tauOf d ^ 3 := by positivity
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) N]

end ArwHighDim.Seeded.Lower.LowerCut
