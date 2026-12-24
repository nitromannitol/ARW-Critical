/-
The coefficients of the first release which contain `w`, bounded by the probability that the bit
at `w` matters at `v`. For fixed initial bits the release is read as a tree; the coefficient of a
set is then a centred mean over the initial bits, which vanishes unless every bit of the set
matters, and the tree looks at boundedly many sites.
-/
import HighDimSeeded.Lower.Cuts.AdjPath
import HighDimSeeded.Lower.Proofs.RunMeas
import HighDimSeeded.Lower.Proofs.Shared.PropSite
import HighDimSeeded.Lower.Proofs.Shared.ReleaseTree
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## Centred means over finitely many bits -/

def pathT_weight (r : ℝ) (a : Torus d n → Bool) : ℝ :=
  ∏ x, if a x then r else 1 - r

def pathT_centred (r : ℝ) (C : Finset (Torus d n)) (a : Torus d n → Bool) : ℝ :=
  ∏ x ∈ C, ((if a x then 1 else 0) - r)

/-- A function which does not see the bit at `x` has no centred mean against a set with `x`. -/
lemma pathT_zero (r : ℝ) (C : Finset (Torus d n)) (g : (Torus d n → Bool) → ℝ)
    (x : Torus d n) (hx : x ∈ C) (hg : ∀ a, g (Function.update a x (!a x)) = g a) :
    ∑ a, pathT_weight r a * (pathT_centred r C a * g a) = 0 := by
  have hinv : Function.Involutive fun a : Torus d n → Bool => Function.update a x (!a x) := by
    intro a
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  set σ := hinv.toPerm with hσ
  set f := fun a => pathT_weight r a * (pathT_centred r C a * g a) with hf
  have hpair : ∀ a, f a + f (σ a) = 0 := by
    intro a
    have hσa : σ a = Function.update a x (!a x) := rfl
    have hw : ∀ b : Torus d n → Bool, pathT_weight r b
        = (if b x then r else 1 - r) * ∏ y ∈ Finset.univ.erase x, if b y then r else 1 - r :=
      fun b => (Finset.mul_prod_erase _ (fun y => if b y then r else 1 - r)
        (Finset.mem_univ x)).symm
    have hc : ∀ b : Torus d n → Bool, pathT_centred r C b
        = ((if b x then 1 else 0) - r) * ∏ y ∈ C.erase x, ((if b y then 1 else 0) - r) :=
      fun b => (Finset.mul_prod_erase _ (fun y => (if b y then (1 : ℝ) else 0) - r) hx).symm
    have h1 : (∏ y ∈ Finset.univ.erase x, if σ a y then r else 1 - r)
        = ∏ y ∈ Finset.univ.erase x, if a y then r else 1 - r := by
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [hσa, Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    have h2 : (∏ y ∈ C.erase x, ((if σ a y then (1 : ℝ) else 0) - r))
        = ∏ y ∈ C.erase x, ((if a y then 1 else 0) - r) := by
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [hσa, Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    have h3 : σ a x = !a x := by rw [hσa, Function.update_self]
    have h4 : g (σ a) = g a := hg a
    simp only [hf, hw, hc, h1, h2, h3, h4]
    cases a x <;> simp <;> ring
  have h5 : ∑ a, f (σ a) = ∑ a, f a := Equiv.sum_comp σ f
  have h6 : ∑ a, (f a + f (σ a)) = 0 := Finset.sum_eq_zero fun a _ => hpair a
  rw [Finset.sum_add_distrib, h5] at h6
  change ∑ a, f a = 0
  linarith

lemma pathT_bound {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (C : Finset (Torus d n))
    (g : (Torus d n → Bool) → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    |∑ a, pathT_weight r a * (pathT_centred r C a * g a)| ≤ (2 * (r * (1 - r))) ^ C.card := by
  have hr0 : 0 ≤ r := hr.1.le
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 hr.2.le
  have hw : ∀ a : Torus d n → Bool, 0 ≤ pathT_weight r a := fun a =>
    Finset.prod_nonneg fun x _ => by split_ifs <;> assumption
  have h1 : ∀ a ∈ Finset.univ, |pathT_weight r a * (pathT_centred r C a * g a)|
      ≤ ∏ x, ((if a x then r else 1 - r) *
          if x ∈ C then |(if a x then (1 : ℝ) else 0) - r| else 1) := by
    intro a _
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, abs_mul, abs_mul,
      abs_of_nonneg (hw a)]
    refine mul_le_mul_of_nonneg_left ?_ (hw a)
    unfold pathT_centred
    rw [Finset.abs_prod]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hg a)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
  rw [← Fintype.prod_sum fun (x : Torus d n) (b : Bool) => (if b then r else 1 - r) *
    if x ∈ C then |(if b then (1 : ℝ) else 0) - r| else 1]
  have h2 : ∀ x : Torus d n, (∑ b : Bool, (if b then r else 1 - r) *
      if x ∈ C then |(if b then (1 : ℝ) else 0) - r| else 1)
        = if x ∈ C then 2 * (r * (1 - r)) else 1 := by
    intro x
    rw [Fintype.sum_bool]
    split_ifs <;> simp_all [abs_of_nonneg]
    ring
  rw [Finset.prod_congr rfl fun x _ => h2 x, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-! ## The sites which the tree looks at -/

lemma pathT_site (t : List (Fin 2) → TreeDatum d) (v : Torus d n) (w : List (Fin 2)) :
    propSite t v w = siteOf t v w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih => rw [propSite_snoc, siteOf_snoc, ih]

/-- Two states which differ only at `x`, and deliveries elsewhere. -/
private lemma pathT_fold (t : List (Fin 2) → TreeDatum d) (x : Torus d n)
    (l : List (Torus d n × List (Fin 2))) :
    ∀ (η η' : Conf (Torus d n)) (acc : List (Torus d n × List (Fin 2))),
      (∀ e ∈ l, e.1 ≠ x) → (∀ y, y ≠ x → η y = η' y) →
      (∀ y, y ≠ x → (l.foldl (treeDeliver t) (η, acc)).1 y
          = (l.foldl (treeDeliver t) (η', acc)).1 y) ∧
        (l.foldl (treeDeliver t) (η, acc)).2 = (l.foldl (treeDeliver t) (η', acc)).2 := by
  induction l with
  | nil => exact fun η η' acc _ h => ⟨h, rfl⟩
  | cons z l ih =>
    intro η η' acc hl h
    have hη : η z.1 = η' z.1 := h _ (hl z List.mem_cons_self)
    set m := 1 + (if η z.1 = none then 1 else 0) - (if (t z.2).1 then 1 else 0) with hm
    set b : Option ℕ := if (t z.2).1 then none else some 0 with hb
    have e1 : treeDeliver t (η, acc) z
        = (Function.update η z.1 b, acc ++ treeKids z.1 z.2 (t z.2) m) := rfl
    have e2 : treeDeliver t (η', acc) z
        = (Function.update η' z.1 b, acc ++ treeKids z.1 z.2 (t z.2) m) := by
      unfold treeDeliver
      simp only [hm, hb, hη]
    rw [List.foldl_cons, List.foldl_cons, e1, e2]
    refine ih _ _ _ (fun e he => hl e (List.mem_cons_of_mem _ he)) (fun y hy => ?_)
    rw [Function.update_apply, Function.update_apply, h y hy]

private lemma pathT_levels (t : List (Fin 2) → TreeDatum d) (v x : Torus d n) (b : ℕ)
    (st st' : Conf (Torus d n)) (hst : ∀ y, y ≠ x → st y = st' y)
    (hx : ∀ z : List (Fin 2), z.length ≤ b → propSite t v z ≠ x) :
    ∀ k ≤ b, (∀ y, y ≠ x → (treeLevels t st v k).1 y = (treeLevels t st' v k).1 y) ∧
      (treeLevels t st v k).2 = (treeLevels t st' v k).2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun y hy => ?_, rfl⟩
    simp only [treeLevels, Function.update_apply, hst y hy]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
    have h3 := pathT_fold t x (treeLevels t st v k).2 _ _ [] (fun e he => by
      rw [levels_site t st v k e he, ← pathT_site]
      exact hx e.2 (levels_length t st v k e he ▸ hk)) h1
    simp only [treeLevels, ← h2]
    exact h3

private def pathT_addr (b : ℕ) : Finset (List (Fin 2)) :=
  (Finset.range (b + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin 2)).image List.ofFn

private lemma pathT_addr_mem (b : ℕ) (z : List (Fin 2)) (hz : z.length ≤ b) :
    z ∈ pathT_addr b :=
  Finset.mem_biUnion.2 ⟨z.length, Finset.mem_range.2 (Nat.lt_succ_of_le hz),
    Finset.mem_image.2 ⟨z.get, Finset.mem_univ _, List.ofFn_get z⟩⟩

private lemma pathT_addr_card (b : ℕ) : (pathT_addr b).card ≤ 2 ^ (b + 1) := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun k => 2 ^ k) fun k _ => ?_).trans ?_
  · exact Finset.card_image_le.trans (le_of_eq (by simp))
  · exact (Nat.geomSum_lt le_rfl fun k hk => Finset.mem_range.1 hk).le

/-! ## The transfer -/

/-- The release does not read the initial bits of the environment. -/
lemma pathT_run (κ : KEnvV (Torus d n) d) (j : Torus d n) (st : Conf (Torus d n))
    (b : ℕ) : levelW tstep κ ∅ j (st, fun _ => 0) b = runI (insOf κ) j st b := by
  have h1 : localW tstep (envOf (insOf κ)) (∅ : Set (Torus d n)) = localW tstep κ ∅ := by
    unfold localW
    rfl
  have h2 : deliverW tstep (envOf (insOf κ)) (∅ : Set (Torus d n)) = deliverW tstep κ ∅ := by
    unfold deliverW
    rw [h1]
  unfold runI
  induction b with
  | zero => simp only [levelW, h1]
  | succ b ih => simp only [levelW, ih, h2]

private lemma pathT_hit (v x : Torus d n) (a : Torus d n → Bool) (c : Bool) :
    ∀ y, y ≠ x → hitState {v} (Function.update a x c) y = hitState {v} a y := by
  intro y hy
  simp only [hitState, Function.update_of_ne hy]

theorem PathTransferStmt_holds : PathTransferStmt := by
  intro read b₀
  refine ⟨4 ^ 2 ^ (b₀ + 1), by positivity, ?_⟩
  intro d n lam r p hd hlam hr hp v w hwv
  classical
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hcoin : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin x) := by
    intro x hx
    have : coin x = coin01 x := by
      unfold coin01
      rw [min_eq_left hx.2, max_eq_right hx.1]
    rw [this]
    infer_instance
  have := hcoin r hr'
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have htree : IsProbabilityMeasure (treeLaw d lam p) := by
    have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
      unfold sOf
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have := hcoin (sOf lam) hs
    have : IsProbabilityMeasure
        (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) := by
      constructor
      simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
      rw [mul_comm d 2]
      refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
      exact_mod_cast (by omega : 2 * d ≠ 0)
    unfold treeLaw
    infer_instance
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
  -- the release on unused instructions is read as a tree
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
  -- one coefficient as an integral over the tree
  set o := fun (t : List (Fin 2) → TreeDatum d) (a : Torus d n → Bool) =>
    (T a).indicator (fun _ => (1 : ℝ)) t with ho
  have ho01 : ∀ t a, |o t a - r| ≤ 1 := by
    intro t a
    have : o t a = 0 ∨ o t a = 1 := by
      simp only [ho, Set.indicator_apply]
      split_ifs <;> simp
    rcases this with h | h <;> rw [h, abs_le] <;> constructor <;> linarith [hr.1, hr.2]
  set D := r * (1 - r) with hD
  have hD0 : 0 < D := mul_pos hr.1 (sub_pos.2 hr.2)
  set c := fun (t : List (Fin 2) → TreeDatum d) (Cs : Finset (Torus d n)) =>
    ∑ a, pathT_weight r a * (pathT_centred r Cs a * (o t a - r)) with hc
  have hoint : ∀ a, Integrable (fun t => o t a) (treeLaw d lam p) := fun a =>
    (integrable_const (1 : ℝ)).indicator (hTm a)
  have hterm : ∀ (Cs : Finset (Torus d n)) (a : Torus d n → Bool), Integrable
      (fun t => pathT_weight r a * (pathT_centred r Cs a * (o t a - r))) (treeLaw d lam p) :=
    fun Cs a => (((hoint a).sub (integrable_const r)).const_mul _).const_mul _
  have hcint : ∀ Cs, Integrable (fun t => c t Cs) (treeLaw d lam p) := fun Cs =>
    integrable_finsetSum _ fun a _ => hterm Cs a
  have hmass : ∀ a, μa.real {a} = pathT_weight r a := by
    intro a
    rw [measureReal_def, hμa, Measure.infinitePi_eq_pi, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    cases a x <;> simp [coin, hr.1.le, hr.2.le]
  have hadj : ∀ Cs : Finset (Torus d n),
      adj1 lam r p b₀ v Cs = (∫ t, c t Cs ∂treeLaw d lam p) / D ^ Cs.card := by
    intro Cs
    set F : KEnvV (Torus d n) d → ℝ := fun κ =>
      ((insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ - r) * pathT_centred r Cs κ.1.1
      with hF
    have hG : ∀ κ, G1 r b₀ ∅ ∅ {v} v {v} κ * ∏ x ∈ Cs, ((if κ.1.1 x then 1 else 0) - r)
        = F κ := by
      intro κ
      have e : G1 r b₀ ∅ ∅ {v} v {v} κ
          = (insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ - r := by
        have hrun : relE κ ∅ v {v} b₀ = runI (insOf κ) v (hitState {v} κ.1.1) b₀ := by
          unfold relE
          rw [Finset.coe_empty]
          exact pathT_run κ v _ b₀
        unfold G1
        simp only [Finset.mem_singleton_self, ite_true, Finset.prod_empty, one_mul,
          Finset.prod_singleton, hrun, Set.indicator_apply, hA, Set.mem_preimage,
          Set.mem_ofPred_eq]
      rw [e]
      rfl
    have h0 : G1 r b₀ ∅ ∅ {v} v (∅ : Finset (Torus d n)) = fun _ => 0 := by
      funext κ
      simp [G1]
    have hcoef : adj1 lam r p b₀ v Cs = (∫ κ, F κ ∂lawT d n lam r p) / D ^ Cs.card := by
      unfold adj1 coefM
      rw [Finset.sum_eq_single {v}]
      · simp only [Nat.sub_self, pow_zero, one_mul, hG, hD]
      · intro E hE hne
        rcases Finset.subset_singleton_iff.1 (Finset.mem_powerset.1 hE) with rfl | rfl
        · simp [h0]
        · exact absurd rfl hne
      · exact fun h => absurd (Finset.mem_powerset_self _) h
    have hFm : Measurable F := by
      have hS : MeasurableSet
          {κ : KEnvV (Torus d n) d | insOf κ ∈ A κ.1.1} := by
        have e : {κ : KEnvV (Torus d n) d | insOf κ ∈ A κ.1.1}
            = ⋃ a, {κ | κ.1.1 = a} ∩ insOf ⁻¹' A a := by
          ext κ
          simp
        rw [e]
        refine MeasurableSet.iUnion fun a => MeasurableSet.inter ?_ (hins.measurable (hAm a))
        exact (measurableSet_singleton a).preimage (measurable_fst.comp measurable_fst)
      have h1 : Measurable fun κ : KEnvV (Torus d n) d =>
          (insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ := by
        have e : (fun κ : KEnvV (Torus d n) d =>
              (insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ)
            = {κ | insOf κ ∈ A κ.1.1}.indicator fun _ => (1 : ℝ) := by
          funext κ
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
        rw [e]
        exact measurable_const.indicator hS
      have h2 : Measurable fun κ : KEnvV (Torus d n) d => pathT_centred r Cs κ.1.1 :=
        (measurable_of_countable (pathT_centred r Cs)).comp
          (measurable_fst.comp measurable_fst)
      exact (h1.sub measurable_const).mul h2
    have hFint : Integrable F (lawT d n lam r p) := by
      have : IsProbabilityMeasure (lawT d n lam r p) := by
        rw [hlaw]
        infer_instance
      refine Integrable.of_bound hFm.aestronglyMeasurable
        (∑ a : Torus d n → Bool, |pathT_centred r Cs a|) (ae_of_all _ fun κ => ?_)
      have h1 : |(insOf ⁻¹' A κ.1.1).indicator (fun _ => (1 : ℝ)) κ - r| ≤ 1 := by
        rw [Set.indicator_apply, abs_le]
        split_ifs <;> constructor <;> linarith [hr.1, hr.2]
      rw [Real.norm_eq_abs, hF, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
      exact Finset.single_le_sum (f := fun a => |pathT_centred r Cs a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have hsplit : ∫ κ, F κ ∂lawT d n lam r p
        = ∑ a, pathT_weight r a * (pathT_centred r Cs a * ((μI.prod μc).real (A a) - r)) := by
      have h1 := hassoc.symm.integral_comp' (g := F)
      rw [hlaw] at hFint ⊢
      rw [← h1]
      have h2 : Integrable (fun z => F (MeasurableEquiv.prodAssoc.symm z))
          (μa.prod (μI.prod μc)) := hassoc.symm.integrable_comp_of_integrable hFint
      rw [integral_prod _ h2, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hmass, smul_eq_mul]
      congr 1
      have e : (fun i : Ins d n => F (MeasurableEquiv.prodAssoc.symm (a, i)))
          = fun i => ((A a).indicator (fun _ => (1 : ℝ)) i - r) * pathT_centred r Cs a := rfl
      rw [e, integral_mul_const, integral_sub ((integrable_const _).indicator (hAm a))
        (integrable_const _), integral_indicator_const _ (hAm a), integral_const,
        probReal_univ, one_smul, smul_eq_mul, mul_one, mul_comm]
    rw [hcoef, hsplit]
    congr 1
    simp only [hc]
    rw [integral_finsetSum _ fun a _ => hterm Cs a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_sub (hoint a) (integrable_const _),
      hread]
    simp only [ho]
    rw [integral_indicator_const _ (hTm a), integral_const, probReal_univ, one_smul,
      smul_eq_mul, mul_one]
  -- the pointwise bound
  set M := {t : List (Fin 2) → TreeDatum d | ∃ a, Matters t v w a b₀} with hM
  have hMm : MeasurableSet M := by
    have e : M = ⋃ a, ⋃ q ∈ {q : (Conf (Torus d n) × List (Torus d n × List (Fin 2))) ×
        (Conf (Torus d n) × List (Torus d n × List (Fin 2))) | q.1.1 v ≠ q.2.1 v},
        {t | treeLevels t (hitState {v} a) v b₀ = q.1} ∩
          {t | treeLevels t (hitState {v} (Function.update a w (!a w))) v b₀ = q.2} := by
      ext t
      simp [hM, Matters]
    rw [e]
    exact MeasurableSet.iUnion fun a => MeasurableSet.biUnion (Set.to_countable _)
      fun q _ => ((RunMeasStmt_holds d n v _).2.2 b₀ q.1).inter
      ((RunMeasStmt_holds d n v _).2.2 b₀ q.2)
  set S := Finset.univ.filter (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs) with hS
  have hpt : ∀ t, ∑ Cs ∈ S, |c t Cs| / D ^ Cs.card
      ≤ M.indicator (fun _ => (4 : ℝ) ^ 2 ^ (b₀ + 1)) t := by
    intro t
    set dep := fun x : Torus d n => ∃ a, o t (Function.update a x (!a x)) ≠ o t a with hdep
    have hzero : ∀ Cs : Finset (Torus d n), (∃ x ∈ Cs, ¬ dep x) → c t Cs = 0 := by
      rintro Cs ⟨x, hx, h⟩
      refine pathT_zero r Cs (fun a => o t a - r) x hx fun a => ?_
      have : o t (Function.update a x (!a x)) = o t a := by
        by_contra hne
        exact h ⟨a, hne⟩
      rw [this]
    have hle : ∀ Cs : Finset (Torus d n), |c t Cs| / D ^ Cs.card ≤ 2 ^ Cs.card := by
      intro Cs
      rw [div_le_iff₀ (pow_pos hD0 _), ← mul_pow]
      exact pathT_bound hr Cs _ fun a => ho01 t a
    have hsame : ∀ a a', (treeLevels t (hitState {v} a) v b₀).1 v
        = (treeLevels t (hitState {v} a') v b₀).1 v → o t a = o t a' := by
      intro a a' h
      simp only [ho, Set.indicator_apply, hT, Set.mem_ofPred_eq, occW, h]
    have hsite : ∀ x, dep x → x ∈ (pathT_addr b₀).image (propSite t v) := by
      rintro x ⟨a, ha⟩
      by_contra hx
      refine ha (hsame _ _ ?_)
      by_cases hxv : x = v
      · have e : hitState {v} (Function.update a x (!a x)) = hitState {v} a := by
          funext y
          by_cases hy : y = x
          · subst hy
            simp [hitState, hxv]
          · exact pathT_hit v x a _ y hy
        rw [e]
      · have hx' : ∀ z : List (Fin 2), z.length ≤ b₀ → propSite t v z ≠ x := fun z hz h =>
          hx (Finset.mem_image.2 ⟨z, pathT_addr_mem b₀ z hz, h⟩)
        exact (pathT_levels t v x b₀ _ _ (pathT_hit v x a _) hx' b₀ le_rfl).1 v (Ne.symm hxv)
    by_cases htM : t ∈ M
    swap
    · rw [Set.indicator_of_notMem htM]
      refine (Finset.sum_eq_zero fun Cs hCs => ?_).le
      have hwC := (Finset.mem_filter.1 hCs).2.1
      have hw : ¬ dep w := by
        rintro ⟨a, ha⟩
        refine htM ⟨a, fun h => ha (hsame _ _ h.symm)⟩
      rw [hzero Cs ⟨w, hwC, hw⟩, abs_zero, zero_div]
    rw [Set.indicator_of_mem htM]
    set P := (pathT_addr b₀).image (propSite t v) with hP
    have hPc : P.card ≤ 2 ^ (b₀ + 1) := Finset.card_image_le.trans (pathT_addr_card b₀)
    have h1 : ∀ Cs ∈ S, |c t Cs| / D ^ Cs.card
        ≤ if Cs ∈ P.powerset then (2 : ℝ) ^ P.card else 0 := by
      intro Cs _
      split_ifs with h
      · exact (hle Cs).trans (pow_le_pow_right₀ one_le_two
          (Finset.card_le_card (Finset.mem_powerset.1 h)))
      · have : ∃ x ∈ Cs, ¬ dep x := by
          by_contra hcon
          refine h (Finset.mem_powerset.2 fun x hx => hsite x ?_)
          by_contra hnd
          exact hcon ⟨x, hx, hnd⟩
        rw [hzero Cs this, abs_zero, zero_div]
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by
      split_ifs <;> positivity).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_powerset,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
      show (2 : ℝ) * 2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hPc
  -- the sum
  have h1 : ∀ Cs ∈ S, |adj1 lam r p b₀ v Cs|
      ≤ ∫ t, |c t Cs| / D ^ Cs.card ∂treeLaw d lam p := by
    intro Cs _
    rw [hadj, abs_div, abs_of_pos (pow_pos hD0 _), integral_div]
    gcongr
    exact abs_integral_le_integral_abs
  have hint : ∀ Cs ∈ S, Integrable (fun t => |c t Cs| / D ^ Cs.card) (treeLaw d lam p) :=
    fun Cs _ => (hcint Cs).abs.div_const _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← integral_finsetSum S hint]
  refine (integral_mono (integrable_finsetSum _ hint)
    ((integrable_const _).indicator hMm) hpt).trans (le_of_eq ?_)
  rw [integral_indicator_const _ hMm, smul_eq_mul, mul_comm]

end ArwHighDim.Seeded.Lower.LowerCut
