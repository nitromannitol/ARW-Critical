/-
The retained edges at distinct sites are independent. The first two jumps and the sleepers have a
product law, and the instruction after a given number of jumps is a jump with probability `u`,
independently of everything which does not read the sleeps at that site. Adding one site at a time
gives the law of all these together, and the sum over the values at each site is the law of the
number of forced jumps.
-/
import Threshold.Measure

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace EdgeLaw

variable {d : ℕ}

/-- The number of jumps before the instruction which decides the forced jumps. -/
private def cnt (x : Site d) (b : Bool) : ℕ := if x = 0 then 0 else b.toNat

/-- The number of forced jumps is the count plus one if the next instruction is a jump. -/
private lemma firstK_eq (ω : Env d) (x : Site d) :
    firstK ω x = cnt x (ω.1 x) + if afterJump ω x (cnt x (ω.1 x)) = none then 0 else 1 := by
  unfold firstK cnt
  by_cases hx : x = 0
  · simp [hx, afterJump]
  · simp only [ite_eq_right hx]
    cases ω.1 x with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.toNat_false]
      split_ifs <;> rfl
    | true =>
      simp only [ite_true, Bool.toNat_true]
      split_ifs <;> rfl

/-- The sleepers and the first two jumps on `T` are given, and on `U` whether the next
instruction after `cnt` jumps is a jump. -/
private def G (T U : Finset (Site d)) (b j : Site d → Bool) (p q : Site d → Fin d × Bool) :
    Set (Env d) :=
  {ω | (∀ x ∈ T, ω.1 x = b x ∧ nthJump ω x 0 = some (p x) ∧ nthJump ω x 1 = some (q x)) ∧
    ∀ x ∈ U, (afterJump ω x (cnt x (b x)) ≠ none ↔ j x = true)}

private lemma measurableSet_G (hn : ∀ (x : Site d) (i : ℕ), Measurable fun ω : Env d =>
      nthJump ω x i)
    (ha : ∀ (x : Site d) (c : ℕ), Measurable fun ω : Env d => afterJump ω x c)
    (T U : Finset (Site d)) (b j : Site d → Bool) (p q : Site d → Fin d × Bool) :
    MeasurableSet (G T U b j p q) := by
  have e : G T U b j p q
      = (⋂ x ∈ T, ({ω : Env d | ω.1 x = b x} ∩ ({ω | nthJump ω x 0 = some (p x)} ∩
          {ω | nthJump ω x 1 = some (q x)}))) ∩
        ⋂ x ∈ U, {ω | afterJump ω x (cnt x (b x)) ≠ none ↔ j x = true} := by
    ext ω
    simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (MeasurableSet.biInter (Set.to_countable _) fun x _ => ?_).inter
    (MeasurableSet.biInter (Set.to_countable _) fun x _ => ?_)
  · have h1 : Measurable fun ω : Env d => ω.1 x := (measurable_pi_apply x).comp measurable_fst
    exact (h1 (MeasurableSet.singleton (b x))).inter
      ((hn x 0 (MeasurableSet.singleton _)).inter (hn x 1 (MeasurableSet.singleton _)))
  · exact ha x (cnt x (b x))
      (Set.to_countable {i : Instr d | i ≠ none ↔ j x = true}).measurableSet

/-- One site at a time. -/
private lemma real_G (hJ : EdgeJumpsPiece) (hGap : GapPiece) (hGood : GoodPiece) {lam ρ : ℝ}
    (hd : 1 ≤ d) (hlam : 0 < lam) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (T U : Finset (Site d))
    (hU : U ⊆ T) (b j : Site d → Bool) (p q : Site d → Fin d × Bool) :
    Pr d lam ρ (G T U b j p q)
      = (∏ x ∈ T, (if b x then ρ else 1 - ρ) / (2 * d) ^ 2)
        * ∏ x ∈ U, if j x then uOf lam else sOf lam := by
  obtain ⟨hn, ha, -, -, hkeep, hlaw⟩ := hJ d lam ρ hd hlam hρ
  have := isProbabilityMeasure_law (d := d) hd hlam hρ
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one, ← hlaw T b p q]
    congr 1
    ext ω
    simp [G]
  | insert w U hw ih =>
    have hwT : w ∈ T := hU (Finset.mem_insert_self _ _)
    have hUT : U ⊆ T := (Finset.subset_insert _ _).trans hU
    set F : Set (Env d) := G T U b j p q with hF
    set S : Set (Env d) := {ω | afterJump ω w (cnt w (b w)) ≠ none} with hS
    have hFm : MeasurableSet F := measurableSet_G hn ha _ _ _ _ _ _
    have hSm : MeasurableSet S :=
      ha w (cnt w (b w)) (MeasurableSet.singleton (none : Instr d)).compl
    have hae : ∀ᵐ ω ∂law d lam ρ, (noSleep {w} ω ∈ F ↔ ω ∈ F) := by
      filter_upwards [hGood d lam ρ hd hlam hρ] with ω hg
      have h1 : (noSleep {w} ω).1 = ω.1 := rfl
      have h2 : ∀ x ∈ U, afterJump (noSleep {w} ω) x (cnt x (b x))
          = afterJump ω x (cnt x (b x)) := by
        intro x hx
        have hxw : x ∉ ({w} : Finset (Site d)) := by
          rw [Finset.mem_singleton]
          rintro rfl
          exact hw hx
        have e : (noSleep {w} ω).2 x = ω.2 x := by
          funext i
          exact ite_eq_right hxw
        unfold afterJump
        rw [e]
      simp only [hF, G, Set.mem_ofPred_eq, h1, hkeep {w} ω hg]
      refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
      rw [h2 x hx]
    have hgap := hGap d lam ρ hd hlam hρ {w} w (Finset.mem_singleton_self w) F
      (fun _ => cnt w (b w)) hFm measurable_const
    have e₁ : Pr d lam ρ {ω | noSleep {w} ω ∈ F ∧ afterJump ω w (cnt w (b w)) ≠ none}
        = (law d lam ρ).real (F ∩ S) := by
      refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [hae] with ω h
      exact and_congr_left fun _ => h
    have e₂ : Pr d lam ρ {ω | noSleep {w} ω ∈ F} = (law d lam ρ).real F :=
      measureReal_congr (Filter.eventuallyEqSet_iff.2 hae)
    rw [e₁, e₂] at hgap
    have hF' : (law d lam ρ).real F = _ := ih hUT
    have hsplit := measureReal_inter_add_sdiff (μ := law d lam ρ) (s := F) hSm
    have e₃ : G T (insert w U) b j p q = if j w then F ∩ S else F \ S := by
      have h : ∀ ω : Env d, ω ∈ G T (insert w U) b j p q ↔
          ω ∈ F ∧ (ω ∈ S ↔ j w = true) := by
        intro ω
        simp only [G, hF, hS, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        tauto
      ext ω
      rw [h]
      cases j w <;> simp
    rw [e₃, Finset.prod_insert hw]
    unfold Pr
    cases hj : j w
    · simp only [Bool.false_eq_true, ite_false]
      have hs : (law d lam ρ).real (F \ S) = sOf lam * (law d lam ρ).real F := by
        have hu : uOf lam = 1 - sOf lam := rfl
        rw [hu] at hgap
        linear_combination hsplit - hgap
      rw [hs, hF']
      ring
    · simp only [ite_true]
      rw [hgap, hF']
      ring

/-- The sum over the sleeper and the next instruction at one site. -/
private lemma site_sum (lam ρ : ℝ) (x : Site d) (k : ℕ) :
    ∑ a : Bool × Bool, (if cnt x a.1 + a.2.toNat = k then
        (if a.1 then ρ else 1 - ρ) / (2 * d) ^ 2 * (if a.2 then uOf lam else sOf lam) else 0)
      = kLaw lam ρ (decide (x = 0)) k / (2 * d) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cnt, kLaw]
  by_cases hx : x = 0
  · simp only [hx, ite_true, decide_true, Bool.toNat_true, Bool.toNat_false,
      Bool.false_eq_true, ite_false, zero_add]
    match k with
    | 0 => simp; ring
    | 1 => simp; ring
    | n + 2 => simp
  · simp only [hx, decide_false, Bool.toNat_true, Bool.toNat_false,
      Bool.false_eq_true, ite_false, ite_true]
    match k with
    | 0 => simp; ring
    | 1 => simp; ring
    | 2 => simp; ring
    | n + 3 => simp

end EdgeLaw

open EdgeLaw in
theorem EdgeLawStep_holds : EdgeLawStep := by
  intro hJ hGap hGood _ d lam ρ hd hlam hρ T k p q
  classical
  have := isProbabilityMeasure_law (d := d) hd hlam hρ
  obtain ⟨hn, ha, -⟩ := hJ d lam ρ hd hlam hρ
  set ext : (T → Bool × Bool) → Site d → Bool × Bool :=
    fun f x => if h : x ∈ T then f ⟨x, h⟩ else (false, false) with hext
  have hval : ∀ (f : T → Bool × Bool) (x : T), ext f x = f x := by
    intro f x
    simp [hext, x.2]
  set H : (T → Bool × Bool) → Set (Env d) :=
    fun f => G T T (fun x => (ext f x).1) (fun x => (ext f x).2) p q with hH
  set C : (T → Bool × Bool) → Prop :=
    fun f => ∀ x : T, cnt (x : Site d) (f x).1 + (f x).2.toNat = k x with hC
  set D : (T → Bool × Bool) → Set (Env d) := fun f => if C f then H f else ∅ with hD
  -- the values at a point of `H f` are those of `f`
  have hread : ∀ (f : T → Bool × Bool) (ω : Env d), ω ∈ H f → ∀ x : T,
      ω.1 x = (f x).1 ∧ (afterJump ω x (cnt (x : Site d) (f x).1) ≠ none ↔ (f x).2 = true) := by
    intro f ω h x
    have h1 := (h.1 x x.2).1
    have h2 := h.2 x x.2
    simp only [hval] at h1 h2
    exact ⟨h1, h2⟩
  have hcount : ∀ (f : T → Bool × Bool) (ω : Env d), ω ∈ H f → ∀ x : T,
      firstK ω x = cnt (x : Site d) (f x).1 + (f x).2.toNat := by
    intro f ω h x
    obtain ⟨h1, h2⟩ := hread f ω h x
    rw [firstK_eq, h1]
    by_cases hz : afterJump ω x (cnt (x : Site d) (f x).1) = none
    · have : (f x).2 = false := by simpa [hz] using h2
      simp [hz, this]
    · have : (f x).2 = true := h2.1 hz
      simp [hz, this]
  have hE : {ω : Env d | ∀ x ∈ T, firstK ω x = k x ∧ nthJump ω x 0 = some (p x) ∧
      nthJump ω x 1 = some (q x)} = ⋃ f, D f := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨f, hf⟩ : ∃ f : T → Bool × Bool, f = fun x : T =>
        (ω.1 x, decide (afterJump ω x (cnt (x : Site d) (ω.1 x)) ≠ none)) := ⟨_, rfl⟩
      have hfH : ω ∈ H f := by
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have e : ext f x = f ⟨x, hx⟩ := hval f ⟨x, hx⟩
          dsimp only
          rw [e, hf]
          exact ⟨rfl, (h x hx).2⟩
        · have e : ext f x = f ⟨x, hx⟩ := hval f ⟨x, hx⟩
          dsimp only
          rw [e, hf]
          exact (decide_eq_true_iff).symm
      refine ⟨f, ?_⟩
      have hCf : C f := fun x => (hcount f ω hfH x).symm.trans (h x x.2).1
      simp only [hD, ite_eq_left hCf]
      exact hfH
    · rintro ⟨f, hf⟩ x hx
      by_cases hCf : C f
      · simp only [hD, ite_eq_left hCf] at hf
        exact ⟨(hcount f ω hf ⟨x, hx⟩).trans (hCf ⟨x, hx⟩), (hf.1 x hx).2⟩
      · simp [hD, hCf] at hf
  have hDm : ∀ f, MeasurableSet (D f) := by
    intro f
    simp only [hD]
    split_ifs
    · exact measurableSet_G hn ha _ _ _ _ _ _
    · exact MeasurableSet.empty
  have hsub : ∀ f, D f ⊆ H f := by
    intro f
    simp only [hD]
    split_ifs
    · exact subset_rfl
    · exact Set.empty_subset _
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro f g hfg
    refine Set.disjoint_left.2 fun ω hf hg => hfg (funext fun x => ?_)
    obtain ⟨a1, a2⟩ := hread f ω (hsub f hf) x
    obtain ⟨b1, b2⟩ := hread g ω (hsub g hg) x
    have h1 : (f x).1 = (g x).1 := a1.symm.trans b1
    rw [← h1] at b2
    exact Prod.ext h1 (Bool.eq_iff_iff.2 (a2.symm.trans b2))
  have hterm : ∀ f, (law d lam ρ).real (D f)
      = ∏ x : T, if cnt (x : Site d) (f x).1 + (f x).2.toNat = k x then
          (if (f x).1 then ρ else 1 - ρ) / (2 * d) ^ 2 * (if (f x).2 then uOf lam else sOf lam)
        else 0 := by
    intro f
    rw [Finset.prod_ite_zero]
    by_cases hCf : C f
    · rw [ite_eq_left fun x _ => hCf x]
      simp only [hD, ite_eq_left hCf]
      have h := real_G hJ hGap hGood hd hlam hρ T T subset_rfl (fun x => (ext f x).1)
        (fun x => (ext f x).2) p q
      rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort] at h
      simp only [hval] at h
      exact h
    · rw [ite_eq_right fun h => hCf fun x => h x (Finset.mem_univ x)]
      simp [hD, hCf]
  unfold Pr
  rw [hE, measureReal_def, measure_iUnion hdis hDm, tsum_fintype,
    ENNReal.toReal_sum fun f _ => measure_ne_top _ _]
  simp only [← measureReal_def, hterm]
  rw [← Fintype.prod_sum fun (x : T) (a : Bool × Bool) =>
      if cnt (x : Site d) a.1 + a.2.toNat = k x then
        (if a.1 then ρ else 1 - ρ) / (2 * d) ^ 2 * (if a.2 then uOf lam else sOf lam) else 0,
    ← Finset.prod_coe_sort T fun x => kLaw lam ρ (decide (x = 0)) (k x) / (2 * d) ^ 2]
  exact Finset.prod_congr rfl fun x _ => site_sum (d := d) lam ρ x.1 (k x.1)

end ArwThreshold
