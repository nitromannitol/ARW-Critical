/-
Mean one and the second moment of the weights of self-avoiding paths: `WeightStep`.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace WeightSum

variable {d : ℕ}

/-! ## The edges of a self-avoiding path -/

lemma nodup_sites {l : List (Fin d × Bool)} (h : SelfAvoiding l) :
    ((edgesOf l).map Prod.fst).Nodup := by
  have e : (edgesOf l).map Prod.fst = (List.range l.length).map fun i => endOf (l.take i) := by
    rw [edgesOf, List.map_filterMap, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    simp [List.getElem?_eq_getElem (List.mem_range.1 hi)]
  rw [e]
  exact List.Nodup.sublist ((List.range_sublist.2 (Nat.le_succ _)).map _) h

/-- The edges of `l` which start at `x`. -/
def edgesAt (l : List (Fin d × Bool)) (x : Site d) : Finset (Site d × (Fin d × Bool)) :=
  (edgesOf l).toFinset.filter fun e => e.1 = x

lemma edgesAt_cases {l : List (Fin d × Bool)} (h : SelfAvoiding l) (x : Site d) :
    edgesAt l x = ∅ ∨ ∃ r, edgesAt l x = {(x, r)} ∧ (x, r) ∈ edgesOf l := by
  rcases (edgesAt l x).eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · exact Or.inl h0
  have he' := Finset.mem_filter.1 he
  rw [List.mem_toFinset] at he'
  obtain ⟨hm, rfl⟩ := he'
  refine Or.inr ⟨e.2, Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun e' h' => ?_⟩, hm⟩
  have h'' := Finset.mem_filter.1 h'
  rw [List.mem_toFinset] at h''
  exact List.inj_on_of_nodup_map (nodup_sites h) h''.1 hm h''.2

/-- A product over the edges, taken site by site. -/
lemma prod_edges {l : List (Fin d × Bool)} (h : SelfAvoiding l) (T : Finset (Site d))
    (hT : ∀ e ∈ edgesOf l, e.1 ∈ T) (g : Site d × (Fin d × Bool) → ℝ) :
    ((edgesOf l).map g).prod = ∏ x ∈ T, ∏ e ∈ edgesAt l x, g e := by
  rw [← List.prod_toFinset g (List.Nodup.of_map _ (nodup_sites h))]
  exact (Finset.prod_fiberwise_of_maps_to (fun e he => hT e (List.mem_toFinset.1 he)) g).symm

/-! ## The expectation of a product over distinct sites -/

/-- The environments with the number of forced jumps and the first two directions `c`. -/
def atom (T : Finset (Site d)) (c : T → Fin 3 × (Fin d × Bool) × (Fin d × Bool)) :
    Set (Env d) :=
  {ω | ∀ x : T, firstK ω x = ((c x).1 : ℕ) ∧ nthJump ω x 0 = some (c x).2.1 ∧
    nthJump ω x 1 = some (c x).2.2}

lemma firstK_le (ω : Env d) (x : Site d) : firstK ω x ≤ 2 := by
  unfold firstK
  split_ifs <;> omega

lemma nthJump_some (hd : 1 ≤ d) {ω : Env d} (hg : Good ω) (x : Site d) (j : ℕ) :
    ∃ p, nthJump ω x j = some p := by
  have h : {i | ω.2 x i ≠ none}.Infinite :=
    (hg x (⟨0, hd⟩, true)).mono fun i hi => by
      change ω.2 x i = _ at hi
      simp [hi]
  have := Nat.nth_mem_of_infinite h j
  exact Option.ne_none_iff_exists'.1 this

lemma mean_prod (hEJ : EdgeJumpsPiece) (hEL : EdgeLawPiece) (hGap : GapPiece)
    (hGood : GoodPiece) (hFresh : FreshPiece) {lam ρ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) [IsProbabilityMeasure (law d lam ρ)] (T : Finset (Site d))
    (f : Site d → ℕ → Fin d × Bool → Fin d × Bool → ℝ) (F : Env d → ℝ)
    (hF : ∀ ω : Env d, ∀ k : Site d → ℕ, ∀ p q : Site d → Fin d × Bool,
      (∀ x ∈ T, firstK ω x = k x ∧ nthJump ω x 0 = some (p x) ∧ nthJump ω x 1 = some (q x)) →
        F ω = ∏ x ∈ T, f x (k x) (p x) (q x)) :
    Integrable F (law d lam ρ) ∧
      ∫ ω, F ω ∂law d lam ρ = ∏ x ∈ T, siteMean lam ρ (decide (x = 0)) (f x) := by
  classical
  have hj := hEJ d lam ρ hd hlam hρ
  let p0 : Fin d × Bool := (⟨0, hd⟩, true)
  have hm : ∀ c, MeasurableSet (atom T c) := fun c => by
    simp only [atom, Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter fun x =>
      ((measurableSet_singleton _).preimage (hj.2.2.1 x)).inter
        (((measurableSet_singleton _).preimage (hj.1 x 0)).inter
          ((measurableSet_singleton _).preimage (hj.1 x 1)))
  -- the constant value of `F` on an atom, and the probability of the atom
  let k (c : T → Fin 3 × (Fin d × Bool) × (Fin d × Bool)) : Site d → ℕ :=
    fun x => if h : x ∈ T then ((c ⟨x, h⟩).1 : ℕ) else 0
  let p (c : T → Fin 3 × (Fin d × Bool) × (Fin d × Bool)) : Site d → Fin d × Bool :=
    fun x => if h : x ∈ T then (c ⟨x, h⟩).2.1 else p0
  let q (c : T → Fin 3 × (Fin d × Bool) × (Fin d × Bool)) : Site d → Fin d × Bool :=
    fun x => if h : x ∈ T then (c ⟨x, h⟩).2.2 else p0
  have hat : ∀ c, atom T c
      = {ω | ∀ x ∈ T, firstK ω x = k c x ∧ nthJump ω x 0 = some (p c x) ∧
          nthJump ω x 1 = some (q c x)} := by
    intro c
    ext ω
    refine ⟨fun h x hx => ?_, fun h x => ?_⟩
    · simpa [k, p, q, hx] using h ⟨x, hx⟩
    · simpa [k, p, q, x.2] using h x x.2
  let v (c : T → Fin 3 × (Fin d × Bool) × (Fin d × Bool)) : ℝ :=
    ∏ x : T, f x ((c x).1 : ℕ) (c x).2.1 (c x).2.2
  have hv : ∀ c, ∀ ω ∈ atom T c, F ω = v c := by
    intro c ω hω
    rw [hat] at hω
    rw [hF ω _ _ _ hω, ← Finset.prod_coe_sort T]
    exact Finset.prod_congr rfl fun x _ => by simp [k, p, q, x.2]
  have hP : ∀ c, (law d lam ρ).real (atom T c)
      = ∏ x : T, kLaw lam ρ (decide ((x : Site d) = 0)) ((c x).1 : ℕ) / (2 * d) ^ 2 := by
    intro c
    rw [hat]
    refine (hEL hGap hGood hFresh d lam ρ hd hlam hρ T (k c) (p c) (q c)).trans ?_
    rw [← Finset.prod_coe_sort T]
    exact Finset.prod_congr rfl fun x _ => by simp [k, x.2]
  have hae : F =ᵐ[law d lam ρ]
      fun ω => ∑ c, (atom T c).indicator (fun _ => v c) ω := by
    filter_upwards [hGood d lam ρ hd hlam hρ] with ω hg
    have h0 : ∀ x : T, ∃ a, firstK ω x = ((a : Fin 3 × (Fin d × Bool) × (Fin d × Bool)).1 : ℕ) ∧
        nthJump ω x 0 = some a.2.1 ∧ nthJump ω x 1 = some a.2.2 := by
      intro x
      obtain ⟨a, ha⟩ := nthJump_some hd hg x 0
      obtain ⟨b, hb⟩ := nthJump_some hd hg x 1
      exact ⟨(⟨firstK ω x, by have := firstK_le ω x; omega⟩, a, b), rfl, ha, hb⟩
    choose c hc using h0
    have hmem : ω ∈ atom T c := hc
    rw [Finset.sum_eq_single c]
    · rw [Set.indicator_of_mem hmem, hv c ω hmem]
    · intro c' _ hne
      refine Set.indicator_of_notMem (fun h => hne (funext fun x => ?_)) _
      obtain ⟨a1, a2, a3⟩ := h x
      obtain ⟨b1, b2, b3⟩ := hmem x
      exact Prod.ext (Fin.ext (a1.symm.trans b1)) (Prod.ext
        (Option.some.inj (a2.symm.trans b2)) (Option.some.inj (a3.symm.trans b3)))
    · simp
  have hint : ∀ c, Integrable ((atom T c).indicator fun _ => v c) (law d lam ρ) :=
    fun c => (integrable_const _).indicator (hm c)
  refine ⟨(integrable_finsetSum _ fun c _ => hint c).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ fun c _ => hint c]
  have hsite : ∀ x : T, siteMean lam ρ (decide ((x : Site d) = 0)) (f x)
      = ∑ a : Fin 3 × (Fin d × Bool) × (Fin d × Bool),
          kLaw lam ρ (decide ((x : Site d) = 0)) (a.1 : ℕ) / (2 * d) ^ 2
            * f x (a.1 : ℕ) a.2.1 a.2.2 := by
    intro x
    rw [siteMean, ← Fin.sum_univ_eq_sum_range]
    simp only [Fintype.sum_prod_type]
  rw [← Finset.prod_coe_sort T, Finset.prod_congr rfl fun x _ => hsite x, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (hm c), hP, smul_eq_mul, ← Finset.prod_mul_distrib]

end WeightSum

open WeightSum

theorem WeightStep_holds : WeightStep := by
  intro hS hEJ hEL hGap hGood hFresh hM d lam ρ hd hlam hρ X Y hX hY
  classical
  have hu : uOf lam = 1 / (1 + lam) := by
    have : (1 + lam) ≠ 0 := by positivity
    rw [uOf, sOf]
    field_simp
    ring
  have hupos : 0 < uOf lam := by rw [hu]; positivity
  have hs0 : 0 ≤ sOf lam := by rw [sOf]; positivity
  have hsu : sOf lam = 1 - uOf lam := by rw [uOf]; ring
  have hρ0 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hρ.1, hρ.2⟩
  have hmu : uOf lam ≤ 1 + ρ - sOf lam := by have := hρ.1; linarith
  have hmpos : 0 < 1 + ρ - sOf lam := hupos.trans_le hmu
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have : IsProbabilityMeasure (law d lam ρ) := (hM d lam ρ hd hlam hρ0).1
  set T : Finset (Site d) :=
    ((edgesOf X).map Prod.fst).toFinset ∪ ((edgesOf Y).map Prod.fst).toFinset with hTdef
  have hTX : ∀ e ∈ edgesOf X, e.1 ∈ T := fun e he =>
    Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem he))
  have hTY : ∀ e ∈ edgesOf Y, e.1 ∈ T := fun e he =>
    Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem he))
  -- the weight of an edge as a function of the values at its site
  let w (x : Site d) (k : ℕ) (p q : Fin d × Bool) (e : Site d × (Fin d × Bool)) : ℝ :=
    siteWeight lam ρ (decide (x = 0)) k p q e.2
  have hw : ∀ ω : Env d, ∀ x k p q, firstK ω x = k → nthJump ω x 0 = some p →
      nthJump ω x 1 = some q → ∀ l, ∀ e ∈ edgesAt l x, edgeWeight lam ρ ω e = w x k p q e := by
    intro ω x k p q hk hp hq l e he
    obtain ⟨y, r⟩ := e
    obtain rfl : y = x := (Finset.mem_filter.1 he).2
    have hk2 : k ≤ 2 := hk ▸ firstK_le ω y
    have hnum : (((Finset.range k).filter fun j => nthJump ω y j = some r).card : ℝ)
        = (if 1 ≤ k ∧ p = r then 1 else 0) + (if 2 ≤ k ∧ q = r then 1 else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hp, hq, Option.some.injEq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] <;> simp
    unfold edgeWeight
    simp only [w, siteWeight, hk, hnum, decide_eq_true_eq]
  let fX (x : Site d) (k : ℕ) (p q : Fin d × Bool) : ℝ := ∏ e ∈ edgesAt X x, w x k p q e
  let fY (x : Site d) (k : ℕ) (p q : Fin d × Bool) : ℝ := ∏ e ∈ edgesAt Y x, w x k p q e
  have hpath : ∀ l, SelfAvoiding l → (∀ e ∈ edgesOf l, e.1 ∈ T) → ∀ ω : Env d,
      ∀ k : Site d → ℕ, ∀ p q : Site d → Fin d × Bool,
      (∀ x ∈ T, firstK ω x = k x ∧ nthJump ω x 0 = some (p x) ∧ nthJump ω x 1 = some (q x)) →
      pathWeight lam ρ ω l = ∏ x ∈ T, ∏ e ∈ edgesAt l x, w x (k x) (p x) (q x) e := by
    intro l hl hT ω k p q h
    rw [pathWeight, prod_edges hl T hT]
    exact Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun e he =>
      hw ω x _ _ _ (h x hx).1 (h x hx).2.1 (h x hx).2.2 l e he
  have h1 := mean_prod hEJ hEL hGap hGood hFresh hd hlam hρ0 T fX
    (fun ω => pathWeight lam ρ ω X) (hpath X hX hTX)
  have h2 := mean_prod hEJ hEL hGap hGood hFresh hd hlam hρ0 T
    (fun x k p q => fX x k p q * fY x k p q)
    (fun ω => pathWeight lam ρ ω X * pathWeight lam ρ ω Y) fun ω k p q h => by
      rw [hpath X hX hTX ω k p q h, hpath Y hY hTY ω k p q h, ← Finset.prod_mul_distrib]
  have hsite := hS d lam ρ hd hlam hρ0
  refine ⟨h2.1, ?_, ?_⟩
  · rw [h1.2]
    refine Finset.prod_eq_one fun x _ => ?_
    have s := hsite (decide (x = 0))
    rcases edgesAt_cases hX x with e | ⟨r, e, -⟩
    · simp only [fX, e, Finset.prod_empty]
      exact s.1
    · simp only [fX, e, Finset.prod_singleton]
      exact s.2.1 r
  rw [h2.2]
  -- the bound at one site
  set g : Site d × (Fin d × Bool) → ℝ :=
    fun e => if e ∈ edgesOf X then 1 + 2 * d / (1 + ρ - sOf lam) else 1 with hg
  set c : ℝ := (1 + ρ - sOf lam) / uOf lam with hc
  have hc1 : 1 ≤ c := (one_le_div hupos).2 hmu
  have hov : overlap lam ρ X Y = ∏ x ∈ T, ∏ e ∈ edgesAt Y x, g e := by
    rw [← prod_edges hY T hTY, overlap]
  have hk0 : ∀ o k, 0 ≤ kLaw lam ρ o k := by
    intro o k
    have h1 : 0 ≤ 1 - ρ := by linarith [hρ.2]
    have h2 := hρ0.1
    have h3 := hupos.le
    unfold kLaw
    split_ifs <;> positivity
  have hw0 : ∀ x k p q e, 0 ≤ w x k p q e := by
    intro x k p q e
    have : 0 ≤ (if decide (x = 0) then uOf lam else 1 + ρ - sOf lam) := by
      split_ifs <;> linarith
    simp only [w, siteWeight]
    exact div_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (div_nonneg this (by positivity))
  have hbound : ∀ x ∈ T,
      siteMean lam ρ (decide (x = 0)) (fun k p q => fX x k p q * fY x k p q)
        ≤ (if x = 0 then c else 1) * ∏ e ∈ edgesAt Y x, g e := by
    intro x _
    have s := hsite (decide (x = 0))
    have hc' : (1 : ℝ) ≤ if x = 0 then c else 1 := by split_ifs <;> [exact hc1; exact le_rfl]
    have hg1 : ∀ e, 1 ≤ g e := fun e => by
      simp only [hg]
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_rfl
    have hR : 1 ≤ (if x = 0 then c else 1) * ∏ e ∈ edgesAt Y x, g e :=
      one_le_mul_of_one_le_of_one_le hc' (Finset.prod_induction _ (fun a : ℝ => 1 ≤ a)
        (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun e _ => hg1 e)
    rcases edgesAt_cases hX x with eX | ⟨r, eX, mX⟩ <;>
      rcases edgesAt_cases hY x with eY | ⟨r', eY, mY⟩
    · simp only [fX, fY, eX, eY, Finset.prod_empty, mul_one] at hR ⊢
      exact s.1.le.trans hR
    · simp only [fX, fY, eX, eY, Finset.prod_empty, Finset.prod_singleton, one_mul] at hR ⊢
      exact (s.2.1 r').le.trans hR
    · simp only [fX, fY, eX, eY, Finset.prod_empty, Finset.prod_singleton, mul_one] at hR ⊢
      exact (s.2.1 r).le.trans hR
    rw [eY] at hR ⊢
    simp only [fX, fY, eX, eY, Finset.prod_singleton] at hR ⊢
    by_cases hr : r = r'
    · subst hr
      have h3 := s.2.2.1 r
      simp only [sq] at h3
      refine h3.trans ?_
      have e : g (x, r) = 1 + 2 * d / (1 + ρ - sOf lam) := by simp [hg, mX]
      rw [e]
      by_cases hx : x = 0
      · simp only [hx, decide_true, ite_true, hc]
        rw [div_mul_eq_mul_div, mul_add, mul_one, mul_div_cancel₀ _ hmpos.ne']
        exact div_le_div_of_nonneg_right (by linarith) hupos.le
      · simp [hx]
    · refine (s.2.2.2 r r' hr).trans ?_
      by_cases hx : x = 0
      · simp only [hx, decide_true, ite_true] at hR ⊢
        linarith
      · simp only [hx, decide_false, Bool.false_eq_true, ite_false] at hR ⊢
        exact hR
  refine (Finset.prod_le_prod₀ (fun x _ => ?_) hbound).trans ?_
  · refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ =>
      Finset.sum_nonneg fun q _ => mul_nonneg (div_nonneg (hk0 _ _) (by positivity)) ?_
    exact mul_nonneg (Finset.prod_nonneg fun e _ => hw0 _ _ _ _ e)
      (Finset.prod_nonneg fun e _ => hw0 _ _ _ _ e)
  rw [Finset.prod_mul_distrib, ← hov, Finset.prod_ite_eq' T (0 : Site d) fun _ => c]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · split_ifs <;> [exact le_rfl; exact hc1]
  · rw [hov]
    exact Finset.prod_nonneg fun x _ => Finset.prod_nonneg fun e _ => by
      simp only [hg]
      split_ifs <;> positivity

end ArwThreshold
