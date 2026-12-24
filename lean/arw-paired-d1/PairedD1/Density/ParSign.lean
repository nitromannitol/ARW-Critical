/-
The expected product of signs over all departures of independent walks on a finite set of the
line, lemma l:parU (l.290-292).

`v i` is the expectation for one walk from `i`. Removing the first step of one particle gives a
recursion for the expectation with any starting numbers; the product `∏ v i ^ h i` satisfies the
same recursion, and a maximum principle on the placements of the particles gives equality.
-/
import PairedD1.Density.Statements
import PairedD1.Density.WalkMgf1
import ArwDensity.OdoVMeas
import ArwPoint.Toppling

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped ENNReal Classical Matrix

namespace ArwPaired

namespace ParSignProof

private abbrev Arr := Site 1 → ℕ → Fin 1 × Bool

/-- The stacks without the first direction at `j`. -/
private def tail1 (j : Site 1) (a : Arr) : Arr := fun y k => a y ([j].count y + k)

/-- Numbers of particles on `Q`, zero outside. -/
private def ofQ (Q : Finset (Site 1)) (k : Q → ℕ) : Site 1 → ℕ :=
  fun x => if hx : x ∈ Q then k ⟨x, hx⟩ else 0

/-- One particle moves from `j` in the direction `p`. -/
private def moveQ (Q : Finset (Site 1)) (k : Q → ℕ) (j : Q) (p : Fin 1 × Bool) : Q → ℕ :=
  fun i => k i - (if i = j then 1 else 0) + (if (i : Site 1) = nbr (j : Site 1) p then 1 else 0)

private noncomputable def F (Q : Finset (Site 1)) (σ : Q → ℝ) (h : Site 1 → ℕ) (a : Arr) : ℝ :=
  ∏ i : Q, σ i ^ (walkOdo 1 Q h a i).toNat

private noncomputable def g (Q : Finset (Site 1)) (σ : Q → ℝ) (h : Site 1 → ℕ) : ℝ :=
  ∫ a, F Q σ h a ∂arrowMeasure 1

/-! ### The neighbours on the line -/

private lemma nbr_at (x : Site 1) (p : Fin 1 × Bool) : nbr x p 0 = x 0 + if p.2 then 1 else -1 := by
  obtain ⟨c, b⟩ := p
  obtain rfl : c = 0 := Subsingleton.elim _ _
  simp [nbr]

private lemma nbr_ne_self (x : Site 1) (p : Fin 1 × Bool) : nbr x p ≠ x := by
  intro h
  have := congrFun h 0
  rw [nbr_at] at this
  split at this <;> omega

private lemma site_ext {x y : Site 1} (h : x 0 = y 0) : x = y := by
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  exact h

private lemma adj_iff (x y : Site 1) : Adj x y ↔ y = nbr x (0, true) ∨ y = nbr x (0, false) := by
  constructor
  · intro h
    have h' : (x 0 - y 0).natAbs = 1 := by simpa [Adj] using h
    have : y 0 = x 0 + 1 ∨ y 0 = x 0 + -1 := by omega
    rcases this with h1 | h1
    · exact Or.inl (site_ext (by rw [nbr_at]; simpa using h1))
    · exact Or.inr (site_ext (by rw [nbr_at]; simpa using h1))
  · rintro (rfl | rfl) <;> simp [Adj, nbr_at]

private lemma sum_dir (f : Fin 1 × Bool → ℝ) : ∑ p, f p = f (0, true) + f (0, false) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]

private lemma sum_at (Q : Finset (Site 1)) (y : Site 1) (f : Q → ℝ) :
    (∑ i : Q, if (i : Site 1) = y then f i else 0) = if hy : y ∈ Q then f ⟨y, hy⟩ else 0 := by
  split_ifs with hy
  · rw [Finset.sum_eq_single (⟨y, hy⟩ : Q)]
    · simp
    · intro i _ hi
      rw [ite_eq_right (fun h : (i : Site 1) = y => hi (Subtype.ext h))]
    · simp
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h : (i : Site 1) = y => hy (h ▸ i.2)

/-! ### The first step -/

private lemma walk_step (Q : Finset (Site 1)) (h h' : Site 1 → ℕ) (j : Site 1) (hj : j ∈ Q)
    (hh : 1 ≤ h j) (a : Arr)
    (hh' : ∀ x ∈ Q, h' x = h x - (if x = j then 1 else 0) + (if x = nbr j (a j 0) then 1 else 0))
    (x : Site 1) :
    walkOdo 1 Q h a x = walkOdo 1 Q h' (tail1 j a) x + ([j].count x : ℕ∞) := by
  have hl : Legal 1 Q (h, fun y k => some (a y k)) [j] := by
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    refine ⟨hj, ?_⟩
    change 0 < h j
    omega
  refine odoV_restart Q (h, fun y k => some (a y k)) [j] h' hl (fun y hy => ?_) x
  change useInstr 1 j (some (a j 0)) (fun z => some (h z)) y = some (h' y)
  have hne : nbr j (a j 0) ≠ j := nbr_ne_self _ _
  rw [hh' y hy]
  simp only [useInstr]
  by_cases h1 : y = nbr j (a j 0)
  · subst h1
    rw [Function.update_self, Function.update_of_ne hne]
    simp [arrive, hne]
  · rw [Function.update_of_ne h1]
    by_cases h2 : y = j
    · subst h2
      rw [Function.update_self, ite_eq_left rfl, ite_eq_right h1]
      simp [actives]
    · rw [Function.update_of_ne h2, ite_eq_right h2, ite_eq_right h1]
      simp

private lemma walk_none (Q : Finset (Site 1)) (h : Site 1 → ℕ) (a : Arr) (h0 : ∀ x ∈ Q, h x = 0)
    (x : Site 1) : walkOdo 1 Q h a x = 0 := by
  have hl : Legal 1 Q (h, fun y k => some (a y k)) [] := fun k hk => by simp at hk
  rw [walkOdo, odoV_eq_count Q _ [] hl (fun y hy => ?_) x]
  · simp
  · change h y = 0
    exact h0 y hy

private lemma walk_finite (Q : Finset (Site 1)) (h : Site 1 → ℕ) :
    ∀ᵐ a ∂arrowMeasure 1, ∀ i : Q, walkOdo 1 Q h a i ≠ ⊤ :=
  ae_all_iff.2 fun i => (WalkMgf1_holds Q h i 0 (by simp)).1

private lemma walk_meas (Q : Finset (Site 1)) (h : Site 1 → ℕ) (x : Site 1) :
    Measurable fun a : Arr => (walkOdo 1 Q h a x).toNat := by
  have hst : Measurable fun a : Arr => ((h, fun y k => some (a y k)) : Stacks 1) :=
    measurable_const.prodMk (Measurable.of_eval fun y => Measurable.of_eval fun k =>
      (measurable_of_finite fun p : Fin 1 × Bool => (some p : Instr 1)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply y)))
  exact (measurable_of_countable fun n : ℕ∞ => n.toNat).comp ((odoVMeas_holds 1 Q x).comp hst)

private lemma F_meas (Q : Finset (Site 1)) (σ : Q → ℝ) (h : Site 1 → ℕ) : Measurable (F Q σ h) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_of_countable fun n : ℕ => σ i ^ n).comp (walk_meas Q h i)

private lemma F_le (Q : Finset (Site 1)) (σ : Q → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (h : Site 1 → ℕ)
    (a : Arr) : ‖F Q σ h a‖ ≤ 1 := by
  rw [Real.norm_eq_abs, F, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hσ i)

private lemma F_int (Q : Finset (Site 1)) (σ : Q → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (h : Site 1 → ℕ) :
    Integrable (F Q σ h) (arrowMeasure 1) :=
  Integrable.of_bound (F_meas Q σ h).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (F_le Q σ hσ h))

/-! ### The first direction at `j` is independent of the rest -/

private lemma arrowLaw_single (p : Fin 1 × Bool) : arrowLaw 1 {p} = 2⁻¹ := by
  have h2 : (ENNReal.ofReal (1 / (2 * ((1 : ℕ) : ℝ)))) = 2⁻¹ := by
    rw [Nat.cast_one, mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private lemma tail_meas (j : Site 1) : Measurable (tail1 j) :=
  Measurable.of_eval fun y => Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply y)

private lemma flat_split (j : Site 1) (p : Fin 1 × Bool) :
    ((Measure.infinitePi fun _ : Site 1 × ℕ => arrowLaw 1).restrict {x | x (j, 0) = p}).map
        (fun x c => x (c.1, [j].count c.1 + c.2))
      = (2⁻¹ : ℝ≥0∞) • Measure.infinitePi fun _ : Site 1 × ℕ => arrowLaw 1 := by
  set P := Measure.infinitePi fun _ : Site 1 × ℕ => arrowLaw 1 with hP
  set s : Site 1 × ℕ → Site 1 × ℕ := fun c => (c.1, [j].count c.1 + c.2) with hs
  set back : Site 1 × ℕ → Site 1 × ℕ := fun d => (d.1, d.2 - [j].count d.1) with hb
  have hbs : ∀ c, back (s c) = c := fun c => by simp [hb, hs]
  have hsinj : Function.Injective s := Function.LeftInverse.injective hbs
  have hnot : ∀ c, s c ≠ (j, 0) := by
    intro c h
    have h1 : c.1 = j := congrArg Prod.fst h
    have h2 : [j].count c.1 + c.2 = 0 := congrArg Prod.snd h
    rw [h1, List.count_singleton_self] at h2
    omega
  have hm : Measurable fun (x : Site 1 × ℕ → Fin 1 × Bool) c => x (s c) :=
    Measurable.of_eval fun c => measurable_pi_apply (s c)
  have key : (2 : ℝ≥0∞) • (P.restrict {x | x (j, 0) = p}).map (fun x c => x (s c)) = P := by
    refine Measure.eq_infinitePi _ fun I t ht => ?_
    set t' : Site 1 × ℕ → Set (Fin 1 × Bool) :=
      fun d => if d = (j, 0) then {p} else t (back d) with ht'
    have hnm : (j, 0) ∉ I.image s := by
      intro h
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
      exact hnot c hc
    have hpi : MeasurableSet (Set.pi (I : Set (Site 1 × ℕ)) t) :=
      MeasurableSet.pi I.countable_toSet fun i _ => ht i
    have h0 : t' (j, 0) = {p} := by simp [ht']
    have hsc : ∀ c, t' (s c) = t c := fun c => by
      simp only [ht', ite_eq_right (hnot c), hbs]
    have hset : (fun (x : Site 1 × ℕ → Fin 1 × Bool) c => x (s c)) ⁻¹' Set.pi I t
        ∩ {x | x (j, 0) = p} = Set.pi ↑(insert (j, 0) (I.image s)) t' := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_ofPred_eq,
        Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨h1, h2⟩ d (rfl | ⟨c, hc, rfl⟩)
        · rw [h0]; exact h2
        · rw [hsc]; exact h1 c hc
      · intro h
        refine ⟨fun c hc => ?_, ?_⟩
        · rw [← hsc]; exact h _ (Or.inr ⟨c, hc, rfl⟩)
        · have := h _ (Or.inl rfl)
          rwa [h0] at this
    rw [Measure.smul_apply, Measure.map_apply hm hpi, Measure.restrict_apply (hm hpi), hset,
      hP, Measure.infinitePi_pi _ (fun d _ => MeasurableSet.of_discrete),
      Finset.prod_insert hnm, Finset.prod_image fun a _ b _ h => hsinj h, h0, arrowLaw_single,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact Finset.prod_congr rfl fun c _ => by rw [hsc]
  calc (P.restrict {x | x (j, 0) = p}).map (fun x c => x (s c))
      = (2⁻¹ : ℝ≥0∞) • ((2 : ℝ≥0∞) • (P.restrict {x | x (j, 0) = p}).map (fun x c => x (s c))) := by
        rw [smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
    _ = (2⁻¹ : ℝ≥0∞) • P := by rw [key]

private lemma split (j : Site 1) (p : Fin 1 × Bool) :
    ((arrowMeasure 1).restrict {a | a j 0 = p}).map (tail1 j)
      = (2⁻¹ : ℝ≥0∞) • arrowMeasure 1 := by
  set e := MeasurableEquiv.curry (Site 1) ℕ (Fin 1 × Bool) with he
  have hμ : arrowMeasure 1 = (Measure.infinitePi fun _ : Site 1 × ℕ => arrowLaw 1).map e :=
    (Measure.infinitePi_map_curry (fun (_ : Site 1) (_ : ℕ) => arrowLaw 1)).symm
  have hev : Measurable fun a : Arr => a j 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply j)
  have hA : MeasurableSet {a : Arr | a j 0 = p} := hev (measurableSet_singleton p)
  have hflat : Measurable fun (x : Site 1 × ℕ → Fin 1 × Bool) (c : Site 1 × ℕ) =>
      x (c.1, [j].count c.1 + c.2) := Measurable.of_eval fun c => measurable_pi_apply _
  have hcomp : tail1 j ∘ e = e ∘ fun x c => x (c.1, [j].count c.1 + c.2) := rfl
  have hpre : e ⁻¹' {a : Arr | a j 0 = p} = {x | x (j, 0) = p} := rfl
  rw [hμ, Measure.restrict_map e.measurable hA, hpre, Measure.map_map (tail_meas j) e.measurable,
    hcomp, ← Measure.map_map e.measurable hflat, flat_split, Measure.map_smul]
  exact e.measurable.aemeasurable

private lemma integral_first (j : Site 1) (G : Fin 1 × Bool → Arr → ℝ) (hG : ∀ p, Measurable (G p))
    (_hb : ∀ p, Integrable (G p) (arrowMeasure 1))
    (hi : ∀ p, Integrable (fun a => G p (tail1 j a)) (arrowMeasure 1)) :
    ∫ a, G (a j 0) (tail1 j a) ∂arrowMeasure 1
      = (∑ p, ∫ b, G p b ∂arrowMeasure 1) / 2 := by
  have hev : Measurable fun a : Arr => a j 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply j)
  have hA : ∀ p, MeasurableSet {a : Arr | a j 0 = p} := fun p => hev (measurableSet_singleton p)
  have hsplit : ∀ a : Arr, G (a j 0) (tail1 j a)
      = ∑ p, {a : Arr | a j 0 = p}.indicator (fun a => G p (tail1 j a)) a := by
    intro a
    rw [Finset.sum_eq_single (a j 0)]
    · rw [Set.indicator_of_mem (show a ∈ {b : Arr | b j 0 = a j 0} from rfl)]
    · intro p _ hp
      exact Set.indicator_of_notMem (show a ∉ {b : Arr | b j 0 = p} from fun h => hp h.symm) _
    · simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_finsetSum _ fun p _ => (hi p).indicator (hA p), Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_indicator (hA p), ← integral_map (tail_meas j).aemeasurable
    (hG p).aestronglyMeasurable, split, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-! ### The recursion -/

private lemma g_rec (Q : Finset (Site 1)) (σ : Q → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (h : Site 1 → ℕ)
    (k : Q → ℕ) (hk : ∀ x ∈ Q, h x = ofQ Q k x) (j : Q) (hj : 1 ≤ k j) :
    g Q σ h = σ j * (∑ p, g Q σ (ofQ Q (moveQ Q k j p))) / 2 := by
  have hhj : h j = k j := by rw [hk _ j.2]; simp [ofQ]
  have hstep : ∀ᵐ a ∂arrowMeasure 1,
      F Q σ h a = σ j * F Q σ (ofQ Q (moveQ Q k j (a j 0))) (tail1 j a) := by
    filter_upwards [walk_finite Q h] with a ha
    have hw : ∀ i : Q, (walkOdo 1 Q h a i).toNat
        = (walkOdo 1 Q (ofQ Q (moveQ Q k j (a j 0))) (tail1 j a) i).toNat
          + if i = j then 1 else 0 := by
      intro i
      have e := walk_step Q h (ofQ Q (moveQ Q k j (a j 0))) j j.2 (hhj ▸ hj) a (fun x hx => by
        rw [hk x hx]
        simp only [ofQ, dite_eq_left hx, moveQ, Subtype.ext_iff]) i
      have hc : [(j : Site 1)].count (i : Site 1) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · rw [ite_eq_right hij, List.count_eq_zero]
          rw [List.mem_singleton]
          exact fun h => hij (Subtype.ext h)
      have hne : walkOdo 1 Q (ofQ Q (moveQ Q k j (a j 0))) (tail1 j a) i ≠ ⊤ := by
        intro htop
        exact ha i (by rw [e, htop, top_add])
      rw [e, ENat.toNat_add hne (ENat.natCast_ne_top _), ENat.toNat_natCast, hc]
    unfold F
    simp only [hw, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hint : ∀ p, Integrable (fun a => F Q σ (ofQ Q (moveQ Q k j p)) (tail1 j a))
      (arrowMeasure 1) := fun p =>
    Integrable.of_bound ((F_meas _ _ _).comp (tail_meas j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => F_le Q σ hσ _ _)
  unfold g
  rw [integral_congr_ae hstep, integral_const_mul, integral_first (j : Site 1)
    (fun p b => F Q σ (ofQ Q (moveQ Q k j p)) b) (fun p => F_meas _ _ _)
    (fun p => F_int Q σ hσ _) hint, mul_div_assoc]

private lemma g_none (Q : Finset (Site 1)) (σ : Q → ℝ) (h : Site 1 → ℕ) (h0 : ∀ x ∈ Q, h x = 0) :
    g Q σ h = 1 := by
  have : ∀ a : Arr, F Q σ h a = 1 := fun a =>
    Finset.prod_eq_one fun i _ => by rw [walk_none Q h a h0]; simp
  unfold g
  simp [this]

/-! ### The maximum principle -/

private lemma sum_moveQ (Q : Finset (Site 1)) (k : Q → ℕ) (j : Q) (hj : 1 ≤ k j)
    (p : Fin 1 × Bool) (f : Q → ℤ) :
    ∑ i, (moveQ Q k j p i : ℤ) * f i = (∑ i, (k i : ℤ) * f i) - f j
      + ∑ i : Q, if (i : Site 1) = nbr (j : Site 1) p then f i else 0 := by
  have e : ∀ i, (moveQ Q k j p i : ℤ) * f i = (k i : ℤ) * f i - (if i = j then f i else 0)
      + (if (i : Site 1) = nbr (j : Site 1) p then f i else 0) := by
    intro i
    have hle : (if i = j then 1 else 0) ≤ k i := by
      split_ifs with h
      · rw [h]; exact hj
      · exact Nat.zero_le _
    unfold moveQ
    rw [Nat.cast_add, Nat.cast_sub hle]
    split_ifs <;> push_cast <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma total_moveQ (Q : Finset (Site 1)) (k : Q → ℕ) (j : Q) (hj : 1 ≤ k j)
    (p : Fin 1 × Bool) :
    (∑ i, moveQ Q k j p i) + 1 = (∑ i, k i) + if nbr (j : Site 1) p ∈ Q then 1 else 0 := by
  have h := sum_moveQ Q k j hj p (fun _ => 1)
  have h1 : (∑ i : Q, if (i : Site 1) = nbr (j : Site 1) p then (1 : ℤ) else 0)
      = if nbr (j : Site 1) p ∈ Q then 1 else 0 := by
    have := sum_at Q (nbr (j : Site 1) p) (fun _ => 1)
    rw [dite_eq_ite] at this
    exact_mod_cast this
  simp only [mul_one, h1] at h
  have h2 : (∑ i, (moveQ Q k j p i : ℤ)) + 1
      = (∑ i, (k i : ℤ)) + if nbr (j : Site 1) p ∈ Q then 1 else 0 := by rw [h]; ring
  exact_mod_cast h2

private lemma unique (Q : Finset (Site 1)) (σ : Q → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (D : (Q → ℕ) → ℝ)
    (h0 : D 0 = 0)
    (hrec : ∀ k j, 1 ≤ k j → D k = σ j * (∑ p, D (moveQ Q k j p)) / 2) : ∀ k, D k = 0 := by
  suffices H : ∀ n, ∀ k : Q → ℕ, ∑ i, k i = n → D k = 0 from fun k => H _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro k hk
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : k = 0 := funext fun i =>
        Finset.sum_eq_zero_iff.1 (hk.trans hn) i (Finset.mem_univ i)
      rw [this, h0]
    set S := Finset.piAntidiag (Finset.univ : Finset Q) n with hS
    have memS : ∀ f : Q → ℕ, f ∈ S ↔ ∑ i, f i = n := fun f => by
      rw [hS, Finset.mem_piAntidiag]; simp
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun f => |D f|) ⟨k, (memS k).2 hk⟩
    suffices hM : |D m| ≤ 0 by
      have := hmax k ((memS k).2 hk)
      exact abs_eq_zero.1 (le_antisymm (this.trans hM) (abs_nonneg _))
    by_contra hpos
    rw [not_le] at hpos
    set T := S.filter fun f => |D f| = |D m| with hT
    obtain ⟨b, hb, hbmax⟩ := T.exists_max_image (fun f => ∑ i : Q, (f i : ℤ) * (i : Site 1) 0)
      ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
    obtain ⟨hbS, hbM⟩ := Finset.mem_filter.1 hb
    have hbn := (memS b).1 hbS
    obtain ⟨j, hj⟩ : ∃ j, 1 ≤ b j := by
      by_contra h
      push Not at h
      have : ∑ i, b i = 0 := Finset.sum_eq_zero fun i _ => by
        have := h i; omega
      omega
    have hnext : ∀ p, |D (moveQ Q b j p)| ≤ |D m| ∧
        (nbr (j : Site 1) p ∉ Q → D (moveQ Q b j p) = 0) := by
      intro p
      have ht := total_moveQ Q b j hj p
      by_cases hy : nbr (j : Site 1) p ∈ Q
      · rw [ite_eq_left hy] at ht
        exact ⟨hmax _ ((memS _).2 (by omega)), fun h => absurd hy h⟩
      · rw [ite_eq_right hy] at ht
        have : D (moveQ Q b j p) = 0 := IH _ (by omega) _ rfl
        exact ⟨by rw [this, abs_zero]; exact abs_nonneg _, fun _ => this⟩
    have havg : |D m| ≤ (|D (moveQ Q b j (0, true))| + |D (moveQ Q b j (0, false))|) / 2 := by
      rw [← hbM, hrec b j hj, sum_dir, abs_div, abs_mul, abs_two]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ j)).trans (abs_add_le _ _)
    have htrue : |D (moveQ Q b j (0, true))| = |D m| := by
      have h1 := (hnext (0, true)).1
      have h2 := (hnext (0, false)).1
      linarith
    have hy : nbr (j : Site 1) (0, true) ∈ Q := by
      by_contra hy
      rw [(hnext _).2 hy, abs_zero] at htrue
      linarith
    have ht := total_moveQ Q b j hj (0, true)
    rw [ite_eq_left hy] at ht
    have hmem : moveQ Q b j (0, true) ∈ T :=
      Finset.mem_filter.2 ⟨(memS _).2 (by omega), htrue⟩
    have hw := hbmax _ hmem
    rw [sum_moveQ Q b j hj (0, true) (fun i : Q => (i : Site 1) 0)] at hw
    have h3 := sum_at Q (nbr (j : Site 1) (0, true)) (fun i => (((i : Site 1) 0 : ℤ) : ℝ))
    rw [dite_eq_left hy] at h3
    have h4 : (∑ i : Q, if (i : Site 1) = nbr (j : Site 1) (0, true) then (i : Site 1) 0 else 0)
        = nbr (j : Site 1) (0, true) 0 := by exact_mod_cast h3
    rw [h4, nbr_at] at hw
    simp at hw
    omega

end ParSignProof

open ParSignProof

theorem ParSign_holds : ParSign := by
  intro Q σ hσ
  have hσ1 : ∀ i, |σ i| ≤ 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  set v : Q → ℝ := fun i => g Q σ (ofQ Q (Pi.single i 1)) with hv
  set vb : Site 1 → ℝ := fun y => if hy : y ∈ Q then v ⟨y, hy⟩ else 1 with hvb
  have hv1 : ∀ i, |v i| ≤ 1 := fun i => by
    have := norm_integral_le_of_norm_le_const (μ := arrowMeasure 1)
      (Filter.Eventually.of_forall (F_le Q σ hσ1 (ofQ Q (Pi.single i 1))))
    simpa [hv, g] using this
  -- one particle moved from its site
  have single : ∀ (j : Q) (p : Fin 1 × Bool), moveQ Q (Pi.single j 1) j p
      = fun i : Q => if (i : Site 1) = nbr (j : Site 1) p then 1 else 0 := by
    intro j p
    funext i
    simp [moveQ, Pi.single_apply]
  have gsingle : ∀ (j : Q) (p : Fin 1 × Bool),
      g Q σ (ofQ Q (moveQ Q (Pi.single j 1) j p)) = vb (nbr (j : Site 1) p) := by
    intro j p
    rw [single]
    simp only [hvb]
    split_ifs with hy
    · have : (fun i : Q => if (i : Site 1) = nbr (j : Site 1) p then 1 else 0)
          = Pi.single (⟨_, hy⟩ : Q) 1 := by
        funext i
        simp [Pi.single_apply, Subtype.ext_iff]
      rw [this]
    · refine g_none Q σ _ fun x hx => ?_
      have : x ≠ nbr (j : Site 1) p := fun h => hy (h ▸ hx)
      simp [ofQ, hx, this]
  have veq : ∀ j : Q, v j = σ j * (∑ p, vb (nbr (j : Site 1) p)) / 2 := by
    intro j
    have := g_rec Q σ hσ1 (ofQ Q (Pi.single j 1)) (Pi.single j 1) (fun _ _ => rfl) j (by simp)
    simpa only [gsingle] using this
  have pareq : ParEq Q σ v := by
    intro i
    have h1 : ∀ f : Q → ℝ, (∑ j : Q, walk 1 Q i j * f j)
        = ((if hy : nbr (i : Site 1) (0, true) ∈ Q then f ⟨_, hy⟩ else 0)
          + (if hy : nbr (i : Site 1) (0, false) ∈ Q then f ⟨_, hy⟩ else 0)) / 2 := by
      intro f
      have e : ∀ j : Q, walk 1 Q i j * f j
          = ((if (j : Site 1) = nbr (i : Site 1) (0, true) then f j else 0)
            + (if (j : Site 1) = nbr (i : Site 1) (0, false) then f j else 0)) / 2 := by
        intro j
        have hne : nbr (i : Site 1) (0, true) ≠ nbr (i : Site 1) (0, false) := by
          intro h
          have := congrFun h 0
          simp [nbr_at] at this
        simp only [walk, Matrix.of_apply, adj_iff]
        by_cases ht : (j : Site 1) = nbr (i : Site 1) (0, true)
        · have hf : (j : Site 1) ≠ nbr (i : Site 1) (0, false) := fun h => hne (ht.symm.trans h)
          rw [ite_eq_left (Or.inl ht), ite_eq_left ht, ite_eq_right hf]
          push_cast; ring
        by_cases hf : (j : Site 1) = nbr (i : Site 1) (0, false)
        · rw [ite_eq_left (Or.inr hf), ite_eq_right ht, ite_eq_left hf]
          push_cast; ring
        · rw [ite_eq_right (not_or.2 ⟨ht, hf⟩), ite_eq_right ht, ite_eq_right hf]
          simp
      simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, sum_at]
    have h2 : (walk 1 Q).mulVec v i + (1 - ∑ j, walk 1 Q i j)
        = (∑ p, vb (nbr (i : Site 1) p)) / 2 := by
      have h3 := h1 v
      have h4 := h1 (fun _ => 1)
      simp only [mul_one] at h4
      unfold Matrix.mulVec dotProduct
      rw [h3, h4, sum_dir]
      simp only [hvb]
      split_ifs <;> ring
    rw [h2, veq i, mul_div_assoc]
  refine ⟨v, hv1, pareq, fun h => ?_⟩
  set P : (Q → ℕ) → ℝ := fun k => ∏ i, v i ^ k i with hP
  have Prec : ∀ (k : Q → ℕ) (j : Q), 1 ≤ k j → P k = σ j * (∑ p, P (moveQ Q k j p)) / 2 := by
    intro k j hj
    set k' : Q → ℕ := fun i => k i - if i = j then 1 else 0 with hk'
    have hmul : ∀ a b : Q → ℕ, P (a + b) = P a * P b := fun a b => by
      simp only [hP, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    have hsingle : P (Pi.single j 1) = v j := by
      simp only [hP]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have hk : k = k' + Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [hk']; omega
      · simp [hk', hi]
    have hmove : ∀ p, P (moveQ Q k j p) = P k' * vb (nbr (j : Site 1) p) := by
      intro p
      have : moveQ Q k j p
          = k' + fun i : Q => if (i : Site 1) = nbr (j : Site 1) p then 1 else 0 := rfl
      rw [this, hmul]
      congr 1
      simp only [hvb, hP]
      split_ifs with hy
      · rw [Finset.prod_eq_single (⟨_, hy⟩ : Q)]
        · simp
        · intro i _ hi
          have : (i : Site 1) ≠ nbr (j : Site 1) p := fun h => hi (Subtype.ext h)
          simp [this]
        · simp
      · refine Finset.prod_eq_one fun i _ => ?_
        have : (i : Site 1) ≠ nbr (j : Site 1) p := fun h => hy (h ▸ i.2)
        simp [this]
    have hPk : P k = P k' * v j := by
      conv_lhs => rw [hk]
      rw [hmul, hsingle]
    rw [hPk, veq j]
    simp only [hmove, ← Finset.mul_sum]
    ring
  have key : ∀ k : Q → ℕ, g Q σ (ofQ Q k) - P k = 0 := by
    refine unique Q σ hσ1 (fun k => g Q σ (ofQ Q k) - P k) ?_ fun k j hj => ?_
    · rw [g_none Q σ _ fun x hx => by simp [ofQ, hx]]
      simp [hP]
    · rw [g_rec Q σ hσ1 (ofQ Q k) k (fun _ _ => rfl) j hj, Prec k j hj, Finset.sum_sub_distrib]
      ring
  set k : Q → ℕ := fun i => h i with hk
  have hcong : g Q σ h = g Q σ (ofQ Q k) := by
    have hag : ∀ x ∈ Q, h x = ofQ Q k x := fun x hx => by simp [ofQ, hx, hk]
    by_cases hz : ∃ j, 1 ≤ k j
    · obtain ⟨j, hj⟩ := hz
      rw [g_rec Q σ hσ1 h k hag j hj, g_rec Q σ hσ1 (ofQ Q k) k (fun _ _ => rfl) j hj]
    · push Not at hz
      have h0 : ∀ x ∈ Q, h x = 0 := fun x hx => by
        have := hz ⟨x, hx⟩
        simp only [hk] at this
        omega
      rw [g_none Q σ h h0, g_none Q σ _ fun x hx => (hag x hx) ▸ h0 x hx]
  change g Q σ h = P k
  rw [hcong]
  exact sub_eq_zero.1 (key k)

end ArwPaired

#print axioms ArwPaired.ParSign_holds
