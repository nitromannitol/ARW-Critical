import StoredChipsThreshold.Claims

/-!
Facts about ordinary walks killed on leaving a finite set, used for the characteristic function of
their visits: the fixed-point equation of the visit counts (`Characters.walk_fix`), the cut of
the walks after given numbers of jumps (`Characters.walk_cut`), and the first jump of one walk
(`Characters.walk_one`, `Characters.first_jump`, `Characters.after_law`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

namespace Characters

variable {d : ℕ}

/-! ### Ordinary walks as a jump count of a rule -/

/-- A rule. Only its existence is used: constant heights `0` of any rule give the ordinary walks,
and the facts about the jump count are stated for rules. -/
noncomputable def rule : Rule where
  B := 1
  one_le := le_rfl
  K := fun h => PMF.pure (1 - h)
  jump := fun h k _ => by omega
  irreducible := fun h k => by
    have key : ∀ a : Fin 2, Relation.ReflTransGen
        (fun a b : Fin 2 => (PMF.pure (1 - a) : PMF (Fin 2)) b ≠ 0) a (1 - a) := fun a =>
      Relation.ReflTransGen.single (by simp)
    have hk : k = h ∨ k = 1 - h := by revert h k; decide
    rcases hk with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact key h

/-- Heights that stay at `0`. -/
noncomputable def zb : HtSt rule d := fun _ _ => 0

lemma needed_zero {B : ℕ} (s : ℕ → Fin (B + 1)) (hs : ∀ n, (s n : ℕ) = 0) :
    needed s = fun n => n := by
  funext n
  simp [needed, hs]

lemma walk_eq (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d) :
    walkVisits V s e = jumps V s e (zb (d := d)) := by
  have h : required V s e (fun _ => store 0) = required V s e (zb (d := d)) := by
    funext u x
    unfold required
    rw [needed_zero (store 0) (fun n => by simp [store]), needed_zero (zb x) (fun _ => rfl)]
  unfold walkVisits jumps
  rw [h]

lemma le_upto {f : ℕ → ℕ} {n : ℕ} {m : ℕ∞} (h : (n : ℕ∞) ≤ m) : (f n : ℕ∞) ≤ upto f m :=
  le_iSup₂ (f := fun (k : ℕ) (_ : (k : ℕ∞) ≤ m) => (f k : ℕ∞)) n h

lemma upto_le {f : ℕ → ℕ} {m a : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ m → (f n : ℕ∞) ≤ a) :
    upto f m ≤ a :=
  iSup₂_le h

lemma upto_nat {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) : upto f n = f n :=
  le_antisymm (upto_le fun _ hk => by exact_mod_cast hf (by exact_mod_cast hk)) (le_upto le_rfl)

lemma upto_id (m : ℕ∞) : upto (fun n => n) m = m := by
  refine le_antisymm (upto_le fun n hn => hn) ?_
  induction m using ENat.recTopCoe with
  | top =>
    refine le_of_eq (Eq.symm ?_)
    have h : upto (fun n => n) ⊤ = ⨆ n : ℕ, (n : ℕ∞) := by simp [upto]
    rw [h, ENat.iSup_natCast]
  | coe k => exact le_upto (f := fun n => n) le_rfl

lemma required_zb (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d) (u : Site d → ℕ∞)
    (x : Site d) : required V s e (zb (d := d)) u x
      = if x ∈ V then (s x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (u y) else 0 := by
  unfold required
  split_ifs
  · rw [needed_zero (zb x) (fun _ => rfl), upto_id]
  · rfl

/-- The visit counts solve their equation. -/
lemma walk_fix (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (s : Site d → ℕ)
    (e : DirSt d)
    (x : Site d) : walkVisits V s e x
      = if x ∈ V then (s x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (walkVisits V s e y) else 0 := by
  rw [walk_eq, ← required_zb]
  exact (congrFun ((h1 rule d).1 V s e zb).1 x).symm

lemma walk_le (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d) (u : Site d → ℕ∞)
    (h : required V s e (zb (d := d)) u ≤ u) : walkVisits V s e ≤ u := by
  rw [walk_eq]
  exact sInf_le h

lemma walk_zero (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d) (hs : ∀ x ∈ V, s x = 0)
    (x : Site d) : walkVisits V s e x = 0 := by
  refine le_antisymm (walk_le V s e 0 (fun z => ?_) x) bot_le
  rw [required_zb]
  split_ifs with hz
  · have h : ∀ y, upto (sentTo e y z) 0 = 0 := fun y => le_antisymm (upto_le fun n hn => by
      have hn0 : n = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hn
      subst hn0
      simp [sentTo]) bot_le
    simp [hs z hz, h]
  · exact le_rfl

/-! ### The cut of the walks after given numbers of jumps -/

lemma sentTo_mono (e : DirSt d) (y x : Site d) : Monotone (sentTo e y x) := fun _ _ h =>
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma sentTo_add (e : DirSt d) (c : Site d → ℕ) (y x : Site d) (m : ℕ) :
    sentTo e y x (c y + m) = sentTo e y x (c y) + sentTo (after e c) y x m := by
  unfold sentTo after
  simp only [Finset.card_filter, Finset.sum_range_add]

lemma upto_add (e : DirSt d) (c : Site d → ℕ) (y x : Site d) (w : ℕ∞) :
    upto (sentTo e y x) ((c y : ℕ∞) + w)
      = (sentTo e y x (c y) : ℕ∞) + upto (sentTo (after e c) y x) w := by
  induction w using ENat.recTopCoe with
  | top =>
    rw [add_top]
    have ht : ∀ f : ℕ → ℕ, upto f ⊤ = ⨆ n : ℕ, (f n : ℕ∞) := fun f => by simp [upto]
    rw [ht, ht, ENat.add_iSup]
    refine le_antisymm (iSup_le fun n => le_iSup_of_le n ?_)
      (iSup_le fun n => le_iSup_of_le (c y + n) ?_)
    · exact_mod_cast (sentTo_mono e y x (Nat.le_add_left n (c y))).trans_eq
        (sentTo_add e c y x n)
    · exact_mod_cast (sentTo_add e c y x n).ge
  | coe m =>
    rw [← Nat.cast_add, upto_nat (sentTo_mono e y x), upto_nat (sentTo_mono (after e c) y x),
      sentTo_add, Nat.cast_add]

/-- If `c` jumps can be made and every `u` that has the required jumps is at least `c`, then the
visits are `c` plus the visits of the walks from where `c` has led them, on the directions that are
left. The counts may be infinite. -/
lemma walk_cut (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (s : Site d → ℕ)
    (e : DirSt d)
    (c : Site d → ℕ) (hc0 : ∀ z ∉ V, c z = 0) (hc : ∀ z ∈ V, c z ≤ s z + deliver V e c z)
    (hmin : ∀ u, required V s e (zb (d := d)) u ≤ u → ∀ z ∈ V, (c z : ℕ∞) ≤ u z) (z : Site d) :
    walkVisits V s e z
      = c z + walkVisits V (fun y => s y + deliver V e c y - c y) (after e c) z := by
  have hsum : ∀ (r : Site d → ℕ∞) (z : Site d),
      ∑ y ∈ V, upto (sentTo e y z) ((c y : ℕ∞) + r y)
        = (deliver V e c z : ℕ∞) + ∑ y ∈ V, upto (sentTo (after e c) y z) (r y) := by
    intro r z
    rw [deliver, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => upto_add e c y z (r y)
  have hsz : ∀ z ∈ V, (s z : ℕ∞) + deliver V e c z
      = c z + ((s z + deliver V e c z - c z : ℕ) : ℕ∞) := fun z hz => by
    exact_mod_cast (Nat.add_sub_cancel' (hc z hz)).symm
  have hreq : ∀ (r : Site d → ℕ∞), ∀ z ∈ V,
      required V s e (zb (d := d)) (fun y => (c y : ℕ∞) + r y) z
        = c z + required V (fun y => s y + deliver V e c y - c y) (after e c) (zb (d := d)) r z :=
          by
    intro r z hz
    rw [required_zb, required_zb, ite_eq_left hz, ite_eq_left hz, hsum, ← add_assoc, hsz z hz,
      add_assoc]
  have hw : ∀ z, required V (fun y => s y + deliver V e c y - c y) (after e c) (zb (d := d))
      (walkVisits V (fun y => s y + deliver V e c y - c y) (after e c)) z
        = walkVisits V (fun y => s y + deliver V e c y - c y) (after e c) z := fun z =>
    (required_zb _ _ _ _ z).trans (walk_fix h1 _ _ _ z).symm
  have hu : ∀ z, required V s e (zb (d := d)) (walkVisits V s e) z = walkVisits V s e z := fun z =>
    (required_zb _ _ _ _ z).trans (walk_fix h1 _ _ _ z).symm
  have hle : walkVisits V s e
      ≤ fun y => c y + walkVisits V (fun y => s y + deliver V e c y - c y) (after e c) y := by
    refine walk_le V s e _ fun z => ?_
    by_cases hz : z ∈ V
    · rw [hreq _ z hz, hw z]
    · rw [required_zb, ite_eq_right hz]
      exact bot_le
  have hcu : ∀ y, (c y : ℕ∞) ≤ walkVisits V s e y := fun y => by
    by_cases hy : y ∈ V
    · exact hmin _ (fun z => (hu z).le) y hy
    · simp [hc0 y hy]
  have hr : (fun y => (c y : ℕ∞) + (walkVisits V s e y - c y)) = walkVisits V s e :=
    funext fun y => add_tsub_cancel_of_le (hcu y)
  have hge : walkVisits V (fun y => s y + deliver V e c y - c y) (after e c)
      ≤ fun y => walkVisits V s e y - c y := by
    refine walk_le V _ _ _ fun z => ?_
    by_cases hz : z ∈ V
    · have h := hreq (fun y => walkVisits V s e y - c y) z hz
      rw [hr, hu z, ← congrFun hr z] at h
      exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top (c z))).1 h.ge
    · rw [required_zb, ite_eq_right hz]
      exact bot_le
  exact le_antisymm (hle z) ((add_le_add le_rfl (hge z)).trans (congrFun hr z).le)

/-! ### One jump -/

lemma nbr_ne (x : Site d) (a : Fin d × Bool) : nbr x a ≠ x := by
  intro h
  have h' := congrFun h a.1
  simp only [nbr, Function.update_self] at h'
  split_ifs at h' <;> omega

lemma sentTo_self (e : DirSt d) (x : Site d) (n : ℕ) : sentTo e x x n = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ => nbr_ne x _)

/-- On the set `{x}` one walk from `x` jumps exactly once. -/
lemma one_site (h1 : JumpCountEquation) [NeZero d] (x : Site d) (e : DirSt d) :
    madeJumps {x} (Pi.single x 1) (e, fun _ => store 0) = Pi.single x 1 := by
  funext z
  change (walkVisits {x} (Pi.single x 1) e z).toNat = (Pi.single x 1 : Site d → ℕ) z
  rw [walk_fix h1]
  by_cases hz : z = x
  · subst hz
    rw [ite_eq_left (Finset.mem_singleton_self z), Finset.sum_singleton]
    have h : upto (sentTo e z z) (walkVisits {z} (Pi.single z 1) e z) = 0 :=
      le_antisymm (upto_le fun n _ => by simp [sentTo_self]) bot_le
    rw [h]
    simp
  · rw [ite_eq_right (by simpa using hz), Pi.single_eq_of_ne hz]
    rfl

lemma measurable_after (u : Site d → ℕ) : Measurable fun e : DirSt d => after e u :=
  Measurable.of_eval fun z => Measurable.of_eval fun k =>
    (measurable_pi_apply (u z + k)).comp (measurable_pi_apply z)

/-- After the first jump from `x` the directions that are left have the law of the directions. -/
lemma after_law (h1 : JumpCountEquation) (h7 : StoredStabilizationFinite) [NeZero d] (x : Site d) :
    (dirLaw d).map (fun e => after e (Pi.single x 1)) = dirLaw d := by
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  refine Measure.ext fun D hD => ?_
  rw [Measure.map_apply (measurable_after _) hD]
  have h := (h7 d {x} 0 (Pi.single x 1)).2.2 Set.univ D MeasurableSet.univ hD
  simp only [one_site h1, Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] at h
  exact h

/-- The first direction at `x` is uniform and independent of what is left. -/
lemma first_jump (h1 : JumpCountEquation) (h7 : StoredStabilizationFinite) [NeZero d] (x : Site d)
    (a : Fin d × Bool) :
    ((dirLaw d).restrict {e | e x 0 = a}).map (fun e => after e (Pi.single x 1))
      = (Fintype.card (Fin d × Bool) : ℝ≥0∞)⁻¹ • dirLaw d := by
  have hm : Measurable fun e : DirSt d => e x 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply x)
  have hp : dirLaw d {e | e x 0 = a} = (Fintype.card (Fin d × Bool) : ℝ≥0∞)⁻¹ := by
    set μ := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hμ
    have h : (dirLaw d).map (fun e => e x 0) = μ := by
      have h₁ := Measure.infinitePi_map_eval
        (fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ) x
      have h₂ := Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
      unfold dirLaw
      rw [← hμ]
      refine Eq.trans ?_ h₂
      conv_rhs => rw [← h₁]
      rw [Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply x)]
      rfl
    have h' := congrArg (fun m : Measure (Fin d × Bool) => m {a}) h
    simp only [Measure.map_apply hm (measurableSet_singleton a), hμ,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.uniformOfFintype_apply] at h'
    exact h'
  have hS : MeasurableSet {p : (Site d → ℕ) × DirSt d | p.2 x 0 = a} :=
    (measurableSet_singleton a).preimage (hm.comp measurable_snd)
  refine Measure.ext fun D hD => ?_
  rw [Measure.map_apply (measurable_after _) hD,
    Measure.restrict_apply (measurable_after _ hD), Measure.smul_apply, smul_eq_mul, ← hp,
    Set.inter_comm]
  have h := (h7 d {x} 0 (Pi.single x 1)).2.2 _ D hS hD
  have hused : ∀ e : DirSt d, usedDirs e (Pi.single x 1) x 0 = e x 0 := fun e => by
    simp [usedDirs]
  simp only [one_site h1, Set.mem_ofPred_eq, hused] at h
  exact h

/-- One walk from `x`: the jump from `x`, then one walk from where it leads. -/
lemma walk_one (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (x : Site d) (hx : x ∈ V)
    (e : DirSt d) (z : Site d) :
    walkVisits V (Pi.single x 1) e z = ((Pi.single x 1 : Site d → ℕ) z : ℕ∞)
      + walkVisits V (Pi.single (nbr x (e x 0)) 1) (after e (Pi.single x 1)) z := by
  have hc0 : ∀ z ∉ V, (Pi.single x 1 : Site d → ℕ) z = 0 := fun z hz =>
    Pi.single_eq_of_ne (fun h => hz (by rw [h]; exact hx)) _
  have hdel : ∀ y, deliver V e (Pi.single x 1) y = (Pi.single (nbr x (e x 0)) 1 : Site d → ℕ) y :=
    by
    intro y
    rw [deliver, Finset.sum_eq_single x]
    · rw [Pi.single_eq_same, Pi.single_apply]
      simp only [sentTo, Finset.range_one, Finset.filter_singleton, eq_comm (a := y)]
      split_ifs <;> simp
    · intro w _ hw
      rw [Pi.single_eq_of_ne hw]
      simp [sentTo]
    · exact fun h => absurd hx h
  have hs : (fun y => (Pi.single x 1 : Site d → ℕ) y + deliver V e (Pi.single x 1) y
      - (Pi.single x 1 : Site d → ℕ) y) = Pi.single (nbr x (e x 0)) 1 :=
    funext fun y => by rw [Nat.add_sub_cancel_left, hdel]
  have h := walk_cut h1 V (Pi.single x 1) e (Pi.single x 1) hc0 (fun _ _ => Nat.le_add_right _ _)
    (fun u hu z hz => by
      by_cases h : z = x
      · subst h
        have h' := hu z
        rw [required_zb, ite_eq_left hz] at h'
        exact le_trans le_self_add h'
      · simp [Pi.single_eq_of_ne h]) z
  rwa [hs] at h

end Characters

end HeightStacks.Threshold
