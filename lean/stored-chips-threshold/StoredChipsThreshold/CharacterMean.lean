import StoredChipsThreshold.CharacterEquation

/-!
The characteristic function of the visits of walks from deterministic starts: the mean of
`∏ σ_x ^ Z_x` is `∏ v_x ^ h_x`, by induction on the number of walks. One walk is run first, and the
others are run on the directions that it has not used.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

namespace Characters

variable {d : ℕ}

/-- The visits read the starts on `V` only. -/
lemma walk_congr (V : Finset (Site d)) (s s' : Site d → ℕ) (e : DirSt d)
    (h : ∀ x ∈ V, s x = s' x) : walkVisits V s e = walkVisits V s' e := by
  have hreq : required V s e (zb (d := d)) = required V s' e zb := by
    funext u x
    rw [required_zb, required_zb]
    split_ifs with hx
    · rw [h x hx]
    · rfl
  rw [walk_eq, walk_eq]
  unfold jumps
  rw [hreq]

lemma measurable_walk (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (s : Site d → ℕ)
    (x : Site d) :
    Measurable fun e : DirSt d => walkVisits V s e x := by
  simp only [walk_eq]
  exact Measurable.comp (g := fun ω : DirSt d × HtSt rule d => jumps V s ω.1 ω.2 x)
    (f := fun e : DirSt d => (e, (zb : HtSt rule d)))
    (((h1 rule d).2.2.2.1 V s (fun _ => 0)).1 x) measurable_prodMk_right

/-- The finite numbers of visits. -/
noncomputable def visits (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d) : Site d → ℕ :=
  fun z => (walkVisits V s e z).toNat

lemma measurable_visits (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (s : Site d → ℕ) :
    Measurable (visits V s : DirSt d → Site d → ℕ) :=
  Measurable.of_eval fun z =>
    (measurable_of_countable ENat.toNat).comp (measurable_walk h1 V s z)

lemma measurable_after_visits (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d))
    (s : Site d → ℕ) :
    Measurable fun e : DirSt d => after e (visits V s e) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun k =>
    measurable_to_countable' fun a => ?_
  have h : (fun e : DirSt d => after e (visits V s e) z k) ⁻¹' {a}
      = ⋃ n : ℕ, (fun e => visits V s e z) ⁻¹' {n} ∩ (fun e : DirSt d => e z (n + k)) ⁻¹' {a} := by
    ext e
    simp [after]
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    (((measurable_pi_apply z).comp (measurable_visits h1 V s)) (measurableSet_singleton n)).inter
      (((measurable_pi_apply (n + k)).comp (measurable_pi_apply z)) (measurableSet_singleton a))

/-- What is left after the walks from `s` has the law of the directions and is independent of the
numbers of visits. -/
lemma visits_prod (h1 : JumpCountEquation) (h7 : StoredStabilizationFinite) [NeZero d]
    (V : Finset (Site d)) (s : Site d → ℕ) :
    (dirLaw d).map (fun e => (visits V s e, after e (visits V s e)))
      = ((dirLaw d).map (visits V s)).prod (dirLaw d) := by
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  refine (Measure.prod_eq fun A D hA hD => ?_).symm
  rw [Measure.map_apply ((measurable_visits h1 V s).prodMk (measurable_after_visits h1 V s))
    (hA.prod hD), Measure.map_apply (measurable_visits h1 V s) hA]
  have h := (h7 d V 0 s).2.2 (A ×ˢ Set.univ) D (hA.prod MeasurableSet.univ) hD
  simp only [Set.mem_prod, Set.mem_univ, and_true] at h
  exact h

lemma after_visits_law (h1 : JumpCountEquation) (h7 : StoredStabilizationFinite) [NeZero d]
    (V : Finset (Site d)) (s : Site d → ℕ) :
    (dirLaw d).map (fun e => after e (visits V s e)) = dirLaw d := by
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  refine Measure.ext fun D hD => ?_
  rw [Measure.map_apply (measurable_after_visits h1 V s) hD]
  have h := (h7 d V 0 s).2.2 Set.univ D MeasurableSet.univ hD
  simp only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] at h
  exact h

/-- The visits of the walk from `x` and then those of the other walks. -/
lemma walk_split (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (x : Site d)
    (hx : 1 ≤ h x) (e : DirSt d) (hfin : ∀ z, walkVisits V (Pi.single x 1) e z ≠ ⊤) (z : Site d) :
    walkVisits V h e z = (visits V (Pi.single x 1) e z : ℕ∞)
      + walkVisits V (fun y => h y - (Pi.single x 1 : Site d → ℕ) y)
          (after e (visits V (Pi.single x 1) e)) z := by
  set s : Site d → ℕ := Pi.single x 1 with hsdef
  set c := visits V s e with hcdef
  have hc : ∀ y, (c y : ℕ∞) = walkVisits V s e y := fun y => ENat.natCast_toNat (hfin y)
  have hsh : ∀ y, s y ≤ h y := fun y => by
    by_cases hy : y = x
    · rw [hy, hsdef, Pi.single_eq_same]
      exact hx
    · rw [hsdef, Pi.single_eq_of_ne hy]
      exact Nat.zero_le _
  have hfix : ∀ y ∈ V, c y = s y + deliver V e c y := fun y hy => by
    have h' := walk_fix h1 V s e y
    rw [ite_eq_left hy] at h'
    have hsum : ∑ w ∈ V, upto (sentTo e w y) (walkVisits V s e w) = (deliver V e c y : ℕ∞) := by
      rw [deliver, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hc w, upto_nat (sentTo_mono e w y)]
    rw [← hc y, hsum] at h'
    exact_mod_cast h'
  have hc0 : ∀ y ∉ V, c y = 0 := fun y hy => by
    have h' := walk_fix h1 V s e y
    rw [ite_eq_right hy, ← hc y] at h'
    exact_mod_cast h'
  have hmin : ∀ u, required V h e (zb (d := d)) u ≤ u → ∀ y ∈ V, (c y : ℕ∞) ≤ u y := by
    intro u hu y _
    rw [hc y]
    refine walk_le V s e u (fun w => le_trans ?_ (hu w)) y
    rw [required_zb, required_zb]
    split_ifs
    · exact add_le_add (Nat.cast_le.2 (hsh w)) le_rfl
    · exact le_rfl
  rw [walk_cut h1 V h e c hc0
    (fun y hy => (hfix y hy).le.trans (Nat.add_le_add_right (hsh y) _)) hmin z]
  refine congrArg _ (congrFun (walk_congr V _ _ _ fun y hy => ?_) z)
  have h' := hfix y hy
  have h'' := hsh y
  omega

/-- The product of `σ` over the visits of the walks from `h`. -/
noncomputable def chiAll [NeZero d] (V : Finset (Site d)) (σ : Site d → ℂ) (h : Site d → ℕ)
    (e : DirSt d) : ℂ :=
  ∏ z ∈ V, σ z ^ (walkVisits V h e z).toNat

lemma measurable_chiAll (h1 : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (σ : Site d → ℂ)
    (h : Site d → ℕ) : Measurable (chiAll V σ h) :=
  Finset.measurable_prod _ fun z _ =>
    (measurable_of_countable fun n : ℕ∞ => σ z ^ n.toNat).comp (measurable_walk h1 V h z)

/-- One more walk: the mean of the product factorizes. -/
lemma mean_split (h1 : JumpCountEquation) (h7 : StoredStabilizationFinite) [NeZero d]
    (V : Finset (Site d)) (σ : Site d → ℂ)
    (h : Site d → ℕ) (x : Site d) (hx : 1 ≤ h x) :
    ∫ e, chiAll V σ h e ∂dirLaw d
      = charMean V σ x
        * ∫ e, chiAll V σ (fun y => h y - (Pi.single x 1 : Site d → ℕ) y) e ∂dirLaw d := by
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  set s : Site d → ℕ := Pi.single x 1 with hsdef
  set h' : Site d → ℕ := fun y => h y - s y with hh'
  set g : (Site d → ℕ) → ℂ := fun p => ∏ z ∈ V, σ z ^ p z with hg
  have hgm : Measurable g := Finset.measurable_prod _ fun z _ =>
    (measurable_of_countable fun n : ℕ => σ z ^ n).comp (measurable_pi_apply z)
  have hFm : Measurable (chiAll V σ h') := measurable_chiAll h1 V σ h'
  have hfin : ∀ᵐ e ∂dirLaw d, ∀ z, walkVisits V s e z ≠ ⊤ := (h7 d V 0 s).1
  have hfin' : ∀ᵐ e ∂dirLaw d, ∀ z, walkVisits V h' (after e (visits V s e)) z ≠ ⊤ := by
    refine ae_of_ae_map (measurable_after_visits h1 V s).aemeasurable
      (p := fun e => ∀ z, walkVisits V h' e z ≠ ⊤) ?_
    rw [after_visits_law h1 h7]
    exact (h7 d V 0 h').1
  have hstep : ∀ᵐ e ∂dirLaw d,
      chiAll V σ h e = g (visits V s e) * chiAll V σ h' (after e (visits V s e)) := by
    filter_upwards [hfin, hfin'] with e he he'
    unfold chiAll
    rw [hg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [walk_split h1 V h x hx e he z, ENat.toNat_add (ENat.natCast_ne_top _) (he' z),
      ENat.toNat_natCast, pow_add]
  have hpair : Measurable fun e : DirSt d => (visits V s e, after e (visits V s e)) :=
    (measurable_visits h1 V s).prodMk (measurable_after_visits h1 V s)
  have hchar : charMean V σ x = ∫ e, g (visits V s e) ∂dirLaw d := rfl
  calc ∫ e, chiAll V σ h e ∂dirLaw d
      = ∫ e, g (visits V s e) * chiAll V σ h' (after e (visits V s e)) ∂dirLaw d :=
        integral_congr_ae hstep
    _ = ∫ p, g p.1 * chiAll V σ h' p.2
          ∂(dirLaw d).map (fun e => (visits V s e, after e (visits V s e))) :=
        (integral_map hpair.aemeasurable
          ((hgm.comp measurable_fst).mul (hFm.comp measurable_snd)).aestronglyMeasurable).symm
    _ = (∫ p, g p ∂(dirLaw d).map (visits V s)) * ∫ e, chiAll V σ h' e ∂dirLaw d := by
        rw [visits_prod h1 h7]
        exact integral_prod_mul g (chiAll V σ h')
    _ = charMean V σ x * ∫ e, chiAll V σ h' e ∂dirLaw d := by
        rw [integral_map (measurable_visits h1 V s).aemeasurable hgm.aestronglyMeasurable, hchar]

end Characters

open Characters in
/-- **`CharacterMean`**. -/
theorem characterMean_holds : StoredStabilizationFinite → JumpCountEquation → CharacterMean := by
  intro h7 h1 d _ V a _ σ _ h
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  change ∫ e, chiAll V σ h e ∂dirLaw d = ∏ x ∈ V, charMean V σ x ^ h x
  have key : ∀ (N : ℕ) (h : Site d → ℕ), ∑ x ∈ V, h x = N →
      ∫ e, chiAll V σ h e ∂dirLaw d = ∏ x ∈ V, charMean V σ x ^ h x := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro h hN
      by_cases hz : ∀ x ∈ V, h x = 0
      · have h1' : ∀ e, chiAll V σ h e = 1 := fun e => Finset.prod_eq_one fun z _ => by
          rw [walk_zero V h e hz z]
          simp
        have h2 : ∏ x ∈ V, charMean V σ x ^ h x = 1 :=
          Finset.prod_eq_one fun x hx => by rw [hz x hx, pow_zero]
        rw [h2]
        simp [h1']
      · push Not at hz
        obtain ⟨x, hxV, hx0⟩ := hz
        have hx : 1 ≤ h x := Nat.one_le_iff_ne_zero.2 hx0
        set h' : Site d → ℕ := fun y => h y - (Pi.single x 1 : Site d → ℕ) y with hh'
        have hsplit : ∀ y, h y = (Pi.single x 1 : Site d → ℕ) y + h' y := fun y => by
          have : (Pi.single x 1 : Site d → ℕ) y ≤ h y := by
            by_cases hy : y = x
            · rw [hy, Pi.single_eq_same]
              exact hx
            · rw [Pi.single_eq_of_ne hy]
              exact Nat.zero_le _
          simp only [hh']
          omega
        have hlt : ∑ y ∈ V, h' y < N := by
          rw [← hN]
          refine Finset.sum_lt_sum (fun y _ => Nat.sub_le _ _) ⟨x, hxV, ?_⟩
          have h2 := hsplit x
          rw [Pi.single_eq_same] at h2
          omega
        have hprod : ∏ y ∈ V, charMean V σ y ^ h y
            = charMean V σ x * ∏ y ∈ V, charMean V σ y ^ h' y := by
          have h1x : ∏ y ∈ V, charMean V σ y ^ (Pi.single x 1 : Site d → ℕ) y
              = charMean V σ x := by
            rw [Finset.prod_eq_single x]
            · rw [Pi.single_eq_same, pow_one]
            · exact fun y _ hy => by rw [Pi.single_eq_of_ne hy, pow_zero]
            · exact fun hx' => absurd hxV hx'
          rw [← h1x, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun y _ => by rw [← pow_add, ← hsplit y]
        rw [mean_split h1 h7 V σ h x hx, ← hh', ih _ hlt h' rfl, hprod]
  exact key _ h rfl

end HeightStacks.Threshold
