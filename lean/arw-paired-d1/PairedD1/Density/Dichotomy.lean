/-
l.268 and l.311: almost surely an interval has a finite odometer everywhere or nowhere. A site
which jumps infinitely often sends infinitely many particles to each neighbour; a neighbour in the
interval keeps at most one of them and so jumps infinitely often.
-/
import PairedD1.Density.LimitStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-- One toppling keeps the agreement of two configurations on `W`. -/
lemma Dichotomy_topple (a : Site 1 → ℕ → Fin 1 × Bool) (W : Finset (Site 1))
    (s t : (Site 1 → ℕ) × (Site 1 → ℕ)) (x : Site 1) (hx : x ∈ W)
    (h1 : ∀ z ∈ W, s.1 z = t.1 z) (h2 : s.2 = t.2) :
    (∀ z ∈ W, (sTopple 1 a s x).1 z = (sTopple 1 a t x).1 z)
      ∧ (sTopple 1 a s x).2 = (sTopple 1 a t x).2 := by
  unfold sTopple
  simp only [h2]
  refine ⟨fun z hz => ?_, trivial⟩
  have e1 : ∀ w ∈ W, Function.update s.1 x (s.1 x - 2) w = Function.update t.1 x (t.1 x - 2) w := by
    intro w hw
    simp only [Function.update_apply, h1 x hx, h1 w hw]
  have e2 : ∀ (b : Site 1) (f g : Site 1 → ℕ), (∀ w ∈ W, f w = g w) →
      ∀ w ∈ W, Function.update f b (f b + 1) w = Function.update g b (g b + 1) w := by
    intro b f g h w hw
    by_cases hwb : w = b
    · subst hwb
      simp only [Function.update_self, h w hw]
    · rw [Function.update_of_ne hwb, Function.update_of_ne hwb, h w hw]
  exact e2 _ _ _ (e2 _ _ _ e1) z hz

/-- The odometer of a finite set reads the particles on that set only. -/
lemma Dichotomy_congr (a : Site 1 → ℕ → Fin 1 × Bool) (W : Finset (Site 1))
    (ν ν' : Site 1 → ℕ) (h : ∀ z ∈ W, ν z = ν' z) (x : Site 1) :
    sOdoV 1 W (ν, a) x = sOdoV 1 W (ν', a) x := by
  have run : ∀ (l : List (Site 1)), (∀ w ∈ l, w ∈ W) →
      ∀ s t : (Site 1 → ℕ) × (Site 1 → ℕ), (∀ z ∈ W, s.1 z = t.1 z) → s.2 = t.2 →
      ∀ z ∈ W, (l.foldl (sTopple 1 a) s).1 z = (l.foldl (sTopple 1 a) t).1 z := by
    intro l
    induction l with
    | nil => intro _ s t h1 _ z hz; exact h1 z hz
    | cons w l ih =>
      intro hl s t h1 h2 z hz
      have hw := Dichotomy_topple a W s t w (hl w List.mem_cons_self) h1 h2
      exact ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) _ _ hw.1 hw.2 z hz
  have legal : ∀ (ν ν' : Site 1 → ℕ), (∀ z ∈ W, ν z = ν' z) → ∀ l : List (Site 1),
      SLegal 1 W (ν, a) l → SLegal 1 W (ν', a) l := by
    intro ν ν' h l hl k hk
    refine ⟨(hl k hk).1, ?_⟩
    have hpre : ∀ w ∈ l.take k, w ∈ W := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_mem_take hw)
      exact (hl i hi).1
    have e := run (l.take k) hpre (ν, fun _ => 0) (ν', fun _ => 0) h rfl l[k] (hl k hk).1
    have h2 := (hl k hk).2
    unfold sRun at h2 ⊢
    exact e ▸ h2
  unfold sOdoV
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · exact le_iSup₂ (f := fun l (_ : SLegal 1 W (ν', a) l) => 2 * (l.count x : ℕ∞)) l
      (legal ν ν' h l hl)
  · exact le_iSup₂ (f := fun l (_ : SLegal 1 W (ν, a) l) => 2 * (l.count x : ℕ∞)) l
      (legal ν' ν (fun z hz => (h z hz).symm) l hl)

/-- Almost surely the odometers of all finite sets, for all particles, are finite. -/
lemma Dichotomy_finite (F : ArwSOdo.SOdoFacts 1) :
    ∀ᵐ a ∂arrowMeasure 1, ∀ (W : Finset (Site 1)) (ν : Site 1 → ℕ) (x : Site 1),
      sOdoV 1 W (ν, a) x ≠ ⊤ := by
  have h : ∀ᵐ a ∂arrowMeasure 1, ∀ (W : Finset (Site 1)) (g : W → ℕ) (x : Site 1),
      sOdoV 1 W (fun z => if hz : z ∈ W then g ⟨z, hz⟩ else 0, a) x ≠ ⊤ :=
    ae_all_iff.2 fun W => ae_all_iff.2 fun g => F.finite W _
  filter_upwards [h] with a ha W ν x
  rw [Dichotomy_congr a W ν (fun z => if hz : z ∈ W then ν z else 0)
    (fun z hz => by simp [hz]) x]
  exact ha W (fun z => ν z) x

/-- Almost surely every site has infinitely many arrows of each direction. -/
lemma Dichotomy_arrows :
    ∀ᵐ a ∂arrowMeasure 1, ∀ (x : Site 1) (p : Fin 1 × Bool) (N : ℕ), ∃ k, N ≤ k ∧ a x k = p := by
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun p => ae_all_iff.2 fun N => ?_
  rw [ae_iff]
  have h1 : arrowLaw 1 {p}ᶜ = 2⁻¹ := by
    have h2 : arrowLaw 1 {p} = 2⁻¹ := by
      unfold arrowLaw
      rw [Measure.finsetSum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq]
      · simp
    rw [prob_compl_eq_one_sub (MeasurableSet.singleton p), h2, ENNReal.one_sub_inv_two]
  have hM : ∀ M : ℕ, arrowMeasure 1 {a | ¬∃ k, N ≤ k ∧ a x k = p} ≤ 2⁻¹ ^ M := by
    intro M
    have hsub : {a : Site 1 → ℕ → Fin 1 × Bool | ¬∃ k, N ≤ k ∧ a x k = p}
        ⊆ Function.eval x ⁻¹' Set.pi (↑(Finset.Ico N (N + M))) (fun _ => {p}ᶜ) := by
      intro a ha k hk hkp
      rw [Finset.coe_Ico, Set.mem_Ico] at hk
      exact ha ⟨k, hk.1, hkp⟩
    refine (measure_mono hsub).trans (le_of_eq ?_)
    have hm : MeasurableSet (Set.pi (↑(Finset.Ico N (N + M)))
        (fun _ : ℕ => ({p}ᶜ : Set (Fin 1 × Bool)))) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => (MeasurableSet.singleton p).compl
    unfold arrowMeasure
    rw [(measurePreserving_eval_infinitePi
        (fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => arrowLaw 1) x).measure_preimage
        hm.nullMeasurableSet,
      Measure.infinitePi_pi _ (fun _ _ => (MeasurableSet.singleton p).compl),
      Finset.prod_const, h1, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hlim : Tendsto (fun M : ℕ => (2⁻¹ : ℝ≥0∞) ^ M) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_iff_inv_lt.2 (by simp))
  exact le_antisymm (ge_of_tendsto' hlim hM) bot_le

theorem Dichotomy_holds : Dichotomy := by
  intro F _
  filter_upwards [Dichotomy_finite F, Dichotomy_arrows] with a hfin harr V hV ν
  -- one step, to a neighbour
  have step : ∀ (x : Site 1) (p : Fin 1 × Bool), x ∈ V → nbr x p ∈ V →
      odoOn V (ν, a) x = ⊤ → odoOn V (ν, a) (nbr x p) = ⊤ := by
    intro x p hx hy htop
    by_contra hne
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
    -- enough arrows from `x` towards the neighbour
    have many : ∀ n : ℕ, ∃ K : ℕ, n ≤ ((Finset.range K).filter fun k => a x k = p).card := by
      intro n
      induction n with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨K, hK⟩ := ih
        obtain ⟨k, hk, hkp⟩ := harr x p K
        refine ⟨k + 1, ?_⟩
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hkp,
          Finset.card_insert_of_notMem (by simp)]
        exact Nat.succ_le_succ (le_trans hK (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.range_mono hk))))
    obtain ⟨K, hK⟩ := many (N + 2)
    have hlt : (K : ℕ∞) < odoOn V (ν, a) x := htop ▸ ENat.natCast_lt_top K
    unfold odoOn at hlt
    obtain ⟨W₀, hlt⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hW₀, hlt⟩ := lt_iSup_iff.1 hlt
    set W : Finset (Site 1) := insert x (insert (nbr x p) W₀) with hW
    have hxW : x ∈ W := Finset.mem_insert_self _ _
    have hyW : nbr x p ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hWV : (↑W : Set (Site 1)) ⊆ V := by
      intro z hz
      rw [hW, Finset.coe_insert, Finset.coe_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hx
      · exact hy
      · exact hW₀ hz
    have hbal : ν (nbr x p)
        + arrivals a (fun z => (sOdoV 1 W (ν, a) z).toNat) W (nbr x p)
        - (sOdoV 1 W (ν, a) (nbr x p)).toNat ≤ 1 :=
      (F.balance W ν a (fun z => hfin W ν z) (nbr x p)).2 hyW
    have hux : K ≤ (sOdoV 1 W (ν, a) x).toNat := by
      have h1 : (K : ℕ∞) ≤ sOdoV 1 W (ν, a) x :=
        le_trans hlt.le (F.mono_set W₀ W (ν, a) (fun z hz =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) x)
      rw [← ENat.natCast_toNat (hfin W ν x)] at h1
      exact_mod_cast h1
    have huy : (sOdoV 1 W (ν, a) (nbr x p)).toNat ≤ N := by
      have h1 : sOdoV 1 W (ν, a) (nbr x p) ≤ (N : ℕ∞) := by
        rw [hN]
        exact le_iSup₂ (f := fun (W : Finset (Site 1)) (_ : (↑W : Set (Site 1)) ⊆ V) =>
          sOdoV 1 W (ν, a) (nbr x p))
          W hWV
      rw [← ENat.natCast_toNat (hfin W ν (nbr x p))] at h1
      exact_mod_cast h1
    have harrive : N + 2 ≤ arrivals a (fun z => (sOdoV 1 W (ν, a) z).toNat) W (nbr x p) := by
      unfold arrivals
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxW)
      refine le_trans hK (Finset.card_le_card fun k hk => ?_)
      rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨lt_of_lt_of_le hk.1 hux, by rw [hk.2]⟩
    omega
  -- walk along the interval
  have right : ∀ x : Site 1, nbr x (0, true) = pt (x 0 + 1) := by
    intro x
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [nbr, pt]
  have left : ∀ x : Site 1, nbr x (0, false) = pt (x 0 - 1) := by
    intro x
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [nbr, pt, sub_eq_add_neg]
  have ept : ∀ x : Site 1, pt (x 0) = x := by
    intro x
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  intro x y hx hy htop
  have mem : ∀ k : ℤ, min (x 0) (y 0) ≤ k → k ≤ max (x 0) (y 0) → pt k ∈ V := by
    intro k h1 h2
    rcases le_total (x 0) (y 0) with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      exact hV x hx y hy (pt k) h1 h2
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      exact hV y hy x hx (pt k) h1 h2
  have up : ∀ n : ℕ, x 0 + n ≤ max (x 0) (y 0) → odoOn V (ν, a) (pt (x 0 + n)) = ⊤ := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero, ept]
      exact htop
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have e : nbr (pt (x 0 + n)) (0, true) = pt (x 0 + (n + 1)) := by
        rw [right]
        exact congrArg pt (add_assoc _ _ _)
      have hm : min (x 0) (y 0) ≤ x 0 + (n + 1) := le_trans (min_le_left _ _) (by omega)
      rw [← e]
      exact step _ _ (mem _ (le_trans (min_le_left _ _) (by omega)) (by omega))
        (e ▸ mem _ hm hn) (ih (by omega))
  have down : ∀ n : ℕ, min (x 0) (y 0) ≤ x 0 - n → odoOn V (ν, a) (pt (x 0 - n)) = ⊤ := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, sub_zero, ept]
      exact htop
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have e : nbr (pt (x 0 - n)) (0, false) = pt (x 0 - (n + 1)) := by
        rw [left]
        exact congrArg pt (sub_sub _ _ _)
      have hm : x 0 - (n + 1) ≤ max (x 0) (y 0) := le_trans (by omega) (le_max_left _ _)
      rw [← e]
      exact step _ _ (mem _ (by omega) (le_trans (by omega) (le_max_left _ _)))
        (e ▸ mem _ hn hm) (ih (by omega))
  rcases le_total (x 0) (y 0) with h | h
  · have e : x 0 + ((y 0 - x 0).toNat : ℤ) = y 0 := by omega
    have := up (y 0 - x 0).toNat (e.le.trans (le_max_right _ _))
    rwa [e, ept] at this
  · have e : x 0 - ((x 0 - y 0).toNat : ℤ) = y 0 := by omega
    have := down (x 0 - y 0).toNat ((min_le_right _ _).trans e.ge)
    rwa [e, ept] at this

end ArwPaired
