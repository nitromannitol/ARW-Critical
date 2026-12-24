/-
The second release with `w` away from the chosen sites (o.396-398): the terminal coefficient is
of order `tau`.
-/
import HighDimSeeded.Lower.Proofs.Shared.AdjRun
import HighDimSeeded.Lower.Proofs.Shared.Centred

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

open TreeLaw

/-- The terminal coefficient of the second release, `w` not next to the chosen site. -/
theorem SecondBoundPiece_holds : SecondBoundPiece := by
  intro held lam hlam b₀ hb p₀ hp₀
  classical
  have hs := sOf_mem hlam
  set N : ℝ := (Fintype.card (Node b₀) : ℝ) with hN
  set m := min (sOf lam) (1 - sOf lam) with hm
  have hm0 : 0 < m := lt_min hs.1 (by linarith [hs.2])
  refine ⟨2 + 4 * N, ⌈1 / m⌉₊ + 1,
    fun d hd => ⟨1, fun n hn z p hz hp v w Cs hwv hwC hvC => ?_⟩⟩
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set τ := tauOf d with hτ
  have hτ' : τ = 1 / (2 * (d : ℝ)) := rfl
  have hτ0 : 0 < τ := by rw [hτ']; positivity
  have h2τ : 2 * τ ≤ m := by
    have h1 : 1 / m ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / m⌉₊ ≤ d by omega))
    rw [div_le_iff₀ hm0] at h1
    have h2 : 2 * τ = 1 / (d : ℝ) := by rw [hτ']; field_simp
    rw [h2, div_le_iff₀ hdR, mul_comm]
    exact h1
  set s := sOf lam with hsd
  set r := s + z * τ with hrd
  have hzτ : |z * τ| ≤ 2 * τ := by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_mul_of_nonneg_right hz hτ0.le
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h2 := abs_le.1 (hzτ.trans h2τ)
    have h3 : m ≤ s := min_le_left _ _
    have h4 : m ≤ 1 - s := min_le_right _ _
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hp0 : 0 ≤ p := hp₀.le.trans hp.1
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0, hp.2⟩
  have := isProbabilityMeasure_coin (Set.Ioo_subset_Icc_self hs)
  have : IsProbabilityMeasure (bitLaw d n r) := by
    have := isProbabilityMeasure_coin hr
    have h : coin01 r = coin r := by rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
    unfold bitLaw
    rw [h]
    infer_instance
  set nl := Measure.pi fun _ : Node (b₀ + 1) =>
    (coin s).prod (Measure.pi fun _ : Fin 2 => coin01 p) with hnl
  have : IsProbabilityMeasure nl := by rw [hnl]; infer_instance
  have hT : treeBits d n (b₀ + 1) lam r p = (bitLaw d n r).prod nl := rfl
  -- the two integrands as functions of the last states and of the deliveries to `v`
  set q : (Torus d n → Bool) → (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n))
      → (Torus d n → Bool) × Bool := fun _ t =>
    (fun y => occW (t (Fin.last b₀)).1 y,
      decide (∃ k : Fin (b₀ + 1), k.val < b₀ ∧ v ∈ (t k).2)) with hq
  set P : (Torus d n → Bool) → ℝ := fun o => ∏ y ∈ Cs, ((if o y then 1 else 0) - r) with hP
  have hfac (b : Bool) : |(if b then (1 : ℝ) else 0) - r| ≤ 1 := by
    rw [abs_le]
    cases b <;> constructor <;> simp <;> linarith [hr.1, hr.2]
  have hprod (C : Finset (Torus d n)) (o : Torus d n → Bool) :
      |∏ y ∈ C, ((if o y then (1 : ℝ) else 0) - r)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun y _ => hfac _
  have hdlv (κ : KEnvV (Torus d n) d) (E : Finset (Torus d n)) :
      dlv κ {v} w E b₀ v ↔ (q κ.1.1 (relSeen b₀ κ {v} E w)).2 = true := by
    have e : (q κ.1.1 (relSeen b₀ κ {v} E w)).2 = true
        ↔ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ v ∈ (relSeen b₀ κ {v} E w k).2 := by
      change decide _ = true ↔ _
      exact decide_eq_true_iff
    rw [e]
    simp only [dlv, relSeen]
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨⟨k, by omega⟩, hk, h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨k.val, hk, h⟩
  have I1 : ∫ κ, G1 r b₀ {v} {v} Cs w {v, w} κ ∂lawT d n lam r p
      = ∫ κ, P (q κ.1.1 (relSeen b₀ κ {v} {v, w} w)).1 ∂lawT d n lam r p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    dsimp only
    unfold G1
    rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)),
      Finset.prod_singleton, ite_eq_left (Or.inl (Finset.mem_insert_self _ _)), one_mul]
    rfl
  have I2 : ∫ κ, G1 r b₀ {v} {v} Cs w {w} κ ∂lawT d n lam r p
      = ∫ κ, (if (q κ.1.1 (relSeen b₀ κ {v} {w} w)).2 then
          P (q κ.1.1 (relSeen b₀ κ {v} {w} w)).1 else 0) ∂lawT d n lam r p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    have hv : v ∉ ({w} : Finset (Torus d n)) := by simpa using hwv.symm
    dsimp only
    unfold G1
    rw [ite_eq_left (Finset.mem_singleton_self w), Finset.prod_singleton]
    simp only [hv, false_or, hdlv, ite_mul, one_mul, zero_mul]
    rfl
  have R1 := integral_relSeen_avg held b₀ hd0 hlam hr hp' (H := {v}) (E := {v, w}) (j := w)
    (by simpa using hwv) (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    (by rw [Finset.pair_comm]) (fun a t => P (q a t).1) fun _ _ => hprod _ _
  have R2 := integral_relSeen_avg held b₀ hd0 hlam hr hp' (H := {v}) (E := {w}) (j := w)
    (by simpa using hwv) (Finset.mem_singleton_self w) (by simp)
    (fun a t => if (q a t).2 then P (q a t).1 else 0) fun _ _ => by
      split_ifs
      · exact hprod _ _
      · simp
  -- the sites visited by the nonempty addresses
  set vis : Torus d n → Steps d (b₀ + 1) → ℝ := fun x σ =>
    ∑ u : Node b₀, if u.1 ≠ [] then (if addrSite tstep σ w u.1 = x then (1 : ℝ) else 0) else 0
    with hvis
  have hterm (x : Torus d n) (σ : Steps d (b₀ + 1)) (u : Node b₀) :
      (0 : ℝ) ≤ if u.1 ≠ [] then (if addrSite tstep σ w u.1 = x then (1 : ℝ) else 0) else 0 := by
    split_ifs <;> norm_num
  have vis0 (x σ) : 0 ≤ vis x σ := Finset.sum_nonneg fun u _ => hterm x σ u
  have vis1 (x σ) (h : vis x σ < 1) (u : List (Fin 2)) (h0 : u ≠ []) (hu : u.length ≤ b₀) :
      addrSite tstep σ w u ≠ x := by
    intro hc
    have := Finset.single_le_sum (fun u _ => hterm x σ u) (Finset.mem_univ (⟨u, hu⟩ : Node b₀))
    simp only [ne_eq, h0, not_false_eq_true, ite_true, hc] at this
    exact absurd (this.trans_lt h) (lt_irrefl _)
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd0⟩, true)⟩
  have avis (x : Torus d n) : avg (vis x) ≤ N * (2 * τ) := by
    rw [hvis, avg_sum, hN, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : u.1 ≠ []
    · simp only [ite_eq_left h]
      refine (avg_addrSite_ne_nil hd0 w u.1 h (u.2.trans (Nat.le_succ _)) x).trans_eq ?_
      rw [hτ']
      ring
    · simp only [ite_eq_right h]
      rw [avg_const]
      positivity
  -- the second integral: `v` gets a delivery only if some address visits it
  have B2 : |∫ κ, G1 r b₀ {v} {v} Cs w {w} κ ∂lawT d n lam r p| ≤ N * (2 * τ) := by
    rw [I2, R2]
    refine (abs_avg_le _).trans ((avg_mono (G := vis v) fun σ => ?_).trans (avis v))
    rcases lt_or_ge (vis v σ) 1 with h | h
    · refine le_trans (le_of_eq ?_) (vis0 v σ)
      rw [abs_eq_zero]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      refine ite_eq_right ?_
      intro hc
      change decide _ = true at hc
      obtain ⟨k, hk, hv⟩ := of_decide_eq_true hc
      simp only [runSeen] at hv
      obtain ⟨u, hu, huv⟩ := List.mem_map.1 hv
      have hl := runLevels_length _ _ _ _ _ u hu
      exact vis1 v σ h u (by rintro rfl; simp at hl) (by omega) huv
    · refine le_trans ?_ h
      have := isProbabilityMeasure_treeBits d n (b₀ + 1) r p hlam
      have := norm_integral_le_of_norm_le_const (μ := treeBits d n (b₀ + 1) lam r p) (C := 1)
        (f := fun z : (Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum) =>
          if (q z.1 (runSeen (addrSite tstep σ w) {v} (extD z.2) (hitV {w} z.1) b₀)).2 then
            P (q z.1 (runSeen (addrSite tstep σ w) {v} (extD z.2) (hitV {w} z.1) b₀)).1 else 0)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          split_ifs
          · exact hprod _ _
          · simp)
      simpa using this
  -- the first integral
  have B1 : |∫ κ, G1 r b₀ {v} {v} Cs w {v, w} κ ∂lawT d n lam r p| ≤ 2 * τ + N * (2 * τ) := by
    obtain ⟨x, hxC, hx⟩ : ∃ x ∈ Cs, x = w → Cs = {w} := by
      by_cases h : Cs = {w}
      · exact ⟨w, hwC, fun _ => h⟩
      · obtain ⟨x, hxC, hxw⟩ : ∃ x ∈ Cs, x ≠ w := by
          by_contra hc
          push Not at hc
          exact h (Finset.eq_singleton_iff_unique_mem.2 ⟨hwC, hc⟩)
        exact ⟨x, hxC, fun h' => absurd h' hxw⟩
    rw [I1, R1]
    have := isProbabilityMeasure_treeBits d n (b₀ + 1) r p hlam
    have key (σ : Steps d (b₀ + 1)) : |∫ z, P (q z.1 (runSeen (addrSite tstep σ w) {v} (extD z.2)
        (hitV {v, w} z.1) b₀)).1 ∂treeBits d n (b₀ + 1) lam r p| ≤ 2 * τ + vis x σ := by
      rcases lt_or_ge (vis x σ) 1 with h | h
      swap
      · have := norm_integral_le_of_norm_le_const (μ := treeBits d n (b₀ + 1) lam r p) (C := 1)
          (f := fun z => P (q z.1 (runSeen (addrSite tstep σ w) {v} (extD z.2)
            (hitV {v, w} z.1) b₀)).1)
          (Filter.Eventually.of_forall fun z => hprod _ _)
        rw [probReal_univ, mul_one] at this
        exact this.trans (h.trans (le_add_of_nonneg_left (by positivity)))
      refine le_trans ?_ (le_add_of_nonneg_right (vis0 x σ))
      set π := addrSite tstep σ w (b := b₀ + 1) with hπ
      have hπ0 : π [] = w := addrSite_nil _ _ _
      -- the state of `x` is the one set at depth zero
      have hstate (a : Torus d n → Bool) (D : List (Fin 2) → NodeDatum) :
          (runLevels π {v} D (hitV {v, w} a) b₀).1 x
            = (runLevels π {v} D (hitV {v, w} a) 0).1 x :=
        runLevels_apply _ _ _ _ _ _ fun u h0 hu => vis1 x σ h u h0 hu
      by_cases hxw : x = w
      · have hCs := hx hxw
        have e (z : (Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum)) :
            P (q z.1 (runSeen π {v} (extD z.2) (hitV {v, w} z.1) b₀)).1
              = (if (z.2 ⟨[], by simp⟩).1 then 1 else 0) - r := by
          have h1 : occW (runLevels π {v} (extD z.2) (hitV {v, w} z.1) b₀).1 w
              = (z.2 ⟨[], by simp⟩).1 := by
            have h2 := hstate z.1 (extD z.2)
            rw [hxw] at h2
            unfold occW
            rw [h2]
            have h3 : extD z.2 [] = z.2 ⟨[], by simp⟩ := by simp [extD]
            simp only [runLevels, hπ0, Function.update_self, h3]
            cases (z.2 ⟨[], by simp⟩).1 <;> simp
          rw [hP, hCs]
          dsimp only
          rw [Finset.prod_singleton]
          exact congrArg (fun c : Bool => (if c then (1 : ℝ) else 0) - r) h1
        simp only [e]
        have hs' : ∫ z, ((if (z.2 ⟨[], by simp⟩).1 then (1 : ℝ) else 0) - r)
            ∂treeBits d n (b₀ + 1) lam r p = s - r := by
          set n0 : Node (b₀ + 1) := ⟨[], by simp⟩ with hn0
          have hA : (treeBits d n (b₀ + 1) lam r p).real {z | (z.2 n0).1 = true} = s := by
            have := isProbabilityMeasure_nodeLaw (p := p) hlam
            have e' : {z : (Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum) | (z.2 n0).1 = true}
                = {z | z.1 ∈ Set.univ ∧ ∀ k ∈ ({n0} : Finset (Node (b₀ + 1))),
                    z.2 k ∈ ({true} ×ˢ Set.univ : Set NodeDatum)} := by
              ext z
              simp
            rw [e']
            rw [addr_nodes_real hlam, Finset.prod_singleton, probReal_univ, one_mul]
            unfold nodeLaw
            rw [measureReal_prod_prod, probReal_univ, mul_one, coin_real (sOf_mem_Icc hlam)]
            simp [hsd]
          have e2 : (fun z : (Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum) =>
              (if (z.2 n0).1 then (1 : ℝ) else 0) - r)
                = fun z => {z : (Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum) |
                    (z.2 n0).1 = true}.indicator 1 z - r := by
            funext z
            simp [Set.indicator_apply]
          rw [e2, integral_sub Integrable.of_finite (integrable_const r),
            integral_indicator_one (Set.toFinite _).measurableSet, hA, integral_const,
            probReal_univ, one_smul]
        rw [hs']
        have : s - r = -(z * τ) := by rw [hrd]; ring
        rw [this, abs_neg]
        exact hzτ
      · have hxE : x ∉ ({v, w} : Finset (Torus d n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hvC (h ▸ hxC), hxw⟩
        have hzero (D : Node (b₀ + 1) → NodeDatum) :
            ∫ a, P (q a (runSeen π {v} (extD D) (hitV {v, w} a) b₀)).1 ∂bitLaw d n r = 0 := by
          set F : (Torus d n → Bool) → ℝ := fun a => ∏ y ∈ Cs.erase x,
            ((if occW (runLevels π {v} (extD D) (hitV {v, w} a) b₀).1 y then 1 else 0) - r) with hF
          have e (a : Torus d n → Bool) : P (q a (runSeen π {v} (extD D) (hitV {v, w} a) b₀)).1
              = ((if a x then 1 else 0) - r) * F a := by
            have h1 : occW (runLevels π {v} (extD D) (hitV {v, w} a) b₀).1 x = a x := by
              unfold occW
              rw [hstate]
              have : x ≠ π [] := by rw [hπ0]; exact hxw
              simp only [runLevels, Function.update_of_ne this, hitV, ite_eq_right hxE]
              cases a x <;> simp
            have h2 : ((if occW (runLevels π {v} (extD D) (hitV {v, w} a) b₀).1 x then (1 : ℝ)
                else 0) - r) = (if a x then 1 else 0) - r :=
              congrArg (fun c : Bool => (if c then (1 : ℝ) else 0) - r) h1
            rw [← h2]
            exact (Finset.mul_prod_erase _ (fun y => ((if occW (runLevels π {v} (extD D)
              (hitV {v, w} a) b₀).1 y then (1 : ℝ) else 0) - r)) hxC).symm
          simp only [e]
          refine Centred.integral_centred_bitLaw hr x F fun a c => Finset.prod_congr rfl fun y hy =>
              ?_
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have hN' : ∀ u : List (Fin 2), u.length ≤ b₀ → π u = π u ∧ π u ∈ {y | y ≠ x} := by
            intro u hu
            refine ⟨rfl, ?_⟩
            rcases eq_or_ne u [] with rfl | h0
            · rw [hπ0]; exact Ne.symm hxw
            · exact vis1 x σ h u h0 hu
          have h1 := (runLevels_congr π π {v} (extD D) (hitV {v, w} a)
            (hitV {v, w} (Function.update a x c)) {y | y ≠ x} b₀ hN'
            (fun y hy => by
              have hy' : y ≠ x := hy
              simp [hitV, Function.update_of_ne hy']) b₀ le_rfl).2 y hyx
          unfold occW
          rw [h1]
        rw [hT, integral_prod_symm _ Integrable.of_finite]
        simp only [hzero, integral_zero, abs_zero]
        positivity
    refine (abs_avg_le _).trans ((avg_mono key).trans ?_)
    rw [avg_add, avg_const]
    exact add_le_add le_rfl (avis x)
  rw [adj2_eq lam r p b₀ v w hwv]
  refine (abs_sub _ _).trans ((add_le_add B1 B2).trans_eq ?_)
  ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.SecondBoundPiece_holds
