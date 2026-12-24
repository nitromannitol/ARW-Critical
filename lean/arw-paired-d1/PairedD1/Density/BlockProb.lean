/-
`BlockProb` (l.339): every block of length `R / (k + 1)` with odometer at least `b R²` has density
close to `ρ`, except with exponentially small probability.

The particles are conditioned on.  Then a block is determined by its left end, the numbers of
entering particles and the part of the added interval inside it: polynomially many inputs in `R`.
For each input the block is moved to `{0, ..., m - 1}`, where `HighOdometer` (p:high) and the
concentration of the stationary law apply.
-/
import PairedD1.Density.OdoRestrict
import PairedD1.Density.Statements
import PairedD1.Density.LimitStatements
import PairedD1.Density.OdoBasic

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-! ### The odometer of a finite set reads the particles of that set only -/

private lemma BlockProb_eta_congr (hF : ArwSOdo.SOdoFacts 1) (a : Site 1 → ℕ → Fin 1 × Bool)
    {V : Finset (Site 1)} {h h' : Site 1 → ℕ} (H : ∀ z ∈ V, h z = h' z) {x : Site 1}
    (hx : x ∈ V) : etaOn ↑V (h, a) x = etaOn ↑V (h', a) x := by
  have e : (fun y => (odoOn ↑V (h, a) y).toNat) = fun y => (odoOn ↑V (h', a) y).toNat := by
    funext y
    rw [(OdoBasic_holds hF).2.1, (OdoBasic_holds hF).2.1, sOdoV_congr_on a H]
  have ex : (odoOn ↑V (h, a) x).toNat = (odoOn ↑V (h', a) x).toNat := congrFun e x
  unfold etaOn endConf
  dsimp only
  rw [e, H x hx, ex]

/-! ### A stabilized finite set holds at most one particle per site -/

private lemma BlockProb_stable (hF : ArwSOdo.SOdoFacts 1) (W : Finset (Site 1))
    (ω : SStacks 1) (hfin : ∀ y, sOdoV 1 W ω y ≠ ⊤) {x : Site 1} (hx : x ∈ W) :
    etaOn ↑W ω x ≤ 1 := by
  have hb := (hF.balance W ω.1 ω.2 hfin x).2 hx
  have e : (fun y => (odoOn ↑W ω y).toNat) = fun y => (sOdoV 1 W ω y).toNat := by
    funext y
    rw [(OdoBasic_holds hF).2.1]
  unfold etaOn endConf
  rw [e, ← arrivals_window ω.2 _ W x fun y hy => by
    rw [hF.outside W _ y hy]
    rfl]
  exact hb

/-! ### Moving a block to `{0, ..., m - 1}` -/

private lemma BlockProb_mem_line (a b : ℤ) (x : Site 1) :
    x ∈ lineIcc a b ↔ a ≤ x 0 ∧ x 0 ≤ b := by
  simp only [lineIcc, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro h
    refine ⟨x 0, h, ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

private lemma BlockProb_mem_cube (m : ℕ) (x : Site 1) :
    x ∈ cube 1 m ↔ 0 ≤ x 0 ∧ x 0 < m := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · exact fun h => h 0
  · intro h i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h

private lemma BlockProb_line_eq (lo : ℤ) (m : ℕ) :
    lineIcc lo (lo + m - 1) = (cube 1 m).image fun y => y + pt lo := by
  ext x
  rw [BlockProb_mem_line, Finset.mem_image]
  constructor
  · intro h
    refine ⟨x - pt lo, ?_, sub_add_cancel _ _⟩
    rw [BlockProb_mem_cube]
    simp only [Pi.sub_apply, pt]
    omega
  · rintro ⟨y, hy, rfl⟩
    rw [BlockProb_mem_cube] at hy
    simp only [Pi.add_apply, pt]
    omega

private lemma BlockProb_add_mem (lo : ℤ) (m : ℕ) {y : Site 1} (hy : y ∈ cube 1 m) :
    y + pt lo ∈ lineIcc lo (lo + m - 1) := by
  rw [BlockProb_line_eq]
  exact Finset.mem_image_of_mem _ hy

private lemma BlockProb_odo_move (hF : ArwSOdo.SOdoFacts 1) (lo : ℤ) (m : ℕ)
    (h : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (y : Site 1) :
    sOdoV 1 (cube 1 m) (ArwSOdo.shiftCfg (pt lo) h, ArwSOdo.shiftCfg (pt lo) a) y
      = sOdoV 1 (lineIcc lo (lo + m - 1)) (h, a) (y + pt lo) := by
  have e : (lineIcc lo (lo + m - 1)).image (fun w => w - pt lo) = cube 1 m := by
    rw [BlockProb_line_eq, Finset.image_image]
    have : ((fun w => w - pt lo) ∘ fun y : Site 1 => y + pt lo) = id := by
      funext z
      simp
    rw [this, Finset.image_id]
  rw [← e]
  exact hF.translate (pt lo) _ h a y

private lemma BlockProb_nbrs_add (y z : Site 1) :
    nbrs (y + z) = (nbrs y).image fun w => w + z := by
  unfold nbrs
  rw [Finset.image_image]
  refine Finset.image_congr fun p _ => ?_
  obtain ⟨i, s⟩ := p
  funext j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [nbr, Function.comp_apply, Pi.add_apply, Function.update_self]
  ring

private lemma BlockProb_nbr_add (w z : Site 1) (p : Fin 1 × Bool) :
    nbr (w + z) p = nbr w p + z := by
  obtain ⟨i, s⟩ := p
  funext j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [nbr, Pi.add_apply, Function.update_self]
  ring

private lemma BlockProb_eta_move (hF : ArwSOdo.SOdoFacts 1) (lo : ℤ) (m : ℕ)
    (h : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (y : Site 1) :
    etaOn ↑(cube 1 m) (ArwSOdo.shiftCfg (pt lo) h, ArwSOdo.shiftCfg (pt lo) a) y
      = etaOn ↑(lineIcc lo (lo + m - 1)) (h, a) (y + pt lo) := by
  set W := lineIcc lo (lo + m - 1) with hW
  set u : Site 1 → ℕ := fun v => (sOdoV 1 W (h, a) v).toNat with hu
  have e1 : (fun v => (odoOn ↑W (h, a) v).toNat) = u := by
    funext v
    rw [(OdoBasic_holds hF).2.1]
  have e2 : (fun v => (odoOn ↑(cube 1 m)
      (ArwSOdo.shiftCfg (pt lo) h, ArwSOdo.shiftCfg (pt lo) a) v).toNat)
      = fun v => u (v + pt lo) := by
    funext v
    rw [(OdoBasic_holds hF).2.1, BlockProb_odo_move hF]
  have harr : arrivals (ArwSOdo.shiftCfg (pt lo) a) (fun v => u (v + pt lo)) (nbrs y) y
      = arrivals a u (nbrs (y + pt lo)) (y + pt lo) := by
    unfold arrivals
    rw [BlockProb_nbrs_add, Finset.sum_image fun v _ w _ hvw => add_right_cancel hvw]
    refine Finset.sum_congr rfl fun w _ => congrArg Finset.card
      (Finset.filter_congr fun k _ => ?_)
    show nbr w (a (w + pt lo) k) = y ↔ nbr (w + pt lo) (a (w + pt lo) k) = y + pt lo
    rw [BlockProb_nbr_add, add_left_inj]
  have ey : (odoOn ↑(cube 1 m)
      (ArwSOdo.shiftCfg (pt lo) h, ArwSOdo.shiftCfg (pt lo) a) y).toNat
      = (odoOn ↑W (h, a) (y + pt lo)).toNat :=
    (congrFun e2 y).trans (congrFun e1 (y + pt lo)).symm
  unfold etaOn endConf
  dsimp only
  rw [e1, e2, harr, ey]
  rfl

/-- The number of sites of `W` which hold one particle after `W` is stabilized. -/
private noncomputable def BlockProb_count (W : Finset (Site 1)) (ω : SStacks 1) : ℝ :=
  ((W.filter fun x => etaOn ↑W ω x = 1).card : ℝ)

private lemma BlockProb_count_move (hF : ArwSOdo.SOdoFacts 1) (lo : ℤ) (m : ℕ)
    (h : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) :
    (∑ x : cube 1 m, bitReal (etaC (cube 1 m)
        (ArwSOdo.shiftCfg (pt lo) h, ArwSOdo.shiftCfg (pt lo) a) x))
      = BlockProb_count (lineIcc lo (lo + m - 1)) (h, a) := by
  have e : ∀ x : cube 1 m, bitReal (etaC (cube 1 m)
        (ArwSOdo.shiftCfg (pt lo) h, ArwSOdo.shiftCfg (pt lo) a) x)
      = (fun y : Site 1 => if etaOn ↑(lineIcc lo (lo + m - 1)) (h, a) (y + pt lo) = 1
          then (1 : ℝ) else 0) x.1 := by
    intro x
    simp only [bitReal, etaC, BlockProb_eta_move hF, decide_eq_true_eq]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_coe_sort (cube 1 m)
    (fun y : Site 1 => if etaOn ↑(lineIcc lo (lo + m - 1)) (h, a) (y + pt lo) = 1
      then (1 : ℝ) else 0)]
  unfold BlockProb_count
  rw [Finset.natCast_card_filter]
  conv_rhs => arg 1; rw [BlockProb_line_eq]
  rw [Finset.sum_image fun v _ w _ hvw => add_right_cancel hvw]

/-! ### Conditioning on the particles of a finite set -/

private lemma BlockProb_slice (p : ℝ≥0) (W : Finset (Site 1)) (F : Set (SStacks 1))
    (T : (W → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool)) (β : ℝ≥0∞)
    (hF : ∀ ω ∈ F, ω.2 ∈ T fun x => ω.1 x.1) (hT : ∀ g, arrowMeasure 1 (T g) ≤ β) :
    pileLaw p F ≤ β := by
  set P : Measure (Site 1 → ℕ) := Measure.infinitePi fun _ : Site 1 => poissonMeasure p with hP
  set S : (W → ℕ) → Set (Site 1 → ℕ) := fun g => (fun ν (x : W) => ν x.1) ⁻¹' {g} with hS
  have hmeas : ∀ g, MeasurableSet (S g) := fun g =>
    (Measurable.of_eval fun x : W => measurable_pi_apply x.1) (measurableSet_singleton g)
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun g g' hgg =>
    Set.disjoint_left.2 fun ν h1 h2 => hgg (h1.symm.trans h2)
  have htot : ∑' g, P (S g) = 1 := by
    rw [← measure_iUnion hdisj hmeas]
    have : (⋃ g, S g) = Set.univ :=
      Set.eq_univ_of_forall fun ν => Set.mem_iUnion.2 ⟨fun x => ν x.1, rfl⟩
    rw [this]
    exact measure_univ
  have hsub : F ⊆ ⋃ g, S g ×ˢ T g := fun ω hω =>
    Set.mem_iUnion.2 ⟨fun x => ω.1 x.1, rfl, hF ω hω⟩
  calc pileLaw p F ≤ ∑' g, pileLaw p (S g ×ˢ T g) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' g, P (S g) * β := by
        refine ENNReal.tsum_le_tsum fun g => ?_
        unfold pileLaw
        rw [Measure.prod_prod]
        exact mul_le_mul_right (hT g) _
    _ = β := by rw [ENNReal.tsum_mul_right, htot, one_mul]

/-! ### The union over the inputs -/

/-- The particles on a block `[lo, lo + m - 1]`: `ν₀`, two more at the positions `s, ..., t - 1`
of the block, and the entering ones. -/
private def BlockProb_input (ν : Site 1 → ℕ) (lo : ℤ) (m inL inR s t : ℕ) : Site 1 → ℕ :=
  fun v => ν v + (if v ∈ lineIcc (lo + s) (lo + t - 1) then 2 else 0)
    + (if v = pt lo then inL else 0) + (if v = pt (lo + m - 1) then inR else 0)

private lemma BlockProb_poly (c3 : ℝ) (hc3 : 0 < c3) (R : ℕ) :
    (R : ℝ) ^ 8 * Real.exp (-(c3 * R))
      ≤ (Nat.factorial 8 : ℝ) * (2 / c3) ^ 8 * Real.exp (-(c3 / 2 * R)) := by
  have h := Real.pow_div_factorial_le_exp (c3 / 2 * R) (by positivity) 8
  rw [div_le_iff₀ (by positivity)] at h
  have h8 : (R : ℝ) ^ 8 = (2 / c3) ^ 8 * (c3 / 2 * R) ^ 8 := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e : Real.exp (c3 / 2 * R) * Real.exp (-(c3 * R)) = Real.exp (-(c3 / 2 * R)) := by
    rw [← Real.exp_add]
    ring_nf
  calc (R : ℝ) ^ 8 * Real.exp (-(c3 * R))
      ≤ (2 / c3) ^ 8 * (Real.exp (c3 / 2 * R) * (Nat.factorial 8 : ℝ))
          * Real.exp (-(c3 * R)) := by
        rw [h8]
        gcongr
    _ = (Nat.factorial 8 : ℝ) * (2 / c3) ^ 8
          * (Real.exp (c3 / 2 * R) * Real.exp (-(c3 * R))) := by ring
    _ = _ := by rw [e]

theorem BlockProb_holds : BlockProb := by
  intro hF _hShift hH ρ hρ p A M hA hM b γ hb hγ
  obtain ⟨C1, C, c, hC1, hC, hc, hHigh⟩ := hH
  obtain ⟨c2, hc2, n0, hconc⟩ := hρ γ hγ
  refine ⟨⌈C1 / b⌉₊ + 1, fun k hk => ?_⟩
  set c3 : ℝ := min (c2 / (k + 1)) (c * b) with hc3def
  have hc3 : 0 < c3 := lt_min (by positivity) (by positivity)
  set D : ℝ := 48 * A * M ^ 2 with hD
  set K : ℝ := D * (3 * Real.exp c2 + C) * ((Nat.factorial 8 : ℝ) * (2 / c3) ^ 8) with hK
  set R1 : ℕ := (k + 1) * (n0 + 1) with hR1
  refine ⟨c3 / 2, by positivity, max K (Real.exp (c3 / 2 * R1)), fun R hR => ?_⟩
  dsimp only
  set m := R / (k + 1) with hm
  have hexp0 : (0 : ℝ) ≤ Real.exp (-(c3 / 2 * R)) := (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · have : {ω : SStacks 1 | ¬ BlockOK ρ b γ k A M R ω} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun h1 => ?_
      omega
    rw [this, measure_empty]
    exact zero_le
  by_cases hmn : m < n0
  · refine (MeasureTheory.prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hRR : R ≤ R1 := by
      have h1 := Nat.lt_mul_div_succ R (Nat.succ_pos k)
      rw [Nat.succ_eq_add_one, ← hm] at h1
      exact le_trans h1.le (Nat.mul_le_mul_left _ (by omega))
    have h2 : (1 : ℝ) ≤ Real.exp (c3 / 2 * R1) * Real.exp (-(c3 / 2 * R)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (R : ℝ) ≤ R1 := by exact_mod_cast hRR
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hexp0)
  have hmn0 : n0 ≤ m := not_lt.1 hmn
  set k' : ℕ := ⌈b * (R : ℝ) ^ 2⌉₊ with hk'
  have hmR : m ≤ R := Nat.div_le_self _ _
  have hmk : m * (k + 1) ≤ R := Nat.div_mul_le_self _ _
  have hkb : C1 ≤ b * (k + 1) := by
    have h1 : C1 / b ≤ k := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast le_trans (Nat.le_succ _) hk
    rw [div_le_iff₀ hb] at h1
    nlinarith
  have hbk' : b * (R : ℝ) ^ 2 ≤ k' := Nat.le_ceil _
  have hCk : C1 * (m : ℝ) ^ 2 ≤ k' := by
    refine le_trans ?_ hbk'
    have h1 : (m : ℝ) * (k + 1) ≤ R := by exact_mod_cast hmk
    have h2 : ((m : ℝ) * (k + 1)) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : C1 ≤ b * (k + 1) ^ 2 := by
      refine hkb.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) k
        linarith
      nlinarith
    calc C1 * (m : ℝ) ^ 2 ≤ b * (k + 1) ^ 2 * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = b * ((m : ℝ) * (k + 1)) ^ 2 := by ring
      _ ≤ b * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 hb.le
  -- one input
  set E : Set (cube 1 m → Bool) :=
    {η | γ < |(∑ x, bitReal (η x)) / (m : ℝ) ^ 1 - ρ|} with hE
  set Q : (Site 1 → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool) := fun h =>
    {a | (∀ x ∈ cube 1 m, (k' : ℕ∞) ≤ sOdoV 1 (cube 1 m) (h, a) x) ∧
      etaC (cube 1 m) (h, a) ∈ E} with hQ
  set β : ℝ := (3 * Real.exp c2 + C) * R * Real.exp (-(c3 * R)) with hβ
  have hRpos : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hQle : ∀ h, arrowMeasure 1 (Q h) ≤ ENNReal.ofReal β := by
    intro h
    have h1 := hHigh m hm1 h E k' hCk
    have h2 : (gridNet 1 (cube 1 m)).stat parityBits E
        ≤ ENNReal.ofReal (Real.exp (-c2 * (m : ℝ) ^ 1)) := hconc m hmn0
    refine h1.trans ((add_le_add (mul_le_mul_right h2 _) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfirst : Real.exp (-c2 * (m : ℝ) ^ 1) ≤ Real.exp c2 * Real.exp (-(c3 * R)) := by
      rw [← Real.exp_add, Real.exp_le_exp, pow_one]
      have h3 : (R : ℝ) < (k + 1) * (m + 1) := by
        have h4 := Nat.lt_mul_div_succ R (Nat.succ_pos k)
        rw [Nat.succ_eq_add_one, ← hm] at h4
        exact_mod_cast h4
      have h5 : c3 * (k + 1) ≤ c2 := by
        have := min_le_left (c2 / (k + 1)) (c * b)
        rwa [← hc3def, le_div_iff₀ (by positivity)] at this
      have h6 : c3 * R ≤ c3 * ((k + 1) * (m + 1)) := mul_le_mul_of_nonneg_left h3.le hc3.le
      have h7 : c3 * (k + 1) * (m + 1) ≤ c2 * (m + 1) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      nlinarith
    have hsecond : C * m * Real.exp (-(c * k' / m)) ≤ C * R * Real.exp (-(c3 * R)) := by
      have h3 : c3 * R ≤ c * k' / m := by
        rw [le_div_iff₀ hm0]
        have h4 : c3 ≤ c * b := min_le_right _ _
        have h5 : (m : ℝ) ≤ R := by exact_mod_cast hmR
        calc c3 * R * m ≤ c * b * R * R :=
              mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) h5 (by positivity)
                (by positivity)
          _ = c * (b * (R : ℝ) ^ 2) := by ring
          _ ≤ c * k' := mul_le_mul_of_nonneg_left hbk' hc.le
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hmR) hC.le)
        (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
    have h8 : Real.exp c2 * Real.exp (-(c3 * R))
        ≤ Real.exp c2 * R * Real.exp (-(c3 * R)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le hRpos)
        (Real.exp_pos _).le
    rw [hβ]
    linarith
  -- the events for the inputs
  set I : Finset (ℤ × ℕ × ℕ × ℕ × ℕ) :=
    Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R) ×ˢ Finset.range (M * R ^ 2 + 1)
      ×ˢ Finset.range (M * R ^ 2 + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1) with hI
  set G : ℤ × ℕ × ℕ × ℕ × ℕ → Set (SStacks 1) := fun i =>
    {ω | (∀ x ∈ lineIcc i.1 (i.1 + m - 1), (k' : ℕ∞) ≤ sOdoV 1 (lineIcc i.1 (i.1 + m - 1))
          (BlockProb_input ω.1 i.1 m i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2, ω.2) x) ∧
        γ < |BlockProb_count (lineIcc i.1 (i.1 + m - 1))
          (BlockProb_input ω.1 i.1 m i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2, ω.2) / m - ρ|} with hG
  have hGle : ∀ i, pileLaw p (G i) ≤ ENNReal.ofReal β := by
    rintro ⟨lo, inL, inR, s, t⟩
    set W := lineIcc lo (lo + m - 1) with hW
    set ext : (W → ℕ) → Site 1 → ℕ := fun g v => if hv : v ∈ W then g ⟨v, hv⟩ else 0 with hext
    refine BlockProb_slice p W _
      (fun g => ArwSOdo.shiftCfg (pt lo) ⁻¹'
        Q (ArwSOdo.shiftCfg (pt lo) (BlockProb_input (ext g) lo m inL inR s t)))
      _ (fun ω hω => ?_) fun g => ?_
    · obtain ⟨h1, h2⟩ := hω
      dsimp only at h1 h2
      have hagree : ∀ z ∈ W, BlockProb_input ω.1 lo m inL inR s t z
          = BlockProb_input (ext fun x => ω.1 x.1) lo m inL inR s t z := by
        intro z hz
        simp only [BlockProb_input, hext, dite_eq_left hz]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [BlockProb_odo_move hF, ← hW,
          ← sOdoV_congr_on ω.2 hagree]
        exact h1 _ (BlockProb_add_mem lo m hx)
      · show γ < |(∑ x, bitReal (etaC (cube 1 m) _ x)) / (m : ℝ) ^ 1 - ρ|
        rw [BlockProb_count_move hF, ← hW, pow_one]
        have hc' : BlockProb_count W
              (BlockProb_input (ext fun x => ω.1 x.1) lo m inL inR s t, ω.2)
            = BlockProb_count W (BlockProb_input ω.1 lo m inL inR s t, ω.2) := by
          unfold BlockProb_count
          exact congrArg (fun S : Finset (Site 1) => (S.card : ℝ))
            (Finset.filter_congr fun x hx => by
              rw [BlockProb_eta_congr hF ω.2 hagree hx])
        rw [hc']
        exact h2
    · have hp := hF.law_shift (pt lo)
      refine le_trans (Measure.le_map_apply hp.measurable.aemeasurable _) ?_
      rw [hp.map_eq]
      exact hQle _
  -- every bad block is one of the inputs
  have hcover : {ω : SStacks 1 | ¬ BlockOK ρ b γ k A M R ω} ⊆ ⋃ i ∈ I, G i := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, BlockOK, ← hm] at hω
    push Not at hω
    obtain ⟨-, w, hlo, hhi, hlen, hinL, hinR, hbdd, hlow, hbad⟩ := hω
    have hhi' : w.hi = w.lo + m - 1 := by omega
    have hsites : w.sites = lineIcc w.lo (w.lo + m - 1) := by rw [Win.sites, hhi']
    -- the part of the added interval inside the block
    obtain ⟨s, t, hs, ht, hq⟩ : ∃ s t : ℕ, s ≤ m ∧ t ≤ m ∧ ∀ j : ℤ, w.lo ≤ j →
        j ≤ w.lo + m - 1 → ((w.qlo ≤ j ∧ j ≤ w.qlo + w.qlen - 1) ↔
          (w.lo + s ≤ j ∧ j ≤ w.lo + t - 1)) := by
      by_cases h : max w.lo w.qlo ≤ min (w.lo + m - 1) (w.qlo + w.qlen - 1)
      · refine ⟨(max w.lo w.qlo - w.lo).toNat,
          (min (w.lo + m - 1) (w.qlo + w.qlen - 1) - w.lo + 1).toNat, ?_, ?_, fun j h1 h2 => ?_⟩
        · omega
        · omega
        · omega
      · exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, fun j h1 h2 => by omega⟩
    set h' := BlockProb_input ω.1 w.lo m w.inL w.inR s t with hh'
    have hagree : ∀ z ∈ w.sites, (w.data ω).1 z = h' z := by
      intro z hz
      rw [hsites, BlockProb_mem_line] at hz
      have hmem : z ∈ lineIcc w.qlo (w.qlo + w.qlen - 1)
          ↔ z ∈ lineIcc (w.lo + s) (w.lo + t - 1) := by
        rw [BlockProb_mem_line, BlockProb_mem_line]
        exact hq _ hz.1 hz.2
      simp only [hh', BlockProb_input, Win.data, addTwo, hmem, hhi']
    have hodo : ∀ x, sOdoV 1 w.sites (w.data ω) x = sOdoV 1 w.sites (h', ω.2) x :=
      fun x => sOdoV_congr_on ω.2 hagree x
    have hfin : ∀ x, sOdoV 1 w.sites (h', ω.2) x ≠ ⊤ := fun x => by
      rw [← hodo]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hbdd x)
    have hocc : ∀ j : ℤ, pt j ∈ w.sites →
        w.occ ω j = etaOn ↑w.sites (h', ω.2) (pt j) := fun j hj =>
      BlockProb_eta_congr hF ω.2 hagree hj
    have hsum : (∑ j ∈ Finset.Icc w.lo w.hi, (w.occ ω j : ℝ))
        = BlockProb_count w.sites (h', ω.2) := by
      unfold BlockProb_count
      rw [Finset.natCast_card_filter]
      conv_rhs => arg 1; rw [Win.sites, lineIcc]
      rw [Finset.sum_image fun u _ v _ huv => congrFun huv 0]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : pt j ∈ w.sites := Finset.mem_image_of_mem _ hj
      have hle := BlockProb_stable hF w.sites (h', ω.2) hfin hj'
      rw [hocc j hj']
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h0 <;> simp [h0]
    have hiI : (w.lo, w.inL, w.inR, s, t) ∈ I := by
      simp only [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨hlo, by omega⟩, by omega, by omega, by omega, by omega⟩
    refine Set.mem_iUnion₂.2 ⟨_, hiI, ?_⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · dsimp only at hx ⊢
      rw [← hsites] at hx ⊢
      rw [← hh']
      have hx0 := hx
      rw [hsites, BlockProb_mem_line] at hx0
      have hxpt : pt (x 0) = x := by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      have h1 := hlow (x 0) (Finset.mem_Icc.2 ⟨hx0.1, hhi'.symm ▸ hx0.2⟩)
      rw [Win.odo, hxpt, hodo] at h1
      have h2 : k' ≤ (sOdoV 1 w.sites (h', ω.2) x).toNat := Nat.ceil_le.2 h1
      rw [← ENat.natCast_toNat (hfin x)]
      exact_mod_cast h2
    · dsimp only
      rw [← hsites, ← hh', ← hsum]
      exact hbad
  -- count
  have hcard : (I.card : ℝ) ≤ D * (R : ℝ) ^ 7 := by
    have e : I.card = (2 * (A * R) + 1) * ((M * R ^ 2 + 1) * ((M * R ^ 2 + 1)
        * ((m + 1) * (m + 1)))) := by
      simp only [hI, Finset.card_product, Finset.card_range, Int.card_Icc]
      congr 1
      have e1 : (A : ℤ) * R + 1 - -((A : ℤ) * R) = ((2 * (A * R) + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e1, Int.toNat_natCast]
    have hAR : 1 ≤ A * R := Nat.mul_pos hA hR
    have hMR : 1 ≤ M * R ^ 2 := Nat.mul_pos hM (pow_pos hR 2)
    have h1 : 2 * (A * R) + 1 ≤ 3 * (A * R) := by omega
    have h2 : M * R ^ 2 + 1 ≤ 2 * (M * R ^ 2) := by omega
    have h3 : m + 1 ≤ 2 * R := by omega
    have h4 : I.card ≤ 48 * A * M ^ 2 * R ^ 7 := by
      rw [e]
      calc _ ≤ (3 * (A * R)) * ((2 * (M * R ^ 2)) * ((2 * (M * R ^ 2))
              * ((2 * R) * (2 * R)))) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 h3)))
        _ = 48 * A * M ^ 2 * R ^ 7 := by ring
    rw [hD]
    exact_mod_cast h4
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hGle i).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD0 : 0 ≤ D := by positivity
  have hCC : 0 ≤ 3 * Real.exp c2 + C := by positivity
  have hβ0 : 0 ≤ β := by positivity
  calc (I.card : ℝ) * β ≤ D * (R : ℝ) ^ 7 * β := mul_le_mul_of_nonneg_right hcard hβ0
    _ = D * (3 * Real.exp c2 + C) * ((R : ℝ) ^ 8 * Real.exp (-(c3 * R))) := by
        rw [hβ]
        ring
    _ ≤ D * (3 * Real.exp c2 + C) * ((Nat.factorial 8 : ℝ) * (2 / c3) ^ 8
          * Real.exp (-(c3 / 2 * R))) :=
        mul_le_mul_of_nonneg_left (BlockProb_poly c3 hc3 R) (mul_nonneg hD0 hCC)
    _ = K * Real.exp (-(c3 / 2 * R)) := by
        rw [hK]
        ring
    _ ≤ max K (Real.exp (c3 / 2 * R1)) * Real.exp (-(c3 / 2 * R)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hexp0

end ArwPaired

#print axioms ArwPaired.BlockProb_holds
