import StoredChipsThreshold.KilledWalkGreenBounds
import StoredChipsThreshold.RawEstimateWalks
import StoredChipsThreshold.InputLaw

/-!
`RawEstimate`, the estimate (raw): for exterior counts at most `C₀ L^2`, except negligibly the
jump counts of the test are finite and within `δ L^2` of `H_Q b + p τ_Q - G_Q η` on the cube. The
visits of the walks of the input are the jumps plus the visits of the walks that carry the terminal
particles on; the two walk counts are close to their means. The numbers of particles are independent
with any law of mean `p` with an exponential moment.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

theorem rawEstimate_holds (h3 : HarmonicExtension) (h1 : JumpCountEquation)
    (hb : FreshAfterStabilization) (hc : WalkCompletion) (ha : VisitDeviation)
    (hp : Iid.InputVisitDeviation)
    (h8 : Iid.ArrivalsAsStacks) : Iid.RawEstimate := by
  intro R d _ ν p hν C₀ δ N hδ
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  obtain ⟨c₁, hc₁, hwa⟩ := ha d
  obtain ⟨c₂, hc₂, hwb⟩ := hp d ν p hν
  obtain ⟨CG, hCG, hG⟩ := GreenBasicAll_holds d hd
  set c : ℝ := min c₁ c₂ with hcdef
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set K : ℝ := |C₀| + ((p : ℝ) + R.B) * (4 * CG) with hKdef
  have hK : 0 ≤ K := by positivity
  set c' : ℝ := c * δ ^ 2 / (16 * (K + δ / 2)) with hc'def
  have hc' : 0 < c' := by positivity
  -- the powers of `L` lose against the exponential
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ L : ℕ, (L : ℝ) ^ (d + N) * Real.exp (-(c' * L)) ≤ M := by
    have h₁ : Filter.Tendsto (fun L : ℕ => c' * (L : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc'
    have h₂ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d + N)).comp h₁).const_mul
      ((c' ^ (d + N))⁻¹)
    obtain ⟨M, hM⟩ := h₂.bddAbove_range
    refine ⟨M, fun L => le_trans (le_of_eq ?_) (hM ⟨L, rfl⟩)⟩
    simp only [Function.comp_apply, mul_pow]
    field_simp
  refine ⟨4 * 2 ^ d * M, fun L hL x bd hbd => ?_⟩
  set Q : Finset (Site d) := centred x L with hQ
  set m : ℕ := 2 * L - 1 with hm
  set z₀ : Site d := fun i => x i - ((L : ℤ) - 1) with hz₀
  have hQs : Q = shift d z₀ (cube d m) := centred_eq_shift x hL
  have hm1 : 1 ≤ m := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hmL : (m : ℝ) ≤ 2 * L := by exact_mod_cast (show m ≤ 2 * L by omega)
  set s : ℝ := δ * (L : ℝ) ^ 2 / 2 with hsdef
  have hs : 0 < s := by positivity
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  have hν' : IsProbabilityMeasure ν := hν.prob
  have hinput : IsProbabilityMeasure (iidInput d ν) := by unfold iidInput; infer_instance
  -- bounds for the two means
  have hgreen := hG m hm1 z₀ Q hQs.subset
  have hgnn : ∀ y ∈ Q, ∀ w ∈ Q, 0 ≤ greenAt d Q y w := fun y hy w hw => by
    have e : greenAt d Q y w = greenMat d Q ⟨y, hy⟩ ⟨w, hw⟩ := dite_eq_left ⟨hy, hw⟩
    rw [e]
    exact (hgreen.2 _ _).1
  have htau : ∀ y ∈ Q, 0 ≤ gpot Q 1 y ∧ gpot Q 1 y ≤ 4 * CG * (L : ℝ) ^ 2 := by
    intro y hy
    constructor
    · rw [gpot_eq_sum Q 1 hy]
      exact Finset.sum_nonneg fun w hw => mul_nonneg (hgnn y hy w hw) zero_le_one
    · have e : gpot Q 1 y = pot d Q (fun _ => 1) ⟨y, hy⟩ := dite_eq_left hy
      rw [e]
      refine le_trans (hgreen.1 _) ?_
      have : (m : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmL 2
      nlinarith
  have hharm : ∀ y ∈ Q, 0 ≤ harm Q (fun w => (bd w : ℝ)) y ∧
      harm Q (fun w => (bd w : ℝ)) y ≤ |C₀| * (L : ℝ) ^ 2 := fun y hy =>
    (h3 d Q).2.2.1 (fun w => (bd w : ℝ)) 0 (|C₀| * (L : ℝ) ^ 2) (fun w hw =>
      ⟨Nat.cast_nonneg _, (hbd w hw).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))⟩) y hy
  -- the exponent
  have hg0 : 0 < gBound d m := by
    unfold gBound
    split_ifs
    · exact_mod_cast hm1
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      exact Real.log_pos (by linarith)
  have hgL : gBound d m ≤ 4 * L := by
    unfold gBound
    split_ifs
    · linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have := Real.log_le_self (show (0 : ℝ) ≤ 2 * m by linarith)
      linarith
  have hexp : ∀ c₀ w : ℝ, c ≤ c₀ → 0 ≤ w → w ≤ K * (L : ℝ) ^ 2 →
      ENNReal.ofReal (2 * Real.exp (-(c₀ * s ^ 2 / (gBound d m * (w + s)))))
        ≤ ENNReal.ofReal (2 * Real.exp (-(c' * L))) := by
    intro c₀ w hcc hw0 hwK
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num))
    have hden : 0 < gBound d m * (w + s) := mul_pos hg0 (by linarith)
    rw [le_div_iff₀ hden]
    have hws : w + s ≤ (K + δ / 2) * (L : ℝ) ^ 2 := by
      rw [hsdef]
      linarith
    have h₁ : gBound d m * (w + s) ≤ 4 * L * ((K + δ / 2) * (L : ℝ) ^ 2) :=
      mul_le_mul hgL hws (by linarith) (by positivity)
    have h₂ : c' * L * (4 * L * ((K + δ / 2) * (L : ℝ) ^ 2)) = c * s ^ 2 := by
      have hne : K + δ / 2 ≠ 0 := by positivity
      rw [hc'def, hsdef]
      field_simp
      ring
    calc c' * L * (gBound d m * (w + s))
        ≤ c' * L * (4 * L * ((K + δ / 2) * (L : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = c * s ^ 2 := h₂
      _ ≤ c₀ * s ^ 2 := mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
  set β : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (-(c' * L))) with hβdef
  set w₁ : Site d → ℝ := fun y => harm Q (fun w => (bd w : ℝ)) y + p * gpot Q 1 y with hw₁
  -- the walks of the input
  have hfirst : ∀ y ∈ Q, iidLaw R d ν {ω | ¬ ∃ r : ℕ,
      walkVisits Q (testInput Q ω.1 bd ω.2.1) ω.2.1 y = r ∧ |(r : ℝ) - w₁ y| ≤ s} ≤ β := by
    intro y hy
    have hw : gpot Q (fun w => ((0 : ℕ) : ℝ) + p + enterMean Q (fun u => (bd u : ℝ)) w) y
        = w₁ y := by
      rw [hw₁]
      simp only [harm, ite_eq_left hy]
      rw [gpot_eq_sum Q _ hy, gpot_eq_sum Q _ hy, gpot_eq_sum Q 1 hy, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Nat.cast_zero, zero_add, Pi.one_apply]
      ring
    have hw0 : 0 ≤ w₁ y := add_nonneg (hharm y hy).1 (mul_nonneg p.2 (htau y hy).1)
    have hwK : w₁ y ≤ K * (L : ℝ) ^ 2 := by
      have h₁ := (hharm y hy).2
      have h₂ := mul_le_mul_of_nonneg_left (htau y hy).2 (show (0 : ℝ) ≤ p from p.2)
      have h₃ : 0 ≤ (R.B : ℝ) * (4 * CG) * (L : ℝ) ^ 2 := by positivity
      rw [hw₁, hKdef]
      nlinarith
    have h := hwb m hm1 z₀
    simp only [← hQs] at h
    have h' := h 0 bd y hy s hs
    simp only [Pi.zero_apply, zero_add] at h'
    simp only [Nat.cast_zero, zero_add] at hw h'
    rw [hw] at h'
    have hmap : (iidLaw R d ν).map (Prod.map id Prod.fst)
        = (iidInput d ν).prod (dirLaw d) := by
      unfold iidLaw
      rw [← Measure.map_prod_map (iidInput d ν) (stackLaw R d fun _ => 0) measurable_id
        measurable_fst, Measure.map_id]
      unfold stackLaw
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    refine le_trans ?_ (h'.trans (hexp c₂ _ (min_le_right _ _) hw0 hwK))
    rw [← hmap]
    refine le_trans ?_ (Measure.le_map_apply ((measurable_id : Measurable
      (id : (Site d → ℕ) → (Site d → ℕ))).prodMap
      (measurable_fst : Measurable (Prod.fst : DirSt d × HtSt R d → DirSt d))).aemeasurable _)
    exact le_rfl
  -- the walks of the terminal particles
  set X : (Site d → ℕ) → Site d → Set (DirSt d × HtSt R d) := fun h y => {ω | ¬ ∃ r : ℕ,
    walkVisits Q (fun u => (terminal Q (testInput Q h bd ω.1) ω u : ℕ))
        (after ω.1 (madeJumps Q (testInput Q h bd ω.1) ω)) y = r ∧
      |(r : ℝ) - gpot Q (fun u => ((terminal Q (testInput Q h bd ω.1) ω u : ℕ) : ℝ)) y| ≤ s}
    with hX
  have hsecond : ∀ y ∈ Q, iidLaw R d ν {ω | ω.2 ∈ X ω.1 y} ≤ β := by
    intro y hy
    have hstack : ∀ h : Site d → ℕ, stackLaw R d (fun _ => 0) (X h y) ≤ β := by
      intro h
      refine RawWalks.second_bad h1 hb R Q h bd y s β fun κ => ?_
      have hwa' := hwa m hm1 z₀
      simp only [← hQs] at hwa'
      refine (hwa' (fun u => (extend κ 0 u).val) y hy s hs).trans
        (hexp c₁ _ (min_le_left _ _) ?_ ?_)
      · rw [gpot_eq_sum Q _ hy]
        exact Finset.sum_nonneg fun w hw => mul_nonneg (hgnn y hy w hw) (Nat.cast_nonneg _)
      · have h₁ : gpot Q (fun u => ((extend κ 0 u).val : ℝ)) y ≤ R.B * gpot Q 1 y := by
          rw [gpot_eq_sum Q _ hy, gpot_eq_sum Q 1 hy, Finset.mul_sum]
          refine Finset.sum_le_sum fun w hw => ?_
          have h₂ : ((extend κ 0 w).val : ℝ) ≤ R.B := by
            exact_mod_cast Nat.le_of_lt_succ (extend κ 0 w).2
          rw [Pi.one_apply, mul_one, mul_comm (R.B : ℝ)]
          exact mul_le_mul_of_nonneg_left h₂ (hgnn y hy w hw)
        have h₃ := mul_le_mul_of_nonneg_left (htau y hy).2 (Nat.cast_nonneg (α := ℝ) R.B)
        have h₄ : 0 ≤ (p : ℝ) * (4 * CG) * (L : ℝ) ^ 2 := by
          have := p.2
          positivity
        have h₅ : 0 ≤ |C₀| * (L : ℝ) ^ 2 := by positivity
        rw [hKdef]
        nlinarith
    have hcover : {ω : (Site d → ℕ) × DirSt d × HtSt R d | ω.2 ∈ X ω.1 y}
        ⊆ ⋃ g : Q → ℕ, {h : Site d → ℕ | ∀ u : Q, h u = g u} ×ˢ X (extend g 0) y := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨fun u => ω.1 u, fun _ => rfl, ?_⟩
      have htt : ∀ u ∈ Q, testInput Q ω.1 bd ω.2.1 u
          = testInput Q (extend (fun u : Q => ω.1 u) 0) bd ω.2.1 u := fun u hu => by
        unfold testInput
        rw [RawWalks.extend_of_mem _ 0 hu]
      have hmj : madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2
          = madeJumps Q (testInput Q (extend (fun u : Q => ω.1 u) 0) bd ω.2.1) ω.2 := by
        unfold madeJumps
        rw [RawWalks.jumps_congr Q htt]
      have har : arrived Q (testInput Q ω.1 bd ω.2.1) ω.2
          = arrived Q (testInput Q (extend (fun u : Q => ω.1 u) 0) bd ω.2.1) ω.2 := by
        funext u
        unfold arrived
        rw [hmj]
        split_ifs with hu
        · rw [htt u hu]
        · rfl
      have htm : terminal Q (testInput Q ω.1 bd ω.2.1) ω.2
          = terminal Q (testInput Q (extend (fun u : Q => ω.1 u) 0) bd ω.2.1) ω.2 := by
        unfold terminal
        rw [har]
      simp only [hX, Set.mem_ofPred_eq] at hω ⊢
      rwa [← htm, ← hmj]
    have hdisj : Pairwise (Function.onFun Disjoint
        fun g : Q → ℕ => {h : Site d → ℕ | ∀ u : Q, h u = g u}) := fun g g' hne =>
      Set.disjoint_left.2 fun h hh hh' => hne (funext fun u => (hh u).symm.trans (hh' u))
    have hmeas : ∀ g : Q → ℕ, MeasurableSet {h : Site d → ℕ | ∀ u : Q, h u = g u} := fun g => by
      have : {h : Site d → ℕ | ∀ u : Q, h u = g u}
          = ⋂ u : Q, (fun h : Site d → ℕ => h u) ⁻¹' {g u} := by
        ext h; simp
      rw [this]
      exact MeasurableSet.iInter fun u =>
        (measurable_pi_apply (u : Site d)) (measurableSet_singleton _)
    refine le_trans (measure_mono hcover) (le_trans (measure_iUnion_le _) ?_)
    refine le_trans (ENNReal.tsum_le_tsum
      (g := fun g : Q → ℕ => iidInput d ν {h | ∀ u : Q, h u = g u} * β) fun g => ?_) ?_
    · unfold iidLaw
      rw [Measure.prod_prod]
      exact mul_le_mul' le_rfl (hstack _)
    · rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj hmeas]
      exact le_trans (mul_le_mul' prob_le_one le_rfl) (one_mul _).le
  -- the heights start at `0` and rise by at most `1`
  have hzero : iidLaw R d ν {ω | ¬ FromZero ω.2.2} = 0 := by
    have h := (h8 R d).2.1
    have h' : ∀ᵐ ω ∂iidLaw R d ν, FromZero ω.2.2 := by
      unfold iidLaw
      exact (Measure.quasiMeasurePreserving_snd (μ := iidInput d ν)).ae h
    exact ae_iff.1 h'
  -- the sample-wise statement
  have hsub : {ω : (Site d → ℕ) × DirSt d × HtSt R d | ∃ z ∈ Q, ¬ ∃ r : ℕ,
        testJumps Q ω.1 bd ω.2.1 ω.2.2 z = r ∧
        |(r : ℝ) - (harm Q (fun y => (bd y : ℝ)) z + p * gpot Q 1 z
          - gpot Q (testEta Q bd ω) z)| ≤ δ * (L : ℝ) ^ 2}
      ⊆ {ω | ¬ FromZero ω.2.2}
        ∪ (⋃ y ∈ Q, {ω | ¬ ∃ r : ℕ, walkVisits Q (testInput Q ω.1 bd ω.2.1) ω.2.1 y = r
            ∧ |(r : ℝ) - w₁ y| ≤ s})
        ∪ ⋃ y ∈ Q, {ω | ω.2 ∈ X ω.1 y} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq,
      not_not, hX] at hcon
    obtain ⟨⟨hfz, hA⟩, hB⟩ := hcon
    obtain ⟨y, hy, hbad⟩ := hω
    refine hbad ?_
    set t := testInput Q ω.1 bd ω.2.1 with ht
    have hfin : ∀ u, jumps Q t ω.2.1 ω.2.2 u ≠ ⊤ := by
      intro u
      by_cases hu : u ∈ Q
      · obtain ⟨r, hr, -⟩ := not_forall_not.1 (hA u hu)
        have hle := RawWalks.jumps_le_walk h1 Q t ω.2.1 ω.2.2 hfz u
        rw [hr] at hle
        exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle
      · rw [((h1 R d).1 Q t ω.2.1 ω.2.2).2 u hu]
        exact ENat.natCast_ne_top 0
    have hsum := congrFun (hc R d Q t ω.2.1 ω.2.2 hfz hfin) y
    obtain ⟨r₁, hr₁, hd₁⟩ := not_forall_not.1 (hA y hy)
    obtain ⟨r₂, hr₂, hd₂⟩ := not_forall_not.1 (hB y hy)
    obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 (hfin y)
    rw [Pi.add_apply, hr₁, ← hu] at hsum
    have hsum' : r₁ = u + r₂ := by
      have := hsum.trans (congrArg (fun a => (u : ℕ∞) + a) hr₂)
      exact_mod_cast this
    refine ⟨u, hu.symm, ?_⟩
    have hη : testEta Q bd ω = fun a => ((terminal Q t ω.2 a : ℕ) : ℝ) := rfl
    have hcast : (u : ℝ) = (r₁ : ℝ) - r₂ := by
      rw [hsum']
      push_cast
      ring
    rw [hη, hcast]
    have hs2 : δ * (L : ℝ) ^ 2 = s + s := by
      rw [hsdef]
      ring
    have h₁ := abs_le.1 hd₁
    have h₂ := abs_le.1 hd₂
    simp only [hw₁] at h₁
    rw [abs_le, hs2]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  -- the union over the sites
  have hcard : (Q.card : ℝ) ≤ 2 ^ d * (L : ℝ) ^ d := by
    have : Q.card ≤ (2 * L) ^ d := by
      rw [hQ]
      unfold StoredChips.centred
      rw [Fintype.card_piFinset]
      refine le_trans (Finset.prod_le_prod (g := fun _ => 2 * L) fun i _ => ?_) (by simp)
      rw [Int.card_Ioo]
      omega
    have h' : (Q.card : ℝ) ≤ (((2 * L) ^ d : ℕ) : ℝ) := by exact_mod_cast this
    rw [← mul_pow]
    exact_mod_cast h'
  have hfinal : (Q.card : ℝ≥0∞) * β + (Q.card : ℝ≥0∞) * β
      ≤ ENNReal.ofReal (4 * 2 ^ d * M / (L : ℝ) ^ N) := by
    have h₀ : (0 : ℝ) ≤ 2 * Real.exp (-(c' * L)) := by positivity
    rw [hβdef, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) h₀)
        (mul_nonneg (Nat.cast_nonneg _) h₀)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLN : (0 : ℝ) < (L : ℝ) ^ N := by positivity
    rw [le_div_iff₀ hLN]
    have h₁ := mul_le_mul_of_nonneg_right hcard h₀
    have h₂ := hM L
    rw [pow_add] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 4 * 2 ^ d by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h₁ hLN.le]
  refine le_trans (measure_mono hsub) (le_trans ?_ hfinal)
  refine le_trans (measure_union_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (measure_union_le _ _) ?_
    rw [hzero, zero_add]
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun y hy => hfirst y hy) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  · refine le_trans (measure_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun y hy => hsecond y hy) ?_
    rw [Finset.sum_const, nsmul_eq_mul]

end HeightStacks.Threshold
