import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.Variance.Analytic

/-!
The bound at all inputs, and the paths and the gluing for two and three successive maps.

The paths and the gluing are deduced on the laws themselves. The cut rule holds at all rational
exterior inputs at once; a real input pair is approached from strictly below by rational pairs, and
the cut positions and the path derivatives there have convergent subsequences. Semicontinuity,
monotonicity in the opposite input and the smallness of positive increases then give all the
inequalities in the limit. The bound at all inputs is the measure of an analytic set.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

attribute [local irreducible] MapData.ev glue

/-- Positive increases of both responses are uniformly small on compact sets. -/
private def LawPathsPiece_Rise (d : MapData) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ w w' : ℝ × ℝ, |w.1| ≤ M → |w.2| ≤ M → |w'.1| ≤ M → |w'.2| ≤ M → w ≤ w' →
      w'.1 - w.1 ≤ δ → w'.2 - w.2 ≤ δ →
      (d.ev w'.1 w'.2).1 - (d.ev w.1 w.2).1 ≤ ε ∧ (d.ev w'.1 w'.2).2 - (d.ev w.1 w.2).2 ≤ ε

/-- The properties of one map that are used. -/
private structure LawPathsPiece_Good (d : MapData) : Prop where
  usc1 : UpperSemicontinuous fun p : ℝ × ℝ => (d.ev p.1 p.2).1
  usc2 : UpperSemicontinuous fun p : ℝ × ℝ => (d.ev p.1 p.2).2
  anti1 : ∀ a c c' : ℝ, c ≤ c' → (d.ev a c').1 ≤ (d.ev a c).1
  anti2 : ∀ c a a' : ℝ, a ≤ a' → (d.ev a' c).2 ≤ (d.ev a c).2
  rise : LawPathsPiece_Rise d
  leftA : ∀ a c : ℝ, Tendsto (fun a' => d.ev a' c) (𝓝[<] a) (𝓝 (d.ev a c))
  leftC : ∀ a c : ℝ, Tendsto (fun c' => d.ev a c') (𝓝[<] c) (𝓝 (d.ev a c))

/-- The properties of a joined map `D` of `d` and `e` that are used. -/
private structure LawPathsPiece_Pair (d e D : MapData) : Prop where
  below : ∀ a c : ℝ, Tendsto (fun n => D.ev (below a n) (below c n)) atTop (𝓝 (D.ev a c))
  cut : ∀ a c : ℚ, ∃ r : ℝ, IsGLB {s : ℝ | 0 ≤ (d.ev a s).2 + (e.ev s c).1} r ∧
    (d.ev a r).2 + (e.ev r c).1 = 0 ∧ D.ev a c = ((d.ev a r).1, (e.ev r c).2)

private lemma LawPathsPiece_usc_le {f : ℝ × ℝ → ℝ} (hf : UpperSemicontinuous f) {w : ℝ × ℝ}
    {v : ℝ} {u : ℕ → ℝ × ℝ} (hu : Tendsto u atTop (𝓝 w))
    (hv : Tendsto (fun n => f (u n)) atTop (𝓝 v)) : v ≤ f w := by
  by_contra h
  push Not at h
  obtain ⟨y, hy1, hy2⟩ := exists_between h
  obtain ⟨n, h1, h2⟩ :=
    ((hu.eventually (hf w y hy1)).and (hv.eventually (eventually_gt_nhds hy2))).exists
  exact lt_asymm h1 h2

/-- What the limit of the values of a map along a convergent sequence of inputs says about the
map at the limit point. -/
private lemma LawPathsPiece_lim {d : MapData} (hd : LawPathsPiece_Good d) {w v : ℝ × ℝ}
    {u : ℕ → ℝ × ℝ} (hu : Tendsto u atTop (𝓝 w))
    (hv : Tendsto (fun n => d.ev (u n).1 (u n).2) atTop (𝓝 v)) :
    v.1 ≤ (d.ev w.1 w.2).1 ∧ AboveLe (fun z => (d.ev z.1 z.2).1) w v.1 ∧
    v.2 ≤ (d.ev w.1 w.2).2 ∧ AboveLe (fun z => (d.ev z.1 z.2).2) w v.2 := by
  have key : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝[Ioi w.1 ×ˢ Ioi w.2] w,
      (d.ev z.1 z.2).1 ≤ v.1 + ε ∧ (d.ev z.1 z.2).2 ≤ v.2 + ε := by
    intro ε hε
    obtain ⟨δ, δpos, hδ⟩ := hd.rise (|w.1| + |w.2| + 2) ε hε
    set ρ : ℝ := min (δ / 2) 1 with hρ
    have ρpos : 0 < ρ := lt_min (by linarith) one_pos
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    have hρ2 : ρ ≤ δ / 2 := min_le_left _ _
    have box : ∀ x y : ℝ, |x - y| < ρ → |y| ≤ |w.1| + |w.2| + 1 →
        |x| ≤ |w.1| + |w.2| + 2 := by
      intro x y h1 h2
      have := abs_sub_abs_le_abs_sub x y
      linarith
    have h0 : ∀ᶠ z in 𝓝[Ioi w.1 ×ˢ Ioi w.2] w, z ∈ Ioi w.1 ×ˢ Ioi w.2 ∧ dist z w < ρ :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds w ρpos))
    filter_upwards [h0] with z ⟨hz, hzw⟩
    obtain ⟨hz1 : w.1 < z.1, hz2 : w.2 < z.2⟩ := hz
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzw
    have hz1' : z.1 - w.1 < ρ := (le_abs_self _).trans_lt hzw.1
    have hz2' : z.2 - w.2 < ρ := (le_abs_self _).trans_lt hzw.2
    have near : ∀ᶠ n in atTop, dist (u n) w < min ρ (min (z.1 - w.1) (z.2 - w.2)) :=
      hu.eventually (Metric.ball_mem_nhds w
        (lt_min ρpos (lt_min (by linarith) (by linarith))))
    have both : ∀ᶠ n in atTop, (d.ev z.1 z.2).1 ≤ (d.ev (u n).1 (u n).2).1 + ε ∧
        (d.ev z.1 z.2).2 ≤ (d.ev (u n).1 (u n).2).2 + ε := by
      filter_upwards [near] with n hn
      simp only [lt_min_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hn
      obtain ⟨⟨n1, n2⟩, ⟨n3, _⟩, ⟨_, n4⟩⟩ := hn
      obtain ⟨a1, _⟩ := abs_lt.1 n1
      obtain ⟨a2, _⟩ := abs_lt.1 n2
      have le1 : (u n).1 ≤ z.1 := by linarith [(abs_lt.1 n3).2]
      have le2 : (u n).2 ≤ z.2 := by linarith [(abs_lt.1 n4).2]
      have hw1 : |w.1| ≤ |w.1| + |w.2| + 1 := by linarith [abs_nonneg w.2]
      have hw2 : |w.2| ≤ |w.1| + |w.2| + 1 := by linarith [abs_nonneg w.1]
      have b1 := box _ _ n1 hw1
      have b2 := box _ _ n2 hw2
      have b3 := box _ _ hzw.1 hw1
      have b4 := box _ _ hzw.2 hw2
      constructor
      · have h1 := (hδ (u n) (z.1, (u n).2) b1 b2 b3 b2 ⟨le1, le_refl _⟩
          (show z.1 - (u n).1 ≤ δ by linarith)
          (show (u n).2 - (u n).2 ≤ δ by linarith)).1
        have h2 := hd.anti1 z.1 (u n).2 z.2 le2
        simp only at h1
        linarith
      · have h1 := (hδ (u n) ((u n).1, z.2) b1 b2 b1 b4 ⟨le_refl _, le2⟩
          (show (u n).1 - (u n).1 ≤ δ by linarith)
          (show z.2 - (u n).2 ≤ δ by linarith)).2
        have h2 := hd.anti2 z.2 (u n).1 z.1 le1
        simp only at h1
        linarith
    constructor
    · exact ge_of_tendsto (hv.fst_nhds.add_const ε) (both.mono fun n h => h.1)
    · exact ge_of_tendsto (hv.snd_nhds.add_const ε) (both.mono fun n h => h.2)
  exact ⟨LawPathsPiece_usc_le hd.usc1 hu hv.fst_nhds, fun ε hε => (key ε hε).mono fun _ h => h.1,
    LawPathsPiece_usc_le hd.usc2 hu hv.snd_nhds, fun ε hε => (key ε hε).mono fun _ h => h.2⟩

/-- The cut position and the path derivative of two maps, as limits from strictly below, with a
bound on every box of inputs. -/
private lemma LawPathsPiece_two {d e D : MapData} (hB : BelowStmt) (hd : LawPathsPiece_Good d)
    (he : LawPathsPiece_Good e) (h : LawPathsPiece_Pair d e D) (A : ℝ) :
    ∃ B : ℝ, ∀ a c : ℝ, |a| ≤ A → |c| ≤ A → ∃ r t : ℝ, |r| ≤ B ∧ |t| ≤ B ∧
      ∃ α ρ γ : ℕ → ℝ, (∀ n, α n < a) ∧ (∀ n, γ n < c) ∧ Tendsto α atTop (𝓝 a) ∧
        Tendsto γ atTop (𝓝 c) ∧ Tendsto ρ atTop (𝓝 r) ∧
        Tendsto (fun n => d.ev (α n) (ρ n)) atTop (𝓝 ((D.ev a c).1, t)) ∧
        Tendsto (fun n => e.ev (ρ n) (γ n)) atTop (𝓝 (-t, (D.ev a c).2)) := by
  obtain ⟨q, hq⟩ := exists_rat_gt (|A| + 1)
  obtain ⟨R0, g0, _, _⟩ := h.cut (-q) (-q)
  obtain ⟨R1, _, z1, _⟩ := h.cut q q
  have cutb : ∀ x y : ℚ, -q ≤ x → x ≤ q → -q ≤ y → y ≤ q → ∀ r : ℝ,
      IsGLB {s : ℝ | 0 ≤ (d.ev x s).2 + (e.ev s y).1} r → r ∈ Icc R0 R1 := by
    intro x y hx0 hx1 hy0 hy1 r hr
    constructor
    · refine hr.2 fun s hs => g0.1 ?_
      have h1 := hd.anti2 s ((-q : ℚ) : ℝ) x (by exact_mod_cast hx0)
      have h2 := he.anti1 s ((-q : ℚ) : ℝ) y (by exact_mod_cast hy0)
      exact le_trans hs (add_le_add h1 h2)
    · refine hr.1 ?_
      have h1 := hd.anti2 R1 x (q : ℝ) (by exact_mod_cast hx1)
      have h2 := he.anti1 R1 y (q : ℝ) (by exact_mod_cast hy1)
      show 0 ≤ (d.ev x R1).2 + (e.ev R1 y).1
      linarith
  have bd2 : UpperSemicontinuousOn (fun p : ℝ × ℝ => (d.ev p.1 p.2).2)
      (Icc (-(q : ℝ)) q ×ˢ Icc R0 R1) := hd.usc2.upperSemicontinuousOn _
  have bd1 : UpperSemicontinuousOn (fun p : ℝ × ℝ => (e.ev p.1 p.2).1)
      (Icc R0 R1 ×ˢ Icc (-(q : ℝ)) q) := he.usc1.upperSemicontinuousOn _
  obtain ⟨M1, hM1⟩ := bd2.bddAbove_of_isCompact (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M2, hM2⟩ := bd1.bddAbove_of_isCompact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨max (max |R0| |R1|) (max |M1| |M2|), fun a c ha hc => ?_⟩
  have range : ∀ a : ℝ, |a| ≤ A → ∀ n, -q ≤ below a n ∧ below a n ≤ q := by
    intro a ha n
    have h1 : |a| ≤ |A| := ha.trans (le_abs_self A)
    have h2 := abs_le.1 h1
    have h0 : a - 1 ≤ (below a 0 : ℝ) := by
      simp only [below, pow_zero, mul_one, div_one]
      push_cast
      linarith [Int.le_ceil a]
    have h3 : (below a 0 : ℝ) ≤ below a n := by exact_mod_cast (hB a).2.1 (Nat.zero_le n)
    have h4 := (hB a).1 n
    constructor
    · have : ((-q : ℚ) : ℝ) ≤ (below a n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have : (below a n : ℝ) ≤ (q : ℝ) := by linarith
      exact_mod_cast this
  have hcut := fun n => h.cut (below a n) (below c n)
  choose ρ hglb hz hD using hcut
  have hρ : ∀ n, ρ n ∈ Icc R0 R1 := fun n =>
    cutb _ _ (range a ha n).1 (range a ha n).2 (range c hc n).1 (range c hc n).2 _ (hglb n)
  set τ : ℕ → ℝ := fun n => (d.ev (below a n) (ρ n)).2 with hτ
  have castq : ∀ (a : ℝ), |a| ≤ A → ∀ n, (below a n : ℝ) ∈ Icc (-(q : ℝ)) q := fun a ha n =>
    ⟨by exact_mod_cast (range a ha n).1, by exact_mod_cast (range a ha n).2⟩
  have hτb : ∀ n, τ n ∈ Icc (-M2) M1 := by
    intro n
    have u1 : τ n ≤ M1 :=
      hM1 ⟨(((below a n : ℚ) : ℝ), ρ n), ⟨castq a ha n, hρ n⟩, rfl⟩
    have u2 : (e.ev (ρ n) (below c n)).1 ≤ M2 :=
      hM2 ⟨(ρ n, ((below c n : ℚ) : ℝ)), ⟨hρ n, castq c hc n⟩, rfl⟩
    have hsum : τ n + (e.ev (ρ n) (below c n)).1 = 0 := hz n
    exact ⟨by linarith, u1⟩
  have hmem : ∀ n, (ρ n, τ n) ∈ Icc R0 R1 ×ˢ Icc (-M2) M1 := fun n => ⟨hρ n, hτb n⟩
  obtain ⟨⟨r, t⟩, hrt, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hr : Tendsto (fun n => ρ (φ n)) atTop (𝓝 r) := hlim.fst_nhds
  have ht : Tendsto (fun n => τ (φ n)) atTop (𝓝 t) := hlim.snd_nhds
  have hDl : Tendsto (fun n => D.ev (below a (φ n)) (below c (φ n))) atTop (𝓝 (D.ev a c)) :=
    (h.below a c).comp hφ.tendsto_atTop
  refine ⟨r, t, ?_, ?_, fun n => below a (φ n), fun n => ρ (φ n), fun n => below c (φ n),
    fun n => (hB a).1 (φ n), fun n => (hB c).1 (φ n), (hB a).2.2.comp hφ.tendsto_atTop,
    (hB c).2.2.comp hφ.tendsto_atTop, hr, ?_, ?_⟩
  · have h1 : |r| ≤ max |R0| |R1| := abs_le_max_abs_abs hrt.1.1 hrt.1.2
    exact h1.trans (le_max_left _ _)
  · have h1 : |t| ≤ max |-M2| |M1| := abs_le_max_abs_abs hrt.2.1 hrt.2.2
    rw [abs_neg, max_comm] at h1
    exact h1.trans (le_max_right _ _)
  · refine (hDl.fst_nhds.prodMk_nhds ht).congr fun n => ?_
    have e := congrArg Prod.fst (hD (φ n))
    exact Prod.ext e rfl
  · refine (ht.neg.prodMk_nhds hDl.snd_nhds).congr fun n => ?_
    have hsum : τ (φ n) + (e.ev (ρ (φ n)) (below c (φ n))).1 = 0 := hz (φ n)
    have k := congrArg Prod.snd (hD (φ n))
    have k' : -τ (φ n) = (e.ev (ρ (φ n)) (below c (φ n))).1 := by linarith
    exact Prod.ext k' k

/-- A cut position and a path derivative for two maps at every real input pair. -/
private lemma LawPathsPiece_path2 {d e D : MapData} (hB : BelowStmt) (hd : LawPathsPiece_Good d)
    (he : LawPathsPiece_Good e) (h : LawPathsPiece_Pair d e D) (a c : ℝ) : ∃ r s : ℝ,
    (D.ev a c).1 ≤ (d.ev a r).1 ∧
    AboveLe (fun w => (d.ev w.1 w.2).1) (a, r) (D.ev a c).1 ∧
    s ≤ (d.ev a r).2 ∧ AboveLe (fun w => (d.ev w.1 w.2).2) (a, r) s ∧
    -s ≤ (e.ev r c).1 ∧ AboveLe (fun w => (e.ev w.1 w.2).1) (r, c) (-s) ∧
    (D.ev a c).2 ≤ (e.ev r c).2 ∧
    AboveLe (fun w => (e.ev w.1 w.2).2) (r, c) (D.ev a c).2 := by
  obtain ⟨B, hB'⟩ := LawPathsPiece_two hB hd he h (max |a| |c|)
  obtain ⟨r, s, _, _, α, ρ, γ, _, _, hα, hγ, hρ, h1, h2⟩ :=
    hB' a c (le_max_left _ _) (le_max_right _ _)
  have l1 := LawPathsPiece_lim hd (u := fun n => (α n, ρ n)) (w := (a, r)) (hα.prodMk_nhds hρ) h1
  have l2 := LawPathsPiece_lim he (u := fun n => (ρ n, γ n)) (w := (r, c)) (hρ.prodMk_nhds hγ) h2
  exact ⟨r, s, l1.1, l1.2.1, l1.2.2.1, l1.2.2.2, l2.1, l2.2.1, l2.2.2.1, l2.2.2.2⟩

/-- Cut positions and path derivatives for three maps at every real input pair. -/
private lemma LawPathsPiece_path3 {d1 d2 d3 E D : MapData} (hB : BelowStmt)
    (g1 : LawPathsPiece_Good d1) (g2 : LawPathsPiece_Good d2) (g3 : LawPathsPiece_Good d3)
    (gE : LawPathsPiece_Good E) (h1 : LawPathsPiece_Pair d1 E D)
    (h2 : LawPathsPiece_Pair d2 d3 E) (a c : ℝ) : ∃ r z s s' : ℝ,
    (D.ev a c).1 ≤ (d1.ev a r).1 ∧ AboveLe (fun w => (d1.ev w.1 w.2).1) (a, r) (D.ev a c).1 ∧
    s ≤ (d1.ev a r).2 ∧ AboveLe (fun w => (d1.ev w.1 w.2).2) (a, r) s ∧
    -s ≤ (d2.ev r z).1 ∧ AboveLe (fun w => (d2.ev w.1 w.2).1) (r, z) (-s) ∧
    s' ≤ (d2.ev r z).2 ∧ AboveLe (fun w => (d2.ev w.1 w.2).2) (r, z) s' ∧
    -s' ≤ (d3.ev z c).1 ∧ AboveLe (fun w => (d3.ev w.1 w.2).1) (z, c) (-s') ∧
    (D.ev a c).2 ≤ (d3.ev z c).2 ∧ AboveLe (fun w => (d3.ev w.1 w.2).2) (z, c) (D.ev a c).2 := by
  obtain ⟨B1, hB1⟩ := LawPathsPiece_two hB g1 gE h1 (max |a| |c|)
  obtain ⟨r, s, _, _, α, ρ, γ, _, _, hα, hγ, hρ, k1, k2⟩ :=
    hB1 a c (le_max_left _ _) (le_max_right _ _)
  -- a tail on which the second cut has inputs in one box
  have ev : ∀ᶠ n in atTop, |ρ n| ≤ max (|r| + 1) (|c| + 1) ∧ |γ n| ≤ max (|r| + 1) (|c| + 1) := by
    have e1 : ∀ᶠ n in atTop, |ρ n| < |r| + 1 :=
      hρ.abs.eventually (eventually_lt_nhds (lt_add_one _))
    have e2 : ∀ᶠ n in atTop, |γ n| < |c| + 1 :=
      hγ.abs.eventually (eventually_lt_nhds (lt_add_one _))
    filter_upwards [e1, e2] with n n1 n2
    exact ⟨n1.le.trans (le_max_left _ _), n2.le.trans (le_max_right _ _)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  obtain ⟨B, hB2⟩ := LawPathsPiece_two hB g2 g3 h2 (max (|r| + 1) (|c| + 1))
  have shift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have pick : ∀ n : ℕ, ∃ z s' β ζ g : ℝ, |z| ≤ B ∧ |s'| ≤ B ∧
      dist (ρ (n + N)) β ≤ 1 / ((n : ℝ) + 1) ∧ dist z ζ ≤ 1 / ((n : ℝ) + 1) ∧
      dist (γ (n + N)) g ≤ 1 / ((n : ℝ) + 1) ∧
      dist (d1.ev (α (n + N)) (ρ (n + N))) (d1.ev (α (n + N)) β) ≤ 1 / ((n : ℝ) + 1) ∧
      dist ((E.ev (ρ (n + N)) (γ (n + N))).1, s') (d2.ev β ζ) ≤ 1 / ((n : ℝ) + 1) ∧
      dist (-s', (E.ev (ρ (n + N)) (γ (n + N))).2) (d3.ev ζ g) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hm := hN (n + N) (Nat.le_add_left _ _)
    obtain ⟨z, s', hz, hs', β, ζ, g, βlt, _, hβ, hg, hζ, m1, m2⟩ :=
      hB2 (ρ (n + N)) (γ (n + N)) hm.1 hm.2
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hβ' : Tendsto β atTop (𝓝[<] ρ (n + N)) :=
      tendsto_nhdsWithin_iff.2 ⟨hβ, Eventually.of_forall βlt⟩
    have m0 := (g1.leftC (α (n + N)) (ρ (n + N))).comp hβ'
    have near : ∀ {X : Type} [PseudoMetricSpace X] {f : ℕ → X} {x : X},
        Tendsto f atTop (𝓝 x) → ∀ᶠ k in atTop, dist x (f k) ≤ 1 / ((n : ℝ) + 1) := by
      intro X _ f x hf
      filter_upwards [hf.eventually (Metric.closedBall_mem_nhds x hε)] with k hk
      rw [dist_comm]
      exact hk
    obtain ⟨k, c1, c2, c3, c4, c5, c6⟩ := ((near hβ).and ((near hζ).and ((near hg).and
      ((near m0).and ((near m1).and (near m2)))))).exists
    exact ⟨z, s', β k, ζ k, g k, hz, hs', c1, c2, c3, c4, c5, c6⟩
  choose z s' β ζ g hz hs' c1 c2 c3 c4 c5 c6 using pick
  have hmem : ∀ n, (z n, s' n) ∈ Icc (-B) B ×ˢ Icc (-B) B := fun n =>
    ⟨abs_le.1 (hz n), abs_le.1 (hs' n)⟩
  obtain ⟨⟨z0, s0⟩, _, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hz0 : Tendsto (fun n => z (φ n)) atTop (𝓝 z0) := hlim.fst_nhds
  have hs0 : Tendsto (fun n => s' (φ n)) atTop (𝓝 s0) := hlim.snd_nhds
  have hψ : Tendsto (fun n => φ n + N) atTop atTop := shift.comp hφ.tendsto_atTop
  have small : ∀ {f : ℕ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ 1 / ((n : ℝ) + 1)) →
      Tendsto (fun n => f (φ n)) atTop (𝓝 0) := fun {f} h0 h1 =>
    (squeeze_zero h0 h1 tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hα' : Tendsto (fun n => α (φ n + N)) atTop (𝓝 a) := hα.comp hψ
  have hρ' : Tendsto (fun n => ρ (φ n + N)) atTop (𝓝 r) := hρ.comp hψ
  have hβ' : Tendsto (fun n => β (φ n)) atTop (𝓝 r) :=
    hρ'.congr_dist (small (fun _ => dist_nonneg) c1)
  have hζ' : Tendsto (fun n => ζ (φ n)) atTop (𝓝 z0) :=
    hz0.congr_dist (small (fun _ => dist_nonneg) c2)
  have hg' : Tendsto (fun n => g (φ n)) atTop (𝓝 c) :=
    (hγ.comp hψ).congr_dist (small (fun _ => dist_nonneg) c3)
  have v1 : Tendsto (fun n => d1.ev (α (φ n + N)) (β (φ n))) atTop (𝓝 ((D.ev a c).1, s)) :=
    (k1.comp hψ).congr_dist (small (fun _ => dist_nonneg) c4)
  have kE : Tendsto (fun n => E.ev (ρ (φ n + N)) (γ (φ n + N))) atTop
      (𝓝 (-s, (D.ev a c).2)) := k2.comp hψ
  have v2 : Tendsto (fun n => d2.ev (β (φ n)) (ζ (φ n))) atTop (𝓝 (-s, s0)) :=
    (kE.fst_nhds.prodMk_nhds hs0).congr_dist (small (fun _ => dist_nonneg) c5)
  have v3 : Tendsto (fun n => d3.ev (ζ (φ n)) (g (φ n))) atTop (𝓝 (-s0, (D.ev a c).2)) :=
    (hs0.neg.prodMk_nhds kE.snd_nhds).congr_dist (small (fun _ => dist_nonneg) c6)
  have l1 := LawPathsPiece_lim g1 (u := fun n => (α (φ n + N), β (φ n))) (w := (a, r))
    (hα'.prodMk_nhds hβ') v1
  have l2 := LawPathsPiece_lim g2 (u := fun n => (β (φ n), ζ (φ n))) (w := (r, z0))
    (hβ'.prodMk_nhds hζ') v2
  have l3 := LawPathsPiece_lim g3 (u := fun n => (ζ (φ n), g (φ n))) (w := (z0, c))
    (hζ'.prodMk_nhds hg') v3
  exact ⟨r, z0, s, s0, l1.1, l1.2.1, l1.2.2.1, l1.2.2.2, l2.1, l2.2.1, l2.2.2.1, l2.2.2.2,
    l3.1, l3.2.1, l3.2.2.1, l3.2.2.2⟩

/-- The gluing inequalities for two maps at every input pair and every cut input. -/
private lemma LawPathsPiece_glue {d e D : MapData} (hB : BelowStmt) (hd : LawPathsPiece_Good d)
    (he : LawPathsPiece_Good e) (h : LawPathsPiece_Pair d e D) (a c r : ℝ)
    (hr : 0 < (d.ev a r).2 + (e.ev r c).1) :
    (d.ev a r).1 ≤ (D.ev a c).1 ∧ (e.ev r c).2 ≤ (D.ev a c).2 := by
  have hcut := fun n => h.cut (below a n) (below c n)
  choose ρ hglb _ hD using hcut
  have hle : ∀ n, ρ n ≤ r := by
    intro n
    refine (hglb n).1 ?_
    have h1 := hd.anti2 r (below a n : ℝ) a ((hB a).1 n).le
    have h2 := he.anti1 r (below c n : ℝ) c ((hB c).1 n).le
    show 0 ≤ (d.ev (below a n) r).2 + (e.ev r (below c n)).1
    linarith
  have ha : Tendsto (fun n => (below a n : ℝ)) atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.2 ⟨(hB a).2.2, Eventually.of_forall (hB a).1⟩
  have hc : Tendsto (fun n => (below c n : ℝ)) atTop (𝓝[<] c) :=
    tendsto_nhdsWithin_iff.2 ⟨(hB c).2.2, Eventually.of_forall (hB c).1⟩
  have l1 := ((hd.leftA a r).comp ha).fst_nhds
  have l2 := ((he.leftC r c).comp hc).snd_nhds
  have hDl := h.below a c
  constructor
  · refine le_of_tendsto_of_tendsto' l1 hDl.fst_nhds fun n => ?_
    have h1 := hd.anti1 (below a n : ℝ) (ρ n) r (hle n)
    have h2 := congrArg Prod.fst (hD n)
    exact h1.trans h2.ge
  · refine le_of_tendsto_of_tendsto' l2 hDl.snd_nhds fun n => ?_
    have h1 := he.anti2 (below c n : ℝ) (ρ n) r (hle n)
    have h2 := congrArg Prod.snd (hD n)
    exact h1.trans h2.ge

/-! ### The properties on the laws -/

private lemma LawPathsPiece_ev (hE : EvMeasurableStmt) {α : Type*} [MeasurableSpace α]
    {f : α → MapData} {g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => (f x).ev (g x) (h x) :=
  Measurable.comp (g := fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2)
    (f := fun x => (f x, (g x, h x))) hE (hf.prodMk (hg.prodMk hh))

/-- Uniformly small positive increases pass to the law. -/
private lemma LawPathsPiece_rise (hE : EvMeasurableStmt) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → MapData} (hg : AEMeasurable g P)
    (h : ∀ᵐ ω ∂P, LawPathsPiece_Rise (g ω)) : ∀ᵐ d ∂P.map g, LawPathsPiece_Rise d := by
  set B : Set (MapData × (ℚ × ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ)))) :=
    {z | 0 < (z.2.2.1 : ℝ) ∧ ∀ n : ℕ,
      |(z.2.2.2 n).1.1| ≤ (z.2.1 : ℝ) ∧ |(z.2.2.2 n).1.2| ≤ (z.2.1 : ℝ) ∧
      |(z.2.2.2 n).2.1| ≤ (z.2.1 : ℝ) ∧ |(z.2.2.2 n).2.2| ≤ (z.2.1 : ℝ) ∧
      (z.2.2.2 n).1.1 ≤ (z.2.2.2 n).2.1 ∧ (z.2.2.2 n).1.2 ≤ (z.2.2.2 n).2.2 ∧
      (z.2.2.2 n).2.1 - (z.2.2.2 n).1.1 ≤ 1 / ((n : ℝ) + 1) ∧
      (z.2.2.2 n).2.2 - (z.2.2.2 n).1.2 ≤ 1 / ((n : ℝ) + 1) ∧
      ((z.2.2.1 : ℝ) < (z.1.ev (z.2.2.2 n).2.1 (z.2.2.2 n).2.2).1
          - (z.1.ev (z.2.2.2 n).1.1 (z.2.2.2 n).1.2).1 ∨
        (z.2.2.1 : ℝ) < (z.1.ev (z.2.2.2 n).2.1 (z.2.2.2 n).2.2).2
          - (z.1.ev (z.2.2.2 n).1.1 (z.2.2.2 n).1.2).2)} with hBdef
  have hBm : MeasurableSet B := by
    have cast : Measurable fun q : ℚ => (q : ℝ) := measurable_of_countable _
    have hM : Measurable fun z : MapData × (ℚ × ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ))) => (z.2.1 : ℝ) :=
      cast.comp measurable_snd.fst
    have hε : Measurable fun z : MapData × (ℚ × ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ))) =>
        (z.2.2.1 : ℝ) := cast.comp measurable_snd.snd.fst
    have hw : ∀ n : ℕ, Measurable fun z : MapData × (ℚ × ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ))) =>
        z.2.2.2 n := fun n => (measurable_pi_apply n).comp measurable_snd.snd.snd
    refine measurableSet_setOfPred.2 ((measurable_const.lt hε).and (Measurable.forall fun n => ?_))
    have m11 := (hw n).fst.fst
    have m12 := (hw n).fst.snd
    have m21 := (hw n).snd.fst
    have m22 := (hw n).snd.snd
    have v1 := LawPathsPiece_ev hE measurable_fst m11 m12
    have v2 := LawPathsPiece_ev hE measurable_fst m21 m22
    have le : ∀ {f g : MapData × (ℚ × ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ))) → ℝ},
        Measurable f → Measurable g → Measurable fun z => f z ≤ g z := fun {f g} hf hg =>
      measurableSet_setOfPred.1 (measurableSet_le hf hg)
    exact (le m11.abs hM).and ((le m12.abs hM).and ((le m21.abs hM).and ((le m22.abs hM).and
      ((le m11 m21).and ((le m12 m22).and ((le (m21.sub m11) measurable_const).and
      ((le (m22.sub m12) measurable_const).and
      ((hε.lt (v2.fst.sub v1.fst)).or (hε.lt (v2.snd.sub v1.snd))))))))))
  have hbad : ∀ᵐ ω ∂P, ∀ w, (g ω, w) ∉ B := by
    filter_upwards [h] with ω hω
    rintro ⟨M, ε, w⟩ ⟨h1, h2⟩
    obtain ⟨δ, δpos, hδ⟩ := hω (M : ℝ) (ε : ℝ) h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt δpos
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h2 n
    have := hδ (w n).1 (w n).2 a1 a2 a3 a4 ⟨a5, a6⟩ (a7.trans hn.le) (a8.trans hn.le)
    rcases a9 with a9 | a9
    · exact this.1.not_gt a9
    · exact this.2.not_gt a9
  have s1 : StandardBorelSpace ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have s2 : StandardBorelSpace (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
  have s3 : StandardBorelSpace (ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ))) := inferInstance
  have s4 : StandardBorelSpace (ℚ × ℚ × (ℕ → (ℝ × ℝ) × (ℝ × ℝ))) := inferInstance
  filter_upwards [Lib_Analytic_ae_map hg hBm hbad] with d hd
  intro M ε hε
  obtain ⟨M', hM'⟩ := exists_rat_gt M
  obtain ⟨ε', hε'0, hε'⟩ := exists_rat_btwn hε
  by_contra hcon
  have hfreq : ∀ n : ℕ, ∃ p : (ℝ × ℝ) × (ℝ × ℝ),
      |p.1.1| ≤ (M' : ℝ) ∧ |p.1.2| ≤ (M' : ℝ) ∧ |p.2.1| ≤ (M' : ℝ) ∧ |p.2.2| ≤ (M' : ℝ) ∧
      p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ p.2.1 - p.1.1 ≤ 1 / ((n : ℝ) + 1) ∧
      p.2.2 - p.1.2 ≤ 1 / ((n : ℝ) + 1) ∧
      ((ε' : ℝ) < (d.ev p.2.1 p.2.2).1 - (d.ev p.1.1 p.1.2).1 ∨
        (ε' : ℝ) < (d.ev p.2.1 p.2.2).2 - (d.ev p.1.1 p.1.2).2) := by
    intro n
    by_contra hn
    refine hcon ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat,
      fun w w' b1 b2 b3 b4 hle s1 s2 => ?_⟩
    by_contra hbig
    refine hn ⟨(w, w'), b1.trans hM'.le, b2.trans hM'.le, b3.trans hM'.le, b4.trans hM'.le,
      hle.1, hle.2, s1, s2, ?_⟩
    rcases not_and_or.1 hbig with hb | hb
    · exact Or.inl (hε'.trans (not_le.1 hb))
    · exact Or.inr (hε'.trans (not_le.1 hb))
  choose p hp using hfreq
  exact hd (M', ε', p) ⟨hε'0, hp⟩

private lemma LawPathsPiece_toFirst {Z : Type*} [TopologicalSpace Z] {f : ℝ × ℝ → Z} {t : ℝ × ℝ}
    (h : Tendsto (fun a => f (a, t.2)) (𝓝[<] t.1) (𝓝 (f t))) :
    Tendsto f (𝓝[{x | x.2 = t.2 ∧ x.1 < t.1}] t) (𝓝 (f t)) := by
  have h1 : Tendsto Prod.fst (𝓝[{x : ℝ × ℝ | x.2 = t.2 ∧ x.1 < t.1}] t) (𝓝[<] t.1) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => hx.2⟩
  refine (h.comp h1).congr' (eventually_mem_nhdsWithin.mono fun x hx => ?_)
  show f (x.1, t.2) = f x
  rw [← hx.1]

private lemma LawPathsPiece_toSecond {Z : Type*} [TopologicalSpace Z] {f : ℝ × ℝ → Z} {t : ℝ × ℝ}
    (h : Tendsto (fun c => f (t.1, c)) (𝓝[<] t.2) (𝓝 (f t))) :
    Tendsto f (𝓝[{x | x.1 = t.1 ∧ x.2 < t.2}] t) (𝓝 (f t)) := by
  have h1 : Tendsto Prod.snd (𝓝[{x : ℝ × ℝ | x.1 = t.1 ∧ x.2 < t.2}] t) (𝓝[<] t.2) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => hx.2⟩
  refine (h.comp h1).congr' (eventually_mem_nhdsWithin.mono fun x hx => ?_)
  show f (t.1, x.2) = f x
  rw [← hx.1]

private lemma LawPathsPiece_ofFirst {Z : Type*} [TopologicalSpace Z] {f : ℝ × ℝ → Z} {a c : ℝ}
    (h : Tendsto f (𝓝[{x | x.2 = c ∧ x.1 < a}] (a, c)) (𝓝 (f (a, c)))) :
    Tendsto (fun a' => f (a', c)) (𝓝[<] a) (𝓝 (f (a, c))) := by
  have k : Tendsto (fun a' : ℝ => (a', c)) (𝓝[<] a) (𝓝[{x | x.2 = c ∧ x.1 < a}] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
        eventually_mem_nhdsWithin.mono fun _ hx => ⟨rfl, hx⟩⟩
  exact h.comp k

private lemma LawPathsPiece_ofSecond {Z : Type*} [TopologicalSpace Z] {f : ℝ × ℝ → Z} {a c : ℝ}
    (h : Tendsto f (𝓝[{x | x.1 = a ∧ x.2 < c}] (a, c)) (𝓝 (f (a, c)))) :
    Tendsto (fun c' => f (a, c')) (𝓝[<] c) (𝓝 (f (a, c))) := by
  have k : Tendsto (fun c' : ℝ => (a, c')) (𝓝[<] c) (𝓝[{x | x.1 = a ∧ x.2 < c}] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds),
        eventually_mem_nhdsWithin.mono fun _ hx => ⟨rfl, hx⟩⟩
  exact h.comp k

/-- Every map has the properties used, under its law. -/
private lemma LawPathsPiece_good (hE : EvMeasurableStmt) (hD : DataStmt) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hfam : RowFamily P F G Real.sqrt 1)
    (hL : Laws (mapLaw P F G)) (l : ℚ) (hl : 0 < l) :
    ∀ᵐ d ∂mapLaw P F G l, LawPathsPiece_Good d := by
  have hM : MapFamily P F G := hfam.toMapFamily
  obtain ⟨hmeas, hae⟩ := hD Ω P F G hM 0 l hl
  have hev : Measurable fun z : MapData × (ℝ × ℝ) => z.1.ev z.2.1 z.2.2 := hE
  have hrise : ∀ᵐ d ∂mapLaw P F G l, LawPathsPiece_Rise d := by
    refine LawPathsPiece_rise hE hmeas.aemeasurable ?_
    filter_upwards [hae, hfam.smallRise 0 l hl] with ω h hs M ε hε
    obtain ⟨δ, δpos, hδ⟩ := hs M ε hε
    refine ⟨δ, δpos, fun w w' b1 b2 b3 b4 hle s1 s2 => ?_⟩
    simp only [h]
    exact hδ w w' b1 b2 b3 b4 hle s1 s2
  have hsA : ∀ᵐ d ∂mapLaw P F G l, ∀ t : ℝ × ℝ,
      Tendsto (fun p : ℝ × ℝ => d.ev p.1 p.2) (𝓝[{x | x.2 = t.2 ∧ x.1 < t.1}] t)
        (𝓝 (d.ev t.1 t.2)) := by
    have k := Lib_Analytic_ae_tendsto (P := P) hmeas.aemeasurable (T := ℝ × ℝ) (X := ℝ × ℝ)
      (φ := fun d p => d.ev p.1 p.2) hev (base := fun t => t) measurable_id'
      (S := {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.2 = z.1.2 ∧ z.2.1 < z.1.1})
      (MeasurableSet.inter (measurableSet_eq_fun measurable_snd.snd measurable_fst.snd)
        (measurableSet_lt measurable_snd.fst measurable_fst.fst)) (by
        filter_upwards [hae, hfam.sepCont 0 l hl] with ω h hs t
        refine LawPathsPiece_toFirst (f := fun p => (dataOf F G 0 l ω).ev p.1 p.2) ?_
        simp only [h]
        exact (hs t.1 t.2).2)
    exact k
  have hsC : ∀ᵐ d ∂mapLaw P F G l, ∀ t : ℝ × ℝ,
      Tendsto (fun p : ℝ × ℝ => d.ev p.1 p.2) (𝓝[{x | x.1 = t.1 ∧ x.2 < t.2}] t)
        (𝓝 (d.ev t.1 t.2)) := by
    have k := Lib_Analytic_ae_tendsto (P := P) hmeas.aemeasurable (T := ℝ × ℝ) (X := ℝ × ℝ)
      (φ := fun d p => d.ev p.1 p.2) hev (base := fun t => t) measurable_id'
      (S := {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 = z.1.1 ∧ z.2.2 < z.1.2})
      (MeasurableSet.inter (measurableSet_eq_fun measurable_snd.fst measurable_fst.fst)
        (measurableSet_lt measurable_snd.snd measurable_fst.snd)) (by
        filter_upwards [hae, hfam.sepCont 0 l hl] with ω h hs t
        refine LawPathsPiece_toSecond (f := fun p => (dataOf F G 0 l ω).ev p.1 p.2) ?_
        simp only [h]
        exact (hs t.1 t.2).1)
    exact k
  filter_upwards [hL.usc l hl, hL.opposite l hl, hrise, hsA, hsC] with d hu ho hr hA hC
  exact ⟨hu.1, hu.2, ho.1, ho.2, hr,
    fun a c => LawPathsPiece_ofFirst (f := fun p => d.ev p.1 p.2) (hA (a, c)),
    fun a c => LawPathsPiece_ofSecond (f := fun p => d.ev p.1 p.2) (hC (a, c))⟩

/-- Two independent maps and their join have the properties of a pair. -/
private lemma LawPathsPiece_pair (hB : BelowStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (hL : Laws μ) (l l' : ℚ) (hl : 0 < l) (hl' : 0 < l') :
    ∀ᵐ p ∂(μ l).prod (μ l'), LawPathsPiece_Pair p.1 p.2 (glue p.1 p.2) := by
  have hg : Measurable fun p : MapData × MapData => glue p.1 p.2 := hGM
  have h1 := hL.fromBelow (l + l') (add_pos hl hl')
  rw [hL.glued l l' hl hl'] at h1
  have h2 := ae_of_ae_map hg.aemeasurable h1
  have h3 : ∀ᵐ p ∂(μ l).prod (μ l'), ∀ a c : ℚ, ∃ r : ℝ,
      IsGLB {s : ℝ | 0 ≤ (p.1.ev a s).2 + (p.2.ev s c).1} r ∧
      (p.1.ev a r).2 + (p.2.ev r c).1 = 0 ∧
      (glue p.1 p.2).ev a c = ((p.1.ev a r).1, (p.2.ev r c).2) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun c => hL.cut l l' hl hl' a c
  filter_upwards [h2, h3] with p hb hc
  refine ⟨fun a c => ?_, hc⟩
  have hlim : Tendsto (fun n => ((below a n : ℝ), (below c n : ℝ))) atTop
      (𝓝[Iio a ×ˢ Iio c] (a, c)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hB a).2.2.prodMk_nhds (hB c).2.2,
      Eventually.of_forall fun n => ⟨(hB a).1 n, (hB c).1 n⟩⟩
  exact (hb a c).comp hlim

/-- The bound at all inputs at once. -/
private lemma LawPathsPiece_box (hE : EvMeasurableStmt) (hD : DataStmt) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hfam : RowFamily P F G Real.sqrt 1)
    (hL : Laws (mapLaw P F G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℚ, 0 < l → ∀ u : ℝ, 1 ≤ u →
    mapLaw P F G l {d | ∃ a c : ℝ,
        C * Real.sqrt l * (u + Real.log (2 + (|a| + |c|) / (l : ℝ) ^ (3 / 2 : ℝ)))
          < bigger (residD l d a c)} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  obtain ⟨C, hC, h⟩ := hfam.tail
  refine ⟨C, hC, fun l hl u hu => ?_⟩
  have hM : MapFamily P F G := hfam.toMapFamily
  obtain ⟨hmeas, hae⟩ := hD Ω P F G hM 0 l hl
  have := hL.prob l hl
  set E : Set MapData := {d | ∃ a c : ℝ,
    C * Real.sqrt l * (u + Real.log (2 + (|a| + |c|) / (l : ℝ) ^ (3 / 2 : ℝ)))
      < bigger (residD l d a c)} with hEdef
  set W : Set (MapData × (ℝ × ℝ)) := {z |
    C * Real.sqrt l * (u + Real.log (2 + (|z.2.1| + |z.2.2|) / (l : ℝ) ^ (3 / 2 : ℝ)))
      < bigger (residD l z.1 z.2.1 z.2.2)} with hW
  have hWm : MeasurableSet W := by
    have hev := LawPathsPiece_ev hE (f := fun z : MapData × (ℝ × ℝ) => z.1) measurable_fst
      measurable_snd.fst measurable_snd.snd
    have hr : Measurable fun z : MapData × (ℝ × ℝ) => residD l z.1 z.2.1 z.2.2 :=
      (hev.fst.sub ((measurable_snd.fst.sub measurable_snd.snd).div_const _)).prodMk
        (hev.snd.sub ((measurable_snd.snd.sub measurable_snd.fst).div_const _))
    refine measurableSet_lt ?_ ?_
    · exact ((((measurable_snd.fst.abs.add measurable_snd.snd.abs).div_const _).const_add
        _).log.const_add _).const_mul _
    · unfold bigger
      exact hr.fst.abs.max hr.snd.abs
  have hEa : AnalyticSet E := by
    have e : E = Prod.fst '' W := by
      ext d
      constructor
      · rintro ⟨a, c, hac⟩
        exact ⟨(d, (a, c)), hac, rfl⟩
      · rintro ⟨⟨d', a, c⟩, hac, rfl⟩
        exact ⟨a, c, hac⟩
    rw [e]
    exact hWm.analyticSet.image_of_continuous continuous_fst
  have hn : NullMeasurableSet E (P.map (dataOf F G 0 l)) :=
    Lib_Analytic_nullMeasurableSet hEa (mapLaw P F G l)
  rw [mapLaw, Measure.map_apply₀ hmeas.aemeasurable hn]
  refine le_trans (measure_mono_ae ?_) (h 0 l hl 0 0 u hu)
  filter_upwards [hae] with ω e hω
  obtain ⟨a, c, hac⟩ := (show dataOf F G 0 l ω ∈ E from hω)
  refine ⟨a, c, ?_⟩
  have h32 : (l : ℝ) ^ (3 / 2 : ℝ) = (l : ℝ) * Real.sqrt l := by
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hl',
      Real.rpow_one]
  simp only [residD, e, h32] at hac
  simpa only [resid, Rat.cast_zero, sub_zero] using hac

theorem LawPathsPiece_holds : LawPathsPiece := by
  intro hB hE hGM hD _ _ Ω _ P _ F G hfam hL
  have good := LawPathsPiece_good hE hD hfam hL
  have pair := LawPathsPiece_pair hB hGM hL
  have hg : Measurable fun p : MapData × MapData => glue p.1 p.2 := hGM
  have two : ∀ l l' : ℚ, 0 < l → 0 < l' → ∀ᵐ p ∂(mapLaw P F G l).prod (mapLaw P F G l'),
      LawPathsPiece_Good p.1 ∧ LawPathsPiece_Good p.2 ∧
        LawPathsPiece_Pair p.1 p.2 (glue p.1 p.2) := by
    intro l l' hl hl'
    have := hL.prob l hl
    have := hL.prob l' hl'
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good l hl),
      Measure.quasiMeasurePreserving_snd.ae (good l' hl'), pair l l' hl hl'] with p a b c
    exact ⟨a, b, c⟩
  have three : ∀ l l' l'' : ℚ, 0 < l → 0 < l' → 0 < l'' →
      ∀ᵐ p ∂(mapLaw P F G l).prod ((mapLaw P F G l').prod (mapLaw P F G l'')),
      LawPathsPiece_Good p.1 ∧ LawPathsPiece_Good p.2.1 ∧ LawPathsPiece_Good p.2.2 ∧
      LawPathsPiece_Good (glue p.2.1 p.2.2) ∧
      LawPathsPiece_Pair p.2.1 p.2.2 (glue p.2.1 p.2.2) ∧
      LawPathsPiece_Pair p.1 (glue p.2.1 p.2.2) (glue p.1 (glue p.2.1 p.2.2)) ∧
      glue (glue p.1 p.2.1) p.2.2 = glue p.1 (glue p.2.1 p.2.2) := by
    intro l l' l'' hl hl' hl''
    have := hL.prob l hl
    have := hL.prob l' hl'
    have := hL.prob l'' hl''
    have hs : 0 < l' + l'' := add_pos hl' hl''
    have := hL.prob _ hs
    have b := Measure.quasiMeasurePreserving_snd (μ := mapLaw P F G l)
      (ν := (mapLaw P F G l').prod (mapLaw P F G l''))
    have gE : ∀ᵐ q ∂(mapLaw P F G l').prod (mapLaw P F G l''),
        LawPathsPiece_Good (glue q.1 q.2) := by
      have h := good _ hs
      rw [hL.glued l' l'' hl' hl''] at h
      exact ae_of_ae_map hg.aemeasurable h
    have outer : ∀ᵐ p ∂(mapLaw P F G l).prod ((mapLaw P F G l').prod (mapLaw P F G l'')),
        LawPathsPiece_Pair p.1 (glue p.2.1 p.2.2) (glue p.1 (glue p.2.1 p.2.2)) := by
      have h := pair l (l' + l'') hl hs
      have e : (mapLaw P F G l).prod (mapLaw P F G (l' + l''))
          = ((mapLaw P F G l).prod ((mapLaw P F G l').prod (mapLaw P F G l''))).map
              (Prod.map id fun q => glue q.1 q.2) := by
        rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id,
          ← hL.glued l' l'' hl' hl'']
      rw [e] at h
      exact ae_of_ae_map (measurable_id.prodMap hg).aemeasurable h
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good l hl), b.ae (two l' l'' hl' hl''),
      b.ae gE, outer, hL.assoc l l' l'' hl hl' hl''] with p p1 p2 p3 p4 p5
    exact ⟨p1, p2.1, p2.2.1, p3, p2.2.2, p4, p5⟩
  refine
    { box := LawPathsPiece_box hE hD hfam hL
      path2 := ?_
      path3 := ?_
      glue2 := ?_
      glue3 := ?_ }
  · intro l l' hl hl'
    filter_upwards [two l l' hl hl'] with p ⟨g1, g2, h⟩ a c
    exact LawPathsPiece_path2 hB g1 g2 h a c
  · intro l l' l'' hl hl' hl''
    filter_upwards [three l l' l'' hl hl' hl''] with p ⟨g1, g2, g3, gE, h2, h1, ha⟩ a c
    rw [ha]
    exact LawPathsPiece_path3 hB g1 g2 g3 gE h1 h2 a c
  · intro l l' hl hl'
    filter_upwards [two l l' hl hl'] with p ⟨g1, g2, h⟩ a c r hr
    exact LawPathsPiece_glue hB g1 g2 h a c r hr
  · intro l l' l'' hl hl' hl''
    filter_upwards [three l l' l'' hl hl' hl''] with p ⟨g1, g2, g3, gE, h2, h1, ha⟩ a c r z u v
    rw [ha]
    have i := LawPathsPiece_glue hB g2 g3 h2 r c z v
    have o := LawPathsPiece_glue hB g1 gE h1 a c r (by linarith [i.1])
    exact ⟨o.1, i.2.trans o.2⟩

#print axioms LawPathsPiece_holds

end ArwHyper.Variance
