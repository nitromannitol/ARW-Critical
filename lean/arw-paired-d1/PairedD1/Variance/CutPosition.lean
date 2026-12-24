import PairedD1.Common.ModelMeasure
import PairedD1.Variance.GoodEvent

/-!
The position of a path at a cut (lines 1615 to 1620). The path and gluing properties of
`LawPaths`, read at one pair or triple of maps, and the bound for a cut position from both sides
of the path inequalities of an end piece.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- The path inequalities for two successive maps (the field `LawPaths.path2` at one pair). -/
def cutPosition_path2 (p q : MapData) : Prop :=
  ∀ a c : ℝ, ∃ r s : ℝ,
    ((glue p q).ev a c).1 ≤ (p.ev a r).1 ∧
    AboveLe (fun w => (p.ev w.1 w.2).1) (a, r) ((glue p q).ev a c).1 ∧
    s ≤ (p.ev a r).2 ∧ AboveLe (fun w => (p.ev w.1 w.2).2) (a, r) s ∧
    -s ≤ (q.ev r c).1 ∧ AboveLe (fun w => (q.ev w.1 w.2).1) (r, c) (-s) ∧
    ((glue p q).ev a c).2 ≤ (q.ev r c).2 ∧
    AboveLe (fun w => (q.ev w.1 w.2).2) (r, c) ((glue p q).ev a c).2

/-- The path inequalities for three successive maps (`LawPaths.path3` at one triple). -/
def cutPosition_path3 (p q u : MapData) : Prop :=
  ∀ a c : ℝ, ∃ r z s s' : ℝ,
    ((glue (glue p q) u).ev a c).1 ≤ (p.ev a r).1 ∧
    AboveLe (fun w => (p.ev w.1 w.2).1) (a, r) ((glue (glue p q) u).ev a c).1 ∧
    s ≤ (p.ev a r).2 ∧ AboveLe (fun w => (p.ev w.1 w.2).2) (a, r) s ∧
    -s ≤ (q.ev r z).1 ∧ AboveLe (fun w => (q.ev w.1 w.2).1) (r, z) (-s) ∧
    s' ≤ (q.ev r z).2 ∧ AboveLe (fun w => (q.ev w.1 w.2).2) (r, z) s' ∧
    -s' ≤ (u.ev z c).1 ∧ AboveLe (fun w => (u.ev w.1 w.2).1) (z, c) (-s') ∧
    ((glue (glue p q) u).ev a c).2 ≤ (u.ev z c).2 ∧
    AboveLe (fun w => (u.ev w.1 w.2).2) (z, c) ((glue (glue p q) u).ev a c).2

/-- Strict gluing at one cut (`LawPaths.glue2` at one pair). -/
def cutPosition_glue2 (p q : MapData) : Prop :=
  ∀ a c r : ℝ, 0 < (p.ev a r).2 + (q.ev r c).1 →
    (p.ev a r).1 ≤ ((glue p q).ev a c).1 ∧ (q.ev r c).2 ≤ ((glue p q).ev a c).2

/-- Strict gluing at two cuts (`LawPaths.glue3` at one triple). -/
def cutPosition_glue3 (p q u : MapData) : Prop :=
  ∀ a c r z : ℝ, 0 < (p.ev a r).2 + (q.ev r z).1 → 0 < (q.ev r z).2 + (u.ev z c).1 →
    (p.ev a r).1 ≤ ((glue (glue p q) u).ev a c).1 ∧
      (u.ev z c).2 ≤ ((glue (glue p q) u).ev a c).2

/-- A response that stays within `B` of a continuous function `L`: a value between the limits
from above and the value at a point is within `B` of `L` there. -/
theorem cutPosition_sandwich {P L B : ℝ × ℝ → ℝ} {w0 : ℝ × ℝ} {v : ℝ} (hL : Continuous L)
    (hB : Continuous B) (h : ∀ w, |P w - L w| ≤ B w) (hv : v ≤ P w0) (ha : AboveLe P w0 v) :
    |v - L w0| ≤ B w0 := by
  have hne : (𝓝[Set.Ioi w0.1 ×ˢ Set.Ioi w0.2] w0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioi, closure_Ioi]
    exact ⟨le_refl w0.1, le_refl w0.2⟩
  rw [abs_sub_le_iff]
  constructor
  · have h1 := (abs_le.mp (h w0)).2
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlim : Tendsto (fun w => L w - B w) (𝓝[Set.Ioi w0.1 ×ˢ Set.Ioi w0.2] w0)
        (𝓝 (L w0 - B w0)) := ((hL.sub hB).tendsto w0).mono_left nhdsWithin_le_nhds
    have h2 : L w0 - B w0 ≤ v + ε := by
      refine le_of_tendsto hlim ((ha ε hε).mono fun w hw => ?_)
      have h1 := (abs_le.mp (h w)).1
      linarith
    linarith

/-- `M log x <= x / 2 + M (2 M + 1)`, used to absorb the logarithm. -/
theorem cutPosition_absorb {M x : ℝ} (hM : 0 ≤ M) (hx : 0 < x) :
    M * Real.log x ≤ x / 2 + M * (2 * M + 1) := by
  have hM1 : 0 < 2 * (M + 1) := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hM1)
  rw [Real.log_div hx.ne' hM1.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hM1
  have h3 : Real.log x ≤ x / (2 * (M + 1)) + (2 * M + 1) := by linarith
  have h4 : M * (x / (2 * (M + 1))) ≤ x / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hM1 two_pos]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h3 hM
  nlinarith

/-- The real inequality behind the cut position bound. -/
theorem cutPosition_bound (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ d1 d a c r v : ℝ, 1 ≤ Λ → 0 < d1 → d1 ≤ d → d ≤ T →
      |v - (a - c) / d| ≤ K * Real.sqrt d * (Λ + Real.log (2 + |a| + |c|)) →
      |v - (a - r) / d1| ≤ K * Real.sqrt d1 * (Λ + Real.log (2 + |a| + |r|)) →
      |r| ≤ C * (Λ + |a| + |c|) := by
  set M : ℝ := T * (K * Real.sqrt T) with hMdef
  have hM : 0 ≤ M := mul_nonneg hT (mul_nonneg hK (Real.sqrt_nonneg _))
  refine ⟨4 * M ^ 2 + 8 * M + 5, by positivity, fun Λ d1 d a c r v hΛ hd1 hdd hdT h1 h2 => ?_⟩
  have hd : 0 < d := hd1.trans_le hdd
  set l1 : ℝ := Real.log (2 + |a| + |c|) with hl1
  set l2 : ℝ := Real.log (2 + |a| + |r|) with hl2
  have ha0 := abs_nonneg a
  have hc0 := abs_nonneg c
  have hr0 := abs_nonneg r
  have hl10 : 0 ≤ l1 := Real.log_nonneg (by linarith)
  have hl20 : 0 ≤ l2 := Real.log_nonneg (by linarith)
  have hs1 : K * Real.sqrt d ≤ K * Real.sqrt T :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdT) hK
  have hs2 : K * Real.sqrt d1 ≤ K * Real.sqrt T :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdd.trans hdT)) hK
  set δ : ℝ := (a - r) / d1 - (a - c) / d with hδ
  have hδb : |δ| ≤ K * Real.sqrt T * (2 * Λ + l1 + l2) := by
    have h3 : |δ| ≤ |v - (a - c) / d| + |v - (a - r) / d1| := by
      have h4 := abs_sub_le ((a - r) / d1) v ((a - c) / d)
      rw [abs_sub_comm ((a - r) / d1) v] at h4
      linarith
    have h5 : K * Real.sqrt d * (Λ + l1) ≤ K * Real.sqrt T * (Λ + l1) :=
      mul_le_mul_of_nonneg_right hs1 (by linarith)
    have h6 : K * Real.sqrt d1 * (Λ + l2) ≤ K * Real.sqrt T * (Λ + l2) :=
      mul_le_mul_of_nonneg_right hs2 (by linarith)
    nlinarith
  have har : a - r = d1 * δ + d1 / d * (a - c) := by
    rw [hδ]
    field_simp
    ring
  have h7 : |a - r| ≤ M * (2 * Λ + l1 + l2) + (|a| + |c|) := by
    rw [har]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hd1, hMdef, mul_assoc]
      exact mul_le_mul (hdd.trans hdT) hδb (abs_nonneg _) hT
    · rw [abs_mul, abs_of_nonneg (div_nonneg hd1.le hd.le)]
      have h8 : d1 / d ≤ 1 := (div_le_one hd).mpr hdd
      have h9 : |a - c| ≤ |a| + |c| := abs_sub a c
      calc d1 / d * |a - c| ≤ 1 * |a - c| := mul_le_mul_of_nonneg_right h8 (abs_nonneg _)
        _ ≤ |a| + |c| := by rw [one_mul]; exact h9
  have h10 : |r| ≤ |a| + |a - r| := by
    have h := abs_sub a (a - r)
    rwa [sub_sub_cancel] at h
  have h11 : M * l1 ≤ M * (1 + |a| + |c|) := by
    refine mul_le_mul_of_nonneg_left ?_ hM
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 + |a| + |c| by linarith)
    rw [← hl1] at h
    linarith
  have h12 : M * l2 ≤ (2 + |a| + |r|) / 2 + M * (2 * M + 1) := by
    rw [hl2]
    exact cutPosition_absorb hM (by linarith)
  have h13 : |r| ≤ (5 + 2 * M) * |a| + (2 + 2 * M) * |c| + 4 * M * Λ
      + (4 * M ^ 2 + 4 * M + 2) := by nlinarith
  have h14 : (4 * M ^ 2 + 4 * M + 2) ≤ (4 * M ^ 2 + 4 * M + 2) * Λ :=
    le_mul_of_one_le_right (by positivity) hΛ
  nlinarith [mul_nonneg (sq_nonneg M) ha0, mul_nonneg (sq_nonneg M) hc0, mul_nonneg hM ha0,
    mul_nonneg hM hc0, mul_nonneg hM (show (0 : ℝ) ≤ Λ by linarith)]

private theorem cutPosition_cont (K s Λ : ℝ) :
    Continuous fun w : ℝ × ℝ => K * s * (Λ + Real.log (2 + |w.1| + |w.2|)) := by
  refine continuous_const.mul (continuous_const.add (Continuous.log (by fun_prop) fun w => ?_))
  have h1 := abs_nonneg w.1
  have h2 := abs_nonneg w.2
  exact (show 0 < 2 + |w.1| + |w.2| by linarith).ne'

/-- The cut position at the right end of a first `P`, from its right response. -/
theorem cutPosition_left (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ d1 d : ℚ, 0 < d1 → d1 ≤ d → d ≤ T →
      ∀ P W : MapData, GoodAt K k d1 P → GoodAt K k d W → ∀ a c r : ℝ,
      (W.ev a c).1 ≤ (P.ev a r).1 → AboveLe (fun w => (P.ev w.1 w.2).1) (a, r) (W.ev a c).1 →
      |r| ≤ C * (Lg k + |a| + |c|) := by
  have hTr : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
  obtain ⟨C, hC, hb⟩ := cutPosition_bound T K hTr hK
  refine ⟨C, hC, fun k hk d1 d hd1 hdd hdT P W hP hW a c r h1 h2 => ?_⟩
  have hs := cutPosition_sandwich (P := fun w => (P.ev w.1 w.2).1)
    (L := fun w => (w.1 - w.2) / (d1 : ℝ))
    (B := fun w => K * Real.sqrt d1 * (Lg k + Real.log (2 + |w.1| + |w.2|)))
    (w0 := (a, r)) (by fun_prop) (cutPosition_cont _ _ _)
    (fun w => (goodEvent_resp hP w.1 w.2).1) h1 h2
  exact hb (Lg k) d1 d a c r _ (goodEvent_one_le_Lg hk) (by exact_mod_cast hd1)
    (by exact_mod_cast hdd) (by exact_mod_cast hdT) (goodEvent_resp hW a c).1 hs

/-- The cut position at the left end of a last `Q`, from its left response. -/
theorem cutPosition_right (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ d2 d : ℚ, 0 < d2 → d2 ≤ d → d ≤ T →
      ∀ Q W : MapData, GoodAt K k d2 Q → GoodAt K k d W → ∀ a c r : ℝ,
      (W.ev a c).2 ≤ (Q.ev r c).2 → AboveLe (fun w => (Q.ev w.1 w.2).2) (r, c) (W.ev a c).2 →
      |r| ≤ C * (Lg k + |a| + |c|) := by
  have hTr : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
  obtain ⟨C, hC, hb⟩ := cutPosition_bound T K hTr hK
  refine ⟨C, hC, fun k hk d2 d hd2 hdd hdT Q W hQ hW a c r h1 h2 => ?_⟩
  have hs := cutPosition_sandwich (P := fun w => (Q.ev w.1 w.2).2)
    (L := fun w => (w.2 - w.1) / (d2 : ℝ))
    (B := fun w => K * Real.sqrt d2 * (Lg k + Real.log (2 + |w.1| + |w.2|)))
    (w0 := (r, c)) (by fun_prop) (cutPosition_cont _ _ _)
    (fun w => (goodEvent_resp hQ w.1 w.2).2) h1 h2
  have hw := (goodEvent_resp hW a c).2
  have e1 : 2 + |a| + |c| = 2 + |c| + |a| := by ring
  have e2 : 2 + |r| + |c| = 2 + |c| + |r| := by ring
  rw [e1] at hw
  simp only [e2] at hs
  have := hb (Lg k) d2 d c a r _ (goodEvent_one_le_Lg hk) (by exact_mod_cast hd2)
    (by exact_mod_cast hdd) (by exact_mod_cast hdT) hw hs
  linarith

end ArwHyper.Variance
