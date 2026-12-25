import StoredChipsThreshold.RequiredJumps
import StoredChipsThreshold.TestBasics

/-!
`FirstStageFills`: when the mean visits are large, the first stage leaves `B` particles at every
site. The completed walks of the halves `⌊h/2⌋` visit every site at least `k/16` times; the walks
that carry on the particles held after the stage make fewer visits; so every site has sent a
particle, and a site sends only when it holds `B`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

private lemma fromZero_store (B : ℕ) : FromZero fun _ : Site d => store B := fun _ =>
  ⟨Fin.ext (Nat.zero_min B), fun n => by
    change min (n + 1) B ≤ min n B + 1
    omega⟩

/-- The halves `⌊h/2⌋` have half the mean visits, up to half the mean lifetime. -/
private lemma half_potential {V : Finset (Site d)} (hG : ∀ y z, 0 ≤ greenAt d V y z)
    (h : Site d → ℕ) {x : Site d} (hx : x ∈ V) :
    gpot V (fun y => (h y : ℝ)) x ≤ 2 * gpot V (fun y => ((h y / 2 : ℕ) : ℝ)) x + gpot V 1 x := by
  rw [gpot_eq_sum V _ hx, gpot_eq_sum V _ hx, gpot_eq_sum V _ hx, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : (h y : ℝ) ≤ 2 * ((h y / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : h y ≤ 2 * (h y / 2) + 1)
  refine (mul_le_mul_of_nonneg_left h1 (hG x y)).trans (le_of_eq ?_)
  rw [Pi.one_apply]
  ring

/-- A site that the completed walks visit more often than the walks which go on after the first
stage has sent a particle in the first stage, so it is full. -/
private lemma full_of_visits [NeZero d] (hT : WalkCompletion) {R : Rule} {Q : Finset (Site d)}
    {h : Site d → ℕ} {e : DirSt d} {k : ℝ}
    (hfin : ∀ x, jumps Q (fun y => h y / 2) e (fun _ => store R.B) x ≠ ⊤)
    (h1 : ∀ x ∈ Q, ∃ r : ℕ, walkVisits Q (fun y => h y / 2) e x = r ∧ k / 16 ≤ r)
    (h2 : ∀ x ∈ Q, ∃ r : ℕ, walkVisits Q
        (fun y => (terminal Q (fun u => h u / 2) (e, fun _ => store R.B) y : ℕ))
        (after e (firstJ R.B Q h e)) x = r ∧ (r : ℝ) < k / 16) :
    Full R.B Q h e := by
  intro x hx
  refine ⟨hfin x, ?_⟩
  obtain ⟨r, hr, hkr⟩ := h1 x hx
  obtain ⟨r', hr', hkr'⟩ := h2 x hx
  have hU : jumps Q (fun y => h y / 2) e (fun _ => store R.B)
      = fun y => (firstJ R.B Q h e y : ℕ∞) :=
    funext fun y => (ENat.natCast_toNat (hfin y)).symm
  have h3 := congrFun
    (hT R d Q (fun y => h y / 2) e (fun _ => store R.B) (fromZero_store R.B) hfin) x
  have h4 : (r : ℕ∞) = (firstJ R.B Q h e x : ℕ∞) + (r' : ℕ∞) :=
    hr.symm.trans (h3.trans (congrArg₂ (· + ·) (congrFun hU x) hr'))
  have h5 : r = firstJ R.B Q h e x + r' := by exact_mod_cast h4
  have h6 : r' < r := by exact_mod_cast hkr'.trans_le hkr
  have h7 : firstJ R.B Q h e x
      = needed (store R.B) (h x / 2 + deliver Q e (firstJ R.B Q h e) x) :=
    TwoStage.fixed_nat hU hx
  rw [TwoStage.needed_store] at h7
  have h8 : arrived Q (fun y => h y / 2) (e, fun _ => store R.B) x
      = h x / 2 + deliver Q e (firstJ R.B Q h e) x := ite_eq_left hx
  rw [h8]
  omega

private lemma card_shiftCube (z : Site d) (m : ℕ) :
    (ArwDensity.shift d z (cube d m)).card = m ^ d := by
  simp [ArwDensity.shift, cube, Fintype.card_piFinset]

theorem firstStageFills_holds : HeldParticleVisits → VisitDeviation → WalkCompletion →
    StoredStabilizationFinite → KilledWalkGreenBounds → FirstStageFills := by
  intro heldParticleVisits h10 hT h7 killedWalkGreenBounds R d _
  obtain ⟨C4, c4, hC4, hc4, H4⟩ := heldParticleVisits R d
  obtain ⟨c1, hc1, H1⟩ := h10 d
  obtain ⟨⟨C0, hC0, H0⟩, -, -⟩ := killedWalkGreenBounds d
  have hc : 0 < min c4 (c1 / 48) := lt_min hc4 (by positivity)
  refine ⟨C4 + 4 * C0 + 2, min c4 (c1 / 48), by positivity, hc, fun m hm z => ?_⟩
  intro Q h k hk hG
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg : 0 ≤ gBound d m := gBound_nonneg d hm
  have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
  have hM : 0 ≤ gBound d m * (m : ℝ) ^ d := mul_nonneg hg (by positivity)
  have hk4 : C4 * ((m : ℝ) ^ 2 + gBound d m * (m : ℝ) ^ d) ≤ k :=
    (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hm2.le hM)).trans hk
  have hkm : 4 * C0 * (m : ℝ) ^ 2 ≤ k := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (by linarith : 4 * C0 ≤ C4 + 4 * C0 + 2)
      (add_nonneg hm2.le hM)).trans hk)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkm
  have hQ := H0 m hm z Q (Finset.Subset.refl _)
  have hs : ∀ x ∈ Q, k / 8 ≤ gpot Q (fun y => ((h y / 2 : ℕ) : ℝ)) x := by
    intro x hx
    have a1 := hG x hx
    have a2 := half_potential (fun y z => (hQ.2 y z).1) h hx
    have a3 := (hQ.1 x).2
    linarith
  have hp : ∀ x ∈ Q, dirLaw d {e | ¬ ∃ r : ℕ,
      walkVisits Q (fun y => h y / 2) e x = r ∧ k / 16 ≤ r}
        ≤ ENNReal.ofReal (2 * Real.exp (-(min c4 (c1 / 48) * k / gBound d m))) := by
    intro x hx
    have hw := hs x hx
    obtain ⟨w, hwe⟩ : ∃ w, w = gpot Q (fun y => ((h y / 2 : ℕ) : ℝ)) x := ⟨_, rfl⟩
    rw [← hwe] at hw
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
    have a1 : dirLaw d {e | ¬ ∃ r : ℕ, walkVisits Q (fun y => h y / 2) e x = r ∧
        |(r : ℝ) - w| ≤ w / 2}
          ≤ ENNReal.ofReal (2 * Real.exp (-(c1 * (w / 2) ^ 2 / (gBound d m * (w + w / 2))))) := by
      rw [hwe]
      exact H1 m hm z (fun y => h y / 2) x hx _ (by rw [← hwe]; positivity)
    have a0 : {e | ¬ ∃ r : ℕ, walkVisits Q (fun y => h y / 2) e x = r ∧ k / 16 ≤ r}
        ⊆ {e | ¬ ∃ r : ℕ, walkVisits Q (fun y => h y / 2) e x = r ∧ |(r : ℝ) - w| ≤ w / 2} := by
      intro e he
      change ¬ ∃ r : ℕ, walkVisits Q (fun y => h y / 2) e x = r ∧ |(r : ℝ) - w| ≤ w / 2
      rintro ⟨r, hr, hd⟩
      have a2 := (abs_le.1 hd).1
      exact he ⟨r, hr, by linarith⟩
    refine (measure_mono a0).trans (a1.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
      have a3 : c1 * (w / 2) ^ 2 / (gBound d m * (w + w / 2)) = c1 / 6 * w / gBound d m := by
        rw [mul_comm (gBound d m), ← div_div]
        congr 1
        field_simp
        ring
      rw [a3]
      refine div_le_div_of_nonneg_right ?_ hg
      have a4 := mul_le_mul_of_nonneg_right (min_le_right c4 (c1 / 48)) hk0.le
      have a5 := mul_le_mul_of_nonneg_left hw (show 0 ≤ c1 / 6 by positivity)
      linarith
  have hN := ae_iff.1 (h7 d Q R.B fun y => h y / 2).1
  have hsub : {e | ¬ Full R.B Q h e}
      ⊆ ({e | ¬ ∀ x, jumps Q (fun y => h y / 2) e (fun _ => store R.B) x ≠ ⊤} ∪
          ⋃ x ∈ Q, {e | ¬ ∃ r : ℕ, walkVisits Q (fun y => h y / 2) e x = r ∧ k / 16 ≤ r}) ∪
        {e | ∃ x ∈ Q, ¬ ∃ r : ℕ, walkVisits Q
            (fun y => (terminal Q (fun u => h u / 2) (e, fun _ => store R.B) y : ℕ))
            (after e (firstJ R.B Q h e)) x = r ∧ (r : ℝ) < k / 16} := by
    intro e he
    by_contra hn
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hn
    obtain ⟨⟨b1, b2⟩, b3⟩ := hn
    refine he (full_of_visits hT (k := k) (not_not.1 b1) (fun x hx => ?_) fun x hx => ?_)
    · exact by_contra fun hr => b2 (Set.mem_iUnion₂.2 ⟨x, hx, hr⟩)
    · exact by_contra fun hr => b3 ⟨x, hx, hr⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(min c4 (c1 / 48) * k / gBound d m)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have hE4 : Real.exp (-(c4 * k / gBound d m)) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hg))
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le
  have hMd : 0 ≤ (m : ℝ) ^ d := by positivity
  have hU : dirLaw d (⋃ x ∈ Q, {e | ¬ ∃ r : ℕ,
      walkVisits Q (fun y => h y / 2) e x = r ∧ k / 16 ≤ r})
        ≤ ENNReal.ofReal ((m : ℝ) ^ d * (2 * E)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hp).trans (le_of_eq ?_))
    rw [Finset.sum_const, card_shiftCube, nsmul_eq_mul, ← hE, ENNReal.ofReal_mul hMd,
      ← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [← hE]
  calc dirLaw d {e | ¬ Full R.B Q h e}
      ≤ (0 + ENNReal.ofReal ((m : ℝ) ^ d * (2 * E))) + ENNReal.ofReal
          (C4 * (m : ℝ) ^ d * Real.exp (-(c4 * k / gBound d m))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add hN.le hU)) (H4 m hm z h k hk4)))
    _ = ENNReal.ofReal ((m : ℝ) ^ d * (2 * E)
          + C4 * (m : ℝ) ^ d * Real.exp (-(c4 * k / gBound d m))) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((C4 + 4 * C0 + 2) * (m : ℝ) ^ d * E) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have a1 := mul_le_mul_of_nonneg_left hE4 (mul_nonneg hC4.le hMd)
        have a2 : 0 ≤ C0 * (m : ℝ) ^ d * E := by positivity
        linarith

end HeightStacks.Threshold
