/-
Lemma contact: contact_spread, contact_spread_star, contact_exists, contact_exists_star.
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs
import DirectedSandpile.Proofs.box_partition
import DirectedSandpile.Proofs.sum_slopes_ge
import DirectedSandpile.Proofs.flat_of_tendsto_zero

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private lemma contact_vol_pos (V : Box d) : 0 < V.vol :=
  mul_pos (sub_pos.2 V.t_lt) (Finset.prod_pos fun i _ => sub_pos.2 (V.lt i))

/-- The limit of Lemma ergodic in real numbers, divided by `R ^ (d + 2)`. -/
private lemma contact_lim (g : ℝ → ℝ≥0∞) (W : Box d) (L : ℝ≥0∞) (hL : L ≠ ⊤)
    (h : Tendsto (fun R : ℝ => g R / ((W.lattice R).card : ℝ≥0∞)) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => (g R).toReal / R ^ (d + 2)) atTop (𝓝 (L.toReal * W.vol)) ∧
      ∀ᶠ R : ℝ in atTop, g R ≠ ⊤ := by
  have hc := DirectedSandpile.tendsto_card_lattice W
  have hc0 : ∀ᶠ R : ℝ in atTop, ((W.lattice R).card : ℝ) ≠ 0 := by
    filter_upwards [hc.eventually_const_lt (contact_vol_pos W)] with R hR h0
    rw [h0, zero_div] at hR
    exact lt_irrefl _ hR
  refine ⟨?_, ?_⟩
  · refine (((ENNReal.tendsto_toReal hL).comp h).mul hc).congr' ?_
    filter_upwards [hc0] with R hR
    simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [div_mul_div_cancel₀ hR]
  · filter_upwards [h.eventually_ne hL] with R hR htop
    exact hR (by rw [htop]; exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _))

/-- The count of eq. contact-count with the limits of the parts, for `μ` or `μ*`. -/
private lemma contact_core (m : Finset (Pt d) → ℝ≥0∞) (L : ℝ≥0∞) (hL : L ≠ ⊤)
    (hlim : ∀ W : Box d,
      Tendsto (fun R : ℝ => m (W.lattice R) / ((W.lattice R).card : ℝ≥0∞)) atTop (𝓝 L))
    (V W : Box d) (θ : ℝ) (hθ : 0 < θ) {n : ℕ} (Wj : Fin n → Box d)
    (hvol : W.vol = V.vol + ∑ j, (Wj j).vol) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ℝ≥0∞,
      m (W.lattice R) ≤ (S + ∑ j, m ((Wj j).lattice R)) + ENNReal.ofReal (θ * R ^ (d + 2)) →
        ENNReal.ofReal ((L.toReal * V.vol - 2 * θ) * R ^ (d + 2)) ≤ S := by
  have hW := contact_lim (fun R => m (W.lattice R)) W L hL (hlim W)
  have hj := fun j => contact_lim (fun R => m ((Wj j).lattice R)) (Wj j) L hL (hlim (Wj j))
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => (hj j).1
  have hdiff := hW.1.sub hsum
  have hval : L.toReal * W.vol - ∑ j, L.toReal * (Wj j).vol = L.toReal * V.vol := by
    rw [← Finset.mul_sum, hvol]; ring
  rw [hval] at hdiff
  have hfin : ∀ᶠ R : ℝ in atTop, ∀ j, m ((Wj j).lattice R) ≠ ⊤ :=
    eventually_all.2 fun j => (hj j).2
  filter_upwards [hdiff.eventually_const_lt (sub_lt_self _ hθ), hfin, hW.2,
    eventually_gt_atTop (0 : ℝ)] with R hR hRj hRW hR0 S hS
  have hp : (0 : ℝ) < R ^ (d + 2) := pow_pos hR0 _
  rcases le_or_gt (L.toReal * V.vol - θ) 0 with hneg | hposv
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  have hsumfin : ∑ j, m ((Wj j).lattice R) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => hRj j
  rw [← Finset.sum_div, ← sub_div, lt_div_iff₀ hp] at hR
  have hmain : ENNReal.ofReal ((L.toReal * V.vol - θ) * R ^ (d + 2))
      + ∑ j, m ((Wj j).lattice R) ≤ m (W.lattice R) := by
    have e1 : ∑ j, m ((Wj j).lattice R)
        = ENNReal.ofReal (∑ j, (m ((Wj j).lattice R)).toReal) := by
      rw [← ENNReal.toReal_sum fun j _ => hRj j, ENNReal.ofReal_toReal hsumfin]
    conv_rhs => rw [← ENNReal.ofReal_toReal hRW]
    rw [e1, ← ENNReal.ofReal_add (mul_nonneg hposv.le hp.le)
      (Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal ((L.toReal * V.vol - θ) * R ^ (d + 2))
      ≤ S + ENNReal.ofReal (θ * R ^ (d + 2)) := by
    refine ENNReal.le_of_add_le_add_right hsumfin ?_
    rw [add_right_comm S]
    exact hmain.trans hS
  have e2 : (L.toReal * V.vol - 2 * θ) * R ^ (d + 2)
      = (L.toReal * V.vol - θ) * R ^ (d + 2) - θ * R ^ (d + 2) := by ring
  rw [e2, ENNReal.ofReal_sub _ (mul_nonneg hθ.le hp.le), tsub_le_iff_right]
  exact h2

theorem contact_spread (P : Measure (Config d)) (η : Config d) (ηmin ηmax : ℤ)
    (_hη : Bdd ηmin ηmax η) (M : SymMat d) (h s : ℝ) (herg : ErgodicAt P η M h s)
    (htop : muBar P M h s ≠ ⊤) (V W : Box d) (hVW : Box.Sub V W) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ R : ℝ in atTop, ∀ f : Pt d → ℤ, Subsol (W.lattice R) η f →
      let u : Pt d → ℝ := fun z => (f z : ℝ) - quadQ M h z + s * quadP z
      mu (W.lattice R) η M h s ≤
          volume (slopes u (W.lattice R)) + ENNReal.ofReal (θ * R ^ (d + 2)) →
        ENNReal.ofReal (((muBar P M h s).toReal * V.vol - 2 * θ) * R ^ (d + 2)) ≤
          ∑ z ∈ V.lattice R, volume (slopeAt u z (W.lattice R)) := by
  obtain ⟨n, Wj, hcov, -, -, hvol⟩ := DirectedSandpile.box_partition V W hVW
  filter_upwards [contact_core (fun A => mu A η M h s) (muBar P M h s) htop
    (fun W => (herg W).1) V W θ hθ Wj hvol, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  intro f hf u hu
  refine hR _ (hu.trans (add_le_add ?_ le_rfl))
  have hf' : Subsol (V.lattice R ∪ Finset.univ.biUnion fun j => (Wj j).lattice R) η f := by
    rw [← hcov R hR0]; exact hf
  have h1 := DirectedSandpile.sum_slopes_ge η f M h s (V.lattice R)
    (fun j => (Wj j).lattice R) hf'
  rw [← hcov R hR0] at h1
  exact h1

theorem contact_spread_star (P : Measure (Config d)) (η : Config d) (ηmin ηmax : ℤ)
    (_hη : Bdd ηmin ηmax η) (M : SymMat d) (h s : ℝ) (herg : ErgodicAt P η M h s)
    (htop : muStarBar P M h s ≠ ⊤) (V W : Box d) (hVW : Box.Sub V W) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ R : ℝ in atTop, ∀ f : Pt d → ℤ, Supersol (W.lattice R) η f →
      let u : Pt d → ℝ := fun z => -((f z : ℝ) - quadQ M h z + s * quadP z)
      muStar (W.lattice R) η M h s ≤
          volume (slopes u (W.lattice R)) + ENNReal.ofReal (θ * R ^ (d + 2)) →
        ENNReal.ofReal (((muStarBar P M h s).toReal * V.vol - 2 * θ) * R ^ (d + 2)) ≤
          ∑ z ∈ V.lattice R, volume (slopeAt u z (W.lattice R)) := by
  obtain ⟨n, Wj, hcov, -, -, hvol⟩ := DirectedSandpile.box_partition V W hVW
  filter_upwards [contact_core (fun A => muStar A η M h s) (muStarBar P M h s) htop
    (fun W => (herg W).2) V W θ hθ Wj hvol, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  intro f hf u hu
  refine hR _ (hu.trans (add_le_add ?_ le_rfl))
  have hf' : Supersol (V.lattice R ∪ Finset.univ.biUnion fun j => (Wj j).lattice R) η f := by
    rw [← hcov R hR0]; exact hf
  have h1 := DirectedSandpile.sum_slopes_ge_star η f M h s (V.lattice R)
    (fun j => (Wj j).lattice R) hf'
  rw [← hcov R hR0] at h1
  exact h1

theorem contact_exists (P : Measure (Config d)) (η : Config d) (ηmin ηmax : ℤ)
    (hη : Bdd ηmin ηmax η) (M : SymMat d) (h s : ℝ) (herg : ErgodicAt P η M h s)
    (htop : muBar P M h s ≠ ⊤) (hpos : muBar P M h s ≠ 0) (V W : Box d) (hVW : Box.Sub V W) :
    ∀ᶠ R : ℝ in atTop, ∃ f : Pt d → ℤ, Subsol (W.lattice R) η f ∧
      ∃ z ∈ V.lattice R,
        (slopeAt (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) z (W.lattice R)).Nonempty := by
  have hL : 0 < (muBar P M h s).toReal * V.vol :=
    mul_pos (ENNReal.toReal_pos hpos htop) (contact_vol_pos V)
  set θ : ℝ := (muBar P M h s).toReal * V.vol / 4 with hθdef
  have hθ : 0 < θ := by positivity
  have hlim := (herg W).1
  filter_upwards [contact_spread P η ηmin ηmax hη M h s herg htop V W hVW θ hθ,
    (contact_lim (fun R => mu (W.lattice R) η M h s) W _ htop hlim).2,
    hlim.eventually_ne hpos, eventually_gt_atTop (0 : ℝ)] with R hR hfin hne hR0
  have hp : (0 : ℝ) < R ^ (d + 2) := pow_pos hR0 _
  have h0 : mu (W.lattice R) η M h s ≠ 0 := fun h0 => hne (by rw [h0, ENNReal.zero_div])
  have hlt : mu (W.lattice R) η M h s - ENNReal.ofReal (θ * R ^ (d + 2))
      < mu (W.lattice R) η M h s :=
    ENNReal.sub_lt_self hfin h0 (ENNReal.ofReal_pos.2 (mul_pos hθ hp)).ne'
  conv_rhs at hlt => unfold mu
  obtain ⟨f, hf'⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hf, hv⟩ := lt_iSup_iff.1 hf'
  have h3 := hR f hf (tsub_le_iff_right.1 hv.le)
  have h4 : 0 < ((muBar P M h s).toReal * V.vol - 2 * θ) * R ^ (d + 2) :=
    mul_pos (by rw [hθdef]; linarith) hp
  have h5 := (ENNReal.ofReal_pos.2 h4).trans_le h3
  obtain ⟨z, hz, hz0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5.ne'
  exact ⟨f, hf, z, hz, nonempty_of_measure_ne_zero hz0⟩

theorem contact_exists_star (P : Measure (Config d)) (η : Config d) (ηmin ηmax : ℤ)
    (hη : Bdd ηmin ηmax η) (M : SymMat d) (h s : ℝ) (herg : ErgodicAt P η M h s)
    (htop : muStarBar P M h s ≠ ⊤) (hpos : muStarBar P M h s ≠ 0) (V W : Box d)
    (hVW : Box.Sub V W) :
    ∀ᶠ R : ℝ in atTop, ∃ f : Pt d → ℤ, Supersol (W.lattice R) η f ∧
      ∃ z ∈ V.lattice R,
        (slopeAt (fun z => -((f z : ℝ) - quadQ M h z + s * quadP z)) z
          (W.lattice R)).Nonempty := by
  have hL : 0 < (muStarBar P M h s).toReal * V.vol :=
    mul_pos (ENNReal.toReal_pos hpos htop) (contact_vol_pos V)
  set θ : ℝ := (muStarBar P M h s).toReal * V.vol / 4 with hθdef
  have hθ : 0 < θ := by positivity
  have hlim := (herg W).2
  filter_upwards [contact_spread_star P η ηmin ηmax hη M h s herg htop V W hVW θ hθ,
    (contact_lim (fun R => muStar (W.lattice R) η M h s) W _ htop hlim).2,
    hlim.eventually_ne hpos, eventually_gt_atTop (0 : ℝ)] with R hR hfin hne hR0
  have hp : (0 : ℝ) < R ^ (d + 2) := pow_pos hR0 _
  have h0 : muStar (W.lattice R) η M h s ≠ 0 := fun h0 => hne (by rw [h0, ENNReal.zero_div])
  have hlt : muStar (W.lattice R) η M h s - ENNReal.ofReal (θ * R ^ (d + 2))
      < muStar (W.lattice R) η M h s :=
    ENNReal.sub_lt_self hfin h0 (ENNReal.ofReal_pos.2 (mul_pos hθ hp)).ne'
  conv_rhs at hlt => unfold muStar
  obtain ⟨f, hf'⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hf, hv⟩ := lt_iSup_iff.1 hf'
  have h3 := hR f hf (tsub_le_iff_right.1 hv.le)
  have h4 : 0 < ((muStarBar P M h s).toReal * V.vol - 2 * θ) * R ^ (d + 2) :=
    mul_pos (by rw [hθdef]; linarith) hp
  have h5 := (ENNReal.ofReal_pos.2 h4).trans_le h3
  obtain ⟨z, hz, hz0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5.ne'
  exact ⟨f, hf, z, hz, nonempty_of_measure_ne_zero hz0⟩

end DirectedSandpile
