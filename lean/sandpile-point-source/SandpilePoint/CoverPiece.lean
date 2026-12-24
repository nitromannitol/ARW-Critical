/-
A long empty path with small odometer is covered by local events at dyadic scales (l.1038-1050), for
the woven lists.

Copied, with the law changed, from the files arw-point-source/ArwPoint/Cover.lean (whole),
CoverAux.lean (`ae_odoV_finite`) and KilledBoxAux.lean (`poisson_zero_le`), at commit ad3ed2e.
-/
import SandpilePoint.Pieces
import ArwPoint.CoverAux
import ArwPoint.KilledBoxAux
import ArwPoint.ShiftInv
import ArwPoint.KilledEqCells

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

variable {d : ℕ}

/-- Almost surely every list has infinitely many jumps and every finite set has a finite
odometer, for all initial configurations at once. -/
private lemma woven_ae_odoV_finite [NeZero d] (hbf : BoxFiniteW) (hd : 1 ≤ d) :
    ∀ᵐ ins ∂wovenMeasure d, (∀ y, {j | ins y j ≠ none}.Infinite) ∧
      ∀ (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d), odoV d V (h, ins) x ≠ ⊤ := by
  have h1 : ∀ᵐ ins ∂wovenMeasure d, ∀ (V : Finset (Site d)) (g : Site d →₀ ℕ),
      (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (⇑g, ins) x ≠ ⊤ :=
    ae_all_iff.2 fun V => ae_all_iff.2 fun g => hbf d hd V g
  filter_upwards [h1] with ins h
  refine ⟨(h ∅ 0).1, fun V g x => ?_⟩
  set g' : Site d →₀ ℕ := Finsupp.onFinset V (fun y => if y ∈ V then g y else 0)
    fun y hy => by
      by_contra hV
      simp [hV] at hy with hg'
  have e : odoV d V (g, ins) x = odoV d V (⇑g', ins) x :=
    odoV_congr_on V (g, ins) (⇑g', ins) (fun y hy => ⟨by simp [g', hy], rfl⟩) x
  rw [e]
  exact (h V g').2 x

/-- At density `0` the field is empty, so a bad set of pairs has the measure of its section at `0`,
and the shift of the lists does not change it. -/
private lemma woven_poisson_zero_le [NeZero d] [IsProbabilityMeasure (wovenMeasure d)]
    (z : Site d)
    (hz : MeasurePreserving (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z))
      (wovenMeasure d) (wovenMeasure d))
    (E : Set ((Site d → ℕ) × (Site d → ℕ → Instr d))) :
    wovenMeasure d ((fun ins => ((0 : Site d → ℕ), fun y => ins (y + z))) ⁻¹' E)
      ≤ poissonInput (wovenModel d) 0 E := by
  have h0 : poissonMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun n => ?_
    rw [poissonMeasure_singleton]
    cases n <;> simp
  have : SFinite (wovenModel d).μ := inferInstanceAs (SFinite (wovenMeasure d))
  have hP : poissonInput (wovenModel d) 0 E
      = wovenMeasure d (Prod.mk (0 : Site d → ℕ) ⁻¹' E) := by
    have e : poissonInput (wovenModel d) 0
        = (wovenMeasure d).map (Prod.mk (0 : Site d → ℕ)) := by
      unfold poissonInput
      rw [h0, Measure.infinitePi_dirac, Measure.dirac_prod]
      rfl
    rw [e]
    exact (measurableEmbedding_prodMk_left (0 : Site d → ℕ)).map_apply (wovenMeasure d) E
  rw [hP]
  set F := Prod.mk (0 : Site d → ℕ) ⁻¹' E
  refine (measure_mono (Set.preimage_mono (subset_toMeasurable (wovenMeasure d) F))).trans_eq ?_
  rw [hz.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]

/-- `Stabilizes` reads only the arrows, the jumps and the occupation, which the two models share. -/
private lemma stabilizes_woven [NeZero d] {N R : ℕ} {M : ℝ} {ν0 : Site d → ℕ}
    {ω : Site d → ℕ → Instr d} {t : Tuple d} (h : Stabilizes (arwModel d 1) N M R ν0 ω t) :
    Stabilizes (wovenModel d) N M R ν0 ω t :=
  ⟨h.domain, h.seed, h.vanish, h.cap, h.balance, h.stab⟩

private lemma mem_nbox_trans {c w v : Site d} {r r' R : ℕ} (h1 : w ∈ nbox c r)
    (h2 : v ∈ nbox w r') (h : r + r' ≤ R) : v ∈ nbox c R := by
  rw [mem_nbox_iff] at h1 h2 ⊢
  intro i
  have := h1 i
  have := h2 i
  omega

private lemma mem_nbox_self (c : Site d) (r : ℕ) : c ∈ nbox c r := by
  rw [mem_nbox_iff]
  intro i
  omega

/-- A stabilization of a finite set which is large at the centre of an empty cube and at most four
times as large on the whole cube puts the instructions there in the bad set of the growth
estimate: in the cube it is a stabilization with particles coming from outside. -/
private lemma mem_bad_of_cube [NeZero d] (hsub : SubStab) (hshift : ShiftInv)
    (htuple : KilledTupleC) (hcongr : StabCongr) (hd : 1 ≤ d)
    (ρ : ℝ) (hρ0 : 0 < ρ) (A s : ℕ) (W : Finset (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d)
    (hfin : ∀ (V : Finset (Site d)) (h : Site d → ℕ) x, odoV d V (h, ins) x ≠ ⊤)
    (z : Site d) (hzW : nbox z (A * s + 1) ⊆ W) (h0 : ∀ y ∈ nbox z (A * s + 1), h y = 0)
    (Bad : Set ((Site d → ℕ) × (Site d → ℕ → Instr d)))
    (hBad : ∀ ω ∉ Bad, ∀ t : Tuple d,
      Stabilizes (wovenModel d) (A * s) 4 s ω.1 ω.2 t → (s : ℝ) ^ 2 ≤ t.u 0 →
        (((0 : ℝ≥0) : ℝ) < ρ → t.S = ∅ → False) ∧
        (ρ < ((0 : ℝ≥0) : ℝ) → ↑(nbox (0 : Site d) (A * s)) ⊆ t.V → False))
    (hz : s ^ 2 ≤ ((arwModel d 1).jumps W h ins z).toNat)
    (hcap : ∀ y ∈ nbox z (A * s + 1), ((arwModel d 1).jumps W h ins y).toNat ≤ 4 * s ^ 2) :
    ((0 : Site d → ℕ), fun y => ins (y + z)) ∈ Bad := by
  by_contra hbad
  set Q := nbox z (A * s + 1) with hQ
  set h' : Site d → ℕ := fun w => h w + arrivals ((arwModel d 1).arrow ins)
    (fun x => ((arwModel d 1).jumps W h ins x).toNat)
    ((Finset.univ.image (nbr w)).filter fun y => y ∉ Q) w with hh'
  have hS : ∀ x ∈ Q, (arwModel d 1).jumps Q h' ins x = (arwModel d 1).jumps W h ins x ∧
      (arwModel d 1).occ Q h' ins x = (arwModel d 1).occ W h ins x :=
    hsub d 1 W Q hzW h ins (hfin W h)
  have himg : Q.image (fun y => y - z) = nbox (0 : Site d) (A * s + 1) := by
    ext w
    have e : w ∈ Q.image (fun y => y - z) ↔ w + z ∈ Q := by
      refine ⟨fun hw => ?_, fun hw => Finset.mem_image.2 ⟨_, hw, add_sub_cancel_right w z⟩⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      simpa using hy
    rw [e, hQ, mem_nbox_iff, mem_nbox_iff]
    refine forall_congr' fun i => ?_
    simp only [Pi.add_apply, Pi.zero_apply]
    omega
  have hmem : ∀ x ∈ nbox (0 : Site d) (A * s + 1), x + z ∈ Q := by
    intro x hx
    rw [hQ, mem_nbox_iff]
    rw [mem_nbox_iff] at hx
    intro i
    have := hx i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega
  have hj : ∀ x ∈ nbox (0 : Site d) (A * s + 1),
      (arwModel d 1).jumps (nbox (0 : Site d) (A * s + 1)) (fun y => h' (y + z))
        (fun y => ins (y + z)) x = (arwModel d 1).jumps W h ins (x + z) := fun x hx => by
    rw [← himg, ((hshift d 1 one_pos z).2 Q h' ins x).1]
    exact (hS _ (hmem x hx)).1
  have hfin' : ∀ x, odoV d (nbox (0 : Site d) (A * s + 1))
      (fun y => h' (y + z), fun y => ins (y + z)) x ≠ ⊤ := fun x => by
    have e := odoV_translate z (h', ins) (nbox (0 : Site d) (A * s + 1)) x
    exact e.symm ▸ hfin _ _ _
  have hst := htuple d hd 1 one_pos (nbox (0 : Site d) (A * s + 1))
    (KilledEqAux.nbox_isCube _) (fun y => h' (y + z)) (fun y => ins (y + z)) hfin' (A * s) s 4
    fun x hx => by
      rw [hj x hx]
      exact_mod_cast hcap _ (hmem x hx)
  have h00 : ∀ x ∈ nbox (0 : Site d) (A * s), h' (x + z) = (0 : Site d → ℕ) x := by
    intro x hx
    have hxz : x + z ∈ nbox z (A * s) := by
      rw [mem_nbox_iff] at hx ⊢
      intro i
      have := hx i
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      omega
    have hnb : ((Finset.univ.image (nbr (x + z))).filter fun y => y ∉ Q) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y hy => not_not.2 ?_
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      refine mem_nbox_trans hxz (r' := 1) ?_ le_rfl
      rw [mem_nbox_iff]
      intro i
      simp only [nbr, Function.update_apply]
      split_ifs with hi <;> try subst hi
      all_goals omega
    have hxQ : x + z ∈ Q := mem_nbox_trans hxz (mem_nbox_self _ 1) le_rfl
    simp only [hh', hnb, h0 _ hxQ, arrivals, Finset.sum_empty, add_zero, Pi.zero_apply]
  have hst0 := hcongr d 1 (A * s) 4 s _ 0 _ _ h00 hst
  have h0Q : (0 : Site d) ∈ nbox (0 : Site d) (A * s + 1) := mem_nbox_self _ _
  refine (hBad (0, fun y => ins (y + z)) hbad _ (stabilizes_woven hst0) ?_).1 (by simpa using hρ0) rfl
  change (s : ℝ) ^ 2 ≤ ((((arwModel d 1).jumps (nbox (0 : Site d) (A * s + 1))
    (fun y => h' (y + z)) (fun y => ins (y + z)) 0).toNat : ℕ) : ℝ)
  rw [hj 0 h0Q, zero_add]
  exact_mod_cast hz

private lemma dependsOn_union {B : Finset (Site d)} {S T : Set (Site d → ℕ → Instr d)}
    (hS : DependsOn B S) (hT : DependsOn B T) : DependsOn B (S ∪ T) :=
  ⟨hS.1.union hT.1, fun ω ω' h => or_congr (hS.2 ω ω' h) (hT.2 ω ω' h)⟩

theorem CoverPiece_holds : CoverPiece := by
  intro hfacts hprob hdet hbf hsub hshiftW hshift htuple hcongr d _ hd hgrow ρ hρ hρ0 hconc
  have := (hfacts d).1
  obtain ⟨A, hA, c, hc, C, hB⟩ :=
    hgrow ρ hρ hconc 0 (by simpa using hρ0.ne) 4 (by norm_num)
  obtain ⟨C', c1, hc1, hDK⟩ := hprob d hd
  have hB' : ∀ R : ℕ, ∃ B : Set ((Site d → ℕ) × (Site d → ℕ → Instr d)), 1 ≤ R →
      MeasurableSet B ∧ LocalOn (wovenModel d) (nbox (0 : Site d) (A * R + 1)) B ∧
      poissonInput (wovenModel d) 0 B ≤ ENNReal.ofReal (C * Real.exp (-c * R)) ∧
      ∀ ω ∉ B, ∀ t : Tuple d, Stabilizes (wovenModel d) (A * R) 4 R ω.1 ω.2 t →
        (R : ℝ) ^ 2 ≤ t.u 0 → (((0 : ℝ≥0) : ℝ) < ρ → t.S = ∅ → False) ∧
          (ρ < ((0 : ℝ≥0) : ℝ) → ↑(nbox (0 : Site d) (A * R)) ⊆ t.V → False) := fun R => by
    by_cases h : 1 ≤ R
    · obtain ⟨B, hB1⟩ := hB R h
      exact ⟨B, fun _ => hB1⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose B hB using hB'
  refine ⟨A, hA, min c (c1 / 2), lt_min hc (half_pos hc1),
    max C 0 + max C' 0 * (2 / c1), 2, fun R0 hR0 => ?_⟩
  intro b
  have hs1 : ∀ j : ℕ, 1 ≤ 2 ^ j * R0 := fun j => Nat.mul_pos (Nat.two_pow_pos j) (by omega)
  have hK : 2 ≤ R0 ^ 2 := hR0.trans (Nat.le_self_pow two_ne_zero R0)
  have hL : (R0 ^ 2) ^ 2 = R0 ^ 4 := by ring
  have hb : ∀ j, b j = 4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0)) := fun _ => rfl
  refine ⟨fun j z => (fun ins => ((0 : Site d → ℕ), fun y => ins (y + z))) ⁻¹' B (2 ^ j * R0)
    ∪ (if j = 0 then DKEvent d (R0 ^ 2) z else ∅), fun j z => ?_, fun j z => ?_,
    fun H l x0 hH => ?_⟩
  · refine dependsOn_union (dependsOn_shift 1 z (A * (2 ^ j * R0) + 1) _ (by rw [hb]; omega) _
      (hB _ (hs1 j)).1 (hB _ (hs1 j)).2.1) ?_
    split_ifs with hj
    · exact dependsOn_DKEvent _ _ _ (by rw [hb, hL]; omega)
    · exact ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  · set e := Real.exp (-min c (c1 / 2) * (2 ^ j * R0 : ℕ)) with he
    have hE : wovenMeasure d
        ((fun ins => ((0 : Site d → ℕ), fun y => ins (y + z))) ⁻¹' B (2 ^ j * R0))
          ≤ ENNReal.ofReal (max C 0 * e) := by
      refine (woven_poisson_zero_le z (hshiftW d z) _).trans
        ((hB _ (hs1 j)).2.2.1.trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right (min_le_left c (c1 / 2))
        (Nat.cast_nonneg (α := ℝ) (2 ^ j * R0))
      linarith
    have hD : wovenMeasure d (if j = 0 then DKEvent d (R0 ^ 2) z else ∅)
        ≤ ENNReal.ofReal (max C' 0 * (2 / c1) * e) := by
      by_cases hj : j = 0
      · rw [ite_eq_left hj]
        refine (hDK _ hK z).trans (ENNReal.ofReal_le_ofReal ?_)
        have h := scale_bound (R0 : ℝ) c1 (min c (c1 / 2))
          (by exact_mod_cast (show 1 ≤ R0 by omega)) hc1 (min_le_right _ _)
        have e0 : e = Real.exp (-min c (c1 / 2) * R0) := by
          rw [he, hj, pow_zero, one_mul]
        push_cast
        rw [e0, mul_assoc, mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left h (le_max_right _ _))
      · rw [ite_eq_right hj, measure_empty]
        exact zero_le
    refine (measure_union_le _ _).trans ((add_le_add hE hD).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (le_max_right _ _) (div_nonneg two_pos.le hc1.le))
        (Real.exp_pos _).le), add_mul]
  filter_upwards [woven_ae_odoV_finite hbf hd] with ins ⟨hinf, hfin⟩
  rintro ⟨V, h, Γ, xe, hchain, hhead, hlast, hfar, hone, hemp, hsmall⟩
  refine ⟨Γ, hchain, hhead, ⟨xe, hlast, hfar⟩, fun x hx => ?_⟩
  have hHL : R0 ^ 4 + 1 ≤ H := by omega
  have hnear : ∀ y ∈ nbox x H, y ∈ V ∧ h y = 0 := fun y hy => hemp y ⟨x, hx, hy⟩
  have hsub1 : ∀ r ≤ H, ∀ y ∈ nbox x r, y ∈ nbox x H := fun r hr y hy =>
    mem_nbox_trans (mem_nbox_self x 0) hy (by omega)
  by_cases h1 : ∀ y ∈ nbox x ((R0 ^ 2) ^ 2 + 1),
      odoIn (arwModel d 1) V h ins y < ((R0 ^ 2 : ℕ) : ℕ∞)
  · refine ⟨0, x, mem_nbox_self _ _, Or.inr ?_⟩
    change ins ∈ if 0 = 0 then DKEvent d (R0 ^ 2) x else ∅
    rw [ite_eq_left rfl]
    have hin : ∀ y ∈ nbox x ((R0 ^ 2) ^ 2), y ∈ nbox x H :=
      hsub1 _ (by rw [hL]; omega)
    exact hdet d hd 1 one_pos _ hK ins hinf V h x (fun y hy => (hnear y (hin y hy)).1)
      (fun y hy => (hnear y (hin y hy)).2) h1 (hone x hx)
  push Not at h1
  obtain ⟨y0, hy0, hy0K⟩ := h1
  set T := ⌊1 / (16 * (A : ℝ) ^ 2) * (H : ℝ) ^ 2⌋₊ with hT
  have hTV : ∀ y ∈ nbox x H, odoIn (arwModel d 1) V h ins y ≤ (T : ℕ∞) := fun y hy =>
    hsmall y ⟨x, hx, hy⟩
  obtain ⟨W, hFW, -, hW⟩ := exists_finset_odoIn 1 V h ins (fun Q y => hfin Q h y) (nbox x H)
    (fun y hy => (hnear y hy).1) T hTV
  set J : Site d → ℕ := fun y => ((arwModel d 1).jumps W h ins y).toNat with hJ
  have hJT : ∀ y ∈ nbox x H, J y ≤ T := fun y hy => by
    refine ENat.toNat_le_of_le_natCast ?_
    rw [hW y hy]
    exact hTV y hy
  have hscale : ∀ s t : ℕ, s ^ 2 ≤ t → t ≤ T → 4 * (A * s) ≤ H := by
    intro s t hst htT
    have h3 : ((s ^ 2 : ℕ) : ℝ) ≤ 1 / (16 * (A : ℝ) ^ 2) * (H : ℝ) ^ 2 :=
      (Nat.cast_le.2 (hst.trans htT)).trans (Nat.floor_le (by positivity))
    have hA0 : (0 : ℝ) < 16 * (A : ℝ) ^ 2 := by
      have : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
      positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hA0] at h3
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    have : (((4 * (A * s)) ^ 2 : ℕ) : ℝ) ≤ ((H ^ 2 : ℕ) : ℝ) := by
      push_cast at h3 ⊢
      linear_combination h3
    exact_mod_cast this
  have hnum : ∀ j : ℕ, 2 * j ≤ 2 ^ j * R0 ∧ R0 ≤ 2 ^ j * R0 ∧
      2 * (2 ^ j * R0) ≤ A * (2 ^ j * R0) := fun j => by
    refine ⟨?_, Nat.le_mul_of_pos_left R0 (Nat.two_pow_pos j), Nat.mul_le_mul_right _ hA⟩
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self).le hR0
  -- the iteration over the scales
  let P : ℕ → Site d → Prop := fun j z => (2 ^ j * R0) ^ 2 ≤ J z ∧
    ∃ r, z ∈ nbox x r ∧ r ≤ H ∧ r + A * R0 = R0 ^ 4 + 1 + A * (2 ^ j * R0) + j
  have hin : ∀ j z, P j z → 4 * (A * (2 ^ j * R0)) ≤ H ∧
      ∀ y ∈ nbox z (A * (2 ^ j * R0) + 1), y ∈ nbox x H := by
    rintro j z ⟨hJz, r, hzr, hrH, hr⟩
    have h4 := hscale _ _ hJz (hJT z (hsub1 r hrH z hzr))
    refine ⟨h4, fun y hy => mem_nbox_trans hzr hy ?_⟩
    have h5 := hnum j
    have h6 : A * R0 ≤ A * (2 ^ j * R0) := Nat.mul_le_mul_left _ h5.2.1
    omega
  have hex : ∃ j z, P j z ∧ ∀ y ∈ nbox z (A * (2 ^ j * R0) + 1), J y ≤ 4 * (2 ^ j * R0) ^ 2 := by
    by_contra hno
    push Not at hno
    have hall : ∀ j, ∃ z, P j z := by
      intro j
      induction j with
      | zero =>
        have hy0H : y0 ∈ nbox x H := hsub1 _ (by rw [hL]; omega) y0 hy0
        refine ⟨y0, ?_, R0 ^ 4 + 1, hL ▸ hy0, by omega, by rw [pow_zero, one_mul]; omega⟩
        rw [← hW y0 hy0H] at hy0K
        rw [pow_zero, one_mul]
        have hne : (arwModel d 1).jumps W h ins y0 ≠ ⊤ := by
          rw [hW y0 hy0H]
          exact ne_top_of_le_ne_top (ENat.natCast_ne_top T) (hTV y0 hy0H)
        exact ENat.toNat_le_toNat hy0K hne
      | succ j ih =>
        obtain ⟨z, hz⟩ := ih
        obtain ⟨y, hy, hyJ⟩ := hno j z hz
        have h4 := (hin j z hz).1
        have h5 := hnum j
        obtain ⟨-, r, hzr, -, hr⟩ := hz
        have h6 : A * R0 ≤ A * (2 ^ j * R0) := Nat.mul_le_mul_left _ h5.2.1
        have e : 2 ^ (j + 1) * R0 = 2 * (2 ^ j * R0) := by ring
        refine ⟨y, ?_, r + (A * (2 ^ j * R0) + 1), mem_nbox_trans hzr hy le_rfl, by omega, ?_⟩
        · rw [e, show (2 * (2 ^ j * R0)) ^ 2 = 4 * (2 ^ j * R0) ^ 2 by ring]
          exact hyJ.le
        · rw [e, Nat.mul_left_comm A 2]
          omega
    obtain ⟨z, hz⟩ := hall H
    have h4 := (hin H z hz).1
    have h5 := hnum H
    have h6 : H < 2 ^ H * R0 :=
      Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨j, z, hPz, hcap⟩ := hex
  obtain ⟨h4, hzH⟩ := hin j z hPz
  obtain ⟨hJz, r, hzr, -, hr⟩ := hPz
  refine ⟨j, z, ?_, Or.inl ?_⟩
  · have hxz : x ∈ nbox z r := by
      rw [mem_nbox_iff] at hzr ⊢
      intro i
      have := hzr i
      omega
    refine mem_nbox_trans (mem_nbox_self z 0) hxz ?_
    have := hnum j
    rw [hb]
    omega
  exact mem_bad_of_cube hsub hshift htuple hcongr hd ρ hρ0 A _ W h ins hfin z
    (fun y hy => hFW (hzH y hy)) (fun y hy => (hnear y (hzH y hy)).2) _
    (hB _ (hs1 j)).2.2.2 hJz hcap

end SandpilePoint
