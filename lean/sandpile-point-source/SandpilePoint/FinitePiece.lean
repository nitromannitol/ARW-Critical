/-
`FinitePiece`: the point-source stabilization of the woven lists on the whole lattice is almost
surely finite and stays in a box (l.1070-1076).

Copied, at commit ad3ed2e, from ArwPoint/FiniteStab.lean, with the woven law in
place of the law of rate `lam`.
-/
import SandpilePoint.Pieces
import ArwPoint.Toppling

open ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim MeasureTheory Filter Topology

namespace SandpilePoint

variable {d : ℕ}

private lemma supNorm_le_iff (x : Site d) (r : ℕ) : supNorm x ≤ r ↔ ∀ k, (x k).natAbs ≤ r := by
  simp [supNorm, Finset.sup_le_iff]

private lemma natAbs_le_supNorm (x : Site d) (k : Fin d) : (x k).natAbs ≤ supNorm x :=
  (supNorm_le_iff x _).1 le_rfl k

private lemma mem_nbox_zero (x : Site d) (r : ℕ) : x ∈ nbox (0 : Site d) r ↔ supNorm x ≤ r := by
  rw [supNorm_le_iff]
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
  exact forall_congr' fun k => by omega

private lemma card_nbox_zero (r : ℕ) : (nbox (0 : Site d) r).card = (2 * r + 1) ^ d := by
  have h : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - r) ((0 : Site d) i + r)).card =
      2 * r + 1 := by
    intro i
    rw [Int.card_Icc, Pi.zero_apply]
    omega
  rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma nbox_zero_eq_shift (r : ℕ) :
    nbox (0 : Site d) r = ArwDensity.shift d (fun _ => -(r : ℤ)) (cube d (2 * r + 1)) := by
  ext x
  simp only [nbox, ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_Ico, Pi.zero_apply]
  refine forall_congr' fun k => ?_
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
  omega

private lemma supNorm_adj {a b : Site d} (h : Adj a b) : supNorm b ≤ supNorm a + 1 := by
  refine (supNorm_le_iff _ _).2 fun k => ?_
  have h1 : (a k - b k).natAbs ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun k => (a k - b k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have h2 := natAbs_le_supNorm a k
  omega

/-- A path from the origin which gets to maximum norm `2 r` has a part which crosses from norm
`r` to norm `2 r`. -/
private lemma exists_crossing (Γ : List (Site d)) (hc : Γ.IsChain Adj) (h0 : Γ.head? = some 0)
    (y : Site d) (hy : y ∈ Γ) (r : ℕ) (hr : 1 ≤ r) (hfar : 2 * r ≤ supNorm y) :
    ∃ (Δ : List (Site d)) (a b : Site d), Δ.IsChain Adj ∧ Δ.head? = some a ∧
      Δ.getLast? = some b ∧ supNorm a ≤ r ∧ supNorm b = 2 * r ∧
      ∀ x ∈ Δ, x ∈ Γ ∧ r ≤ supNorm x ∧ supNorm x ≤ 2 * r := by
  classical
  set g : ℕ → Site d := fun i => Γ.getD i 0 with hg
  have hget : ∀ i (hi : i < Γ.length), g i = Γ[i] := fun i hi => by simp [hg, hi]
  have hadj : ∀ i, i + 1 < Γ.length → Adj (g i) (g (i + 1)) := fun i hi => by
    rw [hget i (by omega), hget (i + 1) hi]
    exact List.isChain_iff_getElem.1 hc i hi
  have hex : ∃ j, j < Γ.length ∧ 2 * r ≤ supNorm (g j) := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨j, hj, by rwa [hget j hj]⟩
  set j := Nat.find hex with hjdef
  obtain ⟨hjlen, hjfar⟩ : j < Γ.length ∧ 2 * r ≤ supNorm (g j) := Nat.find_spec hex
  have hbefore : ∀ k < j, supNorm (g k) < 2 * r := fun k hk => by
    have := Nat.find_min hex hk
    have hklen : k < Γ.length := hk.trans hjlen
    omega
  have hg0 : supNorm (g 0) ≤ r := by
    have : g 0 = 0 := by
      simp [hg, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h0]
    rw [this, supNorm_le_iff]
    simp
  set i := Nat.findGreatest (fun i => supNorm (g i) ≤ r) j with hidef
  have hir : supNorm (g i) ≤ r :=
    Nat.findGreatest_spec (P := fun i => supNorm (g i) ≤ r) (Nat.zero_le j) hg0
  have hij : i ≤ j := Nat.findGreatest_le j
  have hafter : ∀ k, i < k → k ≤ j → r < supNorm (g k) := fun k h1 h2 =>
    not_le.1 (Nat.findGreatest_is_greatest (P := fun i => supNorm (g i) ≤ r) (n := j) h1 h2)
  have hilt : i < j := lt_of_le_of_ne hij fun h => by
    rw [h] at hir
    omega
  have hrange : ∀ k, i ≤ k → k ≤ j → r ≤ supNorm (g k) ∧ supNorm (g k) ≤ 2 * r := by
    intro k h1 h2
    constructor
    · rcases h1.lt_or_eq with h | rfl
      · exact (hafter k h h2).le
      · have h3 := hafter (i + 1) (by omega) (by omega)
        have h4 := supNorm_adj (hadj i (by omega))
        omega
    · rcases h2.lt_or_eq with h | rfl
      · exact (hbefore k h).le
      · have h3 := hbefore (j - 1) (by omega)
        have h4 := supNorm_adj (hadj (j - 1) (by omega))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h4
        omega
  refine ⟨(List.range (j - i + 1)).map fun k => g (i + k), g i, g j, ?_, ?_, ?_, hir, ?_, ?_⟩
  · refine List.isChain_iff_getElem.2 fun k hk => ?_
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact hadj (i + k) (by omega)
  · rw [List.range_succ_eq_map]
    simp
  · rw [List.range_succ, List.map_append]
    simp [Nat.add_sub_cancel' hij]
  · exact le_antisymm (hrange j hij le_rfl).2 hjfar
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hk
    have hlen : i + k < Γ.length := by omega
    refine ⟨?_, hrange (i + k) (by omega) (by omega)⟩
    rw [hget _ hlen]
    exact List.getElem_mem _

private lemma walkOdo_mono_set {Q V : Finset (Site d)} (hQ : Q ⊆ V) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (x : Site d) : walkOdo d Q h a x ≤ walkOdo d V h a x :=
  iSup₂_le fun l hl => le_iSup₂_of_le l (hl.mono hQ) le_rfl

/-- A particle outside `B_{3r}` while the walks in `B_{3r}` stay below `θ (r/10)²` forces a long
empty path. -/
private lemma longEmptyPath_of_exit [NeZero d] (hJ : JumpsLeWalk)
    (hP : PathOut) (n r : ℕ) (hr : 20 ≤ r) (θ : ℝ) (ins : Site d → ℕ → Instr d)
    (hinf : ∀ y, {j | ins y j ≠ none}.Infinite)
    (hfin : ∀ x, odoV d (nbox (0 : Site d) (3 * r)) (Pi.single 0 n, ins) x ≠ ⊤)
    (hwalk : ∀ z ∈ nbox (0 : Site d) (3 * r), walkOdo d (nbox (0 : Site d) (3 * r))
      (Pi.single 0 n) ((arwModel d 1).arrow ins) z ≤ (⌊θ * ((r / 10 : ℕ) : ℝ) ^ 2⌋₊ : ℕ∞))
    (x : Site d) (hx : x ∉ nbox (0 : Site d) (3 * r))
    (hpart : 0 < partCount d (Pi.single 0 n, ins)
      (fun z => (odoV d (nbox (0 : Site d) (3 * r)) (Pi.single 0 n, ins) z).toNat) x) :
    ∃ x0 ∈ nbox (0 : Site d) r, LongEmptyPath (arwModel d 1) θ (r / 10) r x0 ins := by
  set V := nbox (0 : Site d) (3 * r) with hV
  have hxfar : 3 * r < supNorm x := not_le.1 fun h => hx ((mem_nbox_zero _ _).2 h)
  have hx0 : x ≠ 0 := by
    intro h
    exact hx (h ▸ (mem_nbox_zero _ _).2 ((supNorm_le_iff _ _).2 (by simp)))
  obtain ⟨Γ, h1, h2, h3, h4⟩ := hP d 1 one_pos V n ins hfin x hx0 (Or.inl hpart)
  obtain ⟨Δ, a, b, c1, c2, c3, ha, hb, hmem⟩ :=
    exists_crossing Γ h1 h2 x (List.mem_of_getLast? h3) r (by omega) (by omega)
  have hnear : ∀ z ∈ nearPath (r / 10) Δ, z ∈ V ∧ (Pi.single 0 n : Site d → ℕ) z = 0 := by
    rintro z ⟨w, hw, hz⟩
    obtain ⟨-, hw1, hw2⟩ := hmem w hw
    simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hz
    constructor
    · refine (mem_nbox_zero _ _).2 ((supNorm_le_iff _ _).2 fun k => ?_)
      have := natAbs_le_supNorm w k
      have := hz k
      omega
    · refine Pi.single_eq_of_ne (fun h => ?_) _
      have : supNorm w ≤ r / 10 := (supNorm_le_iff _ _).2 fun k => by
        have := hz k
        rw [h, Pi.zero_apply] at this
        omega
      omega
  refine ⟨a, (mem_nbox_zero _ _).2 ha, ↑V, Pi.single 0 n, Δ, b, c1, c2, c3, ?_, ?_, hnear, ?_⟩
  · have : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ this fun k => (b k).natAbs
    change supNorm b = (b k).natAbs at hk
    refine ⟨k, ?_⟩
    have := natAbs_le_supNorm a k
    rw [Int.abs_eq_natAbs]
    omega
  · intro z hz
    obtain ⟨hzΓ, -, hz2⟩ := hmem z hz
    have hzx : z ≠ x := by
      intro h
      rw [h] at hz2
      omega
    exact (h4 z hzΓ hzx).trans (le_iSup₂_of_le V subset_rfl le_rfl)
  · intro z hz
    refine iSup₂_le fun Q hQ => ?_
    have hQV : Q ⊆ V := Finset.coe_subset.1 hQ
    exact (hJ d 1 Q _ ins (fun y _ => hinf y) z).trans
      ((walkOdo_mono_set hQV _ _ z).trans (hwalk z (hnear z hz).1))

/-- The number of visits at one site of `B_{3r}` exceeds `θ (r/10)²` with exponentially small
probability. -/
private lemma walk_tail (hW : WalkConc) (hG : GreenBasic) [NeZero d] (hd : 2 ≤ d) (n : ℕ)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ r : ℕ in atTop, ∀ z ∈ nbox (0 : Site d) (3 * r),
      arrowMeasure d {a | ¬ walkOdo d (nbox (0 : Site d) (3 * r)) (Pi.single 0 n) a z
          ≤ (⌊θ * ((r / 10 : ℕ) : ℝ) ^ 2⌋₊ : ℕ∞)}
        ≤ ENNReal.ofReal (2 * Real.exp (-κ * r)) := by
  obtain ⟨c, hc, hconc⟩ := hW d (by omega)
  simp only [gBound_of_two_le hd] at hconc
  obtain ⟨C, hC, hgreen⟩ := hG d hd
  refine ⟨c * θ / 22400, by positivity, ?_⟩
  have hbig : ∀ᶠ r : ℕ in atTop, 11200 * n * C / θ ≤ (r : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbig, eventually_ge_atTop 20] with r hr1 hr2 z hz
  set m := 2 * (3 * r) + 1 with hm
  have hm1 : 1 ≤ m := by omega
  rw [nbox_zero_eq_shift (3 * r)] at hz ⊢
  set Q := ArwDensity.shift d (fun _ => -((3 * r : ℕ) : ℤ)) (cube d m) with hQ
  have h0Q : (0 : Site d) ∈ Q := by
    rw [hQ, hm, ← nbox_zero_eq_shift]
    exact (mem_nbox_zero _ _).2 ((supNorm_le_iff _ _).2 (by simp))
  set w := meanVisits d Q (Pi.single 0 n) ⟨z, hz⟩ with hw
  have hw' : w = greenMat d Q ⟨z, hz⟩ ⟨0, h0Q⟩ * n := by
    change ∑ i : Q, greenMat d Q ⟨z, hz⟩ i * ((Pi.single 0 n : Site d → ℕ) i.1 : ℝ) = _
    rw [Finset.sum_eq_single (⟨0, h0Q⟩ : Q)]
    · simp
    · intro i _ hi
      have : i.1 ≠ 0 := fun h => hi (Subtype.ext h)
      simp [Pi.single_eq_of_ne this]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hG' := (hgreen m hm1 (fun _ => -((3 * r : ℕ) : ℤ)) Q subset_rfl).2 ⟨z, hz⟩ ⟨0, h0Q⟩
  have hw0 : 0 ≤ w := hw' ▸ mul_nonneg hG'.1 n.cast_nonneg
  have hrR : (20 : ℝ) ≤ r := by exact_mod_cast hr2
  have hmR : (m : ℝ) = 6 * r + 1 := by
    rw [hm]
    push_cast
    ring
  have hlog0 : 0 < Real.log (2 * m) := by
    refine Real.log_pos ?_
    rw [hmR]
    linarith
  have hlog : Real.log (2 * m) ≤ 14 * r := by
    have := Real.log_le_self (show (0 : ℝ) ≤ 2 * m by positivity)
    rw [hmR] at this ⊢
    linarith
  set H : ℝ := ((r / 10 : ℕ) : ℝ) with hH
  have hHr : (r : ℝ) / 20 ≤ H := by
    have : r ≤ 20 * (r / 10) := by omega
    have : (r : ℝ) ≤ 20 * H := by
      rw [hH]
      exact_mod_cast this
    linarith
  set t : ℝ := θ * H ^ 2 / 2 with ht
  have htr : θ * (r : ℝ) ^ 2 / 800 ≤ t := by
    have : ((r : ℝ) / 20) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) hHr 2
    have := mul_le_mul_of_nonneg_left this hθ.le
    rw [ht]
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htr
  have hwt : w ≤ t := by
    have h1 : w ≤ C * Real.log (2 * m) * n := by
      rw [hw']
      exact mul_le_mul_of_nonneg_right (hG'.2.1.trans hG'.2.2) n.cast_nonneg
    have h2 : C * Real.log (2 * m) * n ≤ C * (14 * r) * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le) n.cast_nonneg
    have h3 : 11200 * n * C ≤ r * θ := (div_le_iff₀ hθ).1 hr1
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ r by positivity)
    have h5 : C * (14 * r) * n ≤ θ * (r : ℝ) ^ 2 / 800 := by
      rw [le_div_iff₀ (by norm_num)]
      linear_combination h4
    exact h1.trans (h2.trans (h5.trans htr))
  refine (measure_mono ?_).trans ((hconc m hm1 _ (Pi.single 0 n) ⟨z, hz⟩ t ht0).trans ?_)
  · intro a ha k hk
    by_contra hlt
    refine ha ?_
    refine (show walkOdo d Q (Pi.single 0 n) a z = (k : ℕ∞) from hk).trans_le ?_
    rw [Nat.cast_le]
    refine Nat.le_floor ?_
    have := (abs_lt.1 (not_le.1 hlt)).2
    have : θ * H ^ 2 = 2 * t := by
      rw [ht]
      ring
    change (k : ℝ) ≤ θ * H ^ 2
    linarith
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
    have key : θ * r / 22400 ≤ t ^ 2 / (Real.log (2 * m) * (w + t)) := by
      have hden : 0 < Real.log (2 * m) * (w + t) := mul_pos hlog0 (by linarith)
      rw [le_div_iff₀ hden]
      have h1 : Real.log (2 * m) * (w + t) ≤ 14 * r * (2 * t) :=
        mul_le_mul hlog (by linarith) (by linarith) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ θ * r / 22400 by positivity)
      have h3 := mul_le_mul_of_nonneg_right htr ht0.le
      linear_combination h2 + h3
    have := mul_le_mul_of_nonneg_left key hc.le
    rw [show -c * t ^ 2 / (Real.log (2 * m) * (w + t))
      = -(c * (t ^ 2 / (Real.log (2 * m) * (w + t)))) by ring]
    linear_combination this

private lemma tendsto_card_mul_exp (a : ℕ) (b : ℝ) (hb : 0 < b) (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun r : ℕ => ((2 * (a * r) + 1) ^ d : ℕ) * (A * Real.exp (-b * r))) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℕ => A * (2 * a + 1) ^ d * ((r : ℝ) ^ (d : ℝ) * Real.exp (-b * r)))
      atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) b hb).comp
      tendsto_natCast_atTop_atTop
    simpa using this.const_mul (A * (2 * a + 1) ^ d)
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (2 * ((a : ℝ) * r) + 1) ^ d ≤ ((2 * a + 1) * r) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linear_combination hr') d
  rw [Real.rpow_natCast]
  push_cast
  rw [mul_pow] at h1
  have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hA (Real.exp_pos (-b * r)).le)
  linear_combination this

theorem FinitePiece_holds : FinitePiece := by
  intro hE hW hG hJ hA hB hP hN d _ hd ρ hρ hρ0 hconc n
  obtain ⟨θ, hθ, c, hc, H0, -, Cp, hpath⟩ := hE d hd ρ hρ hρ0 hconc
  obtain ⟨κ, hκ, hwalk⟩ := walk_tail (d := d) hW hG hd n θ hθ
  obtain ⟨harr, hmap⟩ := hA d
  have hpush : ∀ S : Set (Site d → ℕ → Fin d × Bool),
      wovenMeasure d ((arwModel d 1).arrow ⁻¹' S) ≤ arrowMeasure d S := fun S =>
    (Measure.le_map_apply harr.aemeasurable S).trans_eq (DFunLike.congr_fun hmap S)
  have hgood : ∀ᵐ ins ∂wovenMeasure d, (∀ y, {j | ins y j ≠ none}.Infinite) ∧
      ∀ r x, odoV d (nbox (0 : Site d) (3 * r)) (Pi.single 0 n, ins) x ≠ ⊤ := by
    have h := fun r => hB d (by omega) (nbox (0 : Site d) (3 * r)) (Pi.single 0 n)
    filter_upwards [ae_all_iff.2 h] with ins hins
    exact ⟨(hins 0).1, fun r => (hins r).2⟩
  set bad : ℕ → Set (Site d → ℕ → Instr d) := fun r =>
    {ins | ∃ x ∉ nbox (0 : Site d) (3 * r), 0 < partCount d (Pi.single 0 n, ins)
      (fun z => (odoV d (nbox (0 : Site d) (3 * r)) (Pi.single 0 n, ins) z).toNat) x} with hbad
  have hmain : ∀ᵐ ins ∂wovenMeasure d, ∃ r, ins ∉ bad r := by
    set G : Set (Site d → ℕ → Instr d) := {ins | (∀ y, {j | ins y j ≠ none}.Infinite) ∧
      ∀ r x, odoV d (nbox (0 : Site d) (3 * r)) (Pi.single 0 n, ins) x ≠ ⊤} with hGdef
    have hzero : wovenMeasure d (G ∩ ⋂ r, bad r) = 0 := by
      set A : ℝ := max Cp 0 with hAdef
      set eps : ℕ → ℝ := fun r => ((2 * (3 * r) + 1) ^ d : ℕ) * (2 * Real.exp (-κ * r))
        + ((2 * (1 * r) + 1) ^ d : ℕ) * (A * Real.exp (-c * r)) with heps
      have hlim : Tendsto (fun r => ENNReal.ofReal (eps r)) atTop (𝓝 0) := by
        have := (tendsto_card_mul_exp (d := d) 3 κ hκ 2 two_pos.le).add
          (tendsto_card_mul_exp (d := d) 1 c hc A (le_max_right _ _))
        rw [add_zero] at this
        have h0 : Tendsto eps atTop (𝓝 0) := this
        have h1 := ENNReal.tendsto_ofReal h0
        rwa [ENNReal.ofReal_zero] at h1
      refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
      filter_upwards [hwalk, eventually_ge_atTop (10 * H0 + 20)] with r hr hr20
      set V := nbox (0 : Site d) (3 * r) with hV
      set W : Site d → Set (Site d → ℕ → Instr d) := fun z => (arwModel d 1).arrow ⁻¹'
        {a | ¬ walkOdo d V (Pi.single 0 n) a z ≤ (⌊θ * ((r / 10 : ℕ) : ℝ) ^ 2⌋₊ : ℕ∞)} with hWdef
      set P : Site d → Set (Site d → ℕ → Instr d) := fun x0 =>
        {ins | LongEmptyPath (arwModel d 1) θ (r / 10) r x0 ins} with hPdef
      have hsub : G ∩ ⋂ r, bad r ⊆ (⋃ z ∈ V, W z) ∪ ⋃ x0 ∈ nbox (0 : Site d) r, P x0 := by
        rintro ins ⟨⟨hinf, hfin⟩, hb⟩
        obtain ⟨x, hx, hpart⟩ := Set.mem_iInter.1 hb r
        by_cases h : ∃ z ∈ V, ins ∈ W z
        · obtain ⟨z, hz, hzW⟩ := h
          exact Or.inl (Set.mem_biUnion hz hzW)
        push Not at h
        obtain ⟨x0, hx0, hL⟩ := longEmptyPath_of_exit hJ hP n r (by omega) θ ins hinf
          (hfin r) (fun z hz => not_not.1 (h z hz)) x hx hpart
        exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hx0) hL)
      have hWz : ∀ z ∈ V, wovenMeasure d (W z) ≤ ENNReal.ofReal (2 * Real.exp (-κ * r)) := by
        intro z hz
        exact (hpush _).trans (hr z hz)
      have hPx : ∀ x0 ∈ nbox (0 : Site d) r,
          wovenMeasure d (P x0) ≤ ENNReal.ofReal (A * Real.exp (-c * r)) := fun x0 _ =>
        (hpath (r / 10) (by omega) r (by omega) x0).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      have hsum : ∀ (s : ℕ) (F : Site d → Set (Site d → ℕ → Instr d)) (q : ℝ), 0 ≤ q →
          (∀ z ∈ nbox (0 : Site d) s, wovenMeasure d (F z) ≤ ENNReal.ofReal q) →
          wovenMeasure d (⋃ z ∈ nbox (0 : Site d) s, F z)
            ≤ ENNReal.ofReal (((2 * s + 1) ^ d : ℕ) * q) := by
        intro s F q _ hF
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hF).trans ?_)
        rw [Finset.sum_const, card_nbox_zero, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [heps]
      dsimp only
      rw [ENNReal.ofReal_add (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)),
        one_mul]
      exact add_le_add (hsum (3 * r) W _ (by positivity) hWz)
        (hsum r P _ (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hPx)
    have hnot : ∀ᵐ ins ∂wovenMeasure d, ins ∉ G ∩ ⋂ r, bad r :=
      measure_eq_zero_iff_ae_notMem.1 hzero
    filter_upwards [hgood, hnot] with ins h1 h2
    by_contra h
    push Not at h
    exact h2 ⟨h1, Set.mem_iInter.2 h⟩
  filter_upwards [hgood, hmain] with ins h1 h2
  obtain ⟨r, hr⟩ := h2
  refine ⟨3 * r, fun W hsub x => ⟨?_, h1.2 r x⟩⟩
  refine hN d _ W hsub (Pi.single 0 n) ins (fun y hy => ?_) (h1.2 r) (fun y hy => ?_) x
  · refine Pi.single_eq_of_ne (fun h => hy ?_) _
    rw [h, mem_nbox_zero, supNorm_le_iff]
    intro k
    exact Nat.zero_le _
  · by_contra h
    exact hr ⟨y, hy, Nat.pos_of_ne_zero h⟩

end SandpilePoint
