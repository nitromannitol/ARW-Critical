/-
Symmetry in final rotors: a bounded number of disks, each in a bounded number of periods,
carry every bond of the current change in a window of radius `S |q|`.

A lift of the circuit is known by its value of the transverse strip number `G`, and in the window `G` takes a
bounded number of values. Each lift that meets the window gets one disk, for the range of the other strip number
`F` on the window.
-/
import FinalRotors.J3Arc
import FinalRotors.J3Cross
import FinalRotors.J3Strip
import FinalRotors.J3Disk
import FinalRotors.J3Lines

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace J3Place

lemma flowZ_back (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) : flowZ F (x + step d) (d + 2) = -flowZ F x d := by
  have h4 : ∀ e : Fin 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide
  have s0 : step (0 : Fin 4) = unitStep 0 := by decide
  have s1 : step (1 : Fin 4) = unitStep 1 := by decide
  have s2 : step (2 : Fin 4) = -unitStep 0 := by decide
  have s3 : step (3 : Fin 4) = -unitStep 1 := by decide
  rcases h4 d with rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 4) + 2 = 2 by decide, s0]
    show -F 0 (x + unitStep 0 - unitStep 0) = -F 0 x
    rw [add_sub_cancel_right]
  · rw [show (1 : Fin 4) + 2 = 3 by decide, s1]
    show -F 1 (x + unitStep 1 - unitStep 1) = -F 1 x
    rw [add_sub_cancel_right]
  · rw [show (2 : Fin 4) + 2 = 0 by decide, s2, ← sub_eq_add_neg]
    show F 0 (x - unitStep 0) = - -F 0 (x - unitStep 0)
    rw [neg_neg]
  · rw [show (3 : Fin 4) + 2 = 1 by decide, s3, ← sub_eq_add_neg]
    show F 1 (x - unitStep 1) = - -F 1 (x - unitStep 1)
    rw [neg_neg]

/-- A site on an edge of the flow is a site of one of the lifts. -/
lemma on_lift {q m : Z2} {T : TorusFields q m} {ζ : ℂ} {k ℓ : Z2} {j : Fin 2} {Ct : Fin 2 → Z2 → ℤ}
    {L : LatticeLine} (h : IsUnitArc T ζ k ℓ j Ct L) (x : Z2) (d : Fin 4) (hd : flowZ Ct x d ≠ 0) :
    ∃ n z, x = L.X n + mulG q z := by
  have val : flowZ Ct x d = 0 ∨ flowZ Ct x d = 1 ∨ flowZ Ct x d = -1 := by
    have neg : ∀ i y, -Ct i y = 0 ∨ -Ct i y = 1 ∨ -Ct i y = -1 := by
      intro i y
      rcases h.unit i y with a | a | a <;> omega
    unfold flowZ
    split_ifs
    · exact h.unit _ _
    · exact h.unit _ _
    · exact neg _ _
    · exact neg _ _
  rcases val with a | a | a
  · exact absurd a hd
  · obtain ⟨n, z, e, -⟩ := (h.flow x d).1 a
    exact ⟨n, z, e⟩
  · have b : flowZ Ct (x + step d) (d + 2) = 1 := by
      rw [flowZ_back, a, neg_neg]
    obtain ⟨n, z, e, e'⟩ := (h.flow _ _).1 b
    refine ⟨n + 1, z, ?_⟩
    have s : ∀ c : Fin 4, step (c + 2) = -step c := by decide
    rw [L.next, ← e', s, add_right_comm, ← e, add_neg_cancel_right]

/-- In a window of radius `S |q|` a strip number moves by at most `2C + 2S`. -/
lemma strip_window {C S : ℝ} {q m : Z2} {T : TorusFields q m} {ζ : ℂ} {k ℓ : Z2} {i : Fin 2} {G : Z2 → ℤ}
    (hG : IsStripOf C T ζ k ℓ i G) (hk : Compatible k ℓ) (hq : 5 ≤ ‖toC q‖) (hS : 0 ≤ S) {x y : Z2}
    (hy : y ∈ win S q x) : |G y - G x| ≤ ⌈2 * C + 2 * S⌉ := by
  have q0 : (0 : ℝ) < ‖toC q‖ := by linarith
  have dist : ‖toC y - toC x‖ ≤ 2 * S * ‖toC q‖ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a : |(toC y - toC x).re| ≤ S * ‖toC q‖ := by
      simpa [toC] using hy 0
    have b : |(toC y - toC x).im| ≤ S * ‖toC q‖ := by
      simpa [toC] using hy 1
    linarith
  have quot : ‖toC y / toC q - toC x / toC q‖ ≤ 2 * S := by
    rw [← sub_div, norm_div, div_le_iff₀ q0]
    exact dist
  have co : |xi q y i - xi q x i| ≤ 2 * S := by
    unfold xi
    split_ifs
    · rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans quot
    · rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans quot
  have one : |((flipL k ℓ i i - ℓ i : ℤ) : ℝ)| = 1 := by
    have e : flipL k ℓ i i = 2 * k i - 1 - ℓ i := by
      simp [flipL]
    have : flipL k ℓ i i - ℓ i = 1 ∨ flipL k ℓ i i - ℓ i = -1 := by
      rcases hk i with a | a <;> omega
    rcases this with a | a <;> rw [a] <;> simp
  have size := hG.size y x
  have prod : |((flipL k ℓ i i - ℓ i : ℤ) : ℝ) * (xi q y i - xi q x i)| ≤ 2 * S := by
    rw [abs_mul, one, one_mul]
    exact co
  have : |((G y - G x : ℤ) : ℝ)| ≤ 2 * C + 2 * S := by
    have t := abs_add_le
      (((G y - G x : ℤ) : ℝ) - ((flipL k ℓ i i - ℓ i : ℤ) : ℝ) * (xi q y i - xi q x i))
      (((flipL k ℓ i i - ℓ i : ℤ) : ℝ) * (xi q y i - xi q x i))
    rw [sub_add_cancel] at t
    linarith
  have c := this.trans (Int.le_ceil (2 * C + 2 * S))
  exact_mod_cast c

lemma win_trans {A B : ℝ} {q x y z : Z2} (hy : y ∈ win A q x) (hz : z ∈ win B q y) : z ∈ win (A + B) q x := by
  intro i
  have a := hy i
  have b := hz i
  have t := abs_sub_le (z i : ℝ) (y i) (x i)
  linarith

end J3Place

open J3Place in
/-- The placement from the strip numbers and the disk of one lift. -/
theorem placement_of (h_strip : stripExists) (h_disk : oneDisk) : placement := by
  intro C C' S hC hC' hS
  obtain ⟨K, hK⟩ := h_disk C C' hC hC'
  set R : ℤ := ⌈2 * C + 2 * S⌉ with hR
  have R0 : 0 ≤ R := Int.ceil_nonneg (by linarith)
  refine ⟨(2 * R + 1).toNat, ((2 * R : ℤ) : ℝ) + K + S, ?_⟩
  intro q m T hq hpot hcyc ζ k ℓ hk j
  have hne : j + 1 ≠ j := by
    revert j
    decide
  obtain ⟨Ct, L, harc⟩ := unitArc_holds q m T hq ζ k ℓ hk j
  obtain ⟨F, hF⟩ := h_strip C q m T hq hpot ζ k ℓ hk j
  obtain ⟨G, hG⟩ := h_strip C q m T hq hpot ζ k ℓ hk (j + 1)
  obtain ⟨-, -, Gconst, Gone⟩ := crossOnce_holds C q m T hq ζ k ℓ hk j (j + 1) hne Ct L harc F G hF hG
  refine ⟨Ct, harc.eq, harc.sol, fun x0 => ?_⟩
  classical
  -- the lifts that meet the window, each by its value of `G`
  set I : Finset ℤ := (Finset.Icc (G x0 - R) (G x0 + R)).filter fun v =>
    ∃ z n, G (L.X 0 + mulG q z) = v ∧ L.X n + mulG q z ∈ win S q x0 with hI
  have near : ∀ (i : Fin 2) (H : Z2 → ℤ), IsStripOf C T ζ k ℓ i H → ∀ y ∈ win S q x0,
      H x0 - R ≤ H y ∧ H y ≤ H x0 + R := by
    intro i H hH y hy
    have := abs_le.1 (strip_window hH hk hq hS hy)
    rw [← hR] at this
    omega
  have disk : ∀ v ∈ I, ∃ (z : Z2) (P : Placed), G (L.X 0 + mulG q z) = v ∧ P.Geom Ct ∧
      (∀ n, F x0 - R ≤ F (L.X n + mulG q z) → F (L.X n + mulG q z) ≤ F x0 + R →
        ∃ t, 0 < t ∧ t < P.n ∧ P.c t = L.X n + mulG q z) ∧
      (∀ e ∈ P.data.crossed, F (e.1 + unitStep e.2) ≠ F e.1 ∨ G (e.1 + unitStep e.2) ≠ G e.1) ∧
      Set.Icc P.p P.q ⊆ win (((2 * R : ℤ) : ℝ) + K + S) q x0 := by
    intro v hv
    rw [hI, Finset.mem_filter] at hv
    obtain ⟨z, n0, hz, hw⟩ := hv.2
    obtain ⟨P, geom, visit, cross, box⟩ := hK q m T hq hcyc ζ k ℓ hk j (j + 1) hne Ct L harc F G hF hG z
      (F x0 - R) (F x0 + R) (by omega)
    refine ⟨z, P, hz, geom, visit, cross, fun y hy => ?_⟩
    have b := box _ (near j F hF _ hw).1 (near j F hF _ hw).2 (Gconst z n0)
    have len : F x0 + R - (F x0 - R) = 2 * R := by ring
    rw [len] at b
    have := win_trans hw (b hy)
    rwa [add_comm S] at this
  choose z P hz geom visit cross box using disk
  set e := I.equivFin.symm with he
  refine ⟨I.card, fun i => P (e i).1 (e i).2, ?_, fun i => geom _ _, fun i => box _ _, fun i b hb => ?_,
    fun x hx hd => ?_⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [Int.card_Icc]
    exact le_of_eq (congrArg Int.toNat (by ring))
  · rcases cross _ _ b hb with a | a
    · refine ⟨j, fun c => a ?_⟩
      have := hF.grad b.2 b.1
      rw [c, sub_eq_zero] at this
      exact_mod_cast this
    · refine ⟨j + 1, fun c => a ?_⟩
      have := hG.grad b.2 b.1
      rw [c, sub_eq_zero] at this
      exact_mod_cast this
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨n, w, rfl⟩ := on_lift harc x d hd
    have hv : G (L.X 0 + mulG q w) ∈ I := by
      rw [hI, Finset.mem_filter, Finset.mem_Icc]
      have := near (j + 1) G hG _ hx
      rw [Gconst w n] at this
      exact ⟨this, w, n, rfl, hx⟩
    set v := G (L.X 0 + mulG q w) with hvd
    have same : G (L.X 0 + mulG q (z v hv)) = G (L.X n + mulG q w) := by
      rw [hz v hv, Gconst w n]
    obtain ⟨n', hn'⟩ := Gone _ _ _ _ same
    have range := near j F hF _ hx
    rw [hn'] at range
    obtain ⟨t, t0, tn, ht⟩ := visit v hv n' range.1 range.2
    refine ⟨I.equivFin ⟨v, hv⟩, t, ?_⟩
    have ei : e (I.equivFin ⟨v, hv⟩) = ⟨v, hv⟩ := by
      rw [he, Equiv.symm_apply_apply]
    show 0 < t ∧ t < (P (e (I.equivFin ⟨v, hv⟩)).1 (e (I.equivFin ⟨v, hv⟩)).2).n ∧
      (P (e (I.equivFin ⟨v, hv⟩)).1 (e (I.equivFin ⟨v, hv⟩)).2).c t = _
    rw [ei]
    exact ⟨t0, tn, ht.trans hn'.symm⟩

/-- The placement of the disks. -/
theorem placement_holds : placement :=
  placement_of stripExists_holds (oneDisk_holds crossOnce_holds levelLines_holds (meeting_of crossOnce_holds))

#print axioms placement_of
#print axioms placement_holds

end FinalRotors
