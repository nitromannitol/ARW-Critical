/- One lift of the current change and a stretch of it give one disk: two cuts, the second a
translate of the first, and the stretches of the two side lines between them. -/
import FinalRotors.J3Box
import FinalRotors.J3Ring
import FinalRotors.J20
import FinalRotors.J2P
import FinalRotors.J3Lift
import FinalRotors.X24a
import FinalRotors.X24b
import FinalRotors.X24c

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

open J3Lift in
theorem oneDisk_holds (h_cross : crossOnce) (h_lev : levelLines) (h_meet : meeting) : oneDisk := by
  intro C C' hC hC'
  refine ⟨C' + 8 * C + 6, ?_⟩
  intro q m T hq hcyc ζ k ℓ hk j h hjh Ct L hL F G hF hG z a b hab
  have hq0 : toC q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq
    norm_num at hq
  obtain ⟨S, hS, hSd⟩ := h_lev cycleLine_holds C C' q m T hq hcyc ζ k ℓ hk h G hG
  obtain ⟨U, hU, -⟩ := h_lev cycleLine_holds C C' q m T hq hcyc ζ k ℓ hk j F hF
  obtain ⟨hFstep, hFper, hGconst, hGone⟩ := h_cross C q m T hq ζ k ℓ hk j h hjh Ct L hL F G hF hG
  set v0 : Z2 := mulG q z with hv0
  set g : ℤ := G (L.X 0 + v0) with hg
  set len : ℤ := (L.len : ℤ) with hlen
  have hlen0 : 0 < len := by
    have := L.pos
    omega
  have hgL : ∀ n, G (L.X n + v0) = g := fun n => hGconst z n
  -- `F` along the lift
  have fper1 : ∀ n, F (L.X (n + len) + v0) = F (L.X n + v0) + 1 := by
    intro n
    rw [hv0, hF.quasi, hF.quasi, hlen, hFper]
    ring
  have fper : ∀ t n, F (L.X (n + t * len) + v0) = F (L.X n + v0) + t := by
    intro t
    induction t using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro n
      rw [show n + ((i : ℤ) + 1) * len = n + (i : ℤ) * len + len by ring, fper1, ih]
      ring
    | pred i ih =>
      intro n
      have h1 := fper1 (n + (-(i : ℤ) - 1) * len)
      rw [show n + (-(i : ℤ) - 1) * len + len = n + -(i : ℤ) * len by ring, ih] at h1
      omega
  have fmono : ∀ n n' : ℤ, n ≤ n' → F (L.X n + v0) ≤ F (L.X n' + v0) := by
    intro n n' hnn
    induction n', hnn using Int.leInduction with
    | base => exact le_rfl
    | succ w _ ih =>
      have := hFstep z w
      rw [← hv0] at this
      omega
  obtain ⟨n0, hn0, hn1⟩ : ∃ n0, F (L.X n0 + v0) = a - 1 ∧ F (L.X (n0 + 1) + v0) = a := by
    set N0 : ℤ := (a - 1 - F (L.X 0 + v0)) * len with hN0
    have hN : F (L.X N0 + v0) = a - 1 := by
      have := fper (a - 1 - F (L.X 0 + v0)) 0
      rw [zero_add] at this
      rw [hN0, this]; ring
    have hN' : F (L.X (N0 + len) + v0) = a := by rw [fper1, hN]; ring
    obtain ⟨n0, h1, h2⟩ := Int.exists_greatest_of_bdd (P := fun n => F (L.X n + v0) ≤ a - 1)
      ⟨N0 + len, fun w hw => by
        by_contra hc
        have := fmono (N0 + len) w (le_of_lt (not_le.1 hc))
        omega⟩ ⟨N0, hN.le⟩
    have h3 : a - 1 < F (L.X (n0 + 1) + v0) := by
      by_contra hc
      have := h2 (n0 + 1) (not_lt.1 hc)
      omega
    have h4 := hFstep z n0
    rw [← hv0] at h4
    exact ⟨n0, by omega, by omega⟩
  set c : ℤ := b - a + 1 with hc
  have hc1 : 1 ≤ c := by omega
  have hcl : 0 < c * len := mul_pos (by omega) hlen0
  have hnb : F (L.X (n0 + c * len) + v0) = b := by
    rw [fper, hn0, hc]; ring
  have hnb1 : F (L.X (n0 + c * len + 1) + v0) = b + 1 := by
    rw [show n0 + c * len + 1 = n0 + 1 + c * len by ring, fper, hn1, hc]; ring
  -- the period
  set σ : ℤ := 2 * (k j - ℓ j) - 1 with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by
    rcases hk j with h1 | h1 <;> omega
  have hσσ : σ * σ = 1 := by rcases hσ1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hkf : k - flipK k ℓ j = Pi.single j σ := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [flipK, Pi.sub_apply, Function.update_self, Pi.single_eq_same, hσ]
      ring
    · simp [flipK, Pi.sub_apply, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  have hp : L.p = mulG q (Pi.single j σ) := by rw [hL.period, hkf]
  have hpn : ‖toC L.p‖ = ‖toC q‖ := by rw [hp, toC_mulG, norm_mul, norm_single j σ hσ1, mul_one]
  have hcp : ∀ t : ℤ, t • L.p = mulG q (t • Pi.single j σ) := by
    intro t
    rw [mulG_zsmul, hp]
  have hflip : ∀ i, flipL k ℓ i i - ℓ i = 2 * (k i - ℓ i) - 1 := by
    intro i
    simp only [flipL, Function.update_self]
    ring
  have Fp : ∀ (t : ℤ) x, F (x + t • L.p) = F x + t := by
    intro t x
    rw [hcp, hF.quasi, hflip, ← hσ, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    linear_combination t * hσσ
  have Gp : ∀ (t : ℤ) x, G (x + t • L.p) = G x := by
    intro t x
    rw [hcp, hG.quasi, Pi.smul_apply, Pi.single_eq_of_ne hjh, smul_zero, mul_zero, add_zero]
  have Lp : ∀ t n : ℤ, L.X (n + t * len) = L.X n + t • L.p := fun t n => line_zsmul L t n
  -- the side lines have the same period
  have Sp : ∀ lv, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (S lv).p = ε • L.p := by
    intro lv
    obtain ⟨w, hw, hwp⟩ := hS.period lv
    have hh : h + 1 = j := by
      have two : ∀ j h : Fin 2, h ≠ j → h + 1 = j := by decide
      exact two j h hjh
    rw [hh] at hw
    have key : ∀ e : ℤ, e * e = 1 → mulG q (Pi.single j e) = (e * σ) • L.p := by
      intro e _
      rw [hcp, ← Pi.single_smul, smul_eq_mul]
      congr 2
      linear_combination -e * hσσ
    rcases hw with rfl | rfl
    · refine ⟨σ, hσ1, ?_⟩
      have := key 1 (one_mul 1)
      rw [one_mul] at this
      rw [hwp, ← this]
      rfl
    · refine ⟨-σ, by omega, ?_⟩
      have := key (-1) (by norm_num)
      rw [neg_one_mul] at this
      rw [hwp, ← this, Pi.single_neg]
      rfl
  choose ε hε1 hεp using Sp
  have Sper : ∀ lv (t n : ℤ), (S lv).X (n + t * (ε lv * (S lv).len)) = (S lv).X n + t • L.p := by
    intro lv t n
    rw [← mul_assoc, line_zsmul, hεp, smul_smul, mul_assoc]
    rcases hε1 lv with h1 | h1 <;> simp [h1]
  have Sinv : ∀ lv (t : ℤ) f, OnFace (S lv) (f + t • L.p) ↔ OnFace (S lv) f := by
    intro lv t f
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n + -t * (ε lv * (S lv).len), ?_⟩
      rw [Sper, hn, neg_smul, add_neg_cancel_right]
    · rintro ⟨n, hn⟩
      exact ⟨n + t * (ε lv * (S lv).len), by rw [Sper, hn]⟩
  -- the first cut
  have hstep : F ((L.shift v0).X (n0 + 1)) = F ((L.shift v0).X n0) + 1 := by
    show F (L.X (n0 + 1) + v0) = F (L.X n0 + v0) + 1
    omega
  have hmeet := h_meet linesMeet_holds lineSides_holds C q m T hq ζ k ℓ hk j h hjh Ct L hL F G hF hG S U hS hU
    z n0 hstep
  dsimp only at hmeet
  rw [← hv0] at hmeet
  have e1 : (L.shift v0).X n0 = L.X n0 + v0 := rfl
  have e2 : (L.shift v0).D n0 = L.D n0 := rfl
  rw [e1, e2, hn0, hgL] at hmeet
  obtain ⟨α, β, mb, mf, hsides, hαb, hβf, hbetween, ⟨t0, ht01, ht02, ht0⟩, honly, hnear⟩ := hmeet
  set V : LatticeLine := U (a - 1) with hV
  have hmbf : mb ≠ mf := by rcases hsides with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hαβ : α < β := by omega
  have Vlev : ∀ w, LevelEdge F (a - 1) (crossedBy (V.X w) (V.D w)) := fun w =>
    (hU.edges (a - 1) _ _).1 ⟨w, Or.inl ⟨rfl, rfl⟩⟩
  have Vmoved : ∀ w, OnFace (U (a - 1 + c)) (V.X w + c • L.p) := by
    intro w
    have h1 : LevelEdge F (a - 1 + c) (crossedBy (V.X w + c • L.p) (V.D w)) := by
      rw [crossedBy_add]
      unfold LevelEdge
      rcases Vlev w with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · left
        constructor
        · rw [Fp, x1]
        · rw [add_right_comm, Fp, x2]; ring
      · right
        constructor
        · rw [Fp, x1]; ring
        · rw [add_right_comm, Fp, x2]
    obtain ⟨n, hn⟩ := (hU.edges _ _ _).2 h1
    rcases hn with ⟨x1, -⟩ | ⟨x1, -⟩
    · exact ⟨n, x1.symm⟩
    · exact ⟨n + 1, x1.symm⟩
  obtain ⟨sα, hsα⟩ := hαb
  obtain ⟨sβ, hsβ⟩ := hβf
  set lb : ℤ := ε mb * (S mb).len with hlb
  set lf : ℤ := ε mf * (S mf).len with hlf
  have hlne : ∀ lv, ε lv * ((S lv).len : ℤ) ≠ 0 := by
    intro lv
    have := (S lv).pos
    rcases hε1 lv with h1 | h1 <;> rw [h1] <;> omega
  have hclb : c * lb ≠ 0 := mul_ne_zero (by omega) (hlne mb)
  have hclf : c * lf ≠ 0 := mul_ne_zero (by omega) (hlne mf)
  obtain ⟨A1, A10, A1n, A1f, A1c⟩ := seg V 0 α β (ne_of_lt hαβ)
  obtain ⟨A2, A20, A2n, A2f, A2c⟩ := seg (S mf) 0 sβ (sβ + c * lf) (by omega)
  obtain ⟨A3, A30, A3n, A3f, A3c⟩ := seg V (c • L.p) β α (ne_of_gt hαβ)
  obtain ⟨A4, A40, A4n, A4f, A4c⟩ := seg (S mb) 0 (sα + c * lb) sα (by omega)
  simp only [add_zero] at A10 A1n A1f A1c A20 A2n A2f A2c A40 A4n A4f A4c
  have mn : min α β = α := min_eq_left hαβ.le
  have mx : max α β = β := max_eq_right hαβ.le
  rw [mn, mx] at A1f A1c
  rw [min_comm, max_comm, mn, mx] at A3f A3c
  have B0 : A2.x 0 = V.X β := by rw [A20, hsβ]
  have B1 : A2.x A2.n = V.X β + c • L.p := by rw [A2n, hlf, Sper, hsβ]
  have D0 : A4.x 0 = V.X α + c • L.p := by rw [A40, hlb, Sper, hsα]
  have D1 : A4.x A4.n = V.X α := by rw [A4n, hsα]
  have on2 : ∀ f ∈ A2.faces, OnFace (S mf) f := by
    intro f hf
    obtain ⟨w, -, -, rfl⟩ := (A2f f).1 hf
    exact ⟨w, rfl⟩
  have on4 : ∀ f ∈ A4.faces, OnFace (S mb) f := by
    intro f hf
    obtain ⟨w, -, -, rfl⟩ := (A4f f).1 hf
    exact ⟨w, rfl⟩
  have cut_f : ∀ w, α ≤ w → w ≤ β → OnFace (S mf) (V.X w) → w = β := by
    intro w h1 h2 h3
    by_contra hw
    rcases eq_or_lt_of_le h1 with h4 | h4
    · exact hmbf (hS.apart mb mf (V.X w) ⟨sα, by rw [hsα, h4]⟩ h3)
    · exact hbetween w h4 (by omega) mf h3
  have cut_b : ∀ w, α ≤ w → w ≤ β → OnFace (S mb) (V.X w) → w = α := by
    intro w h1 h2 h3
    by_contra hw
    rcases eq_or_lt_of_le h2 with h4 | h4
    · exact hmbf (hS.apart mb mf (V.X w) h3 ⟨sβ, by rw [hsβ, h4]⟩)
    · exact hbetween w (by omega) h4 mb h3
  have d13 : Disjoint A1.faces A3.faces := by
    rw [Set.disjoint_left]
    intro f h1 h3
    obtain ⟨w, -, -, hw⟩ := (A1f f).1 h1
    obtain ⟨w', -, -, hw'⟩ := (A3f f).1 h3
    have := hU.apart (a - 1) (a - 1 + c) f ⟨w, hw.symm⟩ (by rw [hw']; exact Vmoved w')
    omega
  have d24 : Disjoint A2.faces A4.faces := by
    rw [Set.disjoint_left]
    intro f h2 h4
    exact hmbf (hS.apart mb mf f (on4 f h4) (on2 f h2))
  have i12 : A1.faces ∩ A2.faces ⊆ {A2.x 0} := by
    rintro f ⟨h1, h2⟩
    obtain ⟨w, w1, w2, rfl⟩ := (A1f f).1 h1
    rw [Set.mem_singleton_iff, B0, cut_f w w1 w2 (on2 _ h2)]
  have i23 : A2.faces ∩ A3.faces ⊆ {A3.x 0} := by
    rintro f ⟨h2, h3⟩
    obtain ⟨w, w1, w2, rfl⟩ := (A3f f).1 h3
    rw [Set.mem_singleton_iff, A30, cut_f w w1 w2 ((Sinv _ _ _).1 (on2 _ h2))]
  have i34 : A3.faces ∩ A4.faces ⊆ {A4.x 0} := by
    rintro f ⟨h3, h4⟩
    obtain ⟨w, w1, w2, rfl⟩ := (A3f f).1 h3
    rw [Set.mem_singleton_iff, D0, cut_b w w1 w2 ((Sinv _ _ _).1 (on4 _ h4))]
  have i41 : A4.faces ∩ A1.faces ⊆ {A1.x 0} := by
    rintro f ⟨h4, h1⟩
    obtain ⟨w, w1, w2, rfl⟩ := (A1f f).1 h1
    rw [Set.mem_singleton_iff, A10, cut_b w w1 w2 (on4 _ h4)]
  obtain ⟨m1, R, hRc, hRf⟩ := ringJoin_holds A1 A2 A3 A4 (by rw [A1n, B0]) (by rw [B1, A30])
    (by rw [A3n, D0]) (by rw [D1, A10]) d13 d24 i12 i23 i34 i41
  obtain ⟨m2, _, Γ, hΓc, hΓx⟩ := ringLoop_holds m1 R
  have hcross : loopCrossed Γ = A1.crossed ∪ A2.crossed ∪ A3.crossed ∪ A4.crossed := by rw [hΓc, hRc]
  -- the bonds of the lifts that the circuit crosses
  have lift : ∀ x d, flowZ Ct x d = 1 → ∃ (n : ℤ) (z' : Z2), x = L.X n + mulG q z' ∧ d = L.D n ∧
      G x = G (x + step d) := by
    intro x d hx
    obtain ⟨n, z', h1, h2⟩ := (hL.flow x d).1 hx
    refine ⟨n, z', h1, h2, ?_⟩
    have h3 : x + step d = L.X (n + 1) + mulG q z' := by rw [h1, h2, L.next]; abel
    rw [h3, h1, hGconst z' n, hGconst z' (n + 1)]
  have side : ∀ x d, G x = G (x + step d) → ∀ lv w, edgeOf x d ≠ crossedBy ((S lv).X w) ((S lv).D w) := by
    intro x d hG' lv w he
    have h1 : LevelEdge G lv (edgeOf x d) := by
      rw [he]
      exact (hS.edges lv _ _).1 ⟨w, Or.inl ⟨rfl, rfl⟩⟩
    have h2 : G (edgeOf x d).1 = G ((edgeOf x d).1 + unitStep (edgeOf x d).2) := by
      rcases edgeOf_ends x d with ⟨u, v⟩ | ⟨u, v⟩
      · rw [v, u, hG']
      · rw [v, u, hG']
    unfold LevelEdge at h1
    omega
  have shiftflow : ∀ x d (t : ℤ), flowZ Ct x d = 1 → flowZ Ct (x + t • L.p) d = 1 := by
    intro x d t hx
    obtain ⟨n, z', h1, h2⟩ := (hL.flow x d).1 hx
    refine (hL.flow _ _).2 ⟨n + t * len, z', ?_, ?_⟩
    · rw [Lp, h1]; abel
    · rw [h2, hlen, line_D]
  have only : ∀ x d, flowZ Ct x d = 1 → edgeOf x d ∈ loopCrossed Γ →
      (x = L.X n0 + v0) ∨ (x = L.X (n0 + c * len) + v0) := by
    intro x d hx he
    obtain ⟨-, -, -, -, hGx⟩ := lift x d hx
    rw [hcross] at he
    rcases he with ((he | he) | he) | he
    · obtain ⟨w, w1, w2, hw⟩ := (A1c _).1 he
      exact Or.inl (honly w w1 w2 x d hx hw.symm).1
    · obtain ⟨w, -, -, hw⟩ := (A2c _).1 he
      exact absurd hw (side x d hGx mf w)
    · obtain ⟨w, w1, w2, hw⟩ := (A3c _).1 he
      right
      have h1 : crossedBy (V.X w) (V.D w) = edgeOf (x + (-c) • L.p) d := by
        rw [crossedBy_add] at hw
        rw [edgeOf_add, hw]
        dsimp only
        rw [neg_smul, add_neg_cancel_right]
      have h2 := (honly w w1 w2 _ d (shiftflow x d (-c) hx) h1).1
      have h3 : x = L.X n0 + v0 + c • L.p := by rw [← h2, neg_smul, neg_add_cancel_right]
      rw [h3, Lp]; abel
    · obtain ⟨w, -, -, hw⟩ := (A4c _).1 he
      exact absurd hw (side x d hGx mb w)
  have flowL : ∀ n z', flowZ Ct (L.X n + mulG q z') (L.D n) = 1 := fun n z' => (hL.flow _ _).2 ⟨n, z', rfl, rfl⟩
  have first : edgeOf (L.X n0 + v0) (L.D n0) ∈ loopCrossed Γ := by
    rw [hcross]
    exact Or.inl (Or.inl (Or.inl ((A1c _).2 ⟨t0, ht01, ht02, ht0.symm⟩)))
  have last : edgeOf (L.X (n0 + c * len) + v0) (L.D (n0 + c * len)) ∈ loopCrossed Γ := by
    rw [hcross]
    refine Or.inl (Or.inr ((A3c _).2 ⟨t0, ht01, ht02, ?_⟩))
    rw [crossedBy_add, ht0, ← edgeOf_add, hlen, line_D, ← hlen, Lp, add_right_comm]
  have two : ∀ n, edgeOf ((L.shift v0).X n) ((L.shift v0).D n) ∈ loopCrossed Γ ↔ n = n0 ∨ n = n0 + c * len := by
    intro n
    show edgeOf (L.X n + v0) (L.D n) ∈ loopCrossed Γ ↔ _
    constructor
    · intro he
      rcases only _ _ (flowL n z) he with h1 | h1
      · exact Or.inl (L.inj (add_right_cancel h1))
      · exact Or.inr (L.inj (add_right_cancel h1))
    · rintro (rfl | rfl)
      · exact first
      · exact last
  have inside : ∀ n, L.X n + v0 ∈ loopInside Γ ↔ n0 < n ∧ n ≤ n0 + c * len :=
    (lineInOut_holds disk_crossed_holds m2 Γ (L.shift v0)).2 n0 (n0 + c * len) (by omega) two
  have outside : ∀ n z', G (L.X n + mulG q z') ≠ g → ∀ n', L.X n' + mulG q z' ∉ loopInside Γ := by
    intro n z' hne
    refine (lineInOut_holds disk_crossed_holds m2 Γ (L.shift (mulG q z'))).1 fun w he => ?_
    have he' : edgeOf (L.X w + mulG q z') (L.D w) ∈ loopCrossed Γ := he
    have hGw : G (L.X w + mulG q z') = G (L.X n + mulG q z') := by rw [hGconst z' w, hGconst z' n]
    rcases only _ _ (flowL w z') he' with h1 | h1
    · exact hne (by rw [← hGw, h1, hgL])
    · exact hne (by rw [← hGw, h1, hgL])
  -- the box and the arc
  set p0 : Z2 := fun i => Finset.univ.inf' Finset.univ_nonempty (fun s => Γ.x s i) with hp0
  set p1 : Z2 := fun i => Finset.univ.sup' Finset.univ_nonempty (fun s => Γ.x s i) + 1 with hp1
  set na : ℕ := (c * len).toNat + 1 with hna
  have hnaZ : (na : ℤ) = c * len + 1 := by
    rw [hna]; push_cast; rw [Int.toNat_of_nonneg hcl.le]
  set P : Placed :=
    { p := p0, q := p1, m := m2, Γ := Γ, n := na,
      c := fun t => L.X (n0 + t) + v0, d := fun t => L.D (n0 + t) } with hP
  have hcr : ∀ e, e ∈ P.data.crossed ↔ e ∈ loopCrossed Γ := by
    intro e
    unfold DiskData.crossed loopCrossed
    rw [Finset.mem_image]
    exact ⟨fun ⟨s, _, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨s, Finset.mem_univ _, hs⟩⟩
  have hin : P.data.inside = loopInside Γ := rfl
  have geom : P.Geom Ct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 2 ≤ na
      omega
    · intro t _
      show L.X (n0 + ((t + 1 : ℕ) : ℤ)) + v0 = L.X (n0 + t) + v0 + step (L.D (n0 + t))
      rw [show n0 + ((t + 1 : ℕ) : ℤ) = n0 + t + 1 by push_cast; ring, L.next]; abel
    · intro s _ t _ hst
      have := L.inj (add_right_cancel (show L.X (n0 + (s : ℤ)) + v0 = L.X (n0 + (t : ℤ)) + v0 from hst))
      omega
    · intro s
      constructor
      · intro i
        exact Finset.inf'_le _ (Finset.mem_univ s)
      · intro i
        have h1 : Γ.x s i ≤ Finset.univ.sup' Finset.univ_nonempty (fun s => Γ.x s i) :=
          Finset.le_sup' (fun s => Γ.x s i) (Finset.mem_univ s)
        have h2 : (p1 - unitStep 0 - unitStep 1) i
            = Finset.univ.sup' Finset.univ_nonempty (fun s => Γ.x s i) := by
          fin_cases i <;> simp [hp1, unitStep]
        show Γ.x s i ≤ (p1 - unitStep 0 - unitStep 1) i
        rw [h2]
        exact h1
    · rw [hin]
      show L.X (n0 + ((0 : ℕ) : ℤ)) + v0 ∉ loopInside Γ ∧ L.X (n0 + (na : ℤ)) + v0 ∉ loopInside Γ ∧
        ∀ t, 0 < t → t < na → L.X (n0 + (t : ℤ)) + v0 ∈ loopInside Γ
      refine ⟨?_, ?_, ?_⟩
      · rw [inside]; omega
      · rw [inside]; omega
      · intro t t1 t2
        rw [inside]; omega
    · constructor
      · rw [hcr]
        show edgeOf (L.X (n0 + ((0 : ℕ) : ℤ)) + v0) (L.D (n0 + ((0 : ℕ) : ℤ))) ∈ loopCrossed Γ
        rw [Nat.cast_zero, add_zero]
        exact first
      · rw [hcr]
        show edgeOf (L.X (n0 + ((na - 1 : ℕ) : ℤ)) + v0) (L.D (n0 + ((na - 1 : ℕ) : ℤ))) ∈ loopCrossed Γ
        rw [show n0 + ((na - 1 : ℕ) : ℤ) = n0 + c * len by omega]
        exact last
    · rintro ⟨x, i⟩ hmeets
      show Ct i x = ∑ t ∈ Finset.range na,
        if edgeOf (L.X (n0 + t) + v0) (L.D (n0 + t)) = (x, i) then
          (if L.D (n0 + t) = 0 ∨ L.D (n0 + t) = 1 then 1 else -1) else 0
      have val : ∀ y d, flowZ Ct y d = 1 →
          Ct (edgeOf y d).2 (edgeOf y d).1 = if d = 0 ∨ d = 1 then 1 else -1 := by
        intro y d hy
        have n20 : (2 : Fin 4) ≠ 0 := by decide
        have n21 : (2 : Fin 4) ≠ 1 := by decide
        have n30 : (3 : Fin 4) ≠ 0 := by decide
        have n31 : (3 : Fin 4) ≠ 1 := by decide
        have n32 : (3 : Fin 4) ≠ 2 := by decide
        have n10 : (1 : Fin 4) ≠ 0 := by decide
        fin_cases d <;> simp [flowZ, edgeOf, n20, n21, n30, n31, n32, n10] at hy ⊢ <;> omega
      have uniq : ∀ s t : ℕ, edgeOf (L.X (n0 + s) + v0) (L.D (n0 + s)) = (x, i) →
          edgeOf (L.X (n0 + t) + v0) (L.D (n0 + t)) = (x, i) → s = t := by
        intro s t hs ht
        rcases edgeOf_eq (hs.trans ht.symm) with ⟨h1, -⟩ | ⟨h1, h2⟩
        · have := L.inj (add_right_cancel h1)
          omega
        · have h4 : L.X (n0 + t) + v0 = L.X (n0 + s + 1) + v0 := by rw [h1, L.next]; abel
          have h3 : L.X (n0 + s) + v0 = L.X (n0 + t + 1) + v0 := by
            rw [L.next, add_right_comm, h1, h2, step_add_two, add_neg_cancel_right]
          have h5 := L.inj (add_right_cancel h3)
          have h6 := L.inj (add_right_cancel h4)
          omega
      by_cases hex : ∃ t ∈ Finset.range na, edgeOf (L.X (n0 + t) + v0) (L.D (n0 + t)) = (x, i)
      · obtain ⟨t, ht, he⟩ := hex
        rw [Finset.sum_eq_single t, if_pos he]
        · have h1 := val _ _ (flowL (n0 + t) z)
          rw [← hv0, he] at h1
          exact h1
        · intro s _ hst
          exact if_neg fun hs => hst (uniq s t hs he)
        · exact fun h1 => absurd ht h1
      · rw [Finset.sum_eq_zero fun t ht => if_neg fun he => hex ⟨t, ht, he⟩]
        by_contra hne
        obtain ⟨y, d, hy, hyd⟩ : ∃ y d, flowZ Ct y d = 1 ∧ edgeOf y d = (x, i) := by
          rcases hL.unit i x with h0 | h1 | h1
          · exact absurd h0 hne
          · fin_cases i
            · exact ⟨x, 0, by simpa [flowZ] using h1, by simp [edgeOf]⟩
            · exact ⟨x, 1, by simpa [flowZ] using h1, by simp [edgeOf]⟩
          · have n20 : (2 : Fin 4) ≠ 0 := by decide
            have n21 : (2 : Fin 4) ≠ 1 := by decide
            have n30 : (3 : Fin 4) ≠ 0 := by decide
            have n31 : (3 : Fin 4) ≠ 1 := by decide
            have n32 : (3 : Fin 4) ≠ 2 := by decide
            fin_cases i
            · have h2 : Ct 0 x = -1 := h1
              exact ⟨x + unitStep 0, 2, by simp [flowZ, n20, n21, h2], by simp [edgeOf, n20, n21]⟩
            · have h2 : Ct 1 x = -1 := h1
              exact ⟨x + unitStep 1, 3, by simp [flowZ, n30, n31, n32, h2], by simp [edgeOf, n30, n31, n32]⟩
        obtain ⟨n, z', h1, h2, hGy⟩ := lift y d hy
        have ends : y ∈ loopInside Γ ∨ y + step d ∈ loopInside Γ := by
          have h3 : x ∈ loopInside Γ ∨ x + unitStep i ∈ loopInside Γ := hmeets
          have h4 := edgeOf_ends y d
          rw [hyd] at h4
          rcases h4 with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases h3 with h3 | h3
          · left; rw [← u]; exact h3
          · right; rw [← v]; exact h3
          · right; rw [← u]; exact h3
          · left; rw [← v]; exact h3
        have h5 : y + step d = L.X (n + 1) + mulG q z' := by rw [h1, h2, L.next]; abel
        have hGg : G y = g := by
          by_contra hne'
          rw [h1] at hne'
          rcases ends with h6 | h6
          · rw [h1] at h6
            exact outside n z' hne' n h6
          · rw [h5] at h6
            exact outside n z' hne' (n + 1) h6
        -- so the bond is on the chosen lift
        obtain ⟨n', hn'⟩ := hGone z z' 0 n (by rw [← hv0, ← h1, hGg])
        rw [← hv0, ← h1] at hn'
        have h7 : L.X n = L.X n' + mulG q (z - z') := by
          have h8 : L.X n + mulG q z' = L.X n' + v0 := by rw [← h1, ← hn']
          have h9 : mulG q (z - z') = v0 - mulG q z' := by
            rw [hv0]
            funext s
            fin_cases s <;> simp [mulG] <;> ring
          rw [h9, ← add_sub_assoc, ← h8, add_sub_cancel_right]
        obtain ⟨t, ht⟩ := hL.simple n' n _ h7
        have hdn : d = L.D n' := by rw [h2, ht, line_D]
        have hin' : n0 ≤ n' ∧ n' ≤ n0 + c * len := by
          have h10 : y + step d = L.X (n' + 1) + v0 := by rw [hn', hdn, L.next]; abel
          rcases ends with h6 | h6
          · rw [hn', inside] at h6
            omega
          · rw [h10, inside] at h6
            omega
        refine hex ⟨(n' - n0).toNat, Finset.mem_range.2 (by omega), ?_⟩
        rw [show n0 + ((n' - n0).toNat : ℤ) = n' by omega, ← hn', ← hdn]
        exact hyd
  refine ⟨P, geom, ?_, ?_, ?_⟩
  · intro n h1 h2
    have h3 : n0 < n := by
      by_contra h4
      have := fmono n n0 (not_lt.1 h4)
      omega
    have h5 : n ≤ n0 + c * len := by
      by_contra h4
      have := fmono (n0 + c * len + 1) n (by omega)
      omega
    refine ⟨(n - n0).toNat, by omega, show (n - n0).toNat < na by omega, ?_⟩
    show L.X (n0 + ((n - n0).toNat : ℤ)) + v0 = L.X n + v0
    rw [show n0 + ((n - n0).toNat : ℤ) = n by omega]
  · intro e he
    rw [hcr, hcross] at he
    have lev : ∀ (H : Z2 → ℤ) (lv : ℤ) e, LevelEdge H lv e → H (e.1 + unitStep e.2) ≠ H e.1 := by
      intro H lv e h1
      unfold LevelEdge at h1
      omega
    rcases he with ((he | he) | he) | he
    · obtain ⟨w, -, -, rfl⟩ := (A1c _).1 he
      exact Or.inl (lev F _ _ (Vlev w))
    · obtain ⟨w, -, -, rfl⟩ := (A2c _).1 he
      exact Or.inr (lev G mf _ ((hS.edges mf _ _).1 ⟨w, Or.inl ⟨rfl, rfl⟩⟩))
    · obtain ⟨w, -, -, rfl⟩ := (A3c _).1 he
      refine Or.inl ?_
      rw [crossedBy_add]
      show F ((crossedBy (V.X w) (V.D w)).1 + c • L.p + unitStep (crossedBy (V.X w) (V.D w)).2)
        ≠ F ((crossedBy (V.X w) (V.D w)).1 + c • L.p)
      rw [add_right_comm, Fp, Fp]
      have := lev F _ _ (Vlev w)
      omega
    · obtain ⟨w, -, -, rfl⟩ := (A4c _).1 he
      exact Or.inr (lev G mb _ ((hS.edges mb _ _).1 ⟨w, Or.inl ⟨rfl, rfl⟩⟩))
  · intro x hx1 hx2 hx3
    have hQ : (5 : ℝ) ≤ ‖toC q‖ := hq
    set Q : ℝ := ‖toC q‖ with hQdef
    set D : ℝ := ((b - a : ℤ) : ℝ) with hD
    -- from a site of the lift between the two crossings
    have dlift : ∀ r : ℤ, 0 ≤ r → r ≤ c → ‖toC (L.X (n0 + r * len) + v0 - x)‖ ≤ (D + 1 + 4 * C) * Q := by
      intro r r0 r1
      set y := L.X (n0 + r * len) + v0 with hy
      have Fy : F y = a - 1 + r := by rw [hy, fper, hn0]
      have Gy : G y = g := hgL _
      have hj := hF.size y x
      have hh := hG.size y x
      rw [hflip, ← hσ, Fy] at hj
      rw [Gy, hx3, sub_self, Int.cast_zero, zero_sub, abs_neg, abs_mul] at hh
      have hh1 : |((2 * (k h - ℓ h) - 1 : ℤ) : ℝ)| = 1 := by
        rcases hk h with h1 | h1
        · rw [show 2 * (k h - ℓ h) - 1 = -1 by omega]; norm_num
        · rw [show 2 * (k h - ℓ h) - 1 = 1 by omega]; norm_num
      rw [hflip, hh1, one_mul] at hh
      have hF1 : |((a - 1 + r - F x : ℤ) : ℝ)| ≤ D + 1 := by
        rw [hD, abs_le]
        constructor
        · exact_mod_cast (show -(b - a + 1) ≤ a - 1 + r - F x by omega)
        · exact_mod_cast (show a - 1 + r - F x ≤ b - a + 1 by omega)
      have hxj : |xi q y j - xi q x j| ≤ D + 1 + 2 * C := by
        have h1 : |(σ : ℝ) * (xi q y j - xi q x j)| = |xi q y j - xi q x j| := by
          rw [abs_mul]
          rcases hσ1 with h2 | h2 <;> rw [h2] <;> simp
        rw [← h1]
        have h3 := abs_sub_abs_le_abs_sub ((σ : ℝ) * (xi q y j - xi q x j)) ((a - 1 + r - F x : ℤ) : ℝ)
        rw [abs_sub_comm ((σ : ℝ) * _)] at h3
        linarith
      have h2 := dist_xi q y x hq0
      have h4 : |xi q y 0 - xi q x 0| + |xi q y 1 - xi q x 1| ≤ D + 1 + 4 * C := by
        have two' : ∀ (f : Fin 2 → ℝ), f 0 + f 1 = f j + f h := by
          intro f
          have : ∀ j h : Fin 2, h ≠ j → f 0 + f 1 = f j + f h := by
            intro j h hne
            fin_cases j <;> fin_cases h <;>
              first | exact absurd rfl hne | rfl | exact add_comm _ _
          exact this j h hjh
        rw [two' (fun i => |xi q y i - xi q x i|)]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    have dcut : ∀ w, α ≤ w → w ≤ β → ‖toC (V.X w - (L.X n0 + v0))‖ ≤ 1 + (4 * C + 4) * Q := by
      intro w w1 w2
      obtain ⟨⟨s, hs⟩, hd⟩ := corner (V.X w) (V.D w)
      set y := (crossedBy (V.X w) (V.D w)).1 with hy
      have Fy : F y = a - 1 ∨ F y = a - 1 + 1 := by
        rcases Vlev w with ⟨x1, -⟩ | ⟨x1, -⟩
        · exact Or.inl x1
        · exact Or.inr x1
      have Gy : |G y - g| ≤ 1 := hnear w w1 w2 y s hs
      have h1 := boxBounds_holds.1 C q m T hq ζ k ℓ j h hjh F G hF hG (a - 1) g y (L.X n0 + v0) Fy (Or.inl hn0)
        Gy (by rw [hgL]; simp)
      have h2 : toC (V.X w - (L.X n0 + v0)) = toC (V.X w - y) + toC (y - (L.X n0 + v0)) := by
        rw [← toC_add, sub_add_sub_cancel]
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add hd h1)
    have dmoved : ∀ w, α ≤ w → w ≤ β → ∀ r : ℤ, 0 ≤ r → r ≤ c →
        ‖toC (V.X w + r • L.p - x)‖ ≤ 1 + (D + 8 * C + 5) * Q := by
      intro w w1 w2 r r0 r1
      have h1 : V.X w + r • L.p - x = (V.X w - (L.X n0 + v0)) + (L.X (n0 + r * len) + v0 - x) := by
        rw [Lp]; abel
      rw [h1, toC_add]
      refine (norm_add_le _ _).trans ((add_le_add (dcut w w1 w2) (dlift r r0 r1)).trans (le_of_eq (by ring)))
    have dside : ∀ lv (s w : ℤ), ‖toC ((S lv).X s - x)‖ = ‖toC ((S lv).X s - x)‖ → True := fun _ _ _ _ => trivial
    have dstretch : ∀ lv (s w t : ℤ), (∀ r : ℤ, 0 ≤ r → r ≤ c → ‖toC ((S lv).X s + r • L.p - x)‖
          ≤ 1 + (D + 8 * C + 5) * Q) → 0 ≤ t → t ≤ c * (S lv).len → w = s + ε lv * t →
        ‖toC ((S lv).X w - x)‖ ≤ 1 + (D + C' + 8 * C + 5) * Q := by
      intro lv s w t hs t0 t1 hw
      have hl : (0 : ℤ) < (S lv).len := by
        have := (S lv).pos
        omega
      set r := t / (S lv).len with hr
      set rem := t % (S lv).len with hrem
      have hdm : rem + (S lv).len * r = t := Int.emod_add_mul_ediv t _
      have rem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
      have rem1 : rem < (S lv).len := Int.emod_lt_of_pos _ hl
      have r0 : 0 ≤ r := Int.ediv_nonneg t0 hl.le
      have r1 : r ≤ c := by
        by_contra h1
        have h2 : ((S lv).len : ℤ) * (c + 1) ≤ (S lv).len * r := mul_le_mul_of_nonneg_left (by omega) hl.le
        have h3 : ((S lv).len : ℤ) * (c + 1) = c * (S lv).len + (S lv).len := by ring
        omega
      have hw' : w = (s + ε lv * rem) + r * (ε lv * (S lv).len) := by
        rw [hw, ← hdm]; ring
      have hper : ‖toC ((S lv).X (s + ε lv * rem) - (S lv).X s)‖ ≤ C' * Q := by
        obtain ⟨rn, hrn⟩ : ∃ rn : ℕ, rem = rn := ⟨rem.toNat, by omega⟩
        have hrl : rn ≤ (S lv).len := by omega
        rcases hε1 lv with h1 | h1
        · rw [h1, one_mul, hrn]
          exact hSd lv s rn hrl
        · have h2 := hSd lv (s - rn) rn hrl
          rw [sub_add_cancel] at h2
          rw [h1, neg_one_mul, hrn, ← sub_eq_add_neg]
          rw [show (S lv).X (s - rn) - (S lv).X s = -((S lv).X s - (S lv).X (s - rn)) by abel]
          have h3 : ∀ u : Z2, toC (-u) = -toC u := fun u => by apply Complex.ext <;> simp [toC]
          rw [h3, norm_neg]
          exact h2
      have h4 : (S lv).X w - x = ((S lv).X (s + ε lv * rem) - (S lv).X s) + ((S lv).X s + r • L.p - x) := by
        rw [hw', Sper]; abel
      rw [h4, toC_add]
      refine (norm_add_le _ _).trans ((add_le_add hper (hs r r0 r1)).trans (le_of_eq (by ring)))
    have face : ∀ f, f ∈ A1.faces ∨ f ∈ A2.faces ∨ f ∈ A3.faces ∨ f ∈ A4.faces →
        ‖toC (f - x)‖ ≤ 1 + (D + C' + 8 * C + 5) * Q := by
      have mono : 1 + (D + 8 * C + 5) * Q ≤ 1 + (D + C' + 8 * C + 5) * Q := by
        have : 0 ≤ C' * Q := mul_nonneg hC' (norm_nonneg _)
        linarith
      intro f hf
      rcases hf with hf | hf | hf | hf
      · obtain ⟨w, w1, w2, rfl⟩ := (A1f f).1 hf
        have h1 := dmoved w w1 w2 0 le_rfl (by omega)
        rw [zero_smul, add_zero] at h1
        exact h1.trans mono
      · obtain ⟨w, w1, w2, rfl⟩ := (A2f f).1 hf
        have hbase : ∀ r : ℤ, 0 ≤ r → r ≤ c → ‖toC ((S mf).X sβ + r • L.p - x)‖ ≤ 1 + (D + 8 * C + 5) * Q := by
          intro r r0 r1
          rw [hsβ]
          exact dmoved β hαβ.le le_rfl r r0 r1
        have hl : (0 : ℤ) < (S mf).len := by
          have := (S mf).pos
          omega
        have hcl' : 0 < c * ((S mf).len : ℤ) := mul_pos (by omega) hl
        refine dstretch mf sβ w (ε mf * (w - sβ)) hbase ?_ ?_ ?_
        all_goals rcases hε1 mf with h1 | h1
        all_goals simp only [hlf, h1, one_mul, neg_one_mul, mul_neg] at w1 w2 ⊢
        all_goals omega
      · obtain ⟨w, w1, w2, rfl⟩ := (A3f f).1 hf
        exact (dmoved w w1 w2 c (by omega) le_rfl).trans mono
      · obtain ⟨w, w1, w2, rfl⟩ := (A4f f).1 hf
        have hbase : ∀ r : ℤ, 0 ≤ r → r ≤ c → ‖toC ((S mb).X sα + r • L.p - x)‖ ≤ 1 + (D + 8 * C + 5) * Q := by
          intro r r0 r1
          rw [hsα]
          exact dmoved α le_rfl hαβ.le r r0 r1
        have hl : (0 : ℤ) < (S mb).len := by
          have := (S mb).pos
          omega
        have hcl' : 0 < c * ((S mb).len : ℤ) := mul_pos (by omega) hl
        refine dstretch mb sα w (ε mb * (w - sα)) hbase ?_ ?_ ?_
        all_goals rcases hε1 mb with h1 | h1
        all_goals simp only [hlb, h1, one_mul, neg_one_mul, mul_neg] at w1 w2 ⊢
        all_goals omega
    have corners : ∀ s i, |((Γ.x s i : ℤ) : ℝ) - x i| ≤ 1 + (D + C' + 8 * C + 5) * Q := by
      intro s i
      have h1 : Γ.x s ∈ A1.faces ∪ A2.faces ∪ A3.faces ∪ A4.faces := hRf (hΓx ⟨s, rfl⟩)
      have h2 : Γ.x s ∈ A1.faces ∨ Γ.x s ∈ A2.faces ∨ Γ.x s ∈ A3.faces ∨ Γ.x s ∈ A4.faces := by
        simpa only [Set.mem_union, or_assoc] using h1
      exact (coord_le _ _ _).trans (face _ h2)
    intro y hy i
    show |(y i : ℝ) - x i| ≤ (D + (C' + 8 * C + 6)) * Q
    have hlo : p0 i ≤ y i := hy.1 i
    have hhi : y i ≤ p1 i := hy.2 i
    obtain ⟨s1, -, h1⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ZMod m2)) (fun s => Γ.x s i)
    obtain ⟨s2, -, h2⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ZMod m2)) (fun s => Γ.x s i)
    have h3 : Γ.x s1 i ≤ y i := by rw [← h1]; exact hlo
    have h4 : y i ≤ Γ.x s2 i + 1 := by rw [← h2]; exact hhi
    have h5 : ((Γ.x s1 i : ℤ) : ℝ) ≤ y i := by exact_mod_cast h3
    have h6 : (y i : ℝ) ≤ ((Γ.x s2 i : ℤ) : ℝ) + 1 := by exact_mod_cast h4
    have h7 := abs_le.1 (corners s1 i)
    have h8 := abs_le.1 (corners s2 i)
    have h9 : (D + (C' + 8 * C + 6)) * Q = (D + C' + 8 * C + 5) * Q + Q := by ring
    rw [abs_le, h9]
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

end FinalRotors

#print axioms FinalRotors.oneDisk_holds
