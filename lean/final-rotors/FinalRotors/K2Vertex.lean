import FinalRotors.K2
import FinalRotors.K2Loss

/-!
# The three sums at one vertex

The four directions are split into the groups on which the retained references vary and the remaining
directions. On a group the sum of one factor and the difference of the other are small. On the remaining
directions the common value `A` of the current difference has sum zero, and the trial potential difference is
almost constant on its support. `K2Vertex.core` is this count; `k2_vertex_holds` puts in the earlier statements.
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K2Vertex

private lemma mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma sum_le4 (s : Finset (Fin 4)) (f : Fin 4 → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ d ∈ s, |f d| ≤ B) :
    |∑ d ∈ s, f d| ≤ 4 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul s _ B h).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast s.card_le_univ

private lemma core (G : Finset (Finset (Fin 4))) (Vary : Finset (Fin 4) → Prop) [DecidablePred Vary]
    (U Y Z W A : Fin 4 → ℝ) (σ2 β err K1 Kc Kg Ko Ka Kz : ℝ)
    (hσ : 0 ≤ σ2) (hσ1 : σ2 ≤ 1) (hβ : 0 ≤ β) (herr : 0 ≤ err)
    (hK1 : 0 ≤ K1) (hKc : 0 ≤ Kc) (hKg : 0 ≤ Kg) (hKo : 0 ≤ Ko) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hcard : ∀ g ∈ G, g.card = 2) (hdisj : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint g g')
    (hY : ∀ d, |Y d| ≤ Kc * σ2) (hZ : ∀ d, |Z d| ≤ Kc * σ2)
    (hU : ∀ d, |U d| ≤ K1) (hW : ∀ d, |W d| ≤ K1)
    (hgrp : ∀ g ∈ G, Vary g →
      |∑ d ∈ g, U d| ≤ Kg * (β + err) ∧ |∑ d ∈ g, Y d| ≤ Kg * (σ2 * β + err) ∧
      ∀ d ∈ g, ∀ d' ∈ g, |Z d - Z d'| ≤ Kg * (σ2 * β + err) ∧ |W d - W d'| ≤ Kg * (β + err))
    (hout : ∀ d, (∀ g ∈ G, Vary g → d ∉ g) →
      |Y d| ≤ Ko * (σ2 * β + err) ∧ |U d - A d| ≤ Ko * (β + err) ∧ |A d| ≤ Ka)
    (hAg : ∀ g ∈ G, Vary g → ∑ d ∈ g, A d = 0) (hA : ∑ d, A d = 0)
    (hAZ : ∀ d d', (∀ g ∈ G, Vary g → d ∉ g) → (∀ g ∈ G, Vary g → d' ∉ g) → A d ≠ 0 → A d' ≠ 0 →
      |Z d - Z d'| ≤ Kz * (σ2 * β + err)) :
    |∑ d, U d * Z d| + |∑ d, Y d * W d| + |∑ d, Y d * Z d|
      ≤ (16 * (Kg * (4 * Kc + 2 * K1)) + 4 * Ko * K1 + 8 * Ko * Kc + 4 * Ka * Kz) * (σ2 * β + err) := by
  set ω := σ2 * β + err with hω
  have ω0 : 0 ≤ ω := add_nonneg (mul_nonneg hσ hβ) herr
  have sb : σ2 * (β + err) ≤ ω := by
    have := mul_le_mul_of_nonneg_right hσ1 herr
    rw [hω]; linarith
  have sω : σ2 * ω ≤ ω := mul_le_of_le_one_left ω0 hσ1
  set Gv := G.filter Vary with hGv
  set S := Gv.biUnion id with hS
  set R := Finset.univ \ S with hR
  have pd : (Gv : Set (Finset (Fin 4))).PairwiseDisjoint id := fun g hg g' hg' h =>
    hdisj g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1 h
  have split : ∀ f : Fin 4 → ℝ, ∑ d, f d = (∑ g ∈ Gv, ∑ d ∈ g, f d) + ∑ d ∈ R, f d := by
    intro f
    have h := Finset.sum_sdiff (f := f) (Finset.subset_univ S)
    rw [← h, add_comm, hS, Finset.sum_biUnion pd]
    rfl
  have memR : ∀ d ∈ R, ∀ g ∈ G, Vary g → d ∉ g := by
    intro d hd g hg hv hdg
    exact (Finset.mem_sdiff.1 hd).2 (Finset.mem_biUnion.2 ⟨g, Finset.mem_filter.2 ⟨hg, hv⟩, hdg⟩)
  -- one group
  have grp : ∀ g ∈ Gv, |∑ d ∈ g, U d * Z d| + |∑ d ∈ g, Y d * W d| + |∑ d ∈ g, Y d * Z d|
      ≤ Kg * (4 * Kc + 2 * K1) * ω := by
    intro g hg
    obtain ⟨hgG, hv⟩ := Finset.mem_filter.1 hg
    obtain ⟨gU, gY, gd⟩ := hgrp g hgG hv
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (hcard g hgG)
    rw [Finset.sum_pair hij] at gU gY
    have hi : i ∈ ({i, j} : Finset (Fin 4)) := Finset.mem_insert_self _ _
    have hj : j ∈ ({i, j} : Finset (Fin 4)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have dZ := (gd j hj i hi).1
    have dW := (gd j hj i hi).2
    have q := mul_nonneg hKg hKc
    have t1 : |U i * Z i + U j * Z j| ≤ Kg * Kc * ω + K1 * Kg * ω := by
      have e : U i * Z i + U j * Z j = (U i + U j) * Z i + U j * (Z j - Z i) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (mul_le' gU (hZ i)).trans ?_
        have := mul_le_mul_of_nonneg_left sb q
        linarith
      · refine (mul_le' (hU j) dZ).trans (le_of_eq (by ring))
    have t2 : |Y i * W i + Y j * W j| ≤ Kg * K1 * ω + Kc * Kg * ω := by
      have e : Y i * W i + Y j * W j = (Y i + Y j) * W i + Y j * (W j - W i) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (mul_le' gY (hW i)).trans (le_of_eq (by ring))
      · refine (mul_le' (hY j) dW).trans ?_
        have := mul_le_mul_of_nonneg_left sb q
        linarith
    have t3 : |Y i * Z i + Y j * Z j| ≤ Kg * Kc * ω + Kc * Kg * ω := by
      have e : Y i * Z i + Y j * Z j = (Y i + Y j) * Z i + Y j * (Z j - Z i) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left sω q
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (mul_le' gY (hZ i)).trans ?_
        linarith
      · refine (mul_le' (hY j) dZ).trans ?_
        linarith
    rw [Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij]
    linarith
  have groups : |∑ g ∈ Gv, ∑ d ∈ g, U d * Z d| + |∑ g ∈ Gv, ∑ d ∈ g, Y d * W d|
      + |∑ g ∈ Gv, ∑ d ∈ g, Y d * Z d| ≤ 16 * (Kg * (4 * Kc + 2 * K1)) * ω := by
    have h0 : 0 ≤ Kg * (4 * Kc + 2 * K1) * ω := mul_nonneg (mul_nonneg hKg (by positivity)) ω0
    refine (add_le_add (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
      (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_card_nsmul Gv _ _ grp).trans ?_
    rw [nsmul_eq_mul, mul_assoc 16]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have : Gv.card ≤ 16 := Gv.card_le_univ.trans (le_of_eq (by simp))
    exact_mod_cast this
  -- the remaining directions
  have r2 : |∑ d ∈ R, Y d * W d| ≤ 4 * (Ko * ω * K1) :=
    sum_le4 R _ (mul_nonneg (mul_nonneg hKo ω0) hK1) fun d hd =>
      mul_le' (hout d (memR d hd)).1 (hW d)
  have r3 : |∑ d ∈ R, Y d * Z d| ≤ 4 * (Ko * Kc * ω) := by
    refine sum_le4 R _ (mul_nonneg (mul_nonneg hKo hKc) ω0) fun d hd => ?_
    refine (mul_le' (hout d (memR d hd)).1 (hZ d)).trans ?_
    have := mul_le_mul_of_nonneg_left sω (mul_nonneg hKo hKc)
    linarith
  have r1a : |∑ d ∈ R, (U d - A d) * Z d| ≤ 4 * (Ko * Kc * ω) := by
    refine sum_le4 R _ (mul_nonneg (mul_nonneg hKo hKc) ω0) fun d hd => ?_
    refine (mul_le' (hout d (memR d hd)).2.1 (hZ d)).trans ?_
    have := mul_le_mul_of_nonneg_left sb (mul_nonneg hKo hKc)
    linarith
  have AR : ∑ d ∈ R, A d = 0 := by
    have h := split A
    rw [hA, Finset.sum_eq_zero (fun g hg => hAg g (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hg).2),
      zero_add] at h
    exact h.symm
  have r1b : |∑ d ∈ R, A d * Z d| ≤ 4 * (Ka * (Kz * ω)) := by
    have h0 : 0 ≤ Ka * (Kz * ω) := mul_nonneg hKa (mul_nonneg hKz ω0)
    by_cases h : ∃ d1 ∈ R, A d1 ≠ 0
    · obtain ⟨d1, hd1, ha1⟩ := h
      have e : ∑ d ∈ R, A d * Z d = ∑ d ∈ R, A d * (Z d - Z d1) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, AR, zero_mul, sub_zero]
      rw [e]
      refine sum_le4 R _ h0 fun d hd => ?_
      by_cases hd0 : A d = 0
      · rw [hd0, zero_mul, abs_zero]; exact h0
      · exact mul_le' (hout d (memR d hd)).2.2 (hAZ d d1 (memR d hd) (memR d1 hd1) hd0 ha1)
    · push Not at h
      rw [Finset.sum_eq_zero (fun d hd => by rw [h d hd, zero_mul]), abs_zero]
      linarith
  have r1 : |∑ d ∈ R, U d * Z d| ≤ 4 * (Ko * Kc * ω) + 4 * (Ka * (Kz * ω)) := by
    have e : ∑ d ∈ R, U d * Z d = (∑ d ∈ R, (U d - A d) * Z d) + ∑ d ∈ R, A d * Z d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add r1a r1b)
  rw [split (fun d => U d * Z d), split (fun d => Y d * W d), split (fun d => Y d * Z d)]
  have a1 := abs_add_le (∑ g ∈ Gv, ∑ d ∈ g, U d * Z d) (∑ d ∈ R, U d * Z d)
  have a2 := abs_add_le (∑ g ∈ Gv, ∑ d ∈ g, Y d * W d) (∑ d ∈ R, Y d * W d)
  have a3 := abs_add_le (∑ g ∈ Gv, ∑ d ∈ g, Y d * Z d) (∑ d ∈ R, Y d * Z d)
  linarith

private lemma pdir_le (d t : Fin 4) : |pdir d t| ≤ 1 := by
  unfold pdir
  have h : (((d - t : Fin 4).val : ℝ)) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (d - t).isLt
  have h0 : (0 : ℝ) ≤ ((d - t : Fin 4).val : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end K2Vertex

open K2Vertex in
/-- The three sums at one vertex. -/
theorem k2_vertex_holds : k2_vertex := by
  intro hvtx hgroups hcrude htr hpairF hnear hdisc hout hgrp _ hcorr c0 Cu Cst C hc0 hCst
  obtain ⟨K1, σ1, hσ1, H1⟩ := hnear c0 Cu Cst hc0 hCst
  obtain ⟨K2, σ2, hσ2, H2⟩ := hdisc c0 Cu hc0
  obtain ⟨K3, σ3, hσ3, H3⟩ := hout c0 Cu Cst C hc0 hCst
  obtain ⟨K4, σ4, hσ4, H4⟩ := htr c0 Cu Cst C hc0 hCst
  obtain ⟨K5, σ5, hσ5, H5⟩ := hcrude c0 Cu Cst C hc0 hCst
  obtain ⟨K6, σ6, hσ6, H6⟩ := hgrp c0 Cu Cst C hc0 hCst
  refine ⟨16 * (max K6 0 * (4 * max K5 0 + 2 * max K1 0)) + 4 * max K3 0 * max K1 0
      + 8 * max K3 0 * max K5 0 + 4 * (max K1 0 + 1) * (max K4 0 * (4 * max K2 0 + 1)),
    min σ1 (min σ2 (min σ3 (min σ4 (min σ5 (min σ6 1))))),
    lt_min hσ1 (lt_min hσ2 (lt_min hσ3 (lt_min hσ4 (lt_min hσ5 (lt_min hσ6 one_pos))))),
    fun σ hσ hσle => ?_⟩
  simp only [le_min_iff] at hσle
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hσle
  obtain ⟨Q1, G1⟩ := H1 σ hσ s1
  obtain ⟨Q2, G2⟩ := H2 σ hσ s2
  obtain ⟨Q3, G3⟩ := H3 σ hσ s3
  obtain ⟨Q4, G4⟩ := H4 σ hσ s4
  obtain ⟨Q5, G5⟩ := H5 σ hσ s5
  obtain ⟨Q6, G6⟩ := H6 σ hσ s6
  refine ⟨max Q1 (max Q2 (max Q3 (max Q4 (max Q5 Q6)))), fun one lam q m hA hQ T R hU => ?_⟩
  simp only [max_le_iff] at hQ
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hQ
  have h5 : 5 ≤ ‖toC q‖ := hA.1
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at h5
    linarith
  have hσsq : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le s7
  have herr : 0 ≤ epsOf lam q m / NN q := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  have herr1 : epsOf lam q m / NN q ≤ 1 := by
    have hN : 25 ≤ NN q := by
      unfold NN
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
    have he : epsOf lam q m ≤ 2 * σ ^ 3 := hA.2.2.2.1
    have h3 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le s7
    rw [div_le_one (by linarith)]
    linarith
  intro θ B X x n hAt
  dsimp only
  intro s hs F
  obtain ⟨⟨hsys, hx, hnb, a0, ha0, hl0⟩, hbad⟩ := id hAt
  set ζ := zetaAt T lam θ x with hζ
  set e : Z2 → Fin 4 → ℝ := fun k d => stepVal (T.E ζ k) x d with he
  have hβ : 0 ≤ ballBeta T R X lam ζ x n :=
    add_nonneg (Real.exp_pos _).le (tsum_nonneg fun a =>
      mul_nonneg (Real.exp_pos _).le (lossS_nonneg T R X hq hcorr lam θ B x hsys hx hnb _ _))
  have kcB : InBall n (kstar ζ) (kstar ζ) := by simp [InBall]
  have ret0 : Retained T R X lam ζ x n a0 := ⟨by rw [ha0]; exact kcB, hl0⟩
  have ea0 : ∀ d, e a0.1.1 d = e (kstar ζ) d := fun d => by rw [ha0]
  -- the groups
  have hv := hvtx q m T hq
  obtain ⟨G, hG⟩ := hgroups n (kstar ζ) e (fun d => stepVal X.E x d - corr lam q m d)
    (fun k k' h => hv.1 ζ x k k' h) (hv.2 X lam ζ x n (fun h => hbad (Or.inl h)))
  have hGr : GroupsAt T X lam ζ x n G := hG
  obtain ⟨hcard, hdisj, -, -, hgr⟩ := hG
  classical
  have c5 := G5 one lam q m hA t5 T R hU θ s hs F x
  have n1 := G1 one lam q m hA t1 T R hU θ B X x hAt.1 s hs
  dsimp only at c5 n1
  rw [← hζ] at c5 n1
  have pos : ∀ a : ℝ, 0 ≤ max a 0 := fun a => le_max_right _ _
  have up : ∀ {a b c : ℝ}, a ≤ b * c → 0 ≤ c → a ≤ max b 0 * c := fun h hc =>
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
  have ω0 : 0 ≤ σ ^ 2 * ballBeta T R X lam ζ x n + epsOf lam q m / NN q :=
    add_nonneg (mul_nonneg (sq_nonneg _) hβ) herr
  have β0 : 0 ≤ ballBeta T R X lam ζ x n + epsOf lam q m / NN q := add_nonneg hβ herr
  set A : Fin 4 → ℝ := fun d => stepVal X.E x d - Eref T lam ζ x a0.1.1 d with hAdef
  have eref : ∀ (k : Z2) (d : Fin 4), Eref T lam ζ x k d = e k d + corr lam q m d := fun _ _ => rfl
  have outside : ∀ d, (∀ g ∈ G, VariesOn T R X lam ζ x n g → d ∉ g) → _ := fun d hd =>
    G3 one lam q m hA t3 T R hU θ B X x n hAt G hGr s hs F d hd
  refine core G (VariesOn T R X lam ζ x n) (fun d => stepVal X.E x d - Etil T Cst σ s one ζ x d)
    (fun d => stepVal F.Et x d - Etil T Cst σ s one ζ x d)
    (fun d => F.rft x d - rftil T R Cst σ s one ζ x d)
    (fun d => rfTrue X x d - rftil T R Cst σ s one ζ x d) A (σ ^ 2) (ballBeta T R X lam ζ x n)
    (epsOf lam q m / NN q) (max K1 0) (max K5 0) (max K6 0) (max K3 0) (max K1 0 + 1)
    (max K4 0 * (4 * max K2 0 + 1)) (sq_nonneg _) hσsq hβ herr (pos _) (pos _) (pos _) (pos _)
    (add_nonneg (pos _) zero_le_one)
    (mul_nonneg (pos _) (add_nonneg (mul_nonneg (by norm_num) (pos _)) zero_le_one)) hcard hdisj
    (fun d => up (c5 d).1 (sq_nonneg _)) (fun d => up (c5 d).2 (sq_nonneg _))
    (fun d => (n1.2 d).1.trans (le_max_left _ _)) (fun d => (n1.2 d).2.trans (le_max_left _ _))
    ?_ ?_ ?_ ?_ ?_
  · intro g hg hvar
    have h := G6 one lam q m hA t6 T R hU θ B X x n hAt G hGr s hs F g hg hvar
    dsimp only at h
    rw [← hζ] at h
    obtain ⟨hu, hy, hd⟩ := h
    exact ⟨up hu β0, up hy ω0, fun d hdg d' hdg' => ⟨up (hd d hdg d' hdg').1 ω0, up (hd d hdg d' hdg').2 β0⟩⟩
  · intro d hd
    obtain ⟨-, hy, hu⟩ := outside d hd
    refine ⟨up hy ω0, up (hu a0 ret0) β0, ?_⟩
    have h1 := (n1.1 a0 hl0 d).1
    have h2 : |corr lam q m d| ≤ epsOf lam q m / NN q := (hcorr q m T hq lam θ x a0.1.1 a0.1.2).2.2.1 d
    have h3 : A d = (stepVal X.E x d - stepVal (T.E ζ a0.1.1) x d) - corr lam q m d := by
      change stepVal X.E x d - (stepVal (T.E ζ a0.1.1) x d + corr lam q m d) = _
      ring
    rw [h3]
    refine (abs_sub _ _).trans (add_le_add (h1.trans (le_max_left _ _)) (h2.trans herr1))
  · intro g hg _
    obtain ⟨r, Cg, -, hC0, hval, hcur, -, -⟩ := hgr g hg
    have h1 : ∑ d ∈ g, e (kstar ζ) d = ∑ d ∈ g, r d := by
      rcases hval _ kcB with h | h
      · exact Finset.sum_congr rfl h
      · rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, hC0, add_zero]
    have h2 : ∑ d ∈ g, (stepVal X.E x d - corr lam q m d) = ∑ d ∈ g, r d := by
      rcases hcur with h | h
      · exact Finset.sum_congr rfl h
      · rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, hC0, add_zero]
    have h3 : ∑ d ∈ g, A d
        = (∑ d ∈ g, (stepVal X.E x d - corr lam q m d)) - ∑ d ∈ g, e (kstar ζ) d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      change stepVal X.E x d - Eref T lam ζ x a0.1.1 d = _
      rw [eref, ea0]; ring
    rw [h3, h1, h2, sub_self]
  · have h1 : ∑ d : Fin 4, stepVal X.E x d = 0 := by
      have hdiv := hsys.solenoidal x hx hnb
      unfold divg at hdiv
      rw [Fin.sum_univ_two] at hdiv
      rw [Fin.sum_univ_four]
      change X.E 0 x + X.E 1 x + -X.E 0 (x - unitStep 0) + -X.E 1 (x - unitStep 1) = 0
      linarith
    have h2 : ∑ d : Fin 4, Eref T lam ζ x a0.1.1 d = 0 :=
      (hcorr q m T hq lam θ x a0.1.1 a0.1.2).2.2.2.1
    change ∑ d, (stepVal X.E x d - Eref T lam ζ x a0.1.1 d) = 0
    rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
  · intro d d' hd hd' hAd hAd'
    have agree := (outside d hd).1
    have agree' := (outside d' hd').1
    set z0 := rfRef T R ζ x a0.1.1 a0.1.2 d - rfRef T R ζ x a0.1.1 a0.1.2 d' with hz0
    set D : Fin 4 → Ref → ℝ := fun d => Set.indicator {a | ¬ Retained T R X lam ζ x n a}
      (fun a : Ref => Wtail 1 ζ (toC a.1.1) * (1 + |e a.1.1 d - e (kstar ζ) d|)) with hD
    have V0 : ∀ k : Z2, 0 ≤ Wtail 1 ζ (toC k) := fun k => (Real.exp_pos _).le
    have D0 : ∀ d a, 0 ≤ D d a := fun d a =>
      Set.indicator_nonneg (fun a _ => mul_nonneg (V0 _) (by positivity)) a
    have Dn : ∀ d (a : Ref), ¬ Retained T R X lam ζ x n a →
        D d a = Wtail 1 ζ (toC a.1.1) * (1 + |e a.1.1 d - e (kstar ζ) d|) := fun d a h =>
      Set.indicator_of_mem (show a ∈ {a | ¬ Retained T R X lam ζ x n a} from h) _
    have hdis : ∀ d, Summable (D d) ∧ ∑' a, D d a ≤ max K2 0 * ballBeta T R X lam ζ x n := by
      intro d
      have h := G2 one lam q m hA t2 T R hU θ B X x n hAt d
      dsimp only at h
      rw [← hζ] at h
      obtain ⟨hsum, hle⟩ := h
      constructor
      · exact summable_subtype_iff_indicator.1 hsum
      · change ∑' a, Set.indicator _ _ a ≤ _
        rw [← tsum_subtype]
        exact up hle hβ
    have hb : ∀ a : Ref, Wtail 1 ζ (toC a.1.1)
        * |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0| ≤ 2 * (D d a + D d' a) := by
      intro a
      by_cases h : Retained T R X lam ζ x n a
      · have ne : ∀ (y : Fin 4), stepVal (T.E ζ a.1.1) x y = stepVal (T.E ζ a0.1.1) x y →
            A y ≠ 0 → stepVal X.E x y - Eref T lam ζ x a.1.1 y ≠ 0 := by
          intro y hy hAy
          have : Eref T lam ζ x a.1.1 y = Eref T lam ζ x a0.1.1 y := by
            rw [eref, eref]; exact congrArg (· + corr lam q m y) hy
          rw [this]; exact hAy
        have hp := (hpairF q m T R hq lam θ B X x n hAt).2
        have p1 := hp a h d d' (ne d (agree a a0 h ret0) hAd) (ne d' (agree' a a0 h ret0) hAd')
        have p2 := hp a0 ret0 d d' hAd hAd'
        have h0 : rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0 = 0 := by
          rw [hz0]; linarith
        rw [h0, abs_zero, mul_zero]
        exact mul_nonneg (by norm_num) (add_nonneg (D0 _ _) (D0 _ _))
      · have rr : ∀ y, |rfRef T R ζ x a.1.1 a.1.2 y - rfRef T R ζ x a0.1.1 a0.1.2 y|
            ≤ 2 * (1 + |e a.1.1 y - e (kstar ζ) y|) := by
          intro y
          have h1 := abs_le.1 (pdir_le y (R.Ta a.1.1 a.1.2 x))
          have h2 := abs_le.1 (pdir_le y (R.Ta a0.1.1 a0.1.2 x))
          have h4 := le_abs_self (e a.1.1 y - e (kstar ζ) y)
          have h5 := neg_abs_le (e a.1.1 y - e (kstar ζ) y)
          have h6 := abs_nonneg (e a.1.1 y - e (kstar ζ) y)
          have h7 : rfRef T R ζ x a.1.1 a.1.2 y - rfRef T R ζ x a0.1.1 a0.1.2 y
              = pdir y (R.Ta a.1.1 a.1.2 x) - pdir y (R.Ta a0.1.1 a0.1.2 x)
                - (e a.1.1 y - e (kstar ζ) y) / 2 := by
            rw [← ea0]
            change (_ - e a.1.1 y / 2) - (_ - e a0.1.1 y / 2) = _
            ring
          rw [h7, abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        rw [Dn d a h, Dn d' a h]
        have h0 : rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0
            = (rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a0.1.1 a0.1.2 d)
              - (rfRef T R ζ x a.1.1 a.1.2 d' - rfRef T R ζ x a0.1.1 a0.1.2 d') := by rw [hz0]; ring
        have h1 : |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0|
            ≤ 2 * ((1 + |e a.1.1 d - e (kstar ζ) d|) + (1 + |e a.1.1 d' - e (kstar ζ) d'|)) := by
          rw [h0]
          refine (abs_sub _ _).trans ?_
          linarith [rr d, rr d']
        refine (mul_le_mul_of_nonneg_left h1 (V0 _)).trans (le_of_eq (by ring))
    have sB : Summable (fun a => 2 * (D d a + D d' a)) := ((hdis d).1.add (hdis d').1).mul_left 2
    have sS : Summable (fun a : Ref => Wtail 1 ζ (toC a.1.1)
        * |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0|) :=
      Summable.of_nonneg_of_le (fun a => mul_nonneg (V0 _) (abs_nonneg _)) hb sB
    have hS : ∑' a : Ref, Wtail 1 ζ (toC a.1.1)
          * |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0|
        ≤ 4 * max K2 0 * ballBeta T R X lam ζ x n := by
      refine (sS.tsum_le_tsum hb sB).trans ?_
      rw [tsum_mul_left, (hdis d).1.tsum_add (hdis d').1]
      linarith [(hdis d).2, (hdis d').2]
    have S0 : 0 ≤ ∑' a : Ref, Wtail 1 ζ (toC a.1.1)
        * |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0| :=
      tsum_nonneg fun a => mul_nonneg (V0 _) (abs_nonneg _)
    have h1 := (G4 one lam q m hA t4 T R hU θ s hs F x z0).2.2.2 d d'
    dsimp only at h1
    rw [← hζ] at h1
    refine (up h1 (add_nonneg (mul_nonneg (sq_nonneg _) S0) herr)).trans ?_
    rw [mul_assoc (max K4 0)]
    refine mul_le_mul_of_nonneg_left ?_ (pos _)
    nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg σ), mul_nonneg (sq_nonneg σ) hβ,
      mul_nonneg (pos K2) herr]

#print axioms k2_vertex_holds

end FinalRotors
