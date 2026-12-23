import FourSectors.Steps

/-!
The repetition step in the west sector, and the chain: a site with one visit from a direction other than that of the
sector repeats `N` times.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace ChainProofs

open StepProofs

/-- The site at offset `(a, b)` from `y`. -/
def site (y : Z2) (a b : ℤ) : Z2 := y + ![a, b]

lemma site_sub0 (y : Z2) (a b : ℤ) : site y a b - step 0 = site y (a - 1) b := by
  unfold site; rw [add_sub_assoc]; congr 1; funext i; fin_cases i <;> simp [step]

lemma site_sub1 (y : Z2) (a b : ℤ) : site y a b - step 1 = site y a (b - 1) := by
  unfold site; rw [add_sub_assoc]; congr 1; funext i; fin_cases i <;> simp [step]

lemma site_sub2 (y : Z2) (a b : ℤ) : site y a b - step 2 = site y (a + 1) b := by
  unfold site; rw [add_sub_assoc]; congr 1; funext i; fin_cases i <;> simp [step]

lemma site_sub3 (y : Z2) (a b : ℤ) : site y a b - step 3 = site y a (b + 1) := by
  unfold site; rw [add_sub_assoc]; congr 1; funext i; fin_cases i <;> simp [step]

lemma site_zero (y : Z2) : site y 0 0 = y := by
  funext i; fin_cases i <;> simp [site]

section West

variable {G : Agg} {z y : Z2} {N : ℕ} (hN : 10 ≤ N) (hz : 3 * (N : ℝ) + 5 < zdNorm z) (hm : Mono G 2 z N)
  (hy : zdNorm (y - z) ≤ 2 * N)
include hN hz hy

lemma site_ne (a b : ℤ) (h : a * a + b * b ≤ 9) : site y a b ≠ 0 :=
  (near hN hz hy (k := ![a, b]) (by simpa using h)).2

/-- The visits identity at an offset. -/
lemma vis (a b : ℤ) (h : a * a + b * b ≤ 9) :
    (visits G (site y a b) : ℤ) = dep 0 (G.v (site y (a - 1) b)) + dep 1 (G.v (site y a (b - 1)))
      + dep 2 (G.v (site y (a + 1) b)) + dep 3 (G.v (site y a (b + 1))) := by
  have := visits_eq_sum G (site_ne hN hz hy a b h)
  rwa [site_sub0, site_sub1, site_sub2, site_sub3] at this

include hm

/-- The comparison between two offsets whose difference is a shift of the sector. -/
lemma cmp (a b a' b' : ℤ) (h : a * a + b * b ≤ 9) (hw : ![a - a', b - b'] ∈ shifts 2) :
    visits G (site y a b) ≤ visits G (site y a' b') ∧ G.v (site y a b) ≤ G.v (site y a' b') := by
  refine mono_v hN hz hm hy ![a, b] ![a - a', b - b'] (by simpa using h) hw rfl ?_
  unfold site; rw [add_sub_assoc]; congr 1; funext i; fin_cases i <;> simp

/-- Two comparable sites with the same visits have the same inputs. -/
lemma agree (a b a' b' : ℤ) (h : a * a + b * b ≤ 9) (h' : a' * a' + b' * b' ≤ 9)
    (h0 : (a - 1) * (a - 1) + b * b ≤ 9) (h1 : a * a + (b - 1) * (b - 1) ≤ 9)
    (h2 : (a + 1) * (a + 1) + b * b ≤ 9) (h3 : a * a + (b + 1) * (b + 1) ≤ 9)
    (hw : ![a - a', b - b'] ∈ shifts 2) (hF : visits G (site y a b) = visits G (site y a' b')) :
    dep 0 (G.v (site y (a - 1) b)) = dep 0 (G.v (site y (a' - 1) b'))
      ∧ dep 1 (G.v (site y a (b - 1))) = dep 1 (G.v (site y a' (b' - 1)))
      ∧ dep 2 (G.v (site y (a + 1) b)) = dep 2 (G.v (site y (a' + 1) b'))
      ∧ dep 3 (G.v (site y a (b + 1))) = dep 3 (G.v (site y a' (b' + 1))) := by
  have m0 := dep_mono 0 (Nat.cast_le (α := ℤ).2 (cmp hN hz hm hy (a - 1) b (a' - 1) b' h0
    (by rwa [show a - 1 - (a' - 1) = a - a' by ring])).2)
  have m1 := dep_mono 1 (Nat.cast_le (α := ℤ).2 (cmp hN hz hm hy a (b - 1) a' (b' - 1) h1
    (by rwa [show b - 1 - (b' - 1) = b - b' by ring])).2)
  have m2 := dep_mono 2 (Nat.cast_le (α := ℤ).2 (cmp hN hz hm hy (a + 1) b (a' + 1) b' h2
    (by rwa [show a + 1 - (a' + 1) = a - a' by ring])).2)
  have m3 := dep_mono 3 (Nat.cast_le (α := ℤ).2 (cmp hN hz hm hy a (b + 1) a' (b' + 1) h3
    (by rwa [show b + 1 - (b' + 1) = b - b' by ring])).2)
  have e := vis hN hz hy (G := G) a b h
  have e' := vis hN hz hy (G := G) a' b' h'
  omega

end West

end ChainProofs

open StepProofs ChainProofs in
theorem stepWest_holds : Step 2 := by
  intro G d z y N hd hN hz hm hy h
  refine ⟨by decide, ?_⟩
  obtain ⟨_, h0⟩ := single_inputs G h
  have hd3 : d = 3 := by
    have h0' : d ≠ 0 := by
      rintro rfl
      exact excluded hN hz hm hy h (by decide) (by decide)
    have h1 : d ≠ 1 := by
      rintro rfl
      have hW := h0 2 (by decide)
      obtain ⟨_, _, _, hNin⟩ := h
      have hu := (mono_v hN hz hm hy ![0, -1] ![-1, -1] (by decide) (by decide) (a := y - step 1)
        (b := y - step 2) (by rw [sub_eq_add_neg]; congr 1; decide) (by rw [sub_sub, sub_right_inj]; decide)).2
      rw [dep1] at hNin
      rw [dep2] at hW
      omega
    have key : ∀ e : Fin 4, e ≠ 0 → e ≠ 1 → e ≠ 2 → e = 3 := by decide
    exact key d h0' h1 hd
  subst hd3
  obtain ⟨_, _, hvy, hS⟩ := h
  have hE0 := h0 2 (by decide)
  have e00 : G.v (site y 0 0) = 0 := by rw [site_zero]; exact hvy
  have e01 : site y 0 1 = y - step 3 := by
    conv_rhs => rw [← site_zero y, site_sub3]
    rfl
  have e10 : site y 1 0 = y - step 2 := by
    conv_rhs => rw [← site_zero y, site_sub2]
    rfl
  rw [← e01] at hS
  rw [← e10] at hE0
  -- the sites `p = (0, 1)` and `q = (1, 0)`
  have c1 := (cmp hN hz hm hy 0 1 1 0 (by norm_num) (by decide)).2
  rw [dep3] at hS
  rw [dep2] at hE0
  have vp : G.v (site y 0 1) = 2 := by omega
  have vq : G.v (site y 1 0) = 2 := by omega
  have Fp : visits G (site y 0 1) = 3 := by rw [visits_pos_dep G (by omega), vp]
  have Fq : visits G (site y 1 0) = 3 := by rw [visits_pos_dep G (by omega), vq]
  obtain ⟨a0, a1, a2, a3⟩ := agree hN hz hm hy 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (Fp.trans Fq.symm)
  have ep := vis hN hz hy (G := G) 0 1 (by norm_num)
  norm_num only at a0 a1 a2 a3 ep
  rw [e00] at a0 a1 ep
  rw [dep_zero] at a0 a1
  rw [dep_zero, Fp, a0] at ep
  -- `j = (1, 1)`, `k = (2, 0)`, `g = (1, -1)`
  have vg3 : G.v (site y 1 (-1)) ≤ 3 := by rw [dep1] at a1; omega
  have vj : G.v (site y 1 1) = 6 := by
    rw [a3] at ep
    rw [dep2, dep3] at ep
    omega
  have c2 := (cmp hN hz hm hy 1 1 2 0 (by norm_num) (by decide)).2
  have vk : G.v (site y 2 0) = 6 := by
    rw [vj, dep2, dep2] at a2
    omega
  have Fj : visits G (site y 1 1) = 7 := by rw [visits_pos_dep G (by omega), vj]
  have Fk : visits G (site y 2 0) = 7 := by rw [visits_pos_dep G (by omega), vk]
  obtain ⟨_, b1, _, _⟩ := agree hN hz hm hy 1 1 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (Fj.trans Fk.symm)
  norm_num only at b1
  have vl3 : G.v (site y 2 (-1)) ≤ 3 := by
    rw [vq, dep1, dep1] at b1
    omega
  -- the two sites below, and `f = (0, -1)`
  have v02 : G.v (site y 0 (-2)) ≤ 3 := (cmp hN hz hm hy 0 (-2) 2 (-1) (by norm_num) (by decide)).2.trans vl3
  have v12 : G.v (site y 1 (-2)) ≤ 3 := (cmp hN hz hm hy 1 (-2) 2 (-1) (by norm_num) (by decide)).2.trans vl3
  have vc : G.v (site y (-1) (-1)) = 0 := by
    have := (cmp hN hz hm hy (-1) (-1) 0 0 (by norm_num) (by decide)).2
    omega
  have ef := vis hN hz hy (G := G) 0 (-1) (by norm_num)
  norm_num only at ef
  rw [e00, vc, dep_zero, dep_zero, dep1, dep2] at ef
  have vf : G.v (site y 0 (-1)) = 0 := by
    by_contra hc
    have := visits_pos_dep G (Nat.pos_of_ne_zero hc)
    omega
  have eg := vis hN hz hy (G := G) 1 (-1) (by norm_num)
  norm_num only at eg
  rw [vf, vq, dep_zero, dep1, dep2, dep3] at eg
  have hl : G.v (site y 2 (-1)) ≠ 3 := by
    intro hl
    have hg1 : G.v (site y 1 (-1)) = 1 := by
      have h1 := visits_le_succ G (site y 1 (-1))
      rcases Nat.eq_zero_or_pos (G.v (site y 1 (-1))) with hc | hc
      · omega
      · have := visits_pos_dep G hc
        omega
    have t1 : topSite (fun y => (G.v y : ℤ)) (site y 1 (-1)) = site y 2 (-1) := by
      have : topDir 1 = 0 := by decide
      simp only [topSite, hg1, Nat.cast_one, this]
      unfold site; rw [add_assoc]; congr 1; funext i; fin_cases i <;> simp [step]
    have t2 : topSite (fun y => (G.v y : ℤ)) (site y 2 (-1)) = site y 1 (-1) := by
      have : topDir 3 = 2 := by decide
      simp only [topSite, hl, Nat.cast_ofNat, this]
      unfold site; rw [add_assoc]; congr 1; funext i; fin_cases i <;> simp [step]
    have pg : 0 < G.v (site y 1 (-1)) := by omega
    have pl : 0 < G.v (site y 2 (-1)) := by omega
    exact AggregateAcyclic_holds G.n G.A G.v G.isAgg (site y 1 (-1))
      (Relation.TransGen.head ⟨pg, pl, t1.symm⟩ (Relation.TransGen.single ⟨pl, pg, t2.symm⟩))
  have vg : G.v (site y 1 (-1)) = 0 := by
    by_contra hc
    have := visits_pos_dep G (Nat.pos_of_ne_zero hc)
    omega
  have hg : y - rep 2 = site y 1 (-1) := by
    have : rep 2 = -![1, -1] := by decide
    rw [this, sub_neg_eq_add]
    rfl
  rw [hg]
  refine single_of G (site_ne hN hz hy 1 (-1) (by norm_num)) vg ?_
  rw [site_sub3]
  norm_num only
  rw [vq]
  decide

open StepProofs in
theorem colourChain_of (h : ∀ s, Step s) : ColourChain := by
  intro G σ d z N hd hN hz hm hse
  have hrep : ∀ s : Fin 4, rep s 0 * rep s 0 + rep s 1 * rep s 1 ≤ 4 := by decide
  have hnorm : ‖toC (rep σ)‖ ≤ 2 := by
    have h1 : ‖toC (rep σ)‖ ^ 2 ≤ 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have : ((rep σ 0 * rep σ 0 + rep σ 1 * rep σ 1 : ℤ) : ℝ) ≤ 4 := by exact_mod_cast hrep σ
      push_cast at this
      simp only [toC]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 h1
  have hdist : ∀ k ≤ N, zdNorm (z - (k : ℤ) • rep σ - z) ≤ 2 * N := by
    intro k hk
    have e : toC (z - (k : ℤ) • rep σ - z) = -((k : ℂ) * toC (rep σ)) := by
      apply Complex.ext <;> simp [toC]
    rw [← norm_toC_eq_zdNorm, e, norm_neg, norm_mul, Complex.norm_natCast, mul_comm (2 : ℝ)]
    exact mul_le_mul (by exact_mod_cast hk) hnorm (norm_nonneg _) (Nat.cast_nonneg _)
  have chain : ∀ k ≤ N, SingleEntry G (z - (k : ℤ) • rep σ) d := by
    intro k
    induction k with
    | zero => intro _; simpa using hse
    | succ k ih =>
      intro hk
      have := (h σ G d z _ N hd hN hz hm (hdist k (by omega)) (ih (by omega))).2
      have e : z - ((k + 1 : ℕ) : ℤ) • rep σ = z - (k : ℤ) • rep σ - rep σ := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_add_eq_sub_sub]
      rw [e]
      exact this
  have h0 := hdist 0 (Nat.zero_le _)
  rw [Nat.cast_zero, zero_smul, sub_zero] at h0
  exact ⟨(h σ G d z z N hd hN hz hm h0 hse).1, chain N le_rfl⟩

end AlignedRotor.FourSectors
