-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The covering by translated boxes (eq. covering, l. 773-779 of the text).
-/
import DirectedSandpile.Defs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem box_covering_card (W : Box d) (R : ℝ) :
    (W.lattice R).card = (⌊R ^ 2 * W.t1⌋ - ⌊R ^ 2 * W.t0⌋).toNat *
      ∏ i, (⌊R * W.hi i⌋ - ⌊R * W.lo i⌋).toNat := by
  simp [Box.lattice, Finset.card_product, Fintype.card_piFinset, Int.card_Ioc]

/-- A side of the lattice box is almost the side of the box. -/
theorem box_covering_side (a b θ N : ℝ) (hN : 1 ≤ (1 - θ) * N) (L : ℝ) (hL : N ≤ L * (b - a))
    (hθ : θ ≤ 1) : θ * (L * (b - a)) ≤ ((⌊L * b⌋ - ⌊L * a⌋).toNat : ℝ) := by
  have h1 : ((⌊L * b⌋ - ⌊L * a⌋ : ℤ) : ℝ) ≤ ((⌊L * b⌋ - ⌊L * a⌋).toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  have h2 := Int.sub_one_lt_floor (L * b)
  have h3 := Int.floor_le (L * a)
  have h4 : (1 - θ) * N ≤ (1 - θ) * (L * (b - a)) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  push_cast at h1
  nlinarith

/-- A greedy choice of disjoint sets, the largest radius first. -/
theorem box_covering_greedy (A : Pt d → Finset (Pt d)) (Rz : Pt d → ℝ) (F : Finset (Pt d))
    (hne : ∀ z ∈ F, (A z).Nonempty) :
    ∃ F' ⊆ F, (F' : Set (Pt d)).PairwiseDisjoint A ∧
      ∀ z ∈ F, ∃ z' ∈ F', ¬ Disjoint (A z) (A z') ∧ Rz z ≤ Rz z' := by
  classical
  induction F using Finset.strongInduction with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h | h
    · subst h
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    obtain ⟨z0, hz0, hmax⟩ := F.exists_max_image Rz h
    set G := F.filter (fun z => Disjoint (A z) (A z0)) with hG
    have hz0G : z0 ∉ G := by
      intro hc
      have := (Finset.mem_filter.1 hc).2
      exact (hne z0 hz0).ne_empty (by simpa using disjoint_self.1 this)
    have hGF : G ⊂ F :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨z0, hz0, hz0G⟩
    obtain ⟨G', hG'G, hdis, hcov⟩ := ih G hGF fun z hz => hne z (hGF.1 hz)
    refine ⟨insert z0 G', Finset.insert_subset hz0 (hG'G.trans hGF.1), ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hdis.insert fun j hj _ => ?_
      exact ((Finset.mem_filter.1 (hG'G hj)).2).symm
    · intro z hz
      by_cases hz' : Disjoint (A z) (A z0)
      · obtain ⟨z', hz'G, h1, h2⟩ := hcov z (Finset.mem_filter.2 ⟨hz, hz'⟩)
        exact ⟨z', Finset.mem_insert_of_mem hz'G, h1, h2⟩
      · exact ⟨z0, Finset.mem_insert_self _ _, hz', hmax z hz⟩

theorem box_covering (W : Box d) :
    ∃ K R0 : ℝ, 0 < K ∧ 1 ≤ R0 ∧
      (∀ R : ℝ, R0 ≤ R → W.vol / 2 * R ^ (d + 2) ≤ ((W.lattice R).card : ℝ)) ∧
      ∀ (F : Finset (Pt d)) (Rz : Pt d → ℝ), (∀ z ∈ F, R0 ≤ Rz z) →
        ∃ F' ⊆ F, (F' : Set (Pt d)).PairwiseDisjoint
            (fun z => (W.lattice (Rz z)).image (· + z)) ∧
          (F.card : ℝ) ≤ K * ∑ z ∈ F', ((W.lattice (Rz z)).card : ℝ) := by
  have ht : 0 < W.t1 - W.t0 := sub_pos.2 W.t_lt
  have hs : ∀ i, 0 < W.hi i - W.lo i := fun i => sub_pos.2 (W.lt i)
  have hvol : 0 < W.vol := mul_pos ht (Finset.prod_pos fun i _ => hs i)
  set N : ℝ := 2 * (d + 1) with hN
  have hNpos : 0 < N := by positivity
  set R0 : ℝ := 1 + N / (W.t1 - W.t0) + ∑ i, N / (W.hi i - W.lo i) with hR0
  have hsum0 : 0 ≤ ∑ i, N / (W.hi i - W.lo i) :=
    Finset.sum_nonneg fun i _ => (div_pos hNpos (hs i)).le
  have hR01 : 1 ≤ R0 := by
    have := (div_pos hNpos ht).le
    linarith
  have hcard : ∀ R : ℝ, R0 ≤ R → W.vol / 2 * R ^ (d + 2) ≤ ((W.lattice R).card : ℝ) := by
    intro R hR
    have hR1 : 1 ≤ R := hR01.trans hR
    set θ : ℝ := 1 - 1 / N with hθ
    have hθ1 : θ ≤ 1 := by
      have : 0 ≤ 1 / N := by positivity
      linarith
    have hθ0 : 0 ≤ θ := by
      have : 1 / N ≤ 1 := by
        rw [div_le_one hNpos, hN]
        have := Nat.cast_nonneg (α := ℝ) d
        linarith
      linarith
    have h1N : 1 ≤ (1 - θ) * N := by
      have : (1 - θ) * N = 1 := by rw [hθ]; field_simp; ring
      rw [this]
    have hTm : θ * (R ^ 2 * (W.t1 - W.t0)) ≤
        ((⌊R ^ 2 * W.t1⌋ - ⌊R ^ 2 * W.t0⌋).toNat : ℝ) := by
      refine box_covering_side W.t0 W.t1 θ N h1N (R ^ 2) ?_ hθ1
      have h : N / (W.t1 - W.t0) ≤ R ^ 2 := by
        have : N / (W.t1 - W.t0) ≤ R := by linarith
        exact this.trans (le_self_pow₀ hR1 two_ne_zero)
      exact (div_le_iff₀ ht).1 h
    have hSp : ∀ i, θ * (R * (W.hi i - W.lo i)) ≤
        ((⌊R * W.hi i⌋ - ⌊R * W.lo i⌋).toNat : ℝ) := by
      intro i
      refine box_covering_side (W.lo i) (W.hi i) θ N h1N R ?_ hθ1
      have h : N / (W.hi i - W.lo i) ≤ R := by
        have h1 : N / (W.hi i - W.lo i) ≤ ∑ j, N / (W.hi j - W.lo j) :=
          Finset.single_le_sum (f := fun j => N / (W.hi j - W.lo j))
            (fun j _ => (div_pos hNpos (hs j)).le) (Finset.mem_univ i)
        have := (div_pos hNpos ht).le
        linarith
      exact (div_le_iff₀ (hs i)).1 h
    have hB : (1 : ℝ) / 2 ≤ θ ^ (d + 1) := by
      have h := one_add_mul_le_pow (a := -(1 / N)) (by
        have : 1 / N ≤ 1 := by
          rw [div_le_one hNpos, hN]
          have := Nat.cast_nonneg (α := ℝ) d
          linarith
        linarith) (d + 1)
      have e : 1 + ((d + 1 : ℕ) : ℝ) * -(1 / N) = 1 / 2 := by
        rw [hN]; push_cast; field_simp; ring
      rw [e, ← sub_eq_add_neg] at h
      exact h
    have hRpos : 0 < R := by linarith
    have hprod : ∏ i, θ * (R * (W.hi i - W.lo i)) ≤
        ∏ i, ((⌊R * W.hi i⌋ - ⌊R * W.lo i⌋).toNat : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg hθ0 (mul_nonneg hRpos.le (hs i).le))
        fun i _ => hSp i
    have hall := mul_le_mul hTm hprod
      (Finset.prod_nonneg fun i _ => mul_nonneg hθ0 (mul_nonneg hRpos.le (hs i).le))
      (Nat.cast_nonneg _)
    rw [box_covering_card]
    push_cast
    refine le_trans ?_ hall
    have e : θ * (R ^ 2 * (W.t1 - W.t0)) * ∏ i, θ * (R * (W.hi i - W.lo i)) =
        θ ^ (d + 1) * (W.vol * R ^ (d + 2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Box.vol]
      ring
    rw [e]
    have : 0 ≤ W.vol * R ^ (d + 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hB this]
  set ρ : ℝ := 1 + |W.t0| + |W.t1| + ∑ i, (|W.lo i| + |W.hi i|) with hρ
  have hsumρ : 0 ≤ ∑ i, (|W.lo i| + |W.hi i|) :=
    Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hρ1 : 1 ≤ ρ := by
    have := abs_nonneg W.t0
    have := abs_nonneg W.t1
    linarith
  have hρt0 : -ρ ≤ W.t0 := by
    have := neg_abs_le W.t0
    have := abs_nonneg W.t1
    linarith
  have hρt1 : W.t1 ≤ ρ := by
    have := le_abs_self W.t1
    have := abs_nonneg W.t0
    linarith
  have hρi : ∀ i, -ρ ≤ W.lo i ∧ W.hi i ≤ ρ := by
    intro i
    have h : |W.lo i| + |W.hi i| ≤ ∑ j, (|W.lo j| + |W.hi j|) :=
      Finset.single_le_sum (f := fun j => |W.lo j| + |W.hi j|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have := neg_abs_le (W.lo i)
    have := le_abs_self (W.hi i)
    have := abs_nonneg (W.lo i)
    have := abs_nonneg (W.hi i)
    have := abs_nonneg W.t0
    have := abs_nonneg W.t1
    constructor <;> linarith
  set K : ℝ := 2 * (5 * ρ) ^ (d + 1) / W.vol with hK
  have hKpos : 0 < K := by
    have : 0 < ρ := by linarith
    positivity
  refine ⟨K, R0, hKpos, hR01, hcard, ?_⟩
  intro F Rz hRz
  set A : Pt d → Finset (Pt d) := fun z => (W.lattice (Rz z)).image (· + z) with hA
  have hAcard : ∀ z, (A z).card = (W.lattice (Rz z)).card := fun z =>
    Finset.card_image_of_injective _ (add_left_injective z)
  have hne : ∀ z ∈ F, (A z).Nonempty := by
    intro z hz
    have h := hcard (Rz z) (hRz z hz)
    have hRpos : 0 < Rz z := lt_of_lt_of_le one_pos (hR01.trans (hRz z hz))
    have : (0 : ℝ) < ((W.lattice (Rz z)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) h
    rw [← Finset.card_pos, hAcard]
    exact_mod_cast this
  obtain ⟨F', hF', hdis, hcov⟩ := box_covering_greedy A Rz F hne
  refine ⟨F', hF', hdis, ?_⟩
  -- the points of `F` whose set meets the set of `z'` and has no larger radius
  set D : Pt d → Finset (Pt d) := fun z' =>
    Finset.Icc (z'.1 - ⌊2 * ρ * Rz z' ^ 2⌋) (z'.1 + ⌊2 * ρ * Rz z' ^ 2⌋) ×ˢ
      Fintype.piFinset fun i => Finset.Icc (z'.2 i - ⌊2 * ρ * Rz z'⌋) (z'.2 i + ⌊2 * ρ * Rz z'⌋)
    with hD
  have hmem : ∀ (R : ℝ), 0 ≤ R → ∀ u ∈ W.lattice R,
      |(u.1 : ℝ)| ≤ ρ * R ^ 2 ∧ ∀ i, |(u.2 i : ℝ)| ≤ ρ * R := by
    intro R hR u hu
    simp only [Box.lattice, Finset.mem_product, Finset.mem_Ioc, Fintype.mem_piFinset] at hu
    have key : ∀ (a b L : ℝ) (n : ℤ), 0 ≤ L → -ρ ≤ a → b ≤ ρ → ⌊L * a⌋ < n → n ≤ ⌊L * b⌋ →
        |(n : ℝ)| ≤ ρ * L := by
      intro a b L n hL ha hb h1 h2
      have h1' : L * a < n := Int.floor_lt.1 h1
      have h2' : (n : ℝ) ≤ L * b := Int.le_floor.1 h2
      have h3 := mul_le_mul_of_nonneg_left ha hL
      have h4 := mul_le_mul_of_nonneg_left hb hL
      rw [abs_le]; constructor <;> linarith
    exact ⟨key _ _ _ _ (sq_nonneg R) hρt0 hρt1 hu.1.1 hu.1.2,
      fun i => key _ _ _ _ hR (hρi i).1 (hρi i).2 (hu.2 i).1 (hu.2 i).2⟩
  have hsub : F ⊆ F'.biUnion D := by
    intro z hz
    obtain ⟨z', hz', hmeet, hle⟩ := hcov z hz
    refine Finset.mem_biUnion.2 ⟨z', hz', ?_⟩
    obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.1 hmeet
    obtain ⟨u, hu, hup⟩ := Finset.mem_image.1 hp1
    obtain ⟨v, hv, hvp⟩ := Finset.mem_image.1 hp2
    have hRz0 : 0 ≤ Rz z := by
      have := hR01.trans (hRz z hz)
      linarith
    have hRz'0 : 0 ≤ Rz z' := hRz0.trans hle
    have hu' := hmem (Rz z) hRz0 u hu
    have hv' := hmem (Rz z') hRz'0 v hv
    have hρ0 : 0 ≤ ρ := by linarith
    have huv : u + z = v + z' := hup.trans hvp.symm
    have key : ∀ (a b c e : ℤ) (M : ℝ), a + c = b + e → |(a : ℝ)| ≤ M → |(b : ℝ)| ≤ M →
        e - ⌊2 * M⌋ ≤ c ∧ c ≤ e + ⌊2 * M⌋ := by
      intro a b c e M h ha hb
      have h' : (c : ℝ) - e = b - a := by
        have : (a : ℝ) + c = b + e := by exact_mod_cast h
        linarith
      rw [abs_le] at ha hb
      have h1 : c - e ≤ ⌊2 * M⌋ := Int.le_floor.2 (by push_cast; linarith [ha.1, hb.2])
      have h2 : e - c ≤ ⌊2 * M⌋ := Int.le_floor.2 (by push_cast; linarith [ha.2, hb.1])
      omega
    simp only [hD, Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
    constructor
    · have h1 : u.1 + z.1 = v.1 + z'.1 := by simpa using congrArg Prod.fst huv
      have h2 : |(u.1 : ℝ)| ≤ ρ * Rz z' ^ 2 :=
        hu'.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRz0 hle 2) hρ0)
      have := key u.1 v.1 z.1 z'.1 (ρ * Rz z' ^ 2) h1 h2 hv'.1
      rwa [← mul_assoc] at this
    · intro i
      have h1 : u.2 i + z.2 i = v.2 i + z'.2 i := by
        simpa using congrFun (congrArg Prod.snd huv) i
      have h2 : |(u.2 i : ℝ)| ≤ ρ * Rz z' :=
        (hu'.2 i).trans (mul_le_mul_of_nonneg_left hle hρ0)
      have := key (u.2 i) (v.2 i) (z.2 i) (z'.2 i) (ρ * Rz z') h1 h2 (hv'.2 i)
      rwa [← mul_assoc] at this
  have hDcard : ∀ z' ∈ F', ((D z').card : ℝ) ≤ K * ((W.lattice (Rz z')).card : ℝ) := by
    intro z' hz'
    set R := Rz z' with hR
    have hRR0 : R0 ≤ R := hRz z' (hF' hz')
    have hR1 : 1 ≤ R := hR01.trans hRR0
    have hρ0 : 0 ≤ ρ := by linarith
    have hside : ∀ (c : ℤ) (L : ℝ), 1 ≤ L →
        ((Finset.Icc (c - ⌊2 * ρ * L⌋) (c + ⌊2 * ρ * L⌋)).card : ℝ) ≤ 5 * ρ * L := by
      intro c L hL
      have h0 : 0 ≤ ⌊2 * ρ * L⌋ := Int.floor_nonneg.2 (by positivity)
      rw [Int.card_Icc]
      have e : c + ⌊2 * ρ * L⌋ + 1 - (c - ⌊2 * ρ * L⌋) = 2 * ⌊2 * ρ * L⌋ + 1 := by ring
      rw [e]
      have e2 : (((2 * ⌊2 * ρ * L⌋ + 1).toNat : ℕ) : ℝ) = 2 * (⌊2 * ρ * L⌋ : ℝ) + 1 := by
        have : (((2 * ⌊2 * ρ * L⌋ + 1).toNat : ℕ) : ℤ) = 2 * ⌊2 * ρ * L⌋ + 1 :=
          Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [e2]
      have h1 := Int.floor_le (2 * ρ * L)
      have h2 : 1 ≤ ρ * L := one_le_mul_of_one_le_of_one_le hρ1 hL
      nlinarith
    have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have h1 : ((D z').card : ℝ) ≤ (5 * ρ * R ^ 2) * ∏ _i : Fin d, (5 * ρ * R) := by
      simp only [hD, Finset.card_product, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod,
        ← hR]
      exact mul_le_mul (hside _ _ hR2)
        (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hside _ _ hR1)
        (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) (by positivity)
    have h2 : (5 * ρ * R ^ 2) * ∏ _i : Fin d, (5 * ρ * R) = (5 * ρ) ^ (d + 1) * R ^ (d + 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have h3 := mul_le_mul_of_nonneg_left (hcard R hRR0) hKpos.le
    have h4 : K * (W.vol / 2 * R ^ (d + 2)) = (5 * ρ) ^ (d + 1) * R ^ (d + 2) := by
      rw [hK]; field_simp
    linarith
  calc (F.card : ℝ) ≤ ((F'.biUnion D).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ z' ∈ F', ((D z').card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ z' ∈ F', K * ((W.lattice (Rz z')).card : ℝ) := Finset.sum_le_sum hDcard
    _ = K * ∑ z ∈ F', ((W.lattice (Rz z)).card : ℝ) := by rw [Finset.mul_sum]

end DirectedSandpile
