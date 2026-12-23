/- The geometry of the shells around separated copies of a small cube in a large one. -/
import Incompressibility.Copies

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d L M : ℕ} {j k x y z : Site d}

private lemma mem_shift {V : Finset (Site d)} : x ∈ ArwDensity.shift d z V ↔ x - z ∈ V := by
  unfold ArwDensity.shift
  rw [Finset.mem_map_equiv]
  simp [sub_eq_add_neg]

private lemma mem_tcube :
    x ∈ tcube L M j ↔ ∀ i, place L M j i ≤ x i ∧ x i < place L M j i + L := by
  rw [tcube, mem_shift, mem_cube]
  exact forall_congr' fun i => by rw [Pi.sub_apply]; omega

private lemma mem_big : x ∈ ArwDensity.shift d (place L M j - 1) (cube d (L + 2)) ↔
    ∀ i, place L M j i - 1 ≤ x i ∧ x i ≤ place L M j i + L := by
  rw [mem_shift, mem_cube]
  refine forall_congr' fun i => ?_
  simp only [Pi.sub_apply, Pi.one_apply]
  omega

private lemma mem_shell : x ∈ shell L M j ↔
    (∀ i, place L M j i - 1 ≤ x i ∧ x i ≤ place L M j i + L) ∧ x ∉ tcube L M j := by
  rw [shell, Finset.mem_sdiff, mem_big]

private lemma place_bounds (hj : j ∈ places d L M) (i : Fin d) :
    1 ≤ place L M j i ∧ place L M j i + L < M := by
  have hji := mem_cube.1 hj i
  have h1 := Nat.div_mul_le_self M (2 * (L + 3))
  have h2 := Nat.div_mul_le_self M 4
  unfold place
  generalize M / (2 * (L + 3)) = n at hji h1
  generalize M / 4 = q at h2 ⊢
  have h3 : ((L : ℤ) + 3) * j i ≤ ((L : ℤ) + 3) * ((n : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h4 : 0 ≤ ((L : ℤ) + 3) * j i := mul_nonneg (by positivity) hji.1
  have h5 : (n : ℤ) * (2 * ((L : ℤ) + 3)) ≤ M := by exact_mod_cast h1
  have h6 : (q : ℤ) * 4 ≤ M := by exact_mod_cast h2
  constructor
  · omega
  · linarith

private lemma far (hjk : j ≠ k)
    (hx : ∀ i, place L M j i - 1 ≤ x i ∧ x i ≤ place L M j i + L)
    (hy : ∀ i, place L M k i - 1 ≤ y i ∧ y i ≤ place L M k i + L) :
    ∃ i, x i + 2 ≤ y i ∨ y i + 2 ≤ x i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjk
  refine ⟨i, ?_⟩
  have key : ∀ a b : ℤ, a < b → ((L : ℤ) + 3) * a + ((L : ℤ) + 3) ≤ ((L : ℤ) + 3) * b := by
    intro a b hab
    have := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega)
      (show (0 : ℤ) ≤ (L : ℤ) + 3 by positivity)
    linarith
  have hxi := hx i
  have hyi := hy i
  unfold place at hxi hyi
  rcases lt_or_gt_of_ne hi with h | h
  · have := key _ _ h
    omega
  · have := key _ _ h
    omega

private lemma near (h : Adj x y) (i : Fin d) : x i ≤ y i + 1 ∧ y i ≤ x i + 1 := by
  have h1 : (x i - y i).natAbs ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

private lemma shell_card (hd : 1 ≤ d) (hL : 1 ≤ L) : (shell L M j).card ≤ 3 ^ d * L ^ (d - 1) := by
  have hcube : ∀ w : ℕ, (cube d w).card = w ^ d := fun w => by
    simp [cube, Fintype.card_piFinset]
  have hsub : tcube L M j ⊆ ArwDensity.shift d (place L M j - 1) (cube d (L + 2)) := by
    intro x hx
    rw [mem_tcube] at hx
    exact mem_big.2 fun i => by have := hx i; omega
  have htc : (tcube L M j).card = L ^ d := by
    rw [tcube, ArwDensity.shift, Finset.card_map, hcube]
  have hbc : (ArwDensity.shift d (place L M j - 1) (cube d (L + 2))).card = (L + 2) ^ d := by
    rw [ArwDensity.shift, Finset.card_map, hcube]
  have pow_bound : ∀ e : ℕ, (L + 2) ^ (e + 1) + L ^ e ≤ L ^ (e + 1) + 3 ^ (e + 1) * L ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : L ^ e ≤ L ^ (e + 1) := Nat.pow_le_pow_right hL (Nat.le_succ e)
      have h2 : 1 ≤ 3 ^ (e + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 := Nat.mul_le_mul_right (L + 2) ih
      rw [pow_succ (L + 2) (e + 1), pow_succ L (e + 1), pow_succ 3 (e + 1)]
      rw [pow_succ L e] at h1 h3 ⊢
      generalize (L + 2) ^ (e + 1) = a at h3 ⊢
      generalize 3 ^ (e + 1) = t at h2 h3 ⊢
      generalize L ^ e = u at h1 h3 ⊢
      nlinarith [Nat.mul_le_mul_left t h1]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [shell, Finset.card_sdiff_of_subset hsub, htc, hbc, Nat.add_sub_cancel]
  have h1 : L ^ (e + 1) ≤ (L + 2) ^ (e + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : L ^ e ≤ (L + 2) ^ (e + 1) - L ^ (e + 1) + L ^ e := Nat.le_add_left _ _
  have h3 := pow_bound e
  omega

private lemma adj_down (x : Site d) (b : Fin d) : Adj x (x - Pi.single b 1) := by
  unfold Adj
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private lemma step (hd : 2 ≤ d) (hx : x ∈ shell L M j) (hc : x ≠ corner L M j) :
    ∃ y ∈ shell L M j, Adj x y ∧ ∑ i, y i = ∑ i, x i - 1 := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  rw [mem_shell] at hx
  obtain ⟨hbig, hnot⟩ := hx
  -- a coordinate `b` to lower and another one `a` which keeps the site out of the copy
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin d, a ≠ b ∧
      (x a = place L M j a - 1 ∨ x a = place L M j a + L) ∧ place L M j b - 1 < x b := by
    by_cases h : ∃ a, x a = place L M j a - 1
    · obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
      simp only [corner, Pi.sub_apply, Pi.one_apply] at hb
      refine ⟨a, b, ?_, Or.inl ha, ?_⟩
      · rintro rfl
        exact hb ha
      · have := (hbig b).1
        omega
    · push Not at h
      rw [mem_tcube, not_forall] at hnot
      obtain ⟨a, ha⟩ := hnot
      obtain ⟨b, hb⟩ := exists_ne a
      refine ⟨a, b, hb.symm, Or.inr ?_, ?_⟩
      · have := hbig a
        have := h a
        omega
      · have := (hbig b).1
        have := h b
        omega
  have hya : (x - Pi.single b 1 : Site d) a = x a := by simp [hab]
  refine ⟨x - Pi.single b 1, mem_shell.2 ⟨fun i => ?_, fun hy => ?_⟩, adj_down x b, ?_⟩
  · have := hbig i
    by_cases hi : i = b
    · subst hi
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    · simpa [hi] using this
  · have := mem_tcube.1 hy a
    rw [hya] at this
    omega
  · simp [Finset.sum_sub_distrib]

theorem ShellFacts_holds : ShellFacts := by
  intro d hd
  refine ⟨3 ^ d, fun L M hL I hI => ?_⟩
  have hbounds : ∀ j ∈ I, ∀ x : Site d,
      (∀ i, place L M j i - 1 ≤ x i ∧ x i ≤ place L M j i + L) → x ∈ cube d M := by
    intro j hj x hx
    refine mem_cube.2 fun i => ?_
    have := place_bounds (hI hj) i
    have := hx i
    omega
  have htbig : ∀ j x : Site d, x ∈ tcube L M j →
      ∀ i, place L M j i - 1 ≤ x i ∧ x i ≤ place L M j i + L := by
    intro j x hx i
    have := mem_tcube.1 hx i
    omega
  have hcorner : ∀ j : Site d, corner L M j ∈ shell L M j := by
    intro j
    refine mem_shell.2 ⟨fun i => ?_, fun h => ?_⟩
    · simp only [corner, Pi.sub_apply, Pi.one_apply]
      omega
    · have := (mem_tcube.1 h ⟨0, by omega⟩).1
      simp only [corner, Pi.sub_apply, Pi.one_apply] at this
      omega
  refine ⟨fun j hj => ⟨fun x hx => ?_, fun x hx => hbounds j hj x (mem_shell.1 hx).1,
    hcorner j, shell_card (by omega) hL⟩, fun j _ k _ h => ?_, ?_, ?_⟩
  · refine Finset.mem_sdiff.2 ⟨hbounds j hj x (htbig j x hx), fun h => ?_⟩
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.1 h
    rw [mem_shell] at hxk
    by_cases hjk : j = k
    · subst hjk
      exact hxk.2 hx
    · obtain ⟨i, hi⟩ := far hjk (htbig j x hx) hxk.1
      omega
  · funext i
    have h1 := congrFun h i
    simp only [corner, place, Pi.sub_apply, Pi.one_apply] at h1
    exact mul_left_cancel₀ (show (L : ℤ) + 3 ≠ 0 by positivity) (by omega)
  · intro D hD hsub
    have hmem : ∀ x ∈ D, (∃ j ∈ I, x ∈ shell L M j) ∧ ∀ j ∈ I, x ≠ corner L M j := by
      intro x hx
      obtain ⟨hU, hA⟩ := Finset.mem_sdiff.1 (hsub hx)
      obtain ⟨hc, himg⟩ := Finset.mem_sdiff.1 hU
      refine ⟨?_, fun j hj h => himg (Finset.mem_image.2 ⟨j, hj, h.symm⟩)⟩
      by_contra hn
      exact hA (Finset.mem_sdiff.2 ⟨hc, fun h => hn (Finset.mem_biUnion.1 h)⟩)
    set P := (I ×ˢ D).filter fun p => p.2 ∈ shell L M p.1 with hP
    have hPne : P.Nonempty := by
      obtain ⟨x, hx⟩ := hD
      obtain ⟨j, hj, hxj⟩ := (hmem x hx).1
      exact ⟨(j, x), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hx⟩, hxj⟩⟩
    obtain ⟨⟨j, x⟩, hp, hmin⟩ :=
      P.exists_min_image (fun p => ∑ i, p.2 i - ∑ i, corner L M p.1 i) hPne
    obtain ⟨hjx, hxj⟩ := Finset.mem_filter.1 hp
    obtain ⟨hj, hx⟩ := Finset.mem_product.1 hjx
    replace hxj : x ∈ shell L M j := hxj
    obtain ⟨y, hyj, hadj, hsum⟩ := step hd hxj ((hmem x hx).2 j hj)
    refine ⟨x, hx, y, hadj, fun hy => ?_, fun hy => ?_⟩
    · have h1 : ∑ i, x i - ∑ i, corner L M j i ≤ ∑ i, y i - ∑ i, corner L M j i :=
        hmin (j, y) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hy⟩, hyj⟩)
      omega
    · exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_biUnion.2 ⟨j, hj, hyj⟩)
  · intro j hj x hx y hy hyt
    refine ⟨fun h => hyt (h ▸ hx), fun hadj => ?_⟩
    refine (Finset.mem_sdiff.1 hy).2 (Finset.mem_biUnion.2 ⟨j, hj, mem_shell.2 ⟨fun i => ?_, hyt⟩⟩)
    have := mem_tcube.1 hx i
    have := near hadj i
    omega

end ArwIncompressibility
