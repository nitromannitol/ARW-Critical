/-
Two inputs on adjacent intervals which visit no endpoint add up to such an input on the union.
-/
import ExtremalInterval.YBound

open MeasureTheory

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-- A bounded `Y_n` is attained by an admissible input. -/
private lemma Y_attained {I : Instrs} {n : ℕ}
    (h : ∀ z, Supported (cube 1 n) z → Avoids n I z → mass (cube 1 n) z ≤ Yn n I) :
    ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = Yn n I ∧ Avoids n I z := by
  have no_visit : ∀ x, ¬ Visits (cube 1 n) I (fun _ => 0) x := by
    rintro x ⟨l, hl, ha⟩
    cases l with
    | nil => simp [runList, actives] at ha
    | cons a t =>
      have h0 := (hl 0 (by simp)).2
      simp [runList, actives] at h0
  have ne : {k | ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = k ∧ Avoids n I z}.Nonempty :=
    ⟨0, fun _ => 0, fun _ _ => rfl, by simp [mass], no_visit _, no_visit _⟩
  have bdd : BddAbove {k | ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = k ∧ Avoids n I z} :=
    ⟨Yn n I, fun k ⟨z, hz, hm, ha⟩ => hm ▸ h z hz ha⟩
  exact Nat.sSup_mem ne bdd

/-- An input which visits no endpoint has quotas which vanish at the ends and outside, and which
satisfy the particle equality in the interval. -/
private lemma block (hbal : BalanceClaim) (hsq : StableQuotaClaim) {I : Instrs} {n : ℕ}
    {z : Site 1 → ℕ} (ha : Avoids n I z)
    (hst : ∃ l, Legal 1 (cube 1 n) (z, I) l ∧
      ∀ x ∈ cube 1 n, actives ((runList 1 (z, I) l).1 x) = 0) :
    ∃ c : Site 1 → ℕ, (∀ y, c y ≠ 0 → 0 < y 0 ∧ y 0 < (n : ℤ) - 1) ∧
      ∀ x ∈ cube 1 n, z x + arrivals I c x = jumpsOut 1 (z, I) x (c x) + asleep I c x := by
  obtain ⟨l, hl, hs⟩ := hst
  refine ⟨fun y => l.count y, fun y hy => ?_, fun x hx => ?_⟩
  · have hm : y ∈ cube 1 n :=
      ArwPoint.legal_mem hl y (List.count_pos_iff.1 (Nat.pos_of_ne_zero hy))
    have h1 : y 0 ≠ 0 := fun h => hy (by
      rw [eq_site h]; exact count_eq_zero_of_not_visits hl ha.1)
    have h2 : y 0 ≠ (n : ℤ) - 1 := fun h => hy (by
      rw [eq_site h]; exact count_eq_zero_of_not_visits hl ha.2)
    rw [mem_cube_one] at hm
    omega
  · have b := hbal (cube 1 n) I z l hl x
    rw [hsq (cube 1 n) I z l hl hs x hx] at b
    dsimp only at b ⊢
    omega

private lemma nbr_add (m : ℤ) (y : Site 1) (p : Fin 1 × Bool) :
    nbr (y + site m) p = nbr y p + site m := by
  funext i
  rw [Subsingleton.elim i p.1]
  simp only [Pi.add_apply, nbr, Function.update_self, site]
  ring

private lemma arrivals_shift (m : ℤ) (I : Instrs) (c : Site 1 → ℕ) (x : Site 1) :
    arrivals (shiftI m I) c x = arrivals I (fun y => c (y - site m)) (x + site m) := by
  have img : Finset.univ.image (nbr (x + site m))
      = (Finset.univ.image (nbr x)).image (· + site m) := by
    rw [Finset.image_image]
    exact congrArg (fun f => Finset.univ.image f) (funext fun p => nbr_add m x p)
  unfold arrivals
  rw [img, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [add_sub_cancel_right]
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  change (∃ p, I (y + site m) j = some p ∧ nbr y p = x)
    ↔ ∃ p, I (y + site m) j = some p ∧ nbr (y + site m) p = x + site m
  simp only [nbr_add, add_left_inj]

private lemma nbr_coord {x y : Site 1} (hy : y ∈ Finset.univ.image (nbr x)) :
    y 0 = x 0 + 1 ∨ y 0 = x 0 - 1 := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
  rw [nbr_apply_zero]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (by ring)

theorem pYGlue_holds : pYGlue := by
  intro _ hbal hsq hquota hstab hY hlaw lam hlam
  have shifted : ∀ m : ℕ, ∀ᵐ I ∂instrMeasure lam,
      (∀ n : ℕ, Yn n (shiftI m I) ≤ n ∧ ∀ z, Supported (cube 1 n) z → Avoids n (shiftI m I) z →
        mass (cube 1 n) z ≤ Yn n (shiftI m I)) ∧
      ∀ n : ℕ, ∀ z, Supported (cube 1 n) z → ∃ l, Legal 1 (cube 1 n) (z, shiftI m I) l ∧
        ∀ x ∈ cube 1 n, actives ((runList 1 (z, shiftI m I) l).1 x) = 0 := fun m =>
    (((hlaw lam hlam).2.1 m).quasiMeasurePreserving.ae
      ((hY lam hlam).and (ae_all_iff.2 (hstab lam hlam))))
  filter_upwards [hY lam hlam, ae_all_iff.2 (hstab lam hlam), ae_all_iff.2 shifted]
    with I hI hS hsh m n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Yn 0 I = 0 := Nat.le_zero.1 (hI 0).1
    have e : shiftI ((0 : ℕ) : ℤ) I = I := by
      funext x i
      exact congrArg (fun y => I y i) (funext fun k => add_zero (x k))
    rw [h0, e, Nat.zero_add, Nat.zero_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Yn 0 (shiftI m I) = 0 := Nat.le_zero.1 ((hsh m).1 0).1
    rw [h0, Nat.add_zero, Nat.add_zero]
  obtain ⟨z1, hz1, hm1, ha1⟩ := Y_attained (hI m).2
  obtain ⟨z2, hz2, hm2, ha2⟩ := Y_attained ((hsh m).1 n).2
  obtain ⟨c1, s1, q1⟩ := block hbal hsq ha1 (hS m z1 hz1)
  obtain ⟨c2, s2, q2⟩ := block hbal hsq ha2 ((hsh m).2 n z2 hz2)
  have sub0 : ∀ y : Site 1, (y - site m) 0 = y 0 - m := fun _ => rfl
  have z1_out : ∀ x : Site 1, ¬ (0 ≤ x 0 ∧ x 0 < m) → z1 x = 0 := fun x hx =>
    hz1 x fun h => hx (mem_cube_one.1 h)
  have z2_out : ∀ x : Site 1, ¬ ((m : ℤ) ≤ x 0 ∧ x 0 < m + n) → z2 (x - site m) = 0 :=
    fun x hx => hz2 _ fun h => by
      rw [mem_cube_one, sub0] at h
      omega
  have c1_zero : ∀ y : Site 1, ¬ (0 < y 0 ∧ y 0 < (m : ℤ) - 1) → c1 y = 0 := fun y hy =>
    not_not.1 fun h => hy (s1 y h)
  have c2_zero : ∀ y : Site 1, ¬ ((m : ℤ) < y 0 ∧ y 0 < m + n - 1) → c2 (y - site m) = 0 :=
    fun y hy => not_not.1 fun h => by
      have := s2 _ h
      rw [sub0] at this
      omega
  obtain ⟨z, hz⟩ : ∃ z : Site 1 → ℕ, ∀ x, z x = z1 x + z2 (x - site m) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Site 1 → ℕ, ∀ x, h x = c1 x + c2 (x - site m) := ⟨_, fun _ => rfl⟩
  have quota : ∀ x ∈ cube 1 (m + n),
      z x + arrivals I h x ≤ jumpsOut 1 (z, I) x (h x) + asleep I h x := by
    intro x hx
    rw [mem_cube_one] at hx
    refine le_of_eq ?_
    by_cases hxm : x 0 < (m : ℤ)
    · have ez : z x = z1 x := by rw [hz, z2_out x (by omega), add_zero]
      have eh : h x = c1 x := by rw [hh, c2_zero x (by omega), add_zero]
      have ea : arrivals I h x = arrivals I c1 x := Finset.sum_congr rfl fun y hy => by
        have := nbr_coord hy
        rw [hh, c2_zero y (by omega), add_zero]
      have es : asleep I h x = asleep I c1 x := by
        unfold asleep
        rw [eh]
      rw [ez, ea, es, eh]
      exact q1 x (mem_cube_one.2 ⟨hx.1, hxm⟩)
    · have hx' : x - site m ∈ cube 1 n := by
        rw [mem_cube_one, sub0]
        omega
      have ex : x - site m + site m = x := sub_add_cancel _ _
      have ez : z x = z2 (x - site m) := by rw [hz, z1_out x (by omega), zero_add]
      have eh : h x = c2 (x - site m) := by rw [hh, c1_zero x (by omega), zero_add]
      have ea : arrivals I h x = arrivals (shiftI m I) c2 (x - site m) := by
        rw [arrivals_shift, ex]
        refine Finset.sum_congr rfl fun y hy => ?_
        have := nbr_coord hy
        rw [hh, c1_zero y (by omega), zero_add]
      have es : asleep I h x = asleep (shiftI m I) c2 (x - site m) := by
        change _ = if 0 < c2 (x - site m) ∧
          I (x - site m + site m) (c2 (x - site m) - 1) = none then 1 else 0
        rw [ex, ← eh]
        rfl
      have ej : jumpsOut 1 (z, I) x (h x)
          = jumpsOut 1 (z2, shiftI m I) (x - site m) (c2 (x - site m)) := by
        change _ = ((Finset.range (c2 (x - site m))).filter
          fun j => I (x - site m + site m) j ≠ none).card
        rw [ex, ← eh]
        rfl
      rw [ez, ea, es, ej]
      exact q2 _ hx'
  have unused : ∀ e ∈ cube 1 (m + n), h e = 0 → ¬ Visits (cube 1 (m + n)) I z e := by
    rintro e he h0 ⟨l, hl, ha⟩
    have := hquota (cube 1 (m + n)) I z h quota (l ++ [e])
      ((legal_snoc _ _ _ _).2 ⟨hl, he, ha⟩) e
    simp [h0] at this
  have avoid : Avoids (m + n) I z := by
    have e0 : ∀ i : ℤ, site i 0 = i := fun _ => rfl
    constructor
    · refine unused _ (mem_cube_one.2 (by rw [e0]; omega)) ?_
      rw [hh, c1_zero _ (by rw [e0]; omega), c2_zero _ (by rw [e0]; omega)]
    · refine unused _ (mem_cube_one.2 (by rw [e0]; omega)) ?_
      rw [hh, c1_zero _ (by rw [e0]; omega), c2_zero _ (by rw [e0]; omega)]
  have supp : Supported (cube 1 (m + n)) z := fun x hx => by
    rw [mem_cube_one] at hx
    rw [hz, z1_out x (by omega), z2_out x (by omega)]
  have total : mass (cube 1 (m + n)) z = mass (cube 1 m) z1 + mass (cube 1 n) z2 := by
    unfold mass
    simp_rw [hz]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => hz1 x hx).symm
      rw [mem_cube_one] at hx ⊢
      omega
    · have sub : (cube 1 n).map (Equiv.addRight (site m)).toEmbedding ⊆ cube 1 (m + n) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        rw [mem_cube_one] at hy ⊢
        change 0 ≤ y 0 + (m : ℤ) ∧ y 0 + (m : ℤ) < ((m + n : ℕ) : ℤ)
        omega
      rw [← Finset.sum_subset sub, Finset.sum_map]
      · exact Finset.sum_congr rfl fun y _ => congrArg z2 (add_sub_cancel_right y (site m))
      · intro x _ hx
        refine hz2 _ fun hy => hx (Finset.mem_map.2 ⟨x - site m, hy, sub_add_cancel _ _⟩)
  rw [← hm1, ← hm2, ← total]
  exact (hI (m + n)).2 z supp avoid

end ArwExtremal
