/-
Symmetry in final rotors, o(n): a periodic simple path of the lattice has two sides.

The value on a face is the number of crossings, with sign, of the path with a ray from the face, taken
modulo two. The ray goes east when the period has a vertical part; the other case is reduced to this one by
a quarter turn.
-/
import FinalRotors.X24

namespace FinalRotors

namespace X24b

open AlignedRotor AlignedRotor.Circuit Complex

variable (L : LatticeLine)

/-! ### Periodicity -/

theorem per_int (q n : ℤ) : L.X (n + q * L.len) = L.X n + q • L.p := by
  induction q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show n + ((i : ℤ) + 1) * L.len = (n + (i : ℤ) * L.len) + L.len by ring, L.per, ih, add_smul, one_smul,
      add_assoc]
  | pred i ih =>
    have h := L.per (n + (-(i : ℤ) - 1) * L.len)
    rw [show n + (-(i : ℤ) - 1) * L.len + L.len = n + (-(i : ℤ)) * L.len by ring, ih] at h
    rw [sub_smul, one_smul, ← add_sub_assoc, h, add_sub_cancel_right]

/-- When the period has a vertical part, the path spends finitely many steps at bounded height. -/
theorem finite_height (hp : L.p 1 ≠ 0) (a b : ℤ) : {n : ℤ | a ≤ L.X n 1 ∧ L.X n 1 ≤ b}.Finite := by
  have hlen : (0 : ℤ) < L.len := by exact_mod_cast L.pos
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ r ∈ Finset.Ico (0 : ℤ) L.len, |L.X r 1| ≤ B :=
    ⟨∑ r ∈ Finset.Ico (0 : ℤ) L.len, |L.X r 1|, fun r hr =>
      Finset.single_le_sum (f := fun r => |L.X r 1|) (fun _ _ => abs_nonneg _) hr⟩
  set N : ℤ := |a| + |b| + B with hN
  refine (((Finset.Icc (-N) N ×ˢ Finset.Ico (0 : ℤ) L.len).image
    (fun z : ℤ × ℤ => z.2 + z.1 * (L.len : ℤ))).finite_toSet).subset fun n hn => ?_
  have hr : n % (L.len : ℤ) ∈ Finset.Ico (0 : ℤ) L.len :=
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hlen.ne', Int.emod_lt_of_pos _ hlen⟩
  have hdec : n % (L.len : ℤ) + (n / (L.len : ℤ)) * L.len = n := by
    rw [mul_comm]; exact Int.emod_add_mul_ediv n L.len
  have hX := per_int L (n / (L.len : ℤ)) (n % (L.len : ℤ))
  rw [hdec] at hX
  have h1 := congrFun hX 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hq : |n / (L.len : ℤ)| ≤ N := by
    have h2 : |n / (L.len : ℤ)| ≤ |(n / (L.len : ℤ)) * L.p 1| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hp)
    have h3 : (n / (L.len : ℤ)) * L.p 1 = L.X n 1 - L.X (n % (L.len : ℤ)) 1 := by omega
    have h4 := abs_le.1 (hB _ hr)
    have h5 : |L.X n 1 - L.X (n % (L.len : ℤ)) 1| ≤ N := by
      rw [abs_le]
      have := neg_abs_le a
      have := le_abs_self b
      have := abs_nonneg a
      have := abs_nonneg b
      obtain ⟨hna, hnb⟩ := hn
      constructor <;> omega
    rw [h3] at h2
    exact h2.trans h5
  rw [abs_le] at hq
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(n / (L.len : ℤ), n % (L.len : ℤ)), ⟨hq, hr⟩, hdec⟩

/-! ### The crossing number of a ray -/

/-- The number of crossings, with sign, of the path with the ray east of the face `f`. -/
noncomputable def W (f : Z2) : ℤ := ∑ᶠ n : ℤ, Loop.wt f (L.X n) (L.D n)

theorem wt_supp (f : Z2) :
    (Function.support fun n => Loop.wt f (L.X n) (L.D n)) ⊆ {n : ℤ | f 1 ≤ L.X n 1 ∧ L.X n 1 ≤ f 1 + 1} := by
  intro n hn
  rw [Function.mem_support] at hn
  unfold Loop.wt at hn
  split_ifs at hn with h1 h2 h2
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · simp at hn

theorem ind_finite (d : Fin 4) (y : Z2) :
    (Function.support fun n => if L.D n = d ∧ L.X n = y then (1 : ℤ) else 0).Finite := by
  have h : Set.Subsingleton (Function.support fun n => if L.D n = d ∧ L.X n = y then (1 : ℤ) else 0) := by
    intro a ha b hb
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ha hb
    exact L.inj (ha.2.trans hb.2.symm)
  exact h.finite

section

variable (hp : L.p 1 ≠ 0)
include hp

theorem wt_finite (f : Z2) : (Function.support fun n => Loop.wt f (L.X n) (L.D n)).Finite :=
  (finite_height L hp _ _).subset (wt_supp L f)

theorem W_horizontal (f : Z2) : W L f - W L (f + step 0)
    = ∑ᶠ n : ℤ, ((if L.D n = 1 ∧ L.X n = f + step 0 then (1 : ℤ) else 0)
      - (if L.D n = 3 ∧ L.X n = f + step 0 + step 1 then (1 : ℤ) else 0)) := by
  rw [W, W, ← finsum_sub_distrib (wt_finite L hp f) (wt_finite L hp _)]
  exact finsum_congr fun n => Loop.wt_horizontal _ _ _

theorem W_vertical (f : Z2) : W L f - W L (f - step 1)
    = ∑ᶠ n : ℤ, ((if L.D n = 0 ∧ L.X n = f then (1 : ℤ) else 0)
      - (if L.D n = 2 ∧ L.X n = f + step 0 then (1 : ℤ) else 0)) := by
  set g : ℤ → ℤ := fun n => if f 0 < L.X n 0 ∧ L.X n 1 = f 1 then 1 else 0 with hg
  have gfin : g.support.Finite := by
    refine (finite_height L hp (f 1) (f 1)).subset fun n hn => ?_
    simp only [hg, Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hn
    exact ⟨hn.2.ge, hn.2.le⟩
  have gfin' : (fun n => g (n + 1)).support.Finite :=
    gfin.preimage (add_left_injective (1 : ℤ)).injOn
  have tel : ∑ᶠ n : ℤ, (g (n + 1) - g n) = 0 := by
    rw [finsum_sub_distrib gfin' gfin, sub_eq_zero]
    exact finsum_comp_equiv (f := g) (Equiv.addRight (1 : ℤ))
  have dfin : (Function.support fun n => g (n + 1) - g n).Finite :=
    (gfin'.union gfin).subset (Function.support_sub _ _)
  have ifin : (Function.support fun n => (if L.D n = 0 ∧ L.X n = f then (1 : ℤ) else 0)
      - (if L.D n = 2 ∧ L.X n = f + step 0 then (1 : ℤ) else 0)).Finite :=
    ((ind_finite L 0 f).union (ind_finite L 2 _)).subset (Function.support_sub _ _)
  rw [W, W, ← finsum_sub_distrib (wt_finite L hp f) (wt_finite L hp _),
    finsum_congr fun n => Loop.wt_vertical f (L.X n) (L.D n)]
  simp only [← L.next]
  rw [finsum_sub_distrib ifin dfin, tel, sub_zero]

/-- Between neighbouring faces round a vertex the crossing number counts the steps along their common edge. -/
theorem W_jump (v : Z2) (q : Fin 4) : W L (Loop.face v q) - W L (Loop.face v (q - 1))
    = ∑ᶠ n : ℤ, ((if L.D n = q ∧ L.X n = v then (1 : ℤ) else 0)
      - (if L.D n = q + 2 ∧ L.X n = v + step q then (1 : ℤ) else 0)) := by
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases q
  · show W L (Loop.face v 0) - W L (Loop.face v 3) = ∑ᶠ n : ℤ, ((if L.D n = 0 ∧ L.X n = v then (1 : ℤ) else 0)
      - (if L.D n = 2 ∧ L.X n = v + step 0 then (1 : ℤ) else 0))
    rw [Loop.face_zero, Loop.face_three, W_vertical L hp]
  · show W L (Loop.face v 1) - W L (Loop.face v 0) = ∑ᶠ n : ℤ, ((if L.D n = 1 ∧ L.X n = v then (1 : ℤ) else 0)
      - (if L.D n = 3 ∧ L.X n = v + step 1 then (1 : ℤ) else 0))
    rw [Loop.face_zero, Loop.face_one]
    have h := W_horizontal L hp (v - step 0)
    rwa [sub_add_cancel] at h
  · show W L (Loop.face v 2) - W L (Loop.face v 1) = ∑ᶠ n : ℤ, ((if L.D n = 2 ∧ L.X n = v then (1 : ℤ) else 0)
      - (if L.D n = 0 ∧ L.X n = v + step 2 then (1 : ℤ) else 0))
    rw [Loop.face_two, Loop.face_one]
    have h := W_vertical L hp (v - step 0)
    rw [sub_add_cancel] at h
    rw [← neg_sub, h, ← finsum_neg_distrib, s2, ← sub_eq_add_neg]
    exact finsum_congr fun n => neg_sub _ _
  · show W L (Loop.face v 3) - W L (Loop.face v 2) = ∑ᶠ n : ℤ, ((if L.D n = 3 ∧ L.X n = v then (1 : ℤ) else 0)
      - (if L.D n = 1 ∧ L.X n = v + step 3 then (1 : ℤ) else 0))
    rw [Loop.face_three, Loop.face_two]
    have h := W_horizontal L hp (v - step 0 - step 1)
    rw [show v - step 0 - step 1 + step 0 = v - step 1 by abel, sub_add_cancel] at h
    rw [← neg_sub, h, ← finsum_neg_distrib, s3, ← sub_eq_add_neg]
    exact finsum_congr fun n => neg_sub _ _

/-- The crossing number changes by one, up to sign, across an edge of the path and not at all across
another edge. -/
theorem W_sides (x : Z2) (d : Fin 4) :
    ((W L (Loop.face x d) : ZMod 2) = (W L (Loop.face x (d - 1)) : ZMod 2)) ↔ ¬ L.OnEdge x d := by
  have back : ∀ q : Fin 4, step q + step (q + 2) = 0 := by decide
  have two : ∀ q : Fin 4, q + 2 + 2 = q := by decide
  have J := W_jump L hp x d
  -- a step against the direction `d` arrives at `x`
  have arrive : ∀ n, L.D n = d + 2 → L.X n = x + step d → x = L.X (n + 1) ∧ d = L.D n + 2 := by
    intro n hD hX
    refine ⟨?_, by rw [hD, two]⟩
    rw [L.next, hD, hX, add_assoc, back, add_zero]
  by_cases hon : L.OnEdge x d
  · have odd : W L (Loop.face x d) - W L (Loop.face x (d - 1)) = 1 ∨
        W L (Loop.face x d) - W L (Loop.face x (d - 1)) = -1 := by
      obtain ⟨m, ⟨hx, hd⟩ | ⟨hx, hd⟩⟩ := hon
      · left
        rw [J, finsum_eq_single _ m]
        · have h2 : ¬ (L.D m = d + 2 ∧ L.X m = x + step d) := by
            rintro ⟨h, -⟩
            rw [← hd] at h
            revert h
            have : ∀ q : Fin 4, q ≠ q + 2 := by decide
            exact this d
          rw [if_pos ⟨hd.symm, hx.symm⟩, if_neg h2, sub_zero]
        · intro n hn
          have h1 : ¬ (L.D n = d ∧ L.X n = x) := fun h => hn (L.inj (h.2.trans hx))
          have h2 : ¬ (L.D n = d + 2 ∧ L.X n = x + step d) := by
            rintro ⟨hD, hX⟩
            have h3 := L.inj (hx.symm.trans (arrive n hD hX).1)
            have h4 : L.X (m + 1) = L.X n := by
              rw [L.next, ← hx, ← hd, hX]
            have h5 := L.inj h4
            omega
          rw [if_neg h1, if_neg h2, sub_zero]
      · right
        have hDm : L.D m = d + 2 := by rw [hd, two]
        have hXm : L.X m = x + step d := by
          have := L.next m
          rw [← hx, hDm] at this
          rw [this, add_assoc, add_comm (step (d + 2)), back, add_zero]
        rw [J, finsum_eq_single _ m]
        · have h1 : ¬ (L.D m = d ∧ L.X m = x) := by
            rintro ⟨h, -⟩
            rw [hDm] at h
            have : ∀ q : Fin 4, q + 2 ≠ q := by decide
            exact this d h
          rw [if_neg h1, if_pos ⟨hDm, hXm⟩, zero_sub]
        · intro n hn
          have h2 : ¬ (L.D n = d + 2 ∧ L.X n = x + step d) := fun h => hn (L.inj (h.2.trans hXm.symm))
          have h1 : ¬ (L.D n = d ∧ L.X n = x) := by
            rintro ⟨hD, hX⟩
            have h3 := L.inj (hX.trans hx)
            have h4 : L.X (n + 1) = L.X m := by
              rw [L.next, hD, hX, hXm]
            have h5 := L.inj h4
            omega
          rw [if_neg h1, if_neg h2, sub_zero]
    refine iff_of_false (fun h => ?_) (not_not.2 hon)
    have h0 : ((W L (Loop.face x d) - W L (Loop.face x (d - 1)) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [h, sub_self]
    rcases odd with h1 | h1 <;> rw [h1] at h0 <;> revert h0 <;> decide
  · have zero : W L (Loop.face x d) - W L (Loop.face x (d - 1)) = 0 := by
      rw [J]
      refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
      have h1 : ¬ (L.D n = d ∧ L.X n = x) := fun h => hon ⟨n, Or.inl ⟨h.2.symm, h.1.symm⟩⟩
      have h2 : ¬ (L.D n = d + 2 ∧ L.X n = x + step d) := fun h => hon ⟨n, Or.inr (arrive n h.1 h.2)⟩
      rw [if_neg h1, if_neg h2, sub_zero]
    refine iff_of_true ?_ hon
    rw [sub_eq_zero.1 zero]

/-- West of the path at its height the crossing number is the sign of the vertical part of the period. -/
theorem W_west (f : Z2) (h : ∀ n, f 1 ≤ L.X n 1 → L.X n 1 ≤ f 1 + 1 → f 0 < L.X n 0) :
    W L f = if 0 < L.p 1 then 1 else -1 := by
  set g : ℤ → ℤ := fun n => if f 1 < L.X n 1 then 1 else 0 with hg
  have height : ∀ n, |L.X (n + 1) 1 - L.X n 1| ≤ 1 := by
    intro n
    have : ∀ d : Fin 4, |step d 1| ≤ 1 := by decide
    rw [L.next, Pi.add_apply, add_sub_cancel_left]
    exact this _
  have near : ∀ n, g (n + 1) - g n ≠ 0 → f 1 ≤ L.X n 1 ∧ L.X n 1 ≤ f 1 + 1 := by
    intro n hn
    have h1 := abs_le.1 (height n)
    simp only [hg] at hn
    split_ifs at hn with h2 h3 h3
    · simp at hn
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · simp at hn
  have key : ∀ n, Loop.wt f (L.X n) (L.D n) = g (n + 1) - g n := by
    intro n
    by_cases hn : f 1 ≤ L.X n 1 ∧ L.X n 1 ≤ f 1 + 1
    · rw [Loop.wt_height _ _ _ (h n hn.1 hn.2), ← L.next]
    · have h1 : Loop.wt f (L.X n) (L.D n) = 0 := by
        by_contra h1
        exact hn (wt_supp L f h1)
      have h2 : g (n + 1) - g n = 0 := by
        by_contra h2
        exact hn (near n h2)
      rw [h1, h2]
  obtain ⟨T, hT⟩ : ∃ T : ℤ, ∀ n, f 1 ≤ L.X n 1 → L.X n 1 ≤ f 1 + 1 → |n| ≤ T := by
    have hfin := finite_height L hp (f 1) (f 1 + 1)
    refine ⟨∑ n ∈ hfin.toFinset, |n|, fun n h1 h2 => ?_⟩
    exact Finset.single_le_sum (f := fun n : ℤ => |n|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 ⟨h1, h2⟩)
  set C : ℤ := |T| + |f 1 - L.X 0 1| + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hlen : (1 : ℤ) ≤ L.len := by exact_mod_cast L.pos
  have hCl : C ≤ C * L.len := le_mul_of_one_le_right hC0 hlen
  set M : ℕ := (2 * (C * L.len)).toNat with hM
  have hMc : (M : ℤ) = 2 * (C * L.len) := Int.toNat_of_nonneg (by positivity)
  set a : ℤ := -(C * L.len) with ha
  have hsupp : (Function.support fun n => g (n + 1) - g n)
      ⊆ ((Finset.range M).image fun i : ℕ => a + i : Finset ℤ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := near n hn
    have h3 := abs_le.1 ((hT n h1 h2).trans (le_abs_self T))
    have h4 : |T| + 2 ≤ C := by
      rw [hC]; have := abs_nonneg (f 1 - L.X 0 1); omega
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨(n - a).toNat, ?_, ?_⟩
    · rw [Finset.coe_range, Set.mem_Iio]
      omega
    · omega
  rw [W, finsum_congr key, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (by intro i _ j _ hij; simp only at hij; omega)]
  have tel := Finset.sum_range_sub (fun i : ℕ => g (a + i)) M
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at tel
  rw [tel]
  have e1 : L.X (a + (M : ℤ)) 1 = L.X 0 1 + C * L.p 1 := by
    rw [show a + (M : ℤ) = 0 + C * L.len by rw [ha, hMc]; ring, per_int]
    simp
  have e2 : L.X a 1 = L.X 0 1 - C * L.p 1 := by
    rw [show a = 0 + (-C) * L.len by rw [ha]; ring, per_int]
    simp [sub_eq_add_neg]
  have h5 : |f 1 - L.X 0 1| + 2 ≤ C := by rw [hC]; have := abs_nonneg T; omega
  have h6 := abs_le.1 (le_refl |f 1 - L.X 0 1|)
  simp only [hg, e1, e2]
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have h7 : C ≤ C * (-L.p 1) := le_mul_of_one_le_right hC0 (by omega)
    rw [mul_neg] at h7
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    rfl
  · have h7 : C ≤ C * L.p 1 := le_mul_of_one_le_right hC0 (by omega)
    rw [if_pos (by omega), if_neg (by omega), if_pos hpos]
    rfl

omit hp in
/-- East of the path at its height the crossing number vanishes. -/
theorem W_east (f : Z2) (h : ∀ n, f 1 ≤ L.X n 1 → L.X n 1 ≤ f 1 + 1 → L.X n 0 ≤ f 0) : W L f = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  by_contra hn
  obtain ⟨h1, h2⟩ := wt_supp L f hn
  have h3 := h n h1 h2
  unfold Loop.wt at hn
  rw [if_neg (by omega), if_neg (by omega), sub_zero] at hn
  exact hn rfl

end

/-! ### Distance from the straight line -/

theorem norm_p_pos : 0 < ‖toC L.p‖ := by
  rw [norm_pos_iff]
  intro h
  apply L.p_ne
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [toC, Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem off_eq (f : Z2) : L.off f = ((f 1 - L.X 0 1 : ℝ) * L.p 0 - (f 0 - L.X 0 0 : ℝ) * L.p 1) / ‖toC L.p‖ := by
  unfold LatticeLine.off
  congr 1
  simp only [toC, Complex.mul_im, Complex.conj_re, Complex.conj_im, Pi.sub_apply]
  push_cast
  ring

theorem abs_off_le {M : ℝ} (hM : L.Near M) (n : ℤ) : |L.off (L.X n)| ≤ M := by
  have hpos := norm_p_pos L
  have h := hM n
  set t : ℝ := (n : ℝ) / L.len
  set e : ℂ := toC (L.X n - L.X 0) - (t : ℂ) * toC L.p with he
  have h1 : L.off (L.X n) = (e * (starRingEnd ℂ) (toC L.p)).im / ‖toC L.p‖ := by
    unfold LatticeLine.off
    congr 1
    rw [he, sub_mul, Complex.sub_im, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im,
      sub_zero]
  rw [h1, abs_div, abs_norm, div_le_iff₀ hpos]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right h hpos.le

/-! ### The two sides, when the period has a vertical part -/

theorem sides_of (hp : L.p 1 ≠ 0) : ∃ s : Z2 → ZMod 2,
    (∀ x d, s (Loop.face x d) = s (Loop.face x (d - 1)) ↔ ¬ L.OnEdge x d) ∧
    ∀ M : ℝ, L.Near M → ∀ f g : Z2, M + 1 < L.off f → L.off g < -(M + 1) → s f ≠ s g := by
  refine ⟨fun f => (W L f : ZMod 2), W_sides L hp, fun M hM f g hf hg => ?_⟩
  have hpos := norm_p_pos L
  have hp0 : |(L.p 0 : ℝ)| ≤ ‖toC L.p‖ := by
    have := Complex.abs_re_le_norm (toC L.p)
    simpa [toC] using this
  -- at the height of a face far from the path, the path is wholly on one side of the face
  have diff : ∀ (f : Z2) n, f 1 ≤ L.X n 1 → L.X n 1 ≤ f 1 + 1 →
      |L.off (L.X n) - L.off f + ((L.X n 0 - f 0 : ℤ) : ℝ) * L.p 1 / ‖toC L.p‖| ≤ 1 := by
    intro f n h1 h2
    have e : L.off (L.X n) - L.off f + ((L.X n 0 - f 0 : ℤ) : ℝ) * L.p 1 / ‖toC L.p‖
        = ((L.X n 1 - f 1 : ℤ) : ℝ) * L.p 0 / ‖toC L.p‖ := by
      rw [off_eq, off_eq]
      push_cast
      ring
    rw [e, abs_div, abs_norm, div_le_one hpos, abs_mul]
    have h3 : |((L.X n 1 - f 1 : ℤ) : ℝ)| ≤ 1 := by
      have : |L.X n 1 - f 1| ≤ 1 := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    calc _ ≤ 1 * ‖toC L.p‖ := mul_le_mul h3 hp0 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have signf : ∀ n, f 1 ≤ L.X n 1 → L.X n 1 ≤ f 1 + 1 → 0 < (L.X n 0 - f 0) * L.p 1 := by
    intro n h1 h2
    have h3 := abs_le.1 (diff f n h1 h2)
    have h4 := abs_le.1 (abs_off_le L hM n)
    have h5 : 0 < ((L.X n 0 - f 0 : ℤ) : ℝ) * L.p 1 / ‖toC L.p‖ := by linarith [h3.1, h4.2]
    rw [div_pos_iff_of_pos_right hpos] at h5
    exact_mod_cast h5
  have signg : ∀ n, g 1 ≤ L.X n 1 → L.X n 1 ≤ g 1 + 1 → (L.X n 0 - g 0) * L.p 1 < 0 := by
    intro n h1 h2
    have h3 := abs_le.1 (diff g n h1 h2)
    have h4 := abs_le.1 (abs_off_le L hM n)
    have h5 : ((L.X n 0 - g 0 : ℤ) : ℝ) * L.p 1 / ‖toC L.p‖ < 0 := by linarith [h3.2, h4.1]
    rw [div_lt_iff₀ hpos, zero_mul] at h5
    exact_mod_cast h5
  rcases lt_or_gt_of_ne hp with hneg | hpos'
  · have h1 : W L f = 0 := W_east L f fun n h1 h2 => by
      have := neg_of_mul_pos_left (signf n h1 h2) hneg.le
      omega
    have h2 : W L g = -1 := by
      rw [W_west L hp g, if_neg (by omega)]
      intro n h1 h2
      have := pos_of_mul_neg_left (signg n h1 h2) hneg.le
      omega
    show (W L f : ZMod 2) ≠ (W L g : ZMod 2)
    rw [h1, h2]
    decide
  · have h1 : W L f = 1 := by
      rw [W_west L hp f, if_pos hpos']
      intro n h1 h2
      have := pos_of_mul_pos_left (signf n h1 h2) hpos'.le
      omega
    have h2 : W L g = 0 := W_east L g fun n h1 h2 => by
      have := neg_of_mul_neg_left (signg n h1 h2) hpos'.le
      omega
    show (W L f : ZMod 2) ≠ (W L g : ZMod 2)
    rw [h1, h2]
    decide

/-! ### The quarter turn -/

/-- A quarter turn of a site. -/
def rot (x : Z2) : Z2 := ![-x 1, x 0]

theorem rot_injective : Function.Injective rot := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, neg_inj] at h0 h1
  funext i
  fin_cases i
  · exact h1
  · exact h0

theorem rot_add (x y : Z2) : rot (x + y) = rot x + rot y := by
  funext i
  fin_cases i
  · simp [rot, add_comm]
  · simp [rot]

theorem rot_sub (x y : Z2) : rot (x - y) = rot x - rot y := by
  have h := rot_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem rot_step (d : Fin 4) : rot (step d) = step (d + 1) := by
  revert d; decide

theorem toC_rot (x : Z2) : toC (rot x) = I * toC x := by
  apply Complex.ext <;> simp [toC, rot]

/-- The path turned by a quarter turn. -/
def turned : LatticeLine where
  X n := rot (L.X n)
  D n := L.D n + 1
  len := L.len
  p := rot L.p
  pos := L.pos
  p_ne h := L.p_ne (rot_injective (h.trans (by decide : (0 : Z2) = rot 0)))
  next n := by rw [L.next, rot_add, rot_step]
  per n := by rw [L.per, rot_add]
  inj := rot_injective.comp L.inj

/-- The face that a face goes to under the quarter turn. -/
def rotFace (f : Z2) : Z2 := rot f - step 0

theorem rotFace_face (x : Z2) (d : Fin 4) : rotFace (Loop.face x d) = Loop.face (rot x) (d + 1) := by
  have h : ∀ d : Fin 4, rot ((![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) d) + step 0
      = (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d + 1) := by decide
  unfold rotFace Loop.face
  rw [rot_sub, sub_sub, h]

theorem turned_onEdge (x : Z2) (d : Fin 4) : (turned L).OnEdge (rot x) (d + 1) ↔ L.OnEdge x d := by
  have h : ∀ d e : Fin 4, d + 1 = e + 1 + 2 ↔ d = e + 2 := by decide
  unfold LatticeLine.OnEdge turned
  simp only [rot_injective.eq_iff, add_left_inj, h]

theorem turned_near {M : ℝ} (hM : L.Near M) : (turned L).Near M := by
  intro n
  show ‖toC (rot (L.X n) - rot (L.X 0)) - (((n : ℝ) / L.len : ℝ) : ℂ) * toC (rot L.p)‖ ≤ M
  rw [← rot_sub, toC_rot, toC_rot, mul_left_comm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  exact hM n

theorem abs_off_turned (f : Z2) : |(turned L).off (rotFace f) - L.off f| ≤ 1 := by
  have hpos := norm_p_pos L
  have hn : ‖toC (turned L).p‖ = ‖toC L.p‖ := by
    show ‖toC (rot L.p)‖ = ‖toC L.p‖
    rw [toC_rot, norm_mul, Complex.norm_I, one_mul]
  have e : (turned L).off (rotFace f) - L.off f = (L.p 0 : ℝ) / ‖toC L.p‖ := by
    rw [off_eq, off_eq, hn]
    have h0 : (turned L).X 0 = rot (L.X 0) := rfl
    have h1 : (turned L).p = rot L.p := rfl
    rw [h0, h1]
    have a : rotFace f 0 = -f 1 - 1 := by simp [rotFace, rot, step]
    have b : rotFace f 1 = f 0 := by simp [rotFace, rot, step]
    rw [a, b]
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [e, abs_div, abs_norm, div_le_one hpos]
  have := Complex.abs_re_le_norm (toC L.p)
  simpa [toC] using this

end X24b

open AlignedRotor AlignedRotor.Circuit in
theorem lineSides_holds : lineSides := by
  intro L
  by_cases hp : L.p 1 ≠ 0
  · obtain ⟨s, h1, h2⟩ := X24b.sides_of L hp
    exact ⟨s, h1, fun M hM f g hf hg => h2 M hM f g (by linarith) (by linarith)⟩
  · have hp0 : L.p 0 ≠ 0 := by
      intro h
      apply L.p_ne
      funext i
      fin_cases i
      · exact h
      · exact not_not.1 hp
    obtain ⟨s, h1, h2⟩ := X24b.sides_of (X24b.turned L) (show X24b.rot L.p 1 ≠ 0 from hp0)
    refine ⟨fun f => s (X24b.rotFace f), fun x d => ?_, fun M hM f g hf hg => ?_⟩
    · have e : ∀ d : Fin 4, d - 1 + 1 = d + 1 - 1 := by decide
      simp only [X24b.rotFace_face, e]
      rw [h1, X24b.turned_onEdge]
    · have hf' := abs_le.1 (X24b.abs_off_turned L f)
      have hg' := abs_le.1 (X24b.abs_off_turned L g)
      exact h2 M (X24b.turned_near L hM) _ _ (by linarith [hf'.1]) (by linarith [hg'.2])

end FinalRotors

#print axioms FinalRotors.lineSides_holds
