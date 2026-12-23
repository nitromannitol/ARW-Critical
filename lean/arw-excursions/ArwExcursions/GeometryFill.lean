/-
Point (i) of the geometry of the visited set (l.208-221): from a site of the filled set, the coordinate ray in
the outward sign of a largest coordinate meets the visited set. This gives the radius bound, and the count of the
filled sites of the shell by the visited ones. "l." is the line of excursions.tex.
-/
import ArwExcursions.GeometryPoints

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint Filter
open scoped Topology NNReal

namespace ArwExcursions

namespace Fill

variable {d : ℕ}

/-- The sign of a direction. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- The `j`-th site of the coordinate ray from `x`. -/
def ray (x : Site d) (i : Fin d) (b : Bool) (j : ℕ) : Site d := x + Pi.single i (sg b * j)

lemma ray_zero (x : Site d) (i : Fin d) (b : Bool) : ray x i b 0 = x := by simp [ray]

lemma ray_apply_same (x : Site d) (i : Fin d) (b : Bool) (j : ℕ) : ray x i b j i = x i + sg b * j := by
  simp [ray]

lemma ray_apply_ne (x : Site d) {i k : Fin d} (b : Bool) (j : ℕ) (h : k ≠ i) : ray x i b j k = x k := by
  simp [ray, h]

lemma adj_ray (x : Site d) (i : Fin d) (b : Bool) (j : ℕ) : Adj (ray x i b j) (ray x i b (j + 1)) := by
  unfold Adj
  rw [Finset.sum_eq_single i]
  · have : ray x i b j i - ray x i b (j + 1) i = -sg b := by
      rw [ray_apply_same, ray_apply_same]; push_cast; ring
    rw [this]; cases b <;> rfl
  · intro k _ hk
    rw [ray_apply_ne _ _ _ hk, ray_apply_ne _ _ _ hk, sub_self]; rfl
  · simp

lemma ray_injective (x : Site d) (i : Fin d) (b : Bool) : Function.Injective (ray x i b) := by
  intro j j' h
  have h' := congrFun h i
  rw [ray_apply_same, ray_apply_same] at h'
  cases b <;> simp [sg] at h' <;> omega

lemma norm_sq_toE (x : Site d) : ‖toE d x‖ ^ 2 = ∑ k, (x k : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

lemma abs_coord_le_norm (x : Site d) (k : Fin d) : |(x k : ℝ)| ≤ ‖toE d x‖ := by
  have h : ‖(toE d x) k‖ ≤ ‖toE d x‖ := PiLp.norm_apply_le (toE d x) k
  rwa [Real.norm_eq_abs] at h

lemma finite_ball (m : ℕ) : {x : Site d | ‖toE d x‖ ≤ m}.Finite := by
  refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-(m : ℤ)) m).subset fun x hx k _ => ?_
  have h := (abs_coord_le_norm x k).trans hx
  rw [abs_le] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

lemma norm_toE_ray_sub (x : Site d) (i : Fin d) (b : Bool) (j : ℕ) :
    ‖toE d (ray x i b j) - toE d x‖ = j := by
  have h : toE d (ray x i b j) - toE d x = EuclideanSpace.single i ((sg b : ℝ) * j) := by
    ext k
    rw [PiLp.sub_apply, PiLp.single_apply]
    show (ray x i b j k : ℝ) - (x k : ℝ) = _
    split_ifs with hk
    · subst hk; rw [ray_apply_same]; push_cast; ring
    · rw [ray_apply_ne _ _ _ hk, sub_self]
  rw [h, PiLp.norm_single, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  cases b <;> simp [sg]

/-- Along the outward ray of a largest coordinate the radius grows by at least `1 / √d` per step. -/
lemma grow (hd : 1 ≤ d) (x : Site d) (i : Fin d) (b : Bool) (hmax : ∀ k, |(x k : ℝ)| ≤ |(x i : ℝ)|)
    (hb : (sg b : ℝ) * (x i : ℝ) = |(x i : ℝ)|) (j : ℕ) :
    ‖toE d x‖ + j / Real.sqrt d ≤ ‖toE d (ray x i b j)‖ := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hsg : (sg b : ℝ) ^ 2 = 1 := by cases b <;> simp [sg]
  have hsum : ‖toE d (ray x i b j)‖ ^ 2 = ‖toE d x‖ ^ 2 + (2 * j * |(x i : ℝ)| + (j : ℝ) ^ 2) := by
    have h : ∀ k, (ray x i b j k : ℝ) ^ 2
        = (x k : ℝ) ^ 2 + if k = i then 2 * j * |(x i : ℝ)| + (j : ℝ) ^ 2 else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        rw [ray_apply_same, ← hb]; push_cast
        linear_combination (j : ℝ) ^ 2 * hsg
      · rw [ray_apply_ne _ _ _ hk, add_zero]
    rw [norm_sq_toE, norm_sq_toE, Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  have hx : ‖toE d x‖ ≤ Real.sqrt d * |(x i : ℝ)| := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hd0.le, norm_sq_toE]
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      pow_le_pow_left₀ (abs_nonneg _) (hmax k) 2
    simpa only [sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  have h1 : ‖toE d x‖ / Real.sqrt d ≤ |(x i : ℝ)| := by
    rw [div_le_iff₀ hs, mul_comm]; exact hx
  have h2 : ((j : ℝ) / Real.sqrt d) ^ 2 ≤ (j : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd0.le]
    exact div_le_self (sq_nonneg _) hd1
  have h3 : 2 * ‖toE d x‖ * ((j : ℝ) / Real.sqrt d) ≤ 2 * j * |(x i : ℝ)| := by
    have e : 2 * ‖toE d x‖ * ((j : ℝ) / Real.sqrt d) = 2 * j * (‖toE d x‖ / Real.sqrt d) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [hsum, add_sq]
  linarith

/-- A site of the filled set sees `A` along an outward coordinate ray. -/
lemma exists_ray (hd : 1 ≤ d) (A : Set (Site d)) (x : Site d) (hx : x ∈ filled d A) :
    ∃ (i : Fin d) (b : Bool) (j : ℕ), ray x i b j ∈ A ∧
      ‖toE d x‖ + j / Real.sqrt d ≤ ‖toE d (ray x i b j)‖ := by
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => |(x k : ℝ)|)
    ⟨(⟨0, hd⟩ : Fin d), Finset.mem_univ _⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, (sg b : ℝ) * (x i : ℝ) = |(x i : ℝ)| := by
    rcases le_total 0 (x i : ℝ) with h | h
    · exact ⟨true, by simp [sg, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [sg, abs_of_nonpos h]⟩
  have hg := grow hd x i b (fun k => hmax k (Finset.mem_univ k)) hb
  suffices h : ∃ j, ray x i b j ∈ A by
    obtain ⟨j, hj⟩ := h
    exact ⟨i, b, j, hj, hg j⟩
  rcases hx with hx | hfin
  · exact ⟨0, by rwa [ray_zero]⟩
  by_contra h
  rw [not_exists] at h
  have reach : ∀ j, Relation.ReflTransGen (fun a c => Adj a c ∧ c ∉ A) x (ray x i b j) := by
    intro j
    induction j with
    | zero => rw [ray_zero]
    | succ j ih => exact ih.tail ⟨adj_ray x i b j, h (j + 1)⟩
  exact (Set.infinite_of_injective_forall_mem (ray_injective x i b) reach) hfin

/-- The directions of two points differ by at most twice their distance over one of the norms. -/
lemma dir_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = (‖v‖⁻¹ - ‖u‖⁻¹) • v + ‖u‖⁻¹ • (v - u) := by
    rw [sub_smul, smul_sub]; abel
  have h1 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ ‖v - u‖ / ‖u‖ := by
    have e1 : (‖v‖⁻¹ - ‖u‖⁻¹) * ‖v‖ = (‖u‖ - ‖v‖) / ‖u‖ := by
      field_simp
    have e2 : |‖v‖⁻¹ - ‖u‖⁻¹| * ‖v‖ = |‖u‖ - ‖v‖| / ‖u‖ := by
      rw [← abs_of_pos hv0, ← abs_mul, abs_of_pos hv0, e1, abs_div, abs_of_pos hu0]
    rw [norm_smul, Real.norm_eq_abs, e2, norm_sub_rev]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) hu0.le
  have h2 : ‖‖u‖⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h2, two_mul, add_div]
  linarith

/-- The size conditions on `m`. -/
lemma large (hd : 2 ≤ d) (M : ℝ) (hM : 0 ≤ M) : ∀ᶠ m : ℕ in atTop,
    1 ≤ Real.log m ∧ 0 ≤ tOf d m ∧ tOf d m ≤ ((d : ℝ) - 1) * Real.log m ∧
      ((d : ℝ) - 1) * Real.log m * M ≤ m := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd4 : (0 : ℝ) < (d : ℝ) + 4 := by linarith
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : (0 : ℝ) < ((d : ℝ) - 1) / ((d : ℝ) + 4) := div_pos hd1 hd4
  have hM1 : (0 : ℝ) < ((d : ℝ) - 1) * M + 1 := by
    have := mul_nonneg hd1.le hM
    linarith
  have e1 := hlog.eventually_ge_atTop 1
  have e2 := hlog.eventually (Real.isLittleO_log_id_atTop.def hc)
  have e3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def (inv_pos.2 hM1))
  filter_upwards [e1, e2, e3] with m h1 h2 h3
  have hL0 : (0 : ℝ) ≤ Real.log m := zero_le_one.trans h1
  have hLL : 0 ≤ Real.log (Real.log m) := Real.log_nonneg h1
  simp only [id_eq, Real.norm_eq_abs] at h2 h3
  rw [abs_of_nonneg hLL, abs_of_nonneg hL0] at h2
  rw [abs_of_nonneg hL0, abs_of_nonneg (Nat.cast_nonneg m)] at h3
  have h4 : ((d : ℝ) + 4) * Real.log (Real.log m) ≤ ((d : ℝ) - 1) * Real.log m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd4] at h2
    linarith
  have h5 : (((d : ℝ) - 1) * M + 1) * Real.log m ≤ m := by
    rw [inv_mul_eq_div, le_div_iff₀ hM1] at h3
    linarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · unfold tOf
    linarith
  · unfold tOf
    have := mul_nonneg hd4.le hLL
    linarith
  · have e : (((d : ℝ) - 1) * M + 1) * Real.log m = ((d : ℝ) - 1) * Real.log m * M + Real.log m := by ring
    linarith

end Fill

open Fill in
theorem fill_holds : FillPiece := by
  intro _ lip d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  obtain ⟨⟨K0, hK0⟩, hax⟩ := lip d lam hd1 hlam
  set K : ℝ := max K0 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hKlip : ∀ u v : E d, ‖u‖ = 1 → ‖v‖ = 1 → |bRate d lam u - bRate d lam v| ≤ K * ‖u - v‖ :=
    fun u v hu hv => (hK0 u v hu hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set B : ℝ := |bStar d lam| + 2 * K with hBdef
  have hB : 0 ≤ B := by positivity
  have hbB : ∀ u : E d, ‖u‖ = 1 → bRate d lam u ≤ B := by
    intro u hu
    set e : E d := EuclideanSpace.single (⟨0, hd1⟩ : Fin d) (1 : ℝ) with he
    have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
    have h1 := hKlip u e hu hen
    have h2 : ‖u - e‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hu, hen]; norm_num)
    have h3 : bRate d lam e = bStar d lam := hax _
    have h4 := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hK))
    have h5 := le_abs_self (bStar d lam)
    rw [hBdef]
    linarith
  set M : ℝ := max (2 * B) (4 * K * Real.sqrt d) with hMdef
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (large hd M hM)
  refine ⟨2 * d * (Real.sqrt d * ((d : ℝ) - 1) * B + 1), max m0 1, fun m hm A hAfin hR => ?_⟩
  obtain ⟨hL, ht0, htL, hLM⟩ := hm0 m (le_trans (le_max_left _ _) hm)
  have hm1 : (0 : ℝ) < m := Nat.cast_pos.2 (le_trans (le_max_right _ _) hm)
  have hA : ∀ y ∈ A, ‖toE d y‖ ≤ m := fun y hy =>
    (le_csSup (hAfin.image _).bddAbove ⟨y, hy, rfl⟩).trans hR
  have hF : ∀ x ∈ filled d A, ‖toE d x‖ ≤ m := by
    intro x hx
    obtain ⟨i, b, j, hy, hg⟩ := exists_ray hd1 A x hx
    have : (0 : ℝ) ≤ j / Real.sqrt d := by positivity
    exact le_trans (by linarith) (hA _ hy)
  refine ⟨(finite_ball m).subset hF, hF, ?_⟩
  set t : ℝ := tOf d m with htdef
  set S : Set (Site d) := shell d lam m t with hSdef
  set J : ℕ := ⌊Real.sqrt d * (t * B)⌋₊ with hJ
  have htM : t * M ≤ m := (mul_le_mul_of_nonneg_right htL hM).trans hLM
  have htB : t * B ≤ m / 2 := by
    have := mul_le_mul_of_nonneg_left (le_max_left (2 * B) (4 * K * Real.sqrt d)) ht0
    rw [← hMdef] at this
    linarith
  have htK : t * (4 * K * Real.sqrt d) ≤ m :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0).trans htM
  have hfin : (A ∩ S).Finite := hAfin.inter_of_left S
  have key : filled d A ∩ S ⊆
      ↑((hfin.toFinset ×ˢ ((Finset.univ : Finset (Fin d × Bool)) ×ˢ Finset.range (J + 1))).image
        fun p => p.1 - Pi.single p.2.1.1 (sg p.2.1.2 * (p.2.2 : ℤ))) := by
    rintro x ⟨hxF, hxS⟩
    obtain ⟨hx0, hxl, hxm⟩ := hxS
    obtain ⟨i, b, j, hy, hg⟩ := exists_ray hd1 A x hxF
    set y := ray x i b j with hydef
    have htoE : toE d x ≠ 0 := by
      intro h
      apply hx0
      funext k
      have := abs_coord_le_norm x k
      rw [h, norm_zero] at this
      exact_mod_cast abs_nonpos_iff.1 this
    have hux : ‖‖toE d x‖⁻¹ • toE d x‖ = 1 := by
      exact_mod_cast norm_smul_inv_norm (𝕜 := ℝ) htoE
    have hbx := hbB _ hux
    have hxlow : (m : ℝ) / 2 ≤ ‖toE d x‖ := by
      have := mul_le_mul_of_nonneg_left hbx ht0
      linarith
    have hxpos : 0 < ‖toE d x‖ := norm_pos_iff.2 htoE
    have hjs : (0 : ℝ) ≤ j / Real.sqrt d := by positivity
    have hym : ‖toE d y‖ ≤ m := hA y hy
    have hyx : ‖toE d x‖ ≤ ‖toE d y‖ := by linarith
    have hypos : 0 < ‖toE d y‖ := hxpos.trans_le hyx
    have hyE : toE d y ≠ 0 := norm_pos_iff.1 hypos
    have huy : ‖‖toE d y‖⁻¹ • toE d y‖ = 1 := by
      exact_mod_cast norm_smul_inv_norm (𝕜 := ℝ) hyE
    have hjJ : j ≤ J := by
      apply Nat.le_floor
      have h1 : (j : ℝ) / Real.sqrt d ≤ t * B := by
        have := mul_le_mul_of_nonneg_left hbx ht0
        linarith
      rw [div_le_iff₀ hs] at h1
      linarith
    have hyS : y ∈ S := by
      refine ⟨fun h => ?_, ?_, hym⟩
      · apply hyE
        rw [h]
        ext k
        show (((0 : Site d) k : ℤ) : ℝ) = 0
        simp
      have hdir := dir_sub_le htoE hyE
      rw [hydef, norm_toE_ray_sub, ← hydef] at hdir
      have hb1 := (le_abs_self _).trans ((hKlip _ _ hux huy).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hdir) hK))
      have hb2 := mul_le_mul_of_nonneg_left hb1 ht0
      have hb3 : t * (K * (2 * j / ‖toE d x‖)) ≤ j / Real.sqrt d := by
        have h1 : t * (2 * K) * Real.sqrt d ≤ ‖toE d x‖ := by
          have e : t * (2 * K) * Real.sqrt d = t * (4 * K * Real.sqrt d) / 2 := by ring
          linarith
        have e : t * (K * (2 * j / ‖toE d x‖)) = j * (t * (2 * K)) / ‖toE d x‖ := by ring
        rw [e, div_le_div_iff₀ hxpos hs, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      rw [mul_sub] at hb2
      linarith
    rw [Finset.coe_image]
    refine ⟨(y, (i, b), j), ?_, ?_⟩
    · simp only [Finset.coe_product, Set.mem_prod, Set.Finite.coe_toFinset, Finset.coe_univ,
        Set.mem_univ, true_and, Finset.coe_range, Set.mem_Iio]
      exact ⟨⟨hy, hyS⟩, by omega⟩
    · show y - Pi.single i (sg b * (j : ℤ)) = x
      rw [hydef, ray, add_sub_cancel_right]
  have hcard := Set.ncard_le_ncard key (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  have hcard' := hcard.trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Finset.card_range, ← Set.ncard_eq_toFinset_card _ hfin] at hcard'
  have hJ1 : ((J : ℝ) + 1) ≤ (Real.sqrt d * ((d : ℝ) - 1) * B + 1) * Real.log m := by
    have h1 : (J : ℝ) ≤ Real.sqrt d * (t * B) := Nat.floor_le (by positivity)
    have h2 : Real.sqrt d * (t * B) ≤ Real.sqrt d * (((d : ℝ) - 1) * Real.log m * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htL hB) hs.le
    have e : (Real.sqrt d * ((d : ℝ) - 1) * B + 1) * Real.log m
        = Real.sqrt d * (((d : ℝ) - 1) * Real.log m * B) + Real.log m := by ring
    linarith
  calc ((filled d A ∩ S).ncard : ℝ)
      ≤ ((A ∩ S).ncard : ℝ) * ((d : ℝ) * 2 * ((J : ℝ) + 1)) := by exact_mod_cast hcard'
    _ ≤ ((A ∩ S).ncard : ℝ) * ((d : ℝ) * 2 * ((Real.sqrt d * ((d : ℝ) - 1) * B + 1) * Real.log m)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ1 (by positivity)) (Nat.cast_nonneg _)
    _ = 2 * d * (Real.sqrt d * ((d : ℝ) - 1) * B + 1) * Real.log m * ((A ∩ S).ncard : ℝ) := by ring

end ArwExcursions

#print axioms ArwExcursions.fill_holds
