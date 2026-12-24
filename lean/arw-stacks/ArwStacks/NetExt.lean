/-
The odd periodic extension of a potential. The potential of a function bounded by one on a cube
of side `R` extends to the whole lattice, oddly across the hyperplanes just outside the faces of the
cube and periodically with period `2 (R + 1)` in every coordinate. The extension is bounded by a
constant times `R ^ 2` and its discrete Laplacian is at most one everywhere.
-/
import ArwStacks.PotentialNetCut
import ArwStacks.GreenBasic
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity
open scoped Matrix

namespace ArwStacks

open PotentialNetCut

namespace NetExt

variable {d : ℕ}

/-! ## One coordinate -/

/-- The period `2 (R + 1)`. -/
def per (R : ℕ) : ℤ := 2 * (R : ℤ) + 2

/-- The coordinate folded into `0, ..., R + 1`; the values `0` and `R + 1` are the planes. -/
def fld (R : ℕ) (a : ℤ) : ℤ := if a % per R ≤ R + 1 then a % per R else per R - a % per R

/-- The sign: `1` on the direct half of a period and `-1` on the reflected half. -/
def sgnR (R : ℕ) (a : ℤ) : ℤ := if a % per R ≤ R + 1 then 1 else -1

/-- One step up or down. -/
def stp (a : ℤ) (s : Bool) : ℤ := a + if s then 1 else -1

/-- The direction of a step after folding. -/
def flp (R : ℕ) (a : ℤ) (s : Bool) : Bool := if sgnR R a = 1 then s else !s

lemma stp_true (a : ℤ) : stp a true = a + 1 := by rw [stp, ite_eq_left rfl]

lemma stp_false (a : ℤ) : stp a false = a - 1 := by
  rw [stp, ite_eq_right (by decide)]
  ring

lemma stp_sub (a b : ℤ) (s : Bool) : stp a s - b + 1 = stp (a - b + 1) s := by
  unfold stp
  ring

lemma emod_succ (R : ℕ) (a : ℤ) :
    (a + 1) % per R = if a % per R + 1 = per R then 0 else a % per R + 1 := by
  have hP : 0 < per R := by unfold per; omega
  have e := Int.emod_add_mul_ediv a (per R)
  have h0 := Int.emod_nonneg a hP.ne'
  have h1 := Int.emod_lt_of_pos a hP
  split_ifs with h
  · rw [show a + 1 = 0 + per R * (a / per R + 1) by linear_combination h - e,
      Int.add_mul_emod_self_left, Int.zero_emod]
  · rw [show a + 1 = (a % per R + 1) + per R * (a / per R) by linear_combination -e,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

lemma emod_pred (R : ℕ) (a : ℤ) :
    (a - 1) % per R = if a % per R = 0 then per R - 1 else a % per R - 1 := by
  have hP : 0 < per R := by unfold per; omega
  have e := Int.emod_add_mul_ediv a (per R)
  have h0 := Int.emod_nonneg a hP.ne'
  have h1 := Int.emod_lt_of_pos a hP
  split_ifs with h
  · rw [show a - 1 = (per R - 1) + per R * (a / per R - 1) by linear_combination h - e,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [show a - 1 = (a % per R - 1) + per R * (a / per R) by linear_combination -e,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Inside the cube nothing is folded. -/
lemma fld_in (R : ℕ) (a : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ R) : fld R a = a ∧ sgnR R a = 1 := by
  have ht : a % per R = a := Int.emod_eq_of_lt (by omega) (by unfold per; omega)
  simp only [fld, sgnR, ht]
  exact ⟨ite_eq_left (by omega), ite_eq_left (by omega)⟩

/-- A step from a point off the planes is a step of the folded coordinate, in the same direction on
the direct half and in the opposite direction on the reflected half. The sign does not change unless
the step reaches a plane. -/
lemma add_inner (R : ℕ) (a e : ℤ) (he : e = 1 ∨ e = -1) (h1 : 1 ≤ fld R a)
    (h2 : fld R a ≤ R) :
    fld R (a + e) = fld R a + sgnR R a * e ∧
      (sgnR R (a + e) = sgnR R a ∨ ¬ (1 ≤ fld R (a + e) ∧ fld R (a + e) ≤ R)) := by
  have hP : per R = 2 * R + 2 := rfl
  have h0 := Int.emod_nonneg a (show per R ≠ 0 by omega)
  have h1' := Int.emod_lt_of_pos a (show 0 < per R by omega)
  unfold fld at h1 h2
  unfold fld sgnR
  rcases he with rfl | rfl
  · rw [emod_succ]
    generalize a % per R = t at h0 h1' h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  · rw [show a + -1 = a - 1 by ring, emod_pred]
    generalize a % per R = t at h0 h1' h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega

lemma stp_flp (R : ℕ) (a x : ℤ) (s : Bool) :
    stp x (flp R a s) = x + sgnR R a * (if s then 1 else -1) := by
  cases s <;> by_cases h : a % per R ≤ R + 1 <;> simp [stp, flp, sgnR, h]

lemma stp_inner (R : ℕ) (a : ℤ) (s : Bool) (h1 : 1 ≤ fld R a) (h2 : fld R a ≤ R) :
    fld R (stp a s) = stp (fld R a) (flp R a s) ∧
      (sgnR R (stp a s) = sgnR R a ∨ ¬ (1 ≤ fld R (stp a s) ∧ fld R (stp a s) ≤ R)) := by
  rw [stp_flp]
  exact add_inner R a _ (by cases s <;> simp) h1 h2

/-- At a plane the two neighbours fold to the same point with opposite signs. -/
lemma stp_plane (R : ℕ) (hR : 1 ≤ R) (a : ℤ) (h : ¬ (1 ≤ fld R a ∧ fld R a ≤ R)) :
    fld R (stp a true) = fld R (stp a false) ∧ sgnR R (stp a true) = - sgnR R (stp a false) := by
  have hP : per R = 2 * R + 2 := rfl
  have h0 := Int.emod_nonneg a (show per R ≠ 0 by omega)
  have h1' := Int.emod_lt_of_pos a (show 0 < per R by omega)
  unfold fld at h
  unfold fld sgnR
  rw [stp_true, stp_false, emod_succ, emod_pred]
  generalize a % per R = t at h0 h1' h ⊢
  split_ifs at h ⊢ <;> omega

/-! ## The extension -/

/-- The folded point. -/
def phiR (R : ℕ) (z x : Site d) : Site d := fun k => z k - 1 + fld R (x k - z k + 1)

/-- The product of the signs of the coordinates. -/
noncomputable def sigR (R : ℕ) (z x : Site d) : ℝ := ∏ k, ((sgnR R (x k - z k + 1) : ℤ) : ℝ)

/-- The odd periodic extension of a function `g`. -/
noncomputable def oddExt (R : ℕ) (z : Site d) (g : Site d → ℝ) (x : Site d) : ℝ :=
  sigR R z x * g (phiR R z x)

lemma nbr_apply (x : Site d) (k : Fin d) (s : Bool) (l : Fin d) :
    nbr x (k, s) l = if l = k then stp (x k) s else x l := by
  by_cases h : l = k
  · subst h
    simp [nbr, stp]
  · simp [nbr, h]

lemma mem_V {z x : Site d} {R : ℕ} :
    x ∈ ArwDensity.shift d z (cube d R) ↔ ∀ k, 0 ≤ x k - z k ∧ x k - z k < R := by
  constructor
  · intro h k
    exact GreenBound.mem_shift_cube h k
  · intro h
    unfold ArwDensity.shift cube
    refine Finset.mem_map.2 ⟨x - z, Fintype.mem_piFinset.2 fun k => Finset.mem_Ico.2 ?_, ?_⟩
    · rw [Pi.sub_apply]
      exact h k
    · simp

lemma phiR_mem {z y : Site d} {R : ℕ} :
    phiR R z y ∈ ArwDensity.shift d z (cube d R) ↔
      ∀ l, 1 ≤ fld R (y l - z l + 1) ∧ fld R (y l - z l + 1) ≤ R := by
  rw [mem_V]
  refine forall_congr' fun l => ?_
  simp only [phiR]
  constructor <;> intro h <;> omega

lemma sigR_split (R : ℕ) (z y : Site d) (k : Fin d) :
    sigR R z y = ((sgnR R (y k - z k + 1) : ℤ) : ℝ) *
      ∏ l ∈ Finset.univ.erase k, ((sgnR R (y l - z l + 1) : ℤ) : ℝ) :=
  (Finset.mul_prod_erase _ (fun l => ((sgnR R (y l - z l + 1) : ℤ) : ℝ)) (Finset.mem_univ k)).symm

lemma sigR_nbr (R : ℕ) (z x : Site d) (k : Fin d) (s : Bool) :
    sigR R z (nbr x (k, s)) = ((sgnR R (stp (x k - z k + 1) s) : ℤ) : ℝ) *
      ∏ l ∈ Finset.univ.erase k, ((sgnR R (x l - z l + 1) : ℤ) : ℝ) := by
  rw [sigR_split R z _ k, nbr_apply x k s k, ite_eq_left rfl, stp_sub]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by
    rw [nbr_apply, ite_eq_right (Finset.ne_of_mem_erase hl)]

lemma abs_sigR (R : ℕ) (z x : Site d) : |sigR R z x| = 1 := by
  unfold sigR
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun k _ => by unfold sgnR; split_ifs <;> norm_num

/-- The potential, extended by zero, satisfies `g - nbrAvg g = v` on the cube. -/
lemma ext0_lap [NeZero d] (V : Finset (Site d)) (v : V → ℝ) (y : Site d) (hy : y ∈ V) :
    ext0 V (pot d V v) y - nbrAvg (ext0 V (pot d V v)) y = v ⟨y, hy⟩ := by
  have hg0 : ∀ x ∉ V, ext0 V (pot d V v) x = 0 := fun x hx => dite_eq_right hx
  have hV : (fun j : V => ext0 V (pot d V v) j) = pot d V v := funext fun j => dite_eq_left j.2
  have h1 := Restrict.pot_eq V v ⟨y, hy⟩
  rw [← hV, Restrict.walk_mulVec V _ hg0] at h1
  exact h1

/-- The potential is at most the potential of the constant one in absolute value. -/
lemma pot_abs_le (V : Finset (Site d)) (v : V → ℝ) (hv : ∀ x, |v x| ≤ 1)
    (hG : ∀ i j, 0 ≤ greenMat d V i j) (i : V) : |pot d V v i| ≤ pot d V (fun _ => 1) i := by
  unfold pot
  simp only [Matrix.mulVec, dotProduct, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hG i j)]
  exact mul_le_of_le_one_right (hG i j) (hv j)

/-- On the cube the extension is the function itself. -/
lemma oddExt_on (R : ℕ) (z : Site d) (g : Site d → ℝ) (x : Site d)
    (hx : x ∈ ArwDensity.shift d z (cube d R)) : oddExt R z g x = g x := by
  have hm := mem_V.1 hx
  have hphi : phiR R z x = x := funext fun k => by
    have := hm k
    simp only [phiR]
    rw [(fld_in R (x k - z k + 1) (by omega) (by omega)).1]
    ring
  have hsig : sigR R z x = 1 := by
    unfold sigR
    exact Finset.prod_eq_one fun k _ => by
      have := hm k
      simp only [(fld_in R (x k - z k + 1) (by omega) (by omega)).2, Int.cast_one]
  rw [oddExt, hphi, hsig, one_mul]

section Lap

variable (R : ℕ) (z : Site d) (g : Site d → ℝ)
  (hg0 : ∀ y ∉ ArwDensity.shift d z (cube d R), g y = 0)
include hg0

/-- A neighbour of a point which does not fold onto a plane. -/
lemma nbr_inner (x : Site d) (hin : ∀ l, 1 ≤ fld R (x l - z l + 1) ∧ fld R (x l - z l + 1) ≤ R)
    (k : Fin d) (s : Bool) :
    oddExt R z g (nbr x (k, s)) =
      sigR R z x * g (nbr (phiR R z x) (k, flp R (x k - z k + 1) s)) := by
  obtain ⟨hfd, hsg⟩ := stp_inner R (x k - z k + 1) s (hin k).1 (hin k).2
  have hphi : phiR R z (nbr x (k, s)) = nbr (phiR R z x) (k, flp R (x k - z k + 1) s) := by
    funext l
    rw [nbr_apply (phiR R z x)]
    by_cases h : l = k
    · rw [h, ite_eq_left rfl]
      simp only [phiR]
      rw [nbr_apply, ite_eq_left rfl, stp_sub, hfd]
      unfold stp
      ring
    · rw [ite_eq_right h]
      simp only [phiR]
      rw [nbr_apply, ite_eq_right h]
  rw [oddExt, hphi]
  rcases hsg with hs | hout
  · rw [sigR_nbr, hs, ← sigR_split R z x k]
  · have h0 : g (nbr (phiR R z x) (k, flp R (x k - z k + 1) s)) = 0 := by
      rw [← hphi]
      refine hg0 _ fun hm => hout ?_
      have := phiR_mem.1 hm k
      rwa [nbr_apply, ite_eq_left rfl, stp_sub] at this
    rw [h0, mul_zero, mul_zero]

/-- Away from the planes the sum over the neighbours is the signed sum over the neighbours of the
folded point. -/
lemma sum_inner (x : Site d) (hin : ∀ l, 1 ≤ fld R (x l - z l + 1) ∧ fld R (x l - z l + 1) ≤ R) :
    ∑ p : Fin d × Bool, oddExt R z g (nbr x p) =
      sigR R z x * ∑ p : Fin d × Bool, g (nbr (phiR R z x) p) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, nbr_inner R z g hg0 x hin k true,
    nbr_inner R z g hg0 x hin k false]
  unfold flp
  split_ifs <;> (try simp only [Bool.not_true, Bool.not_false]) <;> ring

/-- At a point on a plane the sum over the neighbours vanishes. -/
lemma sum_plane (hR : 1 ≤ R) (x : Site d) (k0 : Fin d)
    (hk0 : ¬ (1 ≤ fld R (x k0 - z k0 + 1) ∧ fld R (x k0 - z k0 + 1) ≤ R)) :
    ∑ p : Fin d × Bool, oddExt R z g (nbr x p) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.sum_bool]
  by_cases hk : k = k0
  · rw [hk]
    obtain ⟨hfd, hsg⟩ := stp_plane R hR _ hk0
    have hphi : phiR R z (nbr x (k0, true)) = phiR R z (nbr x (k0, false)) := by
      funext l
      simp only [phiR]
      rw [nbr_apply, nbr_apply]
      split_ifs with h
      · rw [h, stp_sub, stp_sub, hfd]
      · rfl
    rw [oddExt, oddExt, hphi, sigR_nbr, sigR_nbr, hsg]
    push_cast
    ring
  · have h0 : ∀ s, oddExt R z g (nbr x (k, s)) = 0 := by
      intro s
      have hm' : phiR R z (nbr x (k, s)) ∉ ArwDensity.shift d z (cube d R) := fun hm => hk0 (by
        have := phiR_mem.1 hm k0
        rwa [nbr_apply, ite_eq_right (fun h => hk h.symm)] at this)
      rw [oddExt, hg0 _ hm', mul_zero]
    rw [h0, h0, add_zero]

/-- The discrete Laplacian of the extension is the signed Laplacian of `g` at the folded point, or
zero on the planes. -/
lemma lap_oddExt (hR : 1 ≤ R) (hgv: ∀ y ∈ ArwDensity.shift d z (cube d R), |g y - nbrAvg g y| ≤ 1)
    (x : Site d) : |lap (oddExt R z g) x| ≤ 1 := by
  by_cases hin : ∀ l, 1 ≤ fld R (x l - z l + 1) ∧ fld R (x l - z l + 1) ≤ R
  · have hs : nbrAvg (oddExt R z g) x = sigR R z x * nbrAvg g (phiR R z x) := by
      unfold nbrAvg
      rw [sum_inner R z g hg0 x hin, mul_div_assoc]
    unfold lap
    rw [hs, oddExt, ← mul_sub, abs_mul, abs_sigR, one_mul]
    exact hgv _ (phiR_mem.2 hin)
  · obtain ⟨k0, hk0⟩ := not_forall.1 hin
    have hs : nbrAvg (oddExt R z g) x = 0 := by
      unfold nbrAvg
      rw [sum_plane R z g hg0 hR x k0 hk0, zero_div]
    have hx : oddExt R z g x = 0 := by
      rw [oddExt, hg0 _ fun hm => hk0 (phiR_mem.1 hm k0), mul_zero]
    unfold lap
    rw [hs, hx]
    norm_num

end Lap

end NetExt

open NetExt in
/-- The odd periodic extension of the potential of a function bounded by one on a cube of side `R`
agrees with the potential on the cube, is at most a constant times `R ^ 2`, and has discrete
Laplacian at most one everywhere. -/
theorem NetExt_of : NetExt := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hGB⟩ := GreenBasicAll_holds d hd
  refine ⟨⌈C⌉₊ + 1, by omega, fun R hR z v hv => ?_⟩
  have hb := hGB R hR z (ArwDensity.shift d z (cube d R)) (Finset.Subset.refl _)
  have hg0 : ∀ y ∉ ArwDensity.shift d z (cube d R),
      ext0 (ArwDensity.shift d z (cube d R)) (pot d _ v) y = 0 := fun y hy => dite_eq_right hy
  refine ⟨oddExt R z (ext0 (ArwDensity.shift d z (cube d R)) (pot d _ v)), fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · rw [oddExt_on R z _ x x.2]
    exact dite_eq_left x.2
  · have hgb : ∀ y, |ext0 (ArwDensity.shift d z (cube d R)) (pot d _ v) y| ≤ C * (R : ℝ) ^ 2 := by
      intro y
      unfold ext0
      split_ifs with h
      · exact (pot_abs_le _ v hv (fun i j => (hb.2 i j).1) _).trans (hb.1 _)
      · rw [abs_zero]
        positivity
    have hc := Nat.le_ceil C
    have hc0 : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) := Nat.cast_nonneg _
    have h1 : C ≤ ((⌈C⌉₊ : ℝ) + 1) ^ 2 := by nlinarith
    rw [oddExt, abs_mul, abs_sigR, one_mul]
    refine (hgb _).trans ?_
    push_cast
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · refine lap_oddExt R z _ hg0 hR (fun y hy => ?_) x
    rw [ext0_lap _ v y hy]
    exact hv _

end ArwStacks
