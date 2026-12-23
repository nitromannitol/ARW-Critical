import FinalRotors.C

/-!
# Basics on the torus

One site in each class, translation invariance of sums of periodic functions, and the periodic stream of a
periodic solenoidal field of mean zero.
-/

namespace FinalRotors

open AlignedRotor Complex

namespace G1a0

/-! ### The fundamental set -/

/-- The integer value of `|q|²`. -/
def nq (q : Z2) : ℤ := q 0 * q 0 + q 1 * q 1

def ra (q x : Z2) : ℤ := x 0 * q 0 + x 1 * q 1

def rb (q x : Z2) : ℤ := x 1 * q 0 - x 0 * q 1

theorem nq_pos {q : Z2} (hq : q ≠ 0) : 0 < nq q := by
  unfold nq
  by_contra h
  have h0 : q 0 * q 0 = 0 := by nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1)]
  have h1 : q 1 * q 1 = 0 := by nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1)]
  apply hq
  funext i
  fin_cases i
  · exact mul_self_eq_zero.1 h0
  · exact mul_self_eq_zero.1 h1

theorem NN_eq (q : Z2) : NN q = (nq q : ℝ) := by
  simp [NN, nq, toC, Complex.normSq_apply]

theorem mem_fund {q x : Z2} : x ∈ fund q ↔
    0 ≤ ra q x ∧ ra q x < nq q ∧ 0 ≤ rb q x ∧ rb q x < nq q := by
  have h1 : (toC x * (starRingEnd ℂ) (toC q)).re = (ra q x : ℝ) := by
    simp [toC, ra, Complex.mul_re]
  have h2 : (toC x * (starRingEnd ℂ) (toC q)).im = (rb q x : ℝ) := by
    simp [toC, rb, Complex.mul_im]
    ring
  unfold fund
  rw [Set.mem_setOf_eq, h1, h2, NN_eq]
  norm_cast

theorem mulG_add (q z w : Z2) : mulG q (z + w) = mulG q z + mulG q w := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

theorem mulG_zero (q : Z2) : mulG q 0 = 0 := by
  funext i
  fin_cases i <;> simp [mulG]

theorem mulG_neg (q z : Z2) : mulG q (-z) = -mulG q z := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

theorem ra_add (q x z : Z2) : ra q (x + mulG q z) = ra q x + nq q * z 0 := by
  simp [ra, nq, mulG]
  ring

theorem rb_add (q x z : Z2) : rb q (x + mulG q z) = rb q x + nq q * z 1 := by
  simp [rb, nq, mulG]
  ring

/-- The representative in `fund q`. -/
def red (q x : Z2) : Z2 := x - mulG q ![ra q x / nq q, rb q x / nq q]

theorem eq_red_add (q x : Z2) : x = red q x + mulG q ![ra q x / nq q, rb q x / nq q] :=
  (sub_add_cancel _ _).symm

theorem red_mem {q : Z2} (hq : q ≠ 0) (x : Z2) : red q x ∈ fund q := by
  have hn := nq_pos hq
  have ha : ra q (red q x) = ra q x % nq q := by
    have h := ra_add q (red q x) ![ra q x / nq q, rb q x / nq q]
    rw [← eq_red_add] at h
    simp only [Matrix.cons_val_zero] at h
    have := Int.mul_ediv_add_emod (ra q x) (nq q)
    omega
  have hb : rb q (red q x) = rb q x % nq q := by
    have h := rb_add q (red q x) ![ra q x / nq q, rb q x / nq q]
    rw [← eq_red_add] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have := Int.mul_ediv_add_emod (rb q x) (nq q)
    omega
  rw [mem_fund, ha, hb]
  exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, Int.emod_nonneg _ hn.ne',
    Int.emod_lt_of_pos _ hn⟩

/-- Two elements of `fund q` in the same class are equal. -/
theorem fund_unique {q : Z2} (hq : q ≠ 0) {x y z : Z2} (hx : x ∈ fund q) (hy : y ∈ fund q)
    (h : x = y + mulG q z) : x = y := by
  have hn := nq_pos hq
  rw [mem_fund] at hx hy
  have key : ∀ a b k : ℤ, 0 ≤ a → a < nq q → 0 ≤ b → b < nq q → a = b + nq q * k → k = 0 := by
    intro a b k ha1 ha2 hb1 hb2 e
    have h1 : -1 < k := by
      by_contra hk
      have : nq q * k ≤ nq q * (-1) := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    have h2 : k < 1 := by
      by_contra hk
      have : nq q * 1 ≤ nq q * k := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    omega
  have h0 : z 0 = 0 := key _ _ _ hx.1 hx.2.1 hy.1 hy.2.1 (by rw [h, ra_add])
  have h1 : z 1 = 0 := key _ _ _ hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 (by rw [h, rb_add])
  have hz : z = 0 := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [h, hz, mulG_zero, add_zero]

theorem fund_finite {q : Z2} (hq : q ≠ 0) : (fund q).Finite := by
  have hn := nq_pos hq
  have hinj : Function.Injective (fun x : Z2 => (ra q x, rb q x)) := by
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have key : ∀ v : Z2, v 0 * nq q = ra q v * q 0 - rb q v * q 1 ∧
        v 1 * nq q = ra q v * q 1 + rb q v * q 0 := by
      intro v
      unfold ra rb nq
      constructor <;> ring
    funext i
    fin_cases i
    · refine mul_right_cancel₀ hn.ne' ?_
      show x 0 * nq q = y 0 * nq q
      rw [(key x).1, (key y).1, h1, h2]
    · refine mul_right_cancel₀ hn.ne' ?_
      show x 1 * nq q = y 1 * nq q
      rw [(key x).2, (key y).2, h1, h2]
  refine Set.Finite.subset (Set.Finite.preimage hinj.injOn
    ((Set.finite_Ico (0 : ℤ) (nq q)).prod (Set.finite_Ico (0 : ℤ) (nq q)))) fun x hx => ?_
  rw [mem_fund] at hx
  exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩

theorem fund_ncard {q : Z2} (hq : q ≠ 0) : ((fund q).ncard : ℝ) = NN q := by
  have hn := nq_pos hq
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![q 0, -q 1; q 1, q 0] with hM
  set T : Z2 →ₗ[ℤ] Z2 := Matrix.toLin' M with hT
  have hTz : ∀ z, T z = mulG q z := by
    intro z
    funext i
    fin_cases i <;> simp [hT, hM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mulG]
      <;> ring
  have hdet : LinearMap.det T = nq q := by
    rw [hT, LinearMap.det_toLin', hM, Matrix.det_fin_two_of]
    unfold nq
    ring
  have hinj : Function.Injective T := by
    intro z w h
    rw [hTz, hTz] at h
    have h0 := congrArg (ra q) h
    have h1 := congrArg (rb q) h
    have e0 := ra_add q 0 z
    have e0' := ra_add q 0 w
    have e1 := rb_add q 0 z
    have e1' := rb_add q 0 w
    rw [zero_add] at e0 e0' e1 e1'
    funext i
    fin_cases i
    · exact mul_left_cancel₀ hn.ne' (by show nq q * z 0 = nq q * w 0; omega)
    · exact mul_left_cancel₀ hn.ne' (by show nq q * z 1 = nq q * w 1; omega)
  set N := LinearMap.range T with hN
  have hcard := Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective T hinj)
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective T hinj : Z2 ≃ₗ[ℤ] N) : Z2 →+ N) = T := by
    refine LinearMap.ext fun z => ?_
    rfl
  rw [hcomp, hdet] at hcard
  have hbij : Nat.card (fund q) = Nat.card (Z2 ⧸ N) := by
    refine Nat.card_eq_of_bijective (fun x : fund q => Submodule.Quotient.mk (p := N) x.1) ⟨?_, ?_⟩
    · intro x y h
      rw [Submodule.Quotient.eq] at h
      obtain ⟨z, hz⟩ := h
      rw [hTz] at hz
      exact Subtype.ext (fund_unique hq x.2 y.2 (z := z) (by rw [hz]; abel))
    · intro c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N c
      refine ⟨⟨red q x, red_mem hq x⟩, ?_⟩
      show Submodule.Quotient.mk (red q x) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      refine ⟨-![ra q x / nq q, rb q x / nq q], ?_⟩
      rw [hTz, mulG_neg]
      unfold red
      abel
  rw [← Nat.card_coe_set_eq, hbij, ← hcard, NN_eq, Nat.cast_natAbs, abs_of_pos hn]

/-- Sums of periodic functions do not see a shift. -/
theorem sum_shift {q : Z2} (hq : q ≠ 0) (P : Z2 → ℝ) (hP : ∀ x z, P (x + mulG q z) = P x) (y : Z2) :
    ∑ᶠ x ∈ fund q, P (x + y) = ∑ᶠ x ∈ fund q, P x := by
  have hPred : ∀ x, P (red q x) = P x := by
    intro x
    conv_rhs => rw [eq_red_add q x]
    rw [hP]
  refine finsum_mem_eq_of_bijOn (fun x => red q (x + y)) ⟨fun x _ => red_mem hq _, ?_, ?_⟩
    (fun x _ => (hPred _).symm)
  · intro x hx x' hx' h
    have h' : red q (x + y) = red q (x' + y) := h
    refine fund_unique hq hx hx' (z := ![ra q (x + y) / nq q, rb q (x + y) / nq q]
      + -![ra q (x' + y) / nq q, rb q (x' + y) / nq q]) ?_
    have e := eq_red_add q (x + y)
    have e' := eq_red_add q (x' + y)
    rw [h'] at e
    rw [mulG_add, mulG_neg]
    set u := mulG q ![ra q (x + y) / nq q, rb q (x + y) / nq q]
    set u' := mulG q ![ra q (x' + y) / nq q, rb q (x' + y) / nq q]
    have : x + y - u = x' + y - u' := by
      rw [sub_eq_of_eq_add e, sub_eq_of_eq_add e']
    funext i
    have := congrFun this i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at this ⊢
    omega
  · intro w hw
    refine ⟨red q (w - y), red_mem hq _, ?_⟩
    show red q (red q (w - y) + y) = w
    refine fund_unique hq (red_mem hq _) hw
      (z := -![ra q (red q (w - y) + y) / nq q, rb q (red q (w - y) + y) / nq q]
        + -![ra q (w - y) / nq q, rb q (w - y) / nq q]) ?_
    rw [mulG_add, mulG_neg, mulG_neg]
    unfold red
    abel

/-! ### Closed forms on the lattice are exact -/

theorem int_const (φ : ℤ → ℝ) (h : ∀ n, φ (n + 1) = φ n) (n : ℤ) : φ n = φ 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [h, ih]
  | pred i ih =>
    have := h (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

theorem lattice_const (φ : Z2 → ℝ) (h0 : ∀ x, φ (x + unitStep 0) = φ x)
    (h1 : ∀ x, φ (x + unitStep 1) = φ x) (x : Z2) : φ x = φ 0 := by
  have e0 : ∀ a b : ℤ, ![a, b] + unitStep 0 = ![a + 1, b] := by
    intro a b
    funext i
    fin_cases i <;> simp [unitStep]
  have e1 : ∀ a b : ℤ, ![a, b] + unitStep 1 = ![a, b + 1] := by
    intro a b
    funext i
    fin_cases i <;> simp [unitStep]
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  have h00 : (0 : Z2) = ![0, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, h00]
  refine (int_const (fun a => φ ![a, x 1]) (fun a => ?_) (x 0)).trans
    (int_const (fun b => φ ![0, b]) (fun b => ?_) (x 1))
  · show φ ![a + 1, x 1] = φ ![a, x 1]
    rw [← e0, h0]
  · show φ ![0, b + 1] = φ ![0, b]
    rw [← e1, h1]

/-- The signed sum of `g` from `0` to `n`. -/
noncomputable def isum (g : ℤ → ℝ) (n : ℤ) : ℝ := ∑ t ∈ Finset.Ico 0 n, g t - ∑ t ∈ Finset.Ico n 0, g t

theorem isum_zero (g : ℤ → ℝ) : isum g 0 = 0 := by simp [isum]

theorem isum_succ (g : ℤ → ℝ) (n : ℤ) : isum g (n + 1) = isum g n + g n := by
  unfold isum
  rcases le_or_gt 0 n with h | h
  · have e : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (by omega : ¬ n + 1 < 0),
      Finset.Ico_eq_empty (by omega : ¬ n < 0)]
    simp
    ring
  · have e : Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (by omega : ¬ (0 : ℤ) < n + 1),
      Finset.Ico_eq_empty (by omega : ¬ (0 : ℤ) < n)]
    simp

theorem exact_of_closed (G : Fin 2 → Z2 → ℝ)
    (hG : ∀ f, G 0 f + G 1 (f + unitStep 0) = G 1 f + G 0 (f + unitStep 1)) :
    ∃ H : Z2 → ℝ, gradF H = G := by
  refine ⟨fun f => isum (fun t => G 0 ![t, 0]) (f 0) + isum (fun s => G 1 ![f 0, s]) (f 1), ?_⟩
  have e0 : ∀ a b : ℤ, ![a, b] + unitStep 0 = ![a + 1, b] := by
    intro a b
    funext i
    fin_cases i <;> simp [unitStep]
  have e1 : ∀ a b : ℤ, ![a, b] + unitStep 1 = ![a, b + 1] := by
    intro a b
    funext i
    fin_cases i <;> simp [unitStep]
  have key : ∀ a b : ℤ, isum (fun s => G 1 ![a + 1, s]) b
      = isum (fun s => G 1 ![a, s]) b + G 0 ![a, b] - G 0 ![a, 0] := by
    intro a b
    have h := int_const (fun b => isum (fun s => G 1 ![a + 1, s]) b
      - isum (fun s => G 1 ![a, s]) b - G 0 ![a, b]) (fun b => by
        have h := hG ![a, b]
        rw [e0, e1] at h
        simp only [isum_succ]
        linarith) b
    simp only [isum_zero] at h
    linarith
  funext i f
  have hf : f = ![f 0, f 1] := by
    funext i
    fin_cases i <;> rfl
  unfold gradF
  fin_cases i
  · show (isum (fun t => G 0 ![t, 0]) ((f + unitStep 0) 0)
        + isum (fun s => G 1 ![(f + unitStep 0) 0, s]) ((f + unitStep 0) 1))
      - (isum (fun t => G 0 ![t, 0]) (f 0) + isum (fun s => G 1 ![f 0, s]) (f 1)) = G 0 f
    have h0 : (f + unitStep 0) 0 = f 0 + 1 := by simp [unitStep]
    have h1 : (f + unitStep 0) 1 = f 1 := by simp [unitStep]
    rw [h0, h1, isum_succ, key]
    conv_rhs => rw [hf]
    ring
  · show (isum (fun t => G 0 ![t, 0]) ((f + unitStep 1) 0)
        + isum (fun s => G 1 ![(f + unitStep 1) 0, s]) ((f + unitStep 1) 1))
      - (isum (fun t => G 0 ![t, 0]) (f 0) + isum (fun s => G 1 ![f 0, s]) (f 1)) = G 1 f
    have h0 : (f + unitStep 1) 0 = f 0 := by simp [unitStep]
    have h1 : (f + unitStep 1) 1 = f 1 + 1 := by simp [unitStep]
    rw [h0, h1, isum_succ]
    conv_rhs => rw [hf]
    ring

/-! ### The periodic stream -/

theorem stream {q : Z2} (hq : q ≠ 0) (F : Fin 2 → Z2 → ℝ) (hper : Periodic q F) (hsol : ∀ x, divg F x = 0)
    (hmean : mean q F = 0) :
    ∃ H : Z2 → ℝ, (∀ f z, H (f + mulG q z) = H f) ∧ gradF H = dualRot F := by
  have hn := nq_pos hq
  have hclosed : ∀ f, dualRot F 0 f + dualRot F 1 (f + unitStep 0)
      = dualRot F 1 f + dualRot F 0 (f + unitStep 1) := by
    intro f
    have h := hsol (f + unitStep 0 + unitStep 1)
    unfold divg at h
    rw [Fin.sum_univ_two] at h
    have a : f + unitStep 0 + unitStep 1 - unitStep 0 = f + unitStep 1 := by abel
    have b : f + unitStep 0 + unitStep 1 - unitStep 1 = f + unitStep 0 := by abel
    have c : f + unitStep 1 + unitStep 0 = f + unitStep 0 + unitStep 1 := by abel
    rw [a, b] at h
    simp only [dualRot, if_pos, one_ne_zero, if_false, c]
    linarith
  obtain ⟨H, hH⟩ := exact_of_closed (dualRot F) hclosed
  have hstep : ∀ i x, H (x + unitStep i) - H x = dualRot F i x := fun i x => by
    rw [← hH]
    rfl
  have hGper : ∀ i x z, dualRot F i (x + mulG q z) = dualRot F i x := by
    intro i x z
    have s : ∀ j : Fin 2, x + mulG q z + unitStep j = x + unitStep j + mulG q z := fun j => by abel
    unfold dualRot
    split_ifs <;> rw [s, hper]
  set C : Z2 → ℝ := fun z => H (mulG q z) - H 0 with hC
  have hshift : ∀ f z, H (f + mulG q z) = H f + C z := by
    intro f z
    have inv : ∀ (i : Fin 2) (x : Z2), H (x + unitStep i + mulG q z) - H (x + unitStep i)
        = H (x + mulG q z) - H x := by
      intro i x
      have h1 := hstep i (x + mulG q z)
      have h2 := hstep i x
      rw [hGper] at h1
      rw [show x + unitStep i + mulG q z = x + mulG q z + unitStep i by abel]
      linarith
    have h := lattice_const (fun x => H (x + mulG q z) - H x) (inv 0) (inv 1) f
    simp only [zero_add] at h
    simp only [hC]
    linarith
  have hCadd : ∀ z w, C (z + w) = C z + C w := by
    intro z w
    have h := hshift (mulG q z) w
    rw [← mulG_add] at h
    simp only [hC] at h ⊢
    linarith
  let Chom : Z2 →+ ℝ := AddMonoidHom.mk' C hCadd
  set C1 := C ![1, 0] with hC1
  set C2 := C ![0, 1] with hC2
  have hClin : ∀ z, C z = z 0 * C1 + z 1 * C2 := by
    intro z
    have e : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by
      funext i
      fin_cases i <;> simp
    have h : Chom z = z 0 • Chom ![1, 0] + z 1 • Chom ![0, 1] := by
      conv_lhs => rw [e]
      rw [map_add, map_zsmul, map_zsmul]
    simpa [Chom, zsmul_eq_mul] using h
  have hnR : (nq q : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set a : ℝ := (C1 * q 0 - C2 * q 1) / nq q with ha
  set b : ℝ := (C1 * q 1 + C2 * q 0) / nq q with hb
  set lam : Z2 → ℝ := fun x => a * x 0 + b * x 1 with hlam
  have hladd : ∀ x y, lam (x + y) = lam x + lam y := by
    intro x y
    simp only [hlam, Pi.add_apply]
    push_cast
    ring
  have hlq : ∀ z, lam (mulG q z) = C z := by
    intro z
    have hq' : (q 0 : ℝ) * q 0 + q 1 * q 1 = nq q := by
      unfold nq
      push_cast
      ring
    have h1 : a * q 0 + b * q 1 = C1 := by
      rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hnR, ← hq']
      ring
    have h2 : b * q 0 - a * q 1 = C2 := by
      rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hnR, ← hq']
      ring
    have e : lam (mulG q z) = (z 0 : ℝ) * (a * q 0 + b * q 1) + (z 1 : ℝ) * (b * q 0 - a * q 1) := by
      simp [hlam, mulG]
      ring
    rw [e, h1, h2, hClin]
  have hPper : ∀ x z, H (x + mulG q z) - lam (x + mulG q z) = H x - lam x := by
    intro x z
    rw [hshift, hladd, hlq]
    ring
  set S := (fund_finite hq).toFinset with hS
  have hfs : ∀ g : Z2 → ℝ, ∑ᶠ x ∈ fund q, g x = ∑ x ∈ S, g x := fun g =>
    finsum_mem_eq_finite_toFinset_sum g (fund_finite hq)
  have hF0 : ∀ i, ∑ x ∈ S, F i x = 0 := by
    have h := hmean
    unfold mean at h
    have hNN : (NN q : ℂ) ≠ 0 := by
      rw [NN_eq]
      exact_mod_cast hn.ne'
    rw [div_eq_zero_iff, or_iff_left hNN, finsum_mem_eq_finite_toFinset_sum _ (fund_finite hq),
      ← hS] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    intro i
    fin_cases i
    · exact hre
    · exact him
  have hFshift : ∀ (i : Fin 2) (y : Z2), ∑ x ∈ S, F i (x + y) = 0 := by
    intro i y
    have h := sum_shift hq (F i) (fun x z => hper i x z) y
    rw [hfs, hfs] at h
    rw [h, hF0]
  have hGsum : ∀ i : Fin 2, ∑ x ∈ S, dualRot F i x = 0 := by
    intro i
    unfold dualRot
    split_ifs
    · rw [Finset.sum_neg_distrib, hFshift, neg_zero]
    · exact hFshift _ _
  have hScard : (S.card : ℝ) ≠ 0 := by
    have h := fund_ncard hq
    rw [Set.ncard_eq_toFinset_card _ (fund_finite hq), ← hS] at h
    rw [h, NN_eq]
    exact hnR
  have hlam0 : ∀ i : Fin 2, lam (unitStep i) = 0 := by
    intro i
    have h := sum_shift hq (fun x => H x - lam x) hPper (unitStep i)
    rw [hfs, hfs] at h
    have e : ∀ x, H (x + unitStep i) - lam (x + unitStep i)
        = (H x - lam x) + (dualRot F i x - lam (unitStep i)) := by
      intro x
      rw [← hstep, hladd]
      ring
    simp only [e] at h
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib (f := fun x => dualRot F i x), hGsum,
      Finset.sum_const, nsmul_eq_mul] at h
    have h' : (S.card : ℝ) * lam (unitStep i) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left hScard
  have ha0 : a = 0 := by simpa [hlam, unitStep] using hlam0 0
  have hb0 : b = 0 := by simpa [hlam, unitStep] using hlam0 1
  have hC0 : ∀ z, C z = 0 := fun z => by
    rw [← hlq]
    simp [hlam, ha0, hb0]
  exact ⟨H, fun f z => by rw [hshift, hC0, add_zero], hH⟩

end G1a0

theorem torusBasics_holds : torusBasics := fun q hq =>
  ⟨G1a0.fund_finite hq, G1a0.fund_ncard hq,
    fun x => ⟨G1a0.red q x, G1a0.red_mem hq x, _, G1a0.eq_red_add q x⟩,
    fun P hP y => G1a0.sum_shift hq P hP y, fun F h1 h2 h3 => G1a0.stream hq F h1 h2 h3⟩

end FinalRotors

#print axioms FinalRotors.torusBasics_holds
