/-
`PolynomialPiece` (line 110 of the text): `M f`, `ν f` and `ν₀ f` are polynomials in `r` and `p` of
bounded degrees, with coefficients bounded by a multiple of the norm of `f`.

The polynomials of degree at most `D` in each variable form a finite dimensional, hence closed,
space of functions of `(r, p)`; so it is kept by the sums over the steps. The bound for the
coefficients is that of a polynomial which is bounded on the unit circles.
-/
import LongRange.Tree.OperatorPiece

namespace ArwLongrange
namespace StageB

/-! ## Polynomials in two variables -/

private def monom (i j : ℕ) : ℂ × ℂ → ℂ := fun x => x.1 ^ i * x.2 ^ j

private def polys (D : ℕ) : Submodule ℂ (ℂ × ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun ij : Fin (D + 1) × Fin (D + 1) => monom ij.1 ij.2)

private lemma monom_mem {D i j : ℕ} (hi : i ≤ D) (hj : j ≤ D) : monom i j ∈ polys D :=
  Submodule.subset_span ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩

private lemma polys_mono {a b : ℕ} (hab : a ≤ b) : polys a ≤ polys b := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact monom_mem (by omega) (by omega)

private lemma polys_mul {a b : ℕ} {F G : ℂ × ℂ → ℂ} (hF : F ∈ polys a) (hG : G ∈ polys b) :
    F * G ∈ polys (a + b) := by
  have := Submodule.mul_mem_mul hF hG
  unfold polys at this
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, _, ⟨⟨k, l⟩, rfl⟩, rfl⟩
  have e : monom i j * monom k l = monom (i + k) (j + l) := by
    funext x
    simp only [monom, Pi.mul_apply, pow_add]
    ring
  change monom i j * monom k l ∈ polys (a + b)
  rw [e]
  exact monom_mem (by omega) (by omega)

private lemma const_mem (c : ℂ) (D : ℕ) : (fun _ => c) ∈ polys D := by
  have e : (fun _ : ℂ × ℂ => c) = c • monom 0 0 := by
    funext x
    simp [monom]
  rw [e]
  exact (polys D).smul_mem _ (monom_mem (Nat.zero_le _) (Nat.zero_le _))

private lemma r_mem : (fun x : ℂ × ℂ => x.1) ∈ polys 1 := by
  have e : (fun x : ℂ × ℂ => x.1) = monom 1 0 := by
    funext x
    simp [monom]
  rw [e]
  exact monom_mem le_rfl (Nat.zero_le _)

private lemma p_mem : (fun x : ℂ × ℂ => x.2) ∈ polys 1 := by
  have e : (fun x : ℂ × ℂ => x.2) = monom 0 1 := by
    funext x
    simp [monom]
  rw [e]
  exact monom_mem (Nat.zero_le _) le_rfl

private lemma polys_pow {F : ℂ × ℂ → ℂ} (hF : F ∈ polys 1) (n : ℕ) : F ^ n ∈ polys n := by
  induction n with
  | zero => exact const_mem 1 0
  | succ n ih =>
    rw [pow_succ]
    exact polys_mul ih hF

private lemma binw_mem {n : ℕ} (hn : n ≤ 2) (k : ℕ) : (fun x : ℂ × ℂ => binw x.2 n k) ∈ polys 2 := by
  by_cases hk : k ≤ n
  swap
  · have e : (fun x : ℂ × ℂ => binw x.2 n k) = fun _ => 0 := by
      funext x
      simp [binw, Nat.choose_eq_zero_of_lt (not_le.1 hk)]
    rw [e]
    exact const_mem 0 2
  have h1 : (fun _ => (1 : ℂ)) - (fun x : ℂ × ℂ => x.2) ∈ polys 1 :=
    (polys 1).sub_mem (const_mem 1 1) p_mem
  have := polys_mul (polys_mul (const_mem (n.choose k : ℂ) 0) (polys_pow p_mem k))
    (polys_pow h1 (n - k))
  exact polys_mono (show 0 + k + (n - k) ≤ 2 by omega) this

private lemma emit_mem (s : ℝ) (a : Bool) {D : ℕ} {u : Bool → Fin 3 → ℂ × ℂ → ℂ}
    (hu : ∀ b k, u b k ∈ polys D) :
    (fun x : ℂ × ℂ => emitSum s x.2 a fun b k => u b k x) ∈ polys (2 + D) := by
  have e : (fun x : ℂ × ℂ => emitSum s x.2 a fun b k => u b k x)
      = ∑ b : Bool, ∑ k : Fin 3, bern (s : ℂ) b
          • ((fun x : ℂ × ℂ => binw x.2 (1 + a.toNat - b.toNat) k) * u b k) := by
    funext x
    simp only [emitSum, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  refine polys_mul (binw_mem ?_ _) (hu b k)
  cases a <;> cases b <;> decide

private lemma old_mem (o : Option Bool) {D : ℕ} {u : Bool → Bool → ℂ × ℂ → ℂ}
    (hu : ∀ a n, u a n ∈ polys D) :
    (fun x : ℂ × ℂ => oldSum x.1 o fun a n => u a n x) ∈ polys (1 + D) := by
  cases o with
  | some a => exact polys_mono (Nat.le_add_left _ _) (hu a false)
  | none =>
    have h1 : (fun _ => (1 : ℂ)) - (fun x : ℂ × ℂ => x.1) ∈ polys 1 :=
      (polys 1).sub_mem (const_mem 1 1) r_mem
    exact (polys (1 + D)).add_mem (polys_mul r_mem (hu true true))
      (polys_mul h1 (hu false true))

/-! ## The sums are absolutely convergent for all `r` and `p` -/

private lemma emit_bound (s : ℝ) (p : ℂ) : ∃ W : ℝ, 0 ≤ W ∧ ∀ (a : Bool) (g : Bool → Fin 3 → ℂ)
    (M : ℝ), (∀ b k, ‖g b k‖ ≤ M) → ‖emitSum s p a g‖ ≤ W * M := by
  refine ⟨∑ a : Bool, ∑ b : Bool, ∑ k : Fin 3,
    ‖bern (s : ℂ) b * binw p (1 + a.toNat - b.toNat) k‖, by positivity, fun a g M hg => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg true 0)
  have h1 : ‖emitSum s p a g‖ ≤ (∑ b : Bool, ∑ k : Fin 3,
      ‖bern (s : ℂ) b * binw p (1 + a.toNat - b.toNat) k‖) * M := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg b k) (norm_nonneg _)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hM)
  exact Finset.single_le_sum (f := fun a : Bool => ∑ b : Bool, ∑ k : Fin 3,
    ‖bern (s : ℂ) b * binw p (1 + a.toNat - b.toNat) k‖) (fun _ _ => by positivity)
    (Finset.mem_univ a)

private lemma old_bound (r : ℂ) (o : Option Bool) {g : Bool → Bool → ℂ} {M : ℝ}
    (hg : ∀ a n, ‖g a n‖ ≤ M) : ‖oldSum r o g‖ ≤ (‖r‖ + ‖1 - r‖ + 1) * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg true true)
  have h0 : 0 ≤ (‖r‖ + ‖1 - r‖) * M := by positivity
  cases o with
  | some a => exact (hg a false).trans (by linarith)
  | none =>
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul_of_nonneg_left (hg true true) (norm_nonneg r)
    have a2 := mul_le_mul_of_nonneg_left (hg false true) (norm_nonneg (1 - r))
    linarith

/-! ## Visits -/

variable {G : Type} [AddCommGroup G] [DecidableEq G] {P : G → ℝ} {δ : ℝ} {h : ℕ}

private lemma visits_poly (hP : IsStepLaw P δ) (s : ℝ) (l : List ℕ) {g : (ℕ → TCell G) → ℂ}
    {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) :
    (∀ t, (fun x : ℂ × ℂ => visits P s x.1 x.2 l g t) ∈ polys (3 * l.length)) ∧
      ∀ x : ℂ × ℂ, ∃ M : ℝ, ∀ t, ‖visits P s x.1 x.2 l g t‖ ≤ M := by
  induction l with
  | nil => exact ⟨fun t => const_mem (g t) _, fun _ => ⟨B, hg⟩⟩
  | cons m l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have deg : 3 * l.length ≤ 3 * (m :: l).length := by
      rw [List.length_cons]
      omega
    -- one summand, for all `r` and `p`
    have summand : ∀ x : ℂ × ℂ, ∃ K : ℝ, ∀ (t : ℕ → TCell G) (y : G),
        ‖(P y : ℂ) * oldSum x.1 (lastBit t m (posOf t (m / 2) + y)) (fun a n =>
          emitSum s x.2 a fun b k => visits P s x.1 x.2 l g (Function.update t m ⟨y, b, n, k⟩))‖
          ≤ P y * K := by
      intro x
      obtain ⟨M, hM⟩ := ih2 x
      obtain ⟨W, -, hW⟩ := emit_bound s x.2
      refine ⟨(‖x.1‖ + ‖1 - x.1‖ + 1) * (W * M), fun t y => ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.1 y)]
      exact mul_le_mul_of_nonneg_left
        (old_bound _ _ fun a n => hW a _ _ fun b k => hM _) (hP.1 y)
    refine ⟨fun t => ?_, fun x => ?_⟩
    · simp only [visits, visit]
      by_cases hm : Present t m
      swap
      · simp only [ite_eq_right hm]
        exact polys_mono deg (ih1 t)
      simp only [ite_eq_left hm]
      set F : G → ℂ × ℂ → ℂ := fun y x => (P y : ℂ)
        * oldSum x.1 (lastBit t m (posOf t (m / 2) + y)) (fun a n =>
          emitSum s x.2 a fun b k => visits P s x.1 x.2 l g (Function.update t m ⟨y, b, n, k⟩))
        with hF
      have hmem : ∀ y, F y ∈ polys (3 * (m :: l).length) := by
        intro y
        have h1 := old_mem (lastBit t m (posOf t (m / 2) + y)) fun a n =>
          emit_mem s a fun b (k : Fin 3) => ih1 (Function.update t m ⟨y, b, n, k⟩)
        refine polys_mono ?_ (polys_mul (const_mem (P y : ℂ) 0) h1)
        rw [List.length_cons]
        omega
      have hsum : HasSum F (fun x => ∑' y, F y x) := by
        refine Pi.hasSum.2 fun x => Summable.hasSum ?_
        obtain ⟨K, hK⟩ := summand x
        exact Summable.of_norm_bounded (hP.2.1.summable.mul_right K) fun y => hK t y
      have : FiniteDimensional ℂ (polys (3 * (m :: l).length)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      exact (Submodule.closed_of_finiteDimensional (polys (3 * (m :: l).length))).mem_of_tendsto
        hsum (Filter.Eventually.of_forall fun S => Submodule.sum_mem _ fun y _ => hmem y)
    · obtain ⟨M, hM⟩ := ih2 x
      obtain ⟨K, hK⟩ := summand x
      refine ⟨max M K, fun t => ?_⟩
      simp only [visits, visit]
      split_ifs
      · have hs : HasSum (fun y => P y * K) K := by
          simpa using hP.2.1.mul_right K
        exact (tsum_of_norm_bounded hs fun y => hK t y).trans (le_max_right _ _)
      · exact (hM t).trans (le_max_left _ _)

/-! ## The coefficients -/

/-- A coefficient of a polynomial is at most its maximum on the unit circle. -/
private lemma coeff_le {D k : ℕ} (hk : k ≤ D) {a : ℕ → ℂ} {M : ℝ}
    (ha : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ Finset.range (D + 1), a i * z ^ i‖ ≤ M) : ‖a k‖ ≤ M := by
  set N := D + 1 with hN
  have hN0 : N ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ
  have prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  have nζ : ‖ζ‖ = 1 := prim.norm'_eq_one hN0
  have ζ0 : ζ ≠ 0 := prim.ne_zero hN0
  have orth : ∀ i ∈ Finset.range N, ∑ m ∈ Finset.range N, (ζ ^ i / ζ ^ k) ^ m
      = if i = k then (N : ℂ) else 0 := by
    intro i hi
    split_ifs with hik
    · subst hik
      simp [div_self (pow_ne_zero _ ζ0)]
    · have h1 : ζ ^ i / ζ ^ k ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq (pow_ne_zero _ ζ0)] at h
        exact hik (prim.pow_inj (Finset.mem_range.1 hi) (by omega) h)
      rw [geom_sum_eq h1]
      have h2 : (ζ ^ i / ζ ^ k) ^ N = 1 := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm k, pow_mul, pow_mul,
          prim.pow_eq_one, one_pow, one_pow, div_one]
      rw [h2, sub_self, zero_div]
  have key : ∑ m ∈ Finset.range N, (∑ i ∈ Finset.range N, a i * (ζ ^ m) ^ i) / (ζ ^ k) ^ m
      = N * a k := by
    have e : ∀ m, (∑ i ∈ Finset.range N, a i * (ζ ^ m) ^ i) / (ζ ^ k) ^ m
        = ∑ i ∈ Finset.range N, a i * (ζ ^ i / ζ ^ k) ^ m := by
      intro m
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, mul_div_assoc, ← pow_mul ζ m i, ← pow_mul ζ i m, mul_comm m i]
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi => congrArg (a i * ·) (orth i hi)]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range N) k fun i => a i * (N : ℂ),
      ite_eq_left (Finset.mem_range.2 (by omega)), mul_comm]
  have bound : ‖(N : ℂ) * a k‖ ≤ N * M := by
    rw [← key]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range N,
        ‖(∑ i ∈ Finset.range N, a i * (ζ ^ m) ^ i) / (ζ ^ k) ^ m‖ ≤ M := by
      intro m _
      rw [norm_div, norm_pow (ζ ^ k), norm_pow ζ, nζ, one_pow, one_pow, div_one]
      exact ha _ (by rw [norm_pow, nζ, one_pow])
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  rw [norm_mul, Complex.norm_natCast] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast Nat.pos_of_ne_zero hN0)

private lemma coeffs {D : ℕ} {F : ℂ × ℂ → ℂ} (hF : F ∈ polys D) {M : ℝ}
    (hM : ∀ r p : ℂ, ‖r‖ = 1 → ‖p‖ = 1 → ‖F (r, p)‖ ≤ M) :
    ∃ c : ℕ → ℕ → ℂ, (∀ i j, ‖c i j‖ ≤ M) ∧ ∀ r p : ℂ,
      F (r, p) = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        c i j * r ^ i * p ^ j := by
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hF
  set c : ℕ → ℕ → ℂ := fun i j =>
    if hij : i < D + 1 ∧ j < D + 1 then d (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0 with hc
  have rep : ∀ r p : ℂ, F (r, p) = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
      c i j * r ^ i * p ^ j := by
    intro r p
    rw [← hd, Finset.sum_apply, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hc, monom, mul_assoc, i.is_le, j.is_le]
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 1 norm_one norm_one)
  refine ⟨c, fun i j => ?_, rep⟩
  by_cases hij : i < D + 1 ∧ j < D + 1
  swap
  · rw [show c i j = 0 from dite_eq_right hij, norm_zero]
    exact M0
  refine coeff_le (D := D) (k := j) (by omega) (a := c i) fun p hp => ?_
  refine coeff_le (D := D) (k := i) (by omega)
    (a := fun i => ∑ j ∈ Finset.range (D + 1), c i j * p ^ j) fun r hr => ?_
  refine le_of_eq_of_le (congrArg _ ?_) (hM r p hr hp)
  rw [rep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The piece -/

private lemma root_mem (hP : IsStepLaw P δ) (s : ℝ) (o : Option Bool) {f : TState G h → ℂ}
    {B : ℝ} (hf : Bdd B f) {D : ℕ} (hD : 3 * 2 ^ h + 3 ≤ D) :
    (fun x : ℂ × ℂ => rootMean P s x.1 x.2 o f) ∈ polys D := by
  have h1 := (visits_poly hP s (List.range' 2 (2 ^ h - 2)) (g := fun T => f fun i => T i)
    (fun T => hf _)).1
  have h2 := old_mem o fun a (_ : Bool) => emit_mem s a fun b (k : Fin 3) =>
    h1 (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
  refine polys_mono (le_trans ?_ hD) h2
  rw [List.length_range']
  omega

theorem PolynomialPiece_holds : PolynomialPiece := by
  intro h hh
  obtain ⟨C, hC, op⟩ := OperatorPiece_holds h hh
  refine ⟨3 * 2 ^ h + 3, C, hC, ?_⟩
  intro G _ _ P δ hP s hs f B hf
  have bounds := fun (r p : ℂ) (hr : ‖r‖ = 1) (hp : ‖p‖ = 1) =>
    (op G P δ hP s hs r p (by rw [hr]; norm_num) (by rw [hp]; norm_num)).2.2 f f B hf hf
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have hB : 0 ≤ B := (norm_nonneg _).trans (hf t)
    have mem : (fun x : ℂ × ℂ => meanOp P s x.1 x.2 f t) ∈ polys (3 * 2 ^ h + 3) := by
      have kids : ∀ T : ℕ → TCell G,
          ‖∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0‖
            ≤ ∑ _j : Fin 2, B := by
        intro T
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        split_ifs
        · exact hf _
        · simpa using hB
      refine polys_mono ?_ ((visits_poly hP s (List.range' (2 ^ h) (2 ^ h)) kids).1 t.tree)
      rw [List.length_range']
      omega
    exact coeffs mem fun r p hr hp => (bounds r p hr hp).1 t
  · exact coeffs (root_mem hP s none hf le_rfl) fun r p hr hp => (bounds r p hr hp).2.1
  · exact coeffs (root_mem hP s (some false) hf le_rfl) fun r p hr hp => (bounds r p hr hp).2.2.1

end StageB
end ArwLongrange
