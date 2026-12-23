/-
The orthogonality estimate: summation by parts on a square for the ordinary test.

The square is a product of two integer intervals. A sum of differences along one direction is a
boundary sum. This gives the two orthogonalities (solenoidal against gradient, dual gradient against
gradient) with an error of the order of the side, and it collects the half-edges at the vertices
into edges with an error of the same order.
-/
import FinalRotors.I1

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace I1a

/-- The lattice points of the rectangle `[a₀, b₀) × [a₁, b₁)`. -/
noncomputable def rect (a b : Fin 2 → ℤ) : Finset Z2 :=
  (Finset.Ico (a 0) (b 0) ×ˢ Finset.Ico (a 1) (b 1)).image fun p => ![p.1, p.2]

lemma mem_rect {a b : Fin 2 → ℤ} {x : Z2} : x ∈ rect a b ↔ ∀ i, a i ≤ x i ∧ x i < b i := by
  unfold rect
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    fin_cases i
    · simpa using hp.1
    · simpa using hp.2
  · intro h
    refine ⟨(x 0, x 1), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨h 0, h 1⟩
    · funext i
      fin_cases i <;> rfl

/-- The points which occur after one step from the rectangle. -/
def Near (a b : Fin 2 → ℤ) (y : Z2) : Prop := ∀ i, a i - 1 ≤ y i ∧ y i ≤ b i

/-- The points on which the fields are controlled. -/
def Good (a b : Fin 2 → ℤ) (y : Z2) : Prop := ∀ i, a i - 2 ≤ y i ∧ y i ≤ b i + 1

lemma unit_apply (i j : Fin 2) : unitStep i j = if j = i then 1 else 0 := by
  unfold unitStep
  rw [Pi.single_apply]

lemma near_of_mem {a b : Fin 2 → ℤ} {x : Z2} (hx : x ∈ rect a b) : Near a b x := by
  intro i
  have := mem_rect.1 hx i
  omega

lemma near_add {a b : Fin 2 → ℤ} {x : Z2} (hx : x ∈ rect a b) (j : Fin 2) :
    Near a b (x + unitStep j) := by
  intro i
  have := mem_rect.1 hx i
  rw [Pi.add_apply, unit_apply]
  split <;> omega

lemma near_add_add {a b : Fin 2 → ℤ} {x : Z2} (hx : x ∈ rect a b) :
    Near a b (x + unitStep 0 + unitStep 1) := by
  intro i
  have := mem_rect.1 hx i
  rw [Pi.add_apply, Pi.add_apply, unit_apply, unit_apply]
  fin_cases i <;> simp at this ⊢ <;> omega

lemma good_of_near {a b : Fin 2 → ℤ} {y : Z2} (h : Near a b y) : Good a b y := by
  intro i
  have := h i
  omega

lemma good_sub {a b : Fin 2 → ℤ} {y : Z2} (h : Near a b y) (j : Fin 2) :
    Good a b (y - unitStep j) := by
  intro i
  have := h i
  rw [Pi.sub_apply, unit_apply]
  split <;> omega

lemma sum_Ico_tel (f : ℤ → ℝ) {m n : ℤ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) = f n - f m := by
  induction n, h using Int.le_induction with
  | base => simp
  | succ n hn ih =>
      have e : Finset.Ico m (n + 1) = insert n (Finset.Ico m n) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [e, Finset.sum_insert (by simp), ih]
      ring

lemma sum_rect (a b : Fin 2 → ℤ) (f : Z2 → ℝ) :
    ∑ x ∈ rect a b, f x
      = ∑ m ∈ Finset.Ico (a 0) (b 0), ∑ n ∈ Finset.Ico (a 1) (b 1), f ![m, n] := by
  unfold rect
  rw [Finset.sum_image, Finset.sum_product]
  rintro ⟨p, p'⟩ _ ⟨q, q'⟩ _ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  rw [h0, h1]

/-- A sum of differences along one direction is a boundary sum. -/
lemma tel {a b : Fin 2 → ℤ} {L S : ℝ} (hab : ∀ i, a i ≤ b i) (hside : ∀ i, ((b i - a i : ℤ) : ℝ) ≤ 2 * L)
    (i : Fin 2) (G : Z2 → ℝ) (hG : ∀ y, Near a b y → |G y| ≤ S) (hS : 0 ≤ S) :
    |∑ x ∈ rect a b, (G (x + unitStep i) - G x)| ≤ 4 * L * S := by
  have key : ∀ (s t : ℤ) (f g : ℤ → ℝ), s ≤ t → ((t - s : ℤ) : ℝ) ≤ 2 * L →
      (∀ k ∈ Finset.Ico s t, |f k| ≤ S) → (∀ k ∈ Finset.Ico s t, |g k| ≤ S) →
      |∑ k ∈ Finset.Ico s t, (f k - g k)| ≤ 4 * L * S := by
    intro s t f g hst hlen hf hg
    have h1 : |∑ k ∈ Finset.Ico s t, (f k - g k)| ≤ ∑ _k ∈ Finset.Ico s t, 2 * S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have := abs_sub (f k) (g k)
      linarith [hf k hk, hg k hk]
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul] at h1
    have h2 : (((t - s).toNat : ℕ) : ℝ) = ((t - s : ℤ) : ℝ) := by
      have : (((t - s).toNat : ℕ) : ℤ) = t - s := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [h2] at h1
    nlinarith
  rw [sum_rect]
  have hn : ∀ m n : ℤ, a 0 - 1 ≤ m → m ≤ b 0 → a 1 - 1 ≤ n → n ≤ b 1 → |G ![m, n]| ≤ S := by
    intro m n h1 h2 h3 h4
    refine hG _ fun j => ?_
    fin_cases j
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  have h0 := hab 0
  have h1 := hab 1
  fin_cases i
  · have e : ∀ m n : ℤ, (![m, n] : Z2) + unitStep 0 = ![m + 1, n] := by
      intro m n
      funext j
      fin_cases j <;> simp [unit_apply]
    simp only [Fin.zero_eta, e]
    rw [Finset.sum_comm]
    have t : ∀ n : ℤ, ∑ m ∈ Finset.Ico (a 0) (b 0), (G ![m + 1, n] - G ![m, n])
        = G ![b 0, n] - G ![a 0, n] := fun n => sum_Ico_tel (fun m => G ![m, n]) h0
    simp only [t]
    refine key _ _ _ _ h1 (hside 1) (fun n hn' => ?_) (fun n hn' => ?_)
    · rw [Finset.mem_Ico] at hn'
      exact hn _ _ (by omega) le_rfl (by omega) (by omega)
    · rw [Finset.mem_Ico] at hn'
      exact hn _ _ (by omega) (by omega) (by omega) (by omega)
  · have e : ∀ m n : ℤ, (![m, n] : Z2) + unitStep 1 = ![m, n + 1] := by
      intro m n
      funext j
      fin_cases j <;> simp [unit_apply]
    simp only [Fin.mk_one, e]
    have t : ∀ m : ℤ, ∑ n ∈ Finset.Ico (a 1) (b 1), (G ![m, n + 1] - G ![m, n])
        = G ![m, b 1] - G ![m, a 1] := fun m => sum_Ico_tel (fun n => G ![m, n]) h1
    simp only [t]
    refine key _ _ _ _ h0 (hside 0) (fun m hm => ?_) (fun m hm => ?_)
    · rw [Finset.mem_Ico] at hm
      exact hn _ _ (by omega) (by omega) (by omega) le_rfl
    · rw [Finset.mem_Ico] at hm
      exact hn _ _ (by omega) (by omega) (by omega) (by omega)

/-- The two directions together. -/
lemma tel_two {a b : Fin 2 → ℤ} {L S : ℝ} (hab : ∀ i, a i ≤ b i)
    (hside : ∀ i, ((b i - a i : ℤ) : ℝ) ≤ 2 * L) (G : Fin 2 → Z2 → ℝ)
    (hG : ∀ i y, Near a b y → |G i y| ≤ S) (hS : 0 ≤ S) :
    |∑ x ∈ rect a b, ∑ i, (G i (x + unitStep i) - G i x)| ≤ 8 * L * S := by
  rw [Finset.sum_comm, Fin.sum_univ_two]
  have h0 := tel hab hside 0 (G 0) (hG 0) hS
  have h1 := tel hab hside 1 (G 1) (hG 1) hS
  refine (abs_add_le _ _).trans ?_
  linarith

/-- A solenoidal field against a gradient. -/
lemma sol_grad {a b : Fin 2 → ℤ} {L P Φ : ℝ} (hab : ∀ i, a i ≤ b i)
    (hside : ∀ i, ((b i - a i : ℤ) : ℝ) ≤ 2 * L) (E : Fin 2 → Z2 → ℝ) (φ : Z2 → ℝ)
    (hdiv : ∀ x ∈ rect a b, divg E x = 0) (hE : ∀ i y, Good a b y → |E i y| ≤ P)
    (hφ : ∀ y, Near a b y → |φ y| ≤ Φ) (hP : 0 ≤ P) (hΦ : 0 ≤ Φ) :
    |∑ x ∈ rect a b, ∑ i, E i x * (φ (x + unitStep i) - φ x)| ≤ 8 * L * (P * Φ) := by
  obtain ⟨G, hG⟩ : ∃ G : Fin 2 → Z2 → ℝ, ∀ i y, G i y = E i (y - unitStep i) * φ y :=
    ⟨_, fun _ _ => rfl⟩
  have e : ∑ x ∈ rect a b, ∑ i, E i x * (φ (x + unitStep i) - φ x)
      = ∑ x ∈ rect a b, ∑ i, (G i (x + unitStep i) - G i x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := hdiv x hx
    unfold divg at h
    rw [Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, hG, add_sub_cancel_right]
    linear_combination (-(φ x)) * h
  rw [e]
  refine tel_two hab hside G (fun i y hy => ?_) (mul_nonneg hP hΦ)
  rw [hG]
  rw [abs_mul]
  exact mul_le_mul (hE i _ (good_sub hy i)) (hφ y hy) (abs_nonneg _) hP

/-- The dual gradient of a stream `F` against a field without curl. -/
lemma rot_grad {a b : Fin 2 → ℤ} {L Φ A : ℝ} (hab : ∀ i, a i ≤ b i)
    (hside : ∀ i, ((b i - a i : ℤ) : ℝ) ≤ 2 * L) (F : Z2 → ℝ) (α : Fin 2 → Z2 → ℝ)
    (hcurl : ∀ x ∈ rect a b, α 0 x + α 1 (x + unitStep 0) = α 1 x + α 0 (x + unitStep 1))
    (hF : ∀ y, |F y| ≤ Φ) (hα : ∀ i y, Near a b y → |α i y| ≤ A) (hΦ : 0 ≤ Φ) (hA : 0 ≤ A) :
    |∑ x ∈ rect a b, ((F x - F (x - unitStep 1)) * α 0 x + (F (x - unitStep 0) - F x) * α 1 x)|
      ≤ 8 * L * (Φ * A) := by
  have e : ∑ x ∈ rect a b, ((F x - F (x - unitStep 1)) * α 0 x + (F (x - unitStep 0) - F x) * α 1 x)
      = ∑ x ∈ rect a b, ((fun y => F (y - unitStep 1) * α 0 y) (x + unitStep 1)
            - (fun y => F (y - unitStep 1) * α 0 y) x)
        - ∑ x ∈ rect a b, ((fun y => F (y - unitStep 0) * α 1 y) (x + unitStep 0)
            - (fun y => F (y - unitStep 0) * α 1 y) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := hcurl x hx
    simp only [add_sub_cancel_right]
    linear_combination (F x) * h
  rw [e]
  have h1 := tel hab hside 1 (fun y => F (y - unitStep 1) * α 0 y) (S := Φ * A) (fun y hy => by
    rw [abs_mul]
    exact mul_le_mul (hF _) (hα 0 y hy) (abs_nonneg _) hΦ) (mul_nonneg hΦ hA)
  have h0 := tel hab hside 0 (fun y => F (y - unitStep 0) * α 1 y) (S := Φ * A) (fun y hy => by
    rw [abs_mul]
    exact mul_le_mul (hF _) (hα 1 y hy) (abs_nonneg _) hΦ) (mul_nonneg hΦ hA)
  refine (abs_sub _ _).trans ?_
  linarith

/-- The difference along an edge of a function on half-edges: the two halves of the edge. -/
def join (W : Z2 → Fin 4 → ℝ) : Fin 2 → Z2 → ℝ :=
  fun i x => if i = 0 then W x 0 - W (x + unitStep 0) 2 else W x 1 - W (x + unitStep 1) 3

/-- Half-edges collected into edges, up to a boundary sum. -/
lemma collect {a b : Fin 2 → ℤ} {L P R : ℝ} (hab : ∀ i, a i ≤ b i)
    (hside : ∀ i, ((b i - a i : ℤ) : ℝ) ≤ 2 * L) (Z : Fin 2 → Z2 → ℝ) (W : Z2 → Fin 4 → ℝ)
    (hZ : ∀ i y, Good a b y → |Z i y| ≤ P) (hW : ∀ y d, Near a b y → |W y d| ≤ R)
    (hP : 0 ≤ P) (hR : 0 ≤ R) :
    |∑ x ∈ rect a b, ∑ d : Fin 4, stepVal Z x d * W x d
        - ∑ x ∈ rect a b, ∑ i, Z i x * join W i x| ≤ 8 * L * (P * R) := by
  set G : Fin 2 → Z2 → ℝ := fun i y => Z i (y - unitStep i) * W y (if i = 0 then 2 else 3) with hG
  have e : ∑ x ∈ rect a b, ∑ d : Fin 4, stepVal Z x d * W x d
        - ∑ x ∈ rect a b, ∑ i, Z i x * join W i x
      = ∑ x ∈ rect a b, ∑ i, (G i (x + unitStep i) - G i x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have s0 : stepVal Z x 0 = Z 0 x := by simp [stepVal]
    have s1 : stepVal Z x 1 = Z 1 x := by simp [stepVal]
    have s2 : stepVal Z x 2 = -Z 0 (x - unitStep 0) := by simp [stepVal]
    have s3 : stepVal Z x 3 = -Z 1 (x - unitStep 1) := by simp [stepVal]
    have j0 : join W 0 x = W x 0 - W (x + unitStep 0) 2 := by simp [join]
    have j1 : join W 1 x = W x 1 - W (x + unitStep 1) 3 := by simp [join]
    have g0 : ∀ y, G 0 y = Z 0 (y - unitStep 0) * W y 2 := fun y => by simp [hG]
    have g1 : ∀ y, G 1 y = Z 1 (y - unitStep 1) * W y 3 := fun y => by simp [hG]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, s0, s1, s2, s3, j0, j1, g0, g1,
      add_sub_cancel_right]
    ring
  rw [e]
  refine tel_two hab hside _ (fun i y hy => ?_) (mul_nonneg hP hR)
  rw [hG]
  simp only
  rw [abs_mul]
  exact mul_le_mul (hZ i _ (good_sub hy i)) (hW y _ hy) (abs_nonneg _) hP

/-- The lattice points of a square form a rectangle, with sides at most `2 L`, and two more layers
lie in the square of side `L + 4`. -/
lemma square (c : ℂ) {L : ℝ} (hL : 1 ≤ L) (Ω : Finset Z2) (hΩ : (Ω : Set Z2) = boxAt c L) :
    ∃ a b : Fin 2 → ℤ, Ω = rect a b ∧ (∀ i, a i ≤ b i) ∧ (∀ i, ((b i - a i : ℤ) : ℝ) ≤ 2 * L) ∧
      ∀ y, Good a b y → y ∈ boxAt c (L + 4) := by
  set cc : Fin 2 → ℝ := ![c.re, c.im] with hcc
  refine ⟨fun i => ⌈cc i - L / 2⌉, fun i => ⌈cc i + L / 2⌉, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [← Finset.mem_coe, hΩ, mem_rect]
    simp only [boxAt, Set.mem_setOf_eq, Fin.forall_fin_two, Int.ceil_le, Int.lt_ceil, hcc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  · intro i
    exact Int.ceil_mono (by linarith)
  · intro i
    have h1 := Int.ceil_lt_add_one (cc i + L / 2)
    have h2 := Int.le_ceil (cc i - L / 2)
    push_cast
    linarith
  · intro y hy
    have key : ∀ i, cc i - (L + 4) / 2 ≤ (y i : ℝ) ∧ (y i : ℝ) < cc i + (L + 4) / 2 := by
      intro i
      obtain ⟨h1, h2⟩ := hy i
      have h3 := Int.le_ceil (cc i - L / 2)
      have h4 := Int.ceil_lt_add_one (cc i + L / 2)
      have h5 : ((⌈cc i - L / 2⌉ : ℤ) : ℝ) - 2 ≤ (y i : ℝ) := by exact_mod_cast h1
      have h6 : (y i : ℝ) ≤ (⌈cc i + L / 2⌉ : ℝ) + 1 := by exact_mod_cast h2
      constructor
      · linarith
      · linarith
    have k0 := key 0
    have k1 := key 1
    simp only [hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k0 k1
    exact ⟨k0.1, k0.2, k1.1, k1.2⟩

lemma stepVal_sub (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal F x d - stepVal G x d = stepVal (fun i y => F i y - G i y) x d := by
  unfold stepVal
  split_ifs <;> ring

lemma sq_le {L P c : ℝ} (hL : 0 ≤ L) (hc : c ≤ 100) : c * L * P ^ 2 ≤ 100 * L * P ^ 2 := by
  gcongr

end I1a

open I1a

theorem i1_dot_holds : i1_dot := by
  refine ⟨100, ?_⟩
  intro q m T R Cst σ C s one lam θ F B X hX c L M hL hM hB hE Ω hΩ
  obtain ⟨a, b, rfl, hab, hside, hbox⟩ := square c hL Ω hΩ
  set Q : ℝ := |C| * ‖toC q‖ ^ 2 with hQ
  set P : ℝ := M + Q with hPdef
  have hQ0 : 0 ≤ Q := mul_nonneg (abs_nonneg _) (by positivity)
  have hP : 0 ≤ P := by rw [hPdef]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hmem : ∀ y, Good a b y → y ∈ B := fun y hy => hB (hbox y hy)
  have hCQ : C * ‖toC q‖ ^ 2 ≤ P := by
    have : C * ‖toC q‖ ^ 2 ≤ Q := by
      rw [hQ]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    rw [hPdef]
    linarith
  have hFs : ∀ p, |F.Fs p| ≤ P := fun p => (F.Fs_bound p).trans hCQ
  have hFp : ∀ p, |F.Fp p| ≤ P := fun p => (F.Fp_bound p).trans hCQ
  have hEP : ∀ i y, Good a b y → |X.E i y| ≤ P := fun i y hy =>
    (hE i y (hbox y hy)).trans (by rw [hPdef]; linarith)
  set α : Fin 2 → Z2 → ℝ := fun i x => X.η i x - X.E i x with hα
  have hαP : ∀ i y, Good a b y → Good a b (y + unitStep i) → |α i y| ≤ 2 * P := by
    intro i y hy hy'
    have h1 : |X.η i y| ≤ 1 / 2 := by
      rcases hX.half i y (hmem y hy) (hmem _ hy') with h | h <;> rw [h] <;> norm_num
    have h2 := hE i y (hbox y hy)
    have h3 := abs_sub (X.η i y) (X.E i y)
    simp only [hα]
    rw [hPdef]
    linarith
  have hgood2 : ∀ y, Near a b y → ∀ i, Good a b (y + unitStep i) := by
    intro y hy i j
    have := hy j
    rw [Pi.add_apply, unit_apply]
    split <;> omega
  have haltP : ∀ i y, |F.alt i y| ≤ 2 * P := by
    intro i y
    refine (abs_sub _ _).trans ?_
    linarith [hFp (y + unitStep i), hFp y]
  have hEtP : ∀ i y, |F.Et i y| ≤ 2 * P := by
    intro i y
    unfold TrialFields.Et
    split_ifs
    · refine (abs_sub _ _).trans ?_
      linarith [hFs y, hFs (y - unitStep 1)]
    · refine (abs_sub _ _).trans ?_
      linarith [hFs (y - unitStep 0), hFs y]
  -- the three orthogonalities
  have hdiv : ∀ x ∈ rect a b, divg X.E x = 0 := by
    intro x hx
    refine hX.solenoidal x (hmem x (good_of_near (near_of_mem hx))) fun d => ?_
    refine hmem _ fun i => ?_
    have := mem_rect.1 hx i
    have hs : -1 ≤ step d i ∧ step d i ≤ 1 := by
      fin_cases d <;> fin_cases i <;> simp [step]
    rw [Pi.add_apply]
    omega
  have I1 := sol_grad hab hside X.E F.Fp hdiv hEP (fun y _ => hFp y) hP hP
  have curl_of : ∀ (g : Z2 → ℝ) (β : Fin 2 → Z2 → ℝ),
      (∀ i x, x ∈ B → x + unitStep i ∈ B → β i x = g (x + unitStep i) - g x) →
      ∀ x ∈ rect a b, β 0 x + β 1 (x + unitStep 0) = β 1 x + β 0 (x + unitStep 1) := by
    intro g β h x hx
    have m0 := hmem _ (good_of_near (near_of_mem hx))
    have m1 := hmem _ (good_of_near (near_add hx 0))
    have m2 := hmem _ (good_of_near (near_add hx 1))
    have m3 := hmem _ (good_of_near (near_add_add hx))
    have e : x + unitStep 1 + unitStep 0 = x + unitStep 0 + unitStep 1 := by abel
    rw [h 0 x m0 m1, h 1 _ m1 m3, h 1 x m0 m2, h 0 _ m2 (e ▸ m3), e]
    ring
  obtain ⟨g, hg⟩ := hX.al_grad
  have I2 := rot_grad hab hside F.Fs α (curl_of g α hg) hFs
    (fun i y hy => hαP i y (good_of_near hy) (hgood2 y hy i)) hP (by linarith)
  have I3 := rot_grad hab hside F.Fs F.alt (curl_of F.Fp F.alt fun _ _ _ _ => rfl) hFs
    (fun i y _ => haltP i y) hP (by linarith)
  -- the boundary terms of the half-edges
  set Z : Fin 2 → Z2 → ℝ := fun i y => X.E i y - F.Et i y with hZ
  set Y : Fin 2 → Z2 → ℝ := fun i y => α i y - F.alt i y with hY
  have hZP : ∀ i y, Good a b y → |Z i y| ≤ 3 * P := by
    intro i y hy
    refine (abs_sub _ _).trans ?_
    linarith [hEP i y hy, hEtP i y]
  have hYP : ∀ i y, Good a b y → Good a b (y + unitStep i) → |Y i y| ≤ 4 * P := by
    intro i y hy hy'
    refine (abs_sub _ _).trans ?_
    linarith [hαP i y hy hy', haltP i y]
  have hWP : ∀ y d, Near a b y → |stepVal Y y d| ≤ 4 * P := by
    intro y d hy
    have h0 : ∀ i, |Y i y| ≤ 4 * P := fun i => hYP i y (good_of_near hy) (hgood2 y hy i)
    have h1 : ∀ i, |Y i (y - unitStep i)| ≤ 4 * P := fun i =>
      hYP i _ (good_sub hy i) (by rw [sub_add_cancel]; exact good_of_near hy)
    unfold stepVal
    split_ifs
    · exact h0 0
    · exact h0 1
    · rw [abs_neg]; exact h1 0
    · rw [abs_neg]; exact h1 1
  have I4 := collect hab hside Z (stepVal Y) hZP hWP (by linarith) (by linarith)
  have hjoin : ∀ x, ∑ i, Z i x * join (stepVal Y) i x = 2 * ∑ i, Z i x * Y i x := by
    intro x
    have j0 : join (stepVal Y) 0 x = 2 * Y 0 x := by
      simp [join, stepVal]; ring
    have j1 : join (stepVal Y) 1 x = 2 * Y 1 x := by
      simp [join, stepVal]; ring
    simp only [Fin.sum_univ_two, j0, j1]
    ring
  simp only [hjoin, ← Finset.mul_sum] at I4
  -- the identity
  have hT : F.TsumF X (rect a b)
      = -(∑ x ∈ rect a b, ∑ d : Fin 4, stepVal Z x d * stepVal Y x d) / 2 := by
    unfold TrialFields.TsumF
    rw [neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [stepVal_sub, stepVal_sub, stepVal_sub, mul_div_assoc]
  have hsplit : ∑ x ∈ rect a b, ∑ i, Z i x * Y i x
      = ∑ x ∈ rect a b, pairingDot X x
        - ∑ x ∈ rect a b, ∑ i, X.E i x * (F.Fp (x + unitStep i) - F.Fp x)
        - ∑ x ∈ rect a b, ((F.Fs x - F.Fs (x - unitStep 1)) * α 0 x
            + (F.Fs (x - unitStep 0) - F.Fs x) * α 1 x)
        + ∑ x ∈ rect a b, ((F.Fs x - F.Fs (x - unitStep 1)) * F.alt 0 x
            + (F.Fs (x - unitStep 0) - F.Fs x) * F.alt 1 x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [pairingDot, Fin.sum_univ_two, hZ, hY, hα, TrialFields.Et, TrialFields.alt]
    ring
  have hfin : |F.TsumF X (rect a b) + ∑ x ∈ rect a b, pairingDot X x| ≤ 88 * L * P ^ 2 := by
    rw [hT]
    rw [abs_le] at I1 I2 I3 I4 ⊢
    obtain ⟨I1a', I1b'⟩ := I1
    obtain ⟨I2a, I2b⟩ := I2
    obtain ⟨I3a, I3b⟩ := I3
    obtain ⟨I4a, I4b⟩ := I4
    constructor <;> nlinarith
  exact hfin.trans ((sq_le hL0 (by norm_num)))

end FinalRotors

#print axioms FinalRotors.i1_dot_holds
