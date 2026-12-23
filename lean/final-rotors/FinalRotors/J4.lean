/-
Symmetry in final rotors: the statements for the bad-site bound, and the proof
`corBad_of` that they give `corBad` of Interfaces.lean.

There are eleven statements `j4_... : Prop`: ten below, and `j4_diskGood`, which is stated and proved in
`J4Good.lean`. None of the ten is proved here. Everything else in this file is proved: it is the choice of the
disk fields and the sums over disks, over index choices and over tiles.

  statement        takes
  j4_diskGood      `j1_unit`, `j1_edge`, `disk_inside`, `disk_arc`
  j4_costNat
  j4_pay
  j4_costTrue
  j4_costRef
  j4_periodCost
  j4_torStack
  j4_periodic
  j4_cover
  j4_tiles
  j4_lossFinite    `weightUpper`

`corBad_of` takes in addition: `diskCount`, `placement`, `j1_true`, `j1_ref`, `j1_marks`, `disk_inside`,
`disk_crossed`, `lemVertex`, `weightLower`, `weightUpper`.

What `placement` needs from the reference fields, `PotBound` and `CycleBound`, is read from `UniformRefs`.
`corBad` allows every `Cst`; the scale 32 does not use it, so the weight lemmas are applied at `Cst = 0`.
-/
import FinalRotors.J3
import FinalRotors.J4Good
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-! ### The notions used by the statements -/

/-- The gradients `ℓ` compatible with `k`. -/
def compatL (k : Z2) : Finset Z2 := Fintype.piFinset fun i => {k i - 1, k i}

/-- The ordinary loss on the edge `e` of a third system with field `E_k + A k` and orientation `h`, against the
reference `(k, ℓ)`. -/
noncomputable def j4cost {q m : Z2} (T : TorusFields q m) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ)
    (k ℓ : Z2) (e : Z2 × Fin 2) : ℝ :=
  (A k e.2 e.1 : ℝ) * ((A k e.2 e.1 : ℝ) - (h e.2 e.1 - etaRef T k ℓ e.2 e.1))

/-- The losses of the third system against all references with current label `k`, over the edges that start
at a site of `W`. -/
noncomputable def j4Phi {q m : Z2} (T : TorusFields q m) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ)
    (k : Z2) (W : Finset Z2) : ℝ :=
  ∑ x ∈ W, ∑ i : Fin 2, ∑ ℓ ∈ compatL k, j4cost T A h k ℓ (x, i)

/-! ### The statements -/

/-- An edge loss is a nonnegative integer. -/
def j4_costNat : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ) (k ℓ : Z2) (e : Z2 × Fin 2),
    Compatible k ℓ → (h e.2 e.1 = 1 / 2 ∨ h e.2 e.1 = -(1 / 2)) → ∃ n : ℕ, j4cost T A h k ℓ e = n

/-- The payment inequality. -/
def j4_pay : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ) (ζ : ℂ) (k ℓ : Z2),
    Compatible k ℓ → ∀ (j : Fin 2) (e : Z2 × Fin 2), (h e.2 e.1 = 1 / 2 ∨ h e.2 e.1 = -(1 / 2)) →
    dAl T ζ k ℓ j e.2 e.1 ≠ 0 → |(A k e.2 e.1 : ℝ)| ≤ j4cost T A h k ℓ e + j4cost T A h k (flipL k ℓ j) e

/-- The phase correction. For the true system the two edges that start at `y` cost at most twice the
ordinary loss at `y`, read at the phase of `y`. -/
def j4_costTrue : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ (lam θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X →
    ∀ y, y ∈ B → (∀ d, y + step d ∈ B) → ∀ k ℓ : Z2, Compatible k ℓ →
      0 ≤ lossF T X lam (zetaAt T lam θ y) y k ℓ ∧
      ∑ i : Fin 2, j4cost T (ATrue T X lam θ) X.η k ℓ (y, i) ≤ 2 * lossF T X lam (zetaAt T lam θ y) y k ℓ

/-- The same for another reference `(k2, ℓ2)` as third system. -/
def j4_costRef : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ (ζ : ℂ) (y k ℓ k2 ℓ2 : Z2), Compatible k ℓ →
    Compatible k2 ℓ2 → 0 ≤ pairF T ζ y k2 ℓ2 k ℓ ∧
      ∑ i : Fin 2, j4cost T (fun k => ARef T k k2) (etaRef T k2 ℓ2) k ℓ (y, i) ≤ 2 * pairF T ζ y k2 ℓ2 k ℓ

/-- The cost per period identity. -/
def j4_periodCost : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ k' ℓ' : Z2), Compatible k ℓ →
    Compatible k' ℓ' → ∑ᶠ x ∈ fund q, pairF T ζ x k ℓ k' ℓ'
      = (((k 0 - k' 0) * (ℓ 0 - ℓ' 0) + (k 1 - k' 1) * (ℓ 1 - ℓ' 1) : ℤ) : ℝ)

/-- The stack cost identity on the torus. -/
def j4_torStack : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T), 0 < ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ k' ℓ' : Z2),
    Compatible k ℓ → Compatible k' ℓ' → ∑ᶠ x ∈ fund q, pairS T R ζ x k ℓ k' ℓ'
      = (((k 0 - k' 0) * (ℓ 0 - ℓ' 0) + (k 1 - k' 1) * (ℓ 1 - ℓ' 1) : ℤ) : ℝ)

/-- The losses between two references are periodic and do not depend on the phase. -/
def j4_periodic : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T) (ζ ζ' : ℂ) (x z k ℓ k' ℓ' : Z2),
    pairF T ζ (x + mulG q z) k ℓ k' ℓ' = pairF T ζ' x k ℓ k' ℓ' ∧
    pairS T R ζ (x + mulG q z) k ℓ k' ℓ' = pairS T R ζ' x k ℓ k' ℓ'

/-- A square of a bounded number of periods costs a bounded number of periods. -/
def j4_cover : Prop :=
  ∀ M : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ q : Z2, 5 ≤ ‖toC q‖ → ∀ (x0 : Z2) (f : Z2 → ℝ), (∀ x, 0 ≤ f x) →
    (∀ x z, f (x + mulG q z) = f x) → ∑ᶠ y ∈ win M q x0, f y ≤ K * ∑ᶠ x ∈ fund q, f x

/-- The tiles: `O(|B|/N)` squares of side `|q|` cover `B`, and their enlargements have
bounded overlap. -/
def j4_tiles : Prop :=
  ∀ M : ℝ, ∃ Kov : ℕ, ∀ q : Z2, 5 ≤ ‖toC q‖ → ∀ (c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∃ Y : Finset Z2,
    (∀ x0 ∈ Y, x0 ∈ boxAt c L) ∧ (∀ x ∈ boxAt c L, ∃ x0 ∈ Y, x ∈ win 1 q x0) ∧
    (Y.card : ℝ) ≤ 16 * (boxAt c L).ncard / NN q ∧ ∀ y : Z2, {x0 | x0 ∈ Y ∧ y ∈ win M q x0}.ncard ≤ Kov

/-- The broad ordinary loss of a finite set is finite, so its `toReal` is the sum. -/
def j4_lossFinite : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (σ : ℝ), 0 < σ → σ ≤ 1 → ∀ (Cst : ℝ) (one : Bool) (lam θ : ℂ) (X : Sys)
    (Ω : Set Z2), Ω.Finite →
    DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω ≠ ⊤

/-! ### Glue: labels, windows, flows -/

lemma mem_compatL {k ℓ : Z2} : ℓ ∈ compatL k ↔ Compatible k ℓ := by
  simp only [compatL, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Compatible]
  exact forall_congr' fun i => by omega

lemma card_compatL (k : Z2) : (compatL k).card ≤ 4 := by
  unfold compatL
  rw [Fintype.card_piFinset, Fin.prod_univ_two]
  exact Nat.mul_le_mul (Finset.card_le_two) (Finset.card_le_two)

lemma compatible_self (k : Z2) : Compatible k k := fun i => Or.inl (sub_self _)

lemma ne_flipL (k ℓ : Z2) (j : Fin 2) : ℓ ≠ flipL k ℓ j := by
  intro h
  have := congrFun h j
  simp only [flipL, Function.update_self] at this
  omega

lemma compatible_flipL {k ℓ : Z2} (h : Compatible k ℓ) (j : Fin 2) : Compatible k (flipL k ℓ j) := by
  intro i
  by_cases hi : i = j
  · subst hi
    simp only [flipL, Function.update_self]
    have := h i
    omega
  · simp only [flipL, Function.update_of_ne hi]
    exact h i

/-- A unit change of the current is a flip with a common compatible gradient, in either order. -/
lemma nbr_label {k0 k1 : Z2} (h : Nbr k0 k1) :
    ∃ ℓ j, Compatible k0 ℓ ∧ Compatible k1 ℓ ∧ flipK k0 ℓ j = k1 := by
  obtain ⟨j, h | h⟩ := h
  · refine ⟨k0, j, compatible_self _, fun i => ?_, ?_⟩
    · subst h
      by_cases hi : i = j
      · subst hi; right; simp [unitStep]
      · left; simp [unitStep, hi]
    · funext i
      subst h
      by_cases hi : i = j
      · subst hi; simp only [flipK, Function.update_self, Pi.add_apply, unitStep, Pi.single_eq_same]; ring
      · simp [flipK, unitStep, hi]
  · refine ⟨k1, j, fun i => ?_, compatible_self _, ?_⟩
    · subst h
      by_cases hi : i = j
      · subst hi; right; simp [unitStep]
      · left; simp [unitStep, hi]
    · funext i
      subst h
      by_cases hi : i = j
      · subst hi; simp only [flipK, Function.update_self, Pi.add_apply, unitStep, Pi.single_eq_same]; ring
      · simp [flipK, unitStep, hi]

/-- `win` as a finset. -/
noncomputable def winF (M : ℝ) (q x0 : Z2) : Finset Z2 :=
  Finset.Icc (fun i => x0 i - ⌊M * ‖toC q‖⌋) (fun i => x0 i + ⌊M * ‖toC q‖⌋)

lemma mem_winF {M : ℝ} {q x0 y : Z2} : y ∈ winF M q x0 ↔ y ∈ win M q x0 := by
  simp only [winF, Finset.mem_Icc, Pi.le_def, ← forall_and, win, Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  have h1 : x0 i - ⌊M * ‖toC q‖⌋ ≤ y i ↔ (x0 i : ℝ) - y i ≤ M * ‖toC q‖ := by
    rw [sub_le_comm, Int.le_floor]; push_cast; rfl
  have h2 : y i ≤ x0 i + ⌊M * ‖toC q‖⌋ ↔ (y i : ℝ) - x0 i ≤ M * ‖toC q‖ := by
    rw [← sub_le_iff_le_add', Int.le_floor]; push_cast; rfl
  rw [h1, h2, abs_sub_le_iff, and_comm]

lemma winF_mono {M M' : ℝ} (h : M ≤ M') (q x0 : Z2) : winF M q x0 ⊆ winF M' q x0 := by
  intro y hy
  rw [mem_winF] at hy ⊢
  exact fun i => (hy i).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma E_sub {q m : Z2} (T : TorusFields q m) (ζ ζ' : ℂ) (k k' : Z2) (i : Fin 2) (x : Z2) :
    T.E ζ k' i x - T.E ζ k i x = T.E ζ' k' i x - T.E ζ' k i x := by
  simp only [TorusFields.E, constField, sub_div]
  split_ifs <;> simp only [Complex.sub_re, Complex.sub_im] <;> ring

/-- The difference of two reference currents is an integer. -/
lemma E_int {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k k' : Z2) (i : Fin 2) (x : Z2) :
    ∃ n : ℤ, T.E ζ k' i x - T.E ζ k i x = n := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := T.E0_class k x
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := T.E0_class k' x
  simp only [Complex.add_re, Complex.add_im, sub_div, Complex.sub_re, Complex.sub_im] at ha hb ha' hb'
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · refine ⟨a' - a, ?_⟩
    simp only [TorusFields.E, constField, sub_div, Complex.sub_re, if_true]
    push_cast; linarith
  · refine ⟨b' - b, ?_⟩
    simp only [TorusFields.E, constField, sub_div, Complex.sub_im, one_ne_zero, if_false]
    push_cast; linarith

lemma CtOf_cast {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k k' : Z2) (i : Fin 2) (x : Z2) :
    (CtOf T k k' i x : ℝ) = T.E ζ k' i x - T.E ζ k i x := by
  obtain ⟨n, hn⟩ := E_int T 0 k k' i x
  rw [E_sub T ζ 0, CtOf, hn, round_intCast]

lemma flow_cast {F : Fin 2 → Z2 → ℤ} {G : Fin 2 → Z2 → ℝ} (h : ∀ i x, (F i x : ℝ) = G i x) (x : Z2)
    (d : Fin 4) : (flowZ F x d : ℝ) = stepVal G x d := by
  unfold flowZ stepVal
  split_ifs <;> simp [h]

lemma stepVal_sub_fields (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => F i y - G i y) x d = stepVal F x d - stepVal G x d := by
  unfold stepVal
  split_ifs <;> ring

lemma HasDirIn_mono {S S' : Set Z2} (h : S' ⊆ S) {F : Fin 2 → Z2 → ℤ} : HasDirIn S' F → HasDirIn S F :=
  fun ⟨n, l, hl, hs⟩ => ⟨n, l, fun i => h (hl i), hs⟩

lemma J4Third.mono {q m : Z2} {T : TorusFields q m} {S S' : Set Z2} {A : Z2 → Fin 2 → Z2 → ℤ}
    {h : Fin 2 → Z2 → ℝ} (H : J4Third T S A h) (hs : S' ⊆ S) : J4Third T S' A h :=
  ⟨fun i x hx => H.half i x (hs hx), fun k k' i x hx hx' => H.change k k' i x (hs hx) (hs hx'),
    fun k v hv => H.sol k v (hs hv), fun k hd => H.acyc k (HasDirIn_mono hs hd)⟩

/-! ### Glue: the two kinds of third system -/

lemma thirdTrue_of (h1 : j1_true) {q m : Z2} (T : TorusFields q m) (hq : 0 < ‖toC q‖) (lam θ : ℂ) (B : Set Z2)
    (X : Sys) (hX : IsSystem B lam θ X) (p p' : Z2) (hb : ∀ v ∈ Set.Icc p p', v ∈ B ∧ ∀ d, v + step d ∈ B) :
    J4Third T (Set.Icc p p') (ATrue T X lam θ) X.η := by
  have H := h1 q m T hq lam θ B X hX p p' hb
  have hstep : ∀ i : Fin 2, ∃ d : Fin 4, step d = unitStep i := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩]
  have hB : ∀ i x, x ∈ Set.Icc p p' → x ∈ B ∧ x + unitStep i ∈ B := by
    intro i x hx
    obtain ⟨d, hd⟩ := hstep i
    exact ⟨(hb x hx).1, hd ▸ (hb x hx).2 d⟩
  refine ⟨fun i x hx => hX.half i x (hB i x hx).1 (hB i x hx).2, fun k k' i x hx _ => ?_,
    fun k => (H k).2.2.1, fun k => (H k).2.2.2⟩
  have a := (H k).1 i x (hB i x hx).1 (hB i x hx).2
  have b := (H k').1 i x (hB i x hx).1 (hB i x hx).2
  have c := CtOf_cast T (zetaAt T lam θ x) k k' i x
  have : ((ATrue T X lam θ k i x - ATrue T X lam θ k' i x : ℤ) : ℝ) = (CtOf T k k' i x : ℝ) := by
    push_cast; rw [a, b, c]; ring
  exact_mod_cast this

lemma thirdRef_of (h1 : j1_ref) {q m : Z2} (T : TorusFields q m) (hq : 0 < ‖toC q‖) (k2 ℓ2 : Z2)
    (hc : Compatible k2 ℓ2) (S : Set Z2) : J4Third T S (fun k => ARef T k k2) (etaRef T k2 ℓ2) := by
  refine ⟨fun i x _ => T.half k2 ℓ2 hc i x, fun k k' i x _ _ => ?_, fun k v _ => (h1 q m T hq k k2).2.1 v,
    fun k hd => (h1 q m T hq k k2).2.2 (HasDirIn_mono (Set.subset_univ _) hd)⟩
  have a := (h1 q m T hq k k2).1 0 i x
  have b := (h1 q m T hq k' k2).1 0 i x
  have c := CtOf_cast T 0 k k' i x
  have : ((ARef T k k2 i x - ARef T k' k2 i x : ℤ) : ℝ) = (CtOf T k k' i x : ℝ) := by
    push_cast; rw [a, b, c]; ring
  exact_mod_cast this

/-- The stack loss between two references is a nonnegative integer (the vertex lemma). -/
lemma stackNat_of (hv : lemVertex) {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (ζ : ℂ)
    (x k ℓ k' ℓ' : Z2) : ∃ n : ℕ, pairS T R ζ x k ℓ k' ℓ' = n := by
  obtain ⟨C, -, H⟩ := hv
  have hA : ∀ d, stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d = (flowZ (CtOf T k' k) x d : ℝ) := fun d => by
    rw [flow_cast (fun i y => CtOf_cast T ζ k' k i y) x d, stepVal_sub_fields]
  have hdiv : ∀ a : Z2, ∑ d : Fin 4, stepVal (T.E ζ a) x d = 0 := by
    intro a
    have h0 := T.E0_div a x
    have : ∑ d : Fin 4, stepVal (T.E ζ a) x d = divg (T.E0 a) x := by
      simp [Fin.sum_univ_four, divg, Fin.sum_univ_two, stepVal, TorusFields.E, constField]
      ring
    rw [this, h0]
  have hsum : ∑ d : Fin 4, flowZ (CtOf T k' k) x d = 0 := by
    have : ((∑ d : Fin 4, flowZ (CtOf T k' k) x d : ℤ) : ℝ) = 0 := by
      push_cast
      simp only [← hA, Finset.sum_sub_distrib, hdiv, sub_self]
    exact_mod_cast this
  exact (H (R.Ta k ℓ x) (R.Ta k' ℓ' x) (stepVal (T.E ζ k) x) (stepVal (T.E ζ k') x)
    (flowZ (CtOf T k' k) x) hA hsum).1

/-! ### Glue: one disk -/

lemma j4cost_nonneg (hn : j4_costNat) {q m : Z2} {T : TorusFields q m} {S : Set Z2} {A : Z2 → Fin 2 → Z2 → ℤ}
    {h : Fin 2 → Z2 → ℝ} (H : J4Third T S A h) {k ℓ : Z2} (hc : Compatible k ℓ) {x : Z2} (hx : x ∈ S)
    (i : Fin 2) : 0 ≤ j4cost T A h k ℓ (x, i) := by
  obtain ⟨n, e⟩ := hn q m T A h k ℓ (x, i) hc (H.half i x hx)
  rw [e]; exact Nat.cast_nonneg _

lemma j4Phi_mono (hn : j4_costNat) {q m : Z2} {T : TorusFields q m} {S : Set Z2} {A : Z2 → Fin 2 → Z2 → ℤ}
    {h : Fin 2 → Z2 → ℝ} (H : J4Third T S A h) (k : Z2) {W W' : Finset Z2} (hW : W ⊆ W') (hS : ↑W' ⊆ S) :
    j4Phi T A h k W ≤ j4Phi T A h k W' :=
  Finset.sum_le_sum_of_subset_of_nonneg hW fun x hx _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun ℓ hℓ => j4cost_nonneg hn H (mem_compatL.1 hℓ) (hS hx) i

lemma j4Phi_nonneg (hn : j4_costNat) {q m : Z2} {T : TorusFields q m} {S : Set Z2} {A : Z2 → Fin 2 → Z2 → ℤ}
    {h : Fin 2 → Z2 → ℝ} (H : J4Third T S A h) (k : Z2) {W : Finset Z2} (hS : ↑W ⊆ S) : 0 ≤ j4Phi T A h k W :=
  Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun ℓ hℓ => j4cost_nonneg hn H (mem_compatL.1 hℓ) (hS hx) i

/-- The disk lemma on one placed disk: the marks are paid by the losses against `k0` and `k1`. -/
lemma disk_le (hcount : diskCount) (hpay : j4_pay) (hn : j4_costNat) (hin : disk_inside) (hcr : disk_crossed)
    {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ) (P : Placed)
    (k0 k1 ℓ : Z2) (hℓ0 : Compatible k0 ℓ) (hℓ1 : Compatible k1 ℓ)
    (hG : (diskOf P T A h k0 k1 ℓ).Good) (H : J4Third T (Set.Icc P.p P.q) A h)
    (hcross : ∀ e ∈ P.data.crossed, ∃ j, dAl T ζ k0 ℓ j e.2 e.1 ≠ 0) :
    ((diskOf P T A h k0 k1 ℓ).marks.card : ℝ)
      ≤ 57 * (j4Phi T A h k0 (Finset.Icc P.p P.q) + j4Phi T A h k1 (Finset.Icc P.p P.q)) := by
  set X := diskOf P T A h k0 k1 ℓ with hX
  have hW : ∀ x ∈ Finset.Icc P.p P.q, x ∈ Set.Icc P.p P.q := fun x hx => Finset.mem_Icc.1 hx
  have hbox : ∀ e, X.meets e → e.1 ∈ Finset.Icc P.p P.q := by
    intro e he
    have hi : ∀ v ∈ X.inside, P.p + unitStep 0 + unitStep 1 ≤ v ∧ v ≤ P.q - unitStep 0 - unitStep 1 :=
      fun v hv => hin X hG hv
    rw [Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
    intro i
    rcases he with he | he <;> obtain ⟨a, b⟩ := hi _ he <;> have a := a i <;> have b := b i <;>
      obtain ⟨e1, j⟩ := e <;> fin_cases i <;> fin_cases j <;> simp [unitStep] at a b ⊢ <;> omega
  have hcost : ∀ (k ℓ' : Z2), Compatible k ℓ' → ∀ e : Z2 × Fin 2, e.1 ∈ Finset.Icc P.p P.q →
      0 ≤ j4cost T A h k ℓ' e := fun k ℓ' hc e he => j4cost_nonneg hn H hc (hW _ he) e.2
  set f : Z2 → Z2 × Fin 2 → ℝ := fun k e => ∑ ℓ' ∈ compatL k, j4cost T A h k ℓ' e with hf
  have hfnn : ∀ k, ∀ e : Z2 × Fin 2, e.1 ∈ Finset.Icc P.p P.q → 0 ≤ f k e := fun k e he =>
    Finset.sum_nonneg fun ℓ' hℓ' => hcost k ℓ' (mem_compatL.1 hℓ') e he
  have hΦ : ∀ k, j4Phi T A h k (Finset.Icc P.p P.q)
      = ∑ e ∈ Finset.Icc P.p P.q ×ˢ (Finset.univ : Finset (Fin 2)), f k e := by
    intro k
    rw [Finset.sum_product]
    rfl
  have hsub : ∀ s : Finset (Z2 × Fin 2), (∀ e ∈ s, X.meets e) → ∀ k,
      ∑ e ∈ s, f k e ≤ j4Phi T A h k (Finset.Icc P.p P.q) := by
    intro s hs k
    rw [hΦ]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => ?_
    · exact Finset.mem_product.2 ⟨hbox e (hs e he), Finset.mem_univ _⟩
    · exact hfnn k e (Finset.mem_product.1 he).1
  have hcm : ∀ e ∈ X.crossed, X.meets e := by
    intro e he
    have := (hcr X e).1 he
    unfold DiskData.meets
    by_contra hc
    rw [not_or] at hc
    exact this (iff_of_false hc.1 hc.2)
  have hB : (X.B : ℝ) ≤ j4Phi T A h k0 (Finset.Icc P.p P.q) := by
    refine le_trans ?_ (hsub X.crossed hcm k0)
    unfold DiskData.B
    push_cast
    refine Finset.sum_le_sum fun e he => ?_
    have hm := hcm e he
    obtain ⟨j, hj⟩ := hcross e he
    have h2 := hpay q m T A h ζ k0 ℓ hℓ0 j e (H.half _ _ (hW _ (hbox e hm))) hj
    refine h2.trans ?_
    have hsubset : ({ℓ, flipL k0 ℓ j} : Finset Z2) ⊆ compatL k0 := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact mem_compatL.2 hℓ0
      · rw [Finset.mem_singleton.1 ha]; exact mem_compatL.2 (compatible_flipL hℓ0 j)
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ' => j4cost T A h k0 ℓ' e) hsubset
      (fun a ha _ => hcost k0 a (mem_compatL.1 ha) e (hbox e hm))
    rwa [Finset.sum_pair (ne_flipL k0 ℓ j)] at this
  have hmm : ∀ e ∈ X.meeting, X.meets e := by
    intro e he
    classical
    exact (Finset.mem_filter.1 he).2
  have hd : ∀ (k ℓ' : Z2), Compatible k ℓ' → ∀ e : Z2 × Fin 2, e.1 ∈ Finset.Icc P.p P.q →
      (dOf (A k) h (etaRef T k ℓ') e : ℝ) = j4cost T A h k ℓ' e := by
    intro k ℓ' hc e he
    obtain ⟨n, hn'⟩ := hn q m T A h k ℓ' e hc (H.half _ _ (hW _ he))
    have : dOf (A k) h (etaRef T k ℓ') e = n := by
      show (round (j4cost T A h k ℓ' e)).toNat = n
      rw [hn', round_natCast, Int.toNat_natCast]
    rw [this, hn']
  have hD : (X.Dstar : ℝ)
      ≤ j4Phi T A h k0 (Finset.Icc P.p P.q) + j4Phi T A h k1 (Finset.Icc P.p P.q) := by
    refine le_trans ?_ (add_le_add (hsub X.meeting hmm k0) (hsub X.meeting hmm k1))
    rw [← Finset.sum_add_distrib]
    unfold DiskData.Dstar
    push_cast
    refine Finset.sum_le_sum fun e he => ?_
    have hm := hbox e (hmm e he)
    have h0 : (X.d0 e : ℝ) = j4cost T A h k0 ℓ e := hd k0 ℓ hℓ0 e hm
    have h1 : (X.d1 e : ℝ) = j4cost T A h k1 ℓ e := hd k1 ℓ hℓ1 e hm
    rw [h0, h1]
    exact add_le_add
      (Finset.single_le_sum (f := fun ℓ' => j4cost T A h k0 ℓ' e)
        (fun a ha => hcost k0 a (mem_compatL.1 ha) e hm) (mem_compatL.2 hℓ0))
      (Finset.single_le_sum (f := fun ℓ' => j4cost T A h k1 ℓ' e)
        (fun a ha => hcost k1 a (mem_compatL.1 ha) e hm) (mem_compatL.2 hℓ1))
  have hm := hcount X hG
  have hm' : (X.marks.card : ℝ) ≤ 45 * (X.B : ℝ) + 12 * (X.Dstar : ℝ) := by exact_mod_cast hm
  have n0 := j4Phi_nonneg hn H k0 (W := Finset.Icc P.p P.q) (by rw [Finset.coe_Icc])
  have n1 := j4Phi_nonneg hn H k1 (W := Finset.Icc P.p P.q) (by rw [Finset.coe_Icc])
  linarith

/-! ### Glue: one choice of indices in one tile -/

lemma flowZ_meets (X : DiskData) (G : Fin 2 → Z2 → ℤ) (hG : ∀ e, X.meets e → G e.2 e.1 = X.C e.2 e.1)
    {x : Z2} (hx : x ∈ X.inside) (d : Fin 4) : flowZ G x d = flowZ X.C x d := by
  have hm : X.meets (edgeOf x d) := by
    unfold edgeOf DiskData.meets
    split_ifs
    · exact Or.inl hx
    · exact Or.inl hx
    · exact Or.inr (by simpa using hx)
    · exact Or.inr (by simpa using hx)
  have := hG _ hm
  revert this
  unfold flowZ edgeOf
  split_ifs <;> intro this <;> simp_all

open Classical in
/-- The marks of one unit change against one third system, in a tile: a bounded number of disks
. `N` and `M` depend only on the bound of the uniform bounds. -/
lemma index_le (hplace : placement) (hgood : j4_diskGood) (hcount : diskCount) (hpay : j4_pay)
    (hn : j4_costNat) (hin : disk_inside) (hcr : disk_crossed) (hmk : j1_marks) (Cu : ℝ) (hCu : 0 ≤ Cu) :
    ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → PotBound Cu T →
      CycleBound Cu T → ∀ (ζ : ℂ) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ) (k0 k1 x0 : Z2), Nbr k0 k1 →
      J4Third T (↑(winF M q x0)) A h →
      (((winF 1 q x0).filter fun x => Marked (fun d => (flowZ (CtOf T k0 k1) x d : ℝ))
          (fun d => (flowZ (A k0) x d : ℝ))).card : ℝ)
        ≤ N * (57 * (j4Phi T A h k0 (winF M q x0) + j4Phi T A h k1 (winF M q x0))) := by
  obtain ⟨N, M, H⟩ := hplace Cu Cu 1 hCu hCu zero_le_one
  refine ⟨N, max M 0, le_max_right _ _, fun q m T h5 hpot hcyc ζ A h k0 k1 x0 hnbr h3 => ?_⟩
  have hq : 0 < ‖toC q‖ := by linarith
  obtain ⟨ℓ, j, hℓ0, hℓ1, hflip⟩ := nbr_label hnbr
  obtain ⟨Ct, hCt, -, hP⟩ := H q m T h5 hpot hcyc ζ k0 ℓ hℓ0 j
  have hCtOf : Ct = CtOf T k0 k1 := by
    funext i x
    have : (Ct i x : ℝ) = (CtOf T k0 k1 i x : ℝ) := by rw [hCt, CtOf_cast T ζ, hflip]
    exact_mod_cast this
  subst hCtOf
  obtain ⟨K, P, hK, hgeom, hbox, hcross, hcov⟩ := hP x0
  have hsub : ∀ i, Finset.Icc (P i).p (P i).q ⊆ winF (max M 0) q x0 := by
    intro i y hy
    have : y ∈ win M q x0 := hbox i (Finset.mem_Icc.1 hy)
    exact winF_mono (le_max_left _ _) q x0 (mem_winF.2 this)
  have h3i : ∀ i, J4Third T (Set.Icc (P i).p (P i).q) A h := fun i => h3.mono (by
    rw [← Finset.coe_Icc]; exact_mod_cast hsub i)
  have hG : ∀ i, (diskOf (P i) T A h k0 k1 ℓ).Good := fun i =>
    hgood q m T hq A h (P i) k0 k1 ℓ hnbr hℓ0 hℓ1 (hgeom i) (h3i i)
  have hcovF : ((winF 1 q x0).filter fun x => Marked (fun d => (flowZ (CtOf T k0 k1) x d : ℝ))
        (fun d => (flowZ (A k0) x d : ℝ)))
      ⊆ Finset.univ.biUnion fun i => (diskOf (P i) T A h k0 k1 ℓ).marks.image (P i).c := by
    intro x hx
    obtain ⟨hxW, hM⟩ := Finset.mem_filter.1 hx
    obtain ⟨d, hd⟩ := hM.1
    have hd' : flowZ (CtOf T k0 k1) x d ≠ 0 := fun h0 => hd (by simp [h0])
    obtain ⟨i, t, ht0, htn, htx⟩ := hcov x (mem_winF.1 hxW) ⟨d, hd'⟩
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨t, ?_, htx⟩⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨ht0, htn⟩, ?_⟩
    refine (hmk _ (hG i) t ht0 htn).2 ?_
    have hin' : (diskOf (P i) T A h k0 k1 ℓ).c t ∈ (diskOf (P i) T A h k0 k1 ℓ).inside :=
      (hgeom i).ends.2.2 t ht0 htn
    have hC : (fun d => (flowZ (diskOf (P i) T A h k0 k1 ℓ).C ((diskOf (P i) T A h k0 k1 ℓ).c t) d : ℝ))
        = fun d => (flowZ (CtOf T k0 k1) x d : ℝ) := by
      funext d
      rw [← flowZ_meets (diskOf (P i) T A h k0 k1 ℓ) (CtOf T k0 k1) (hG i).ctEq hin' d]
      exact congrArg (fun y => (flowZ (CtOf T k0 k1) y d : ℝ)) htx
    have hA : (fun d => (flowZ (diskOf (P i) T A h k0 k1 ℓ).A ((diskOf (P i) T A h k0 k1 ℓ).c t) d : ℝ))
        = fun d => (flowZ (A k0) x d : ℝ) := by
      funext d
      exact congrArg (fun y => (flowZ (A k0) y d : ℝ)) htx
    rw [hC, hA]
    exact hM
  have hdisk : ∀ i, (((diskOf (P i) T A h k0 k1 ℓ).marks.image (P i).c).card : ℝ)
      ≤ 57 * (j4Phi T A h k0 (winF (max M 0) q x0) + j4Phi T A h k1 (winF (max M 0) q x0)) := by
    intro i
    have h1 := disk_le hcount hpay hn hin hcr T ζ A h (P i) k0 k1 ℓ hℓ0 hℓ1 (hG i) (h3i i) (hcross i)
    have h2 := j4Phi_mono hn h3 k0 (hsub i) (le_refl _)
    have h3' := j4Phi_mono hn h3 k1 (hsub i) (le_refl _)
    have h4 : (((diskOf (P i) T A h k0 k1 ℓ).marks.image (P i).c).card : ℝ)
        ≤ ((diskOf (P i) T A h k0 k1 ℓ).marks.card : ℝ) := by exact_mod_cast Finset.card_image_le
    linarith
  have hnn : 0 ≤ 57 * (j4Phi T A h k0 (winF (max M 0) q x0) + j4Phi T A h k1 (winF (max M 0) q x0)) := by
    have a := j4Phi_nonneg hn h3 k0 (le_refl _)
    have b := j4Phi_nonneg hn h3 k1 (le_refl _)
    linarith
  have h1 := (Finset.card_le_card hcovF).trans Finset.card_biUnion_le
  have h2 : (((winF 1 q x0).filter fun x => Marked (fun d => (flowZ (CtOf T k0 k1) x d : ℝ))
        (fun d => (flowZ (A k0) x d : ℝ))).card : ℝ)
      ≤ ∑ i : Fin K, (((diskOf (P i) T A h k0 k1 ℓ).marks.image (P i).c).card : ℝ) := by exact_mod_cast h1
  refine h2.trans ((Finset.sum_le_sum fun i _ => hdisk i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hnn

/-! ### Glue: phases and labels in a tile -/

lemma norm_sub_le_of_win {M : ℝ} {q x0 y : Z2} (hy : y ∈ win M q x0) : ‖toC y - toC x0‖ ≤ 2 * M * ‖toC q‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h0 := hy 0
  have h1 := hy 1
  have e0 : (toC y - toC x0).re = (y 0 : ℝ) - x0 0 := rfl
  have e1 : (toC y - toC x0).im = (y 1 : ℝ) - x0 1 := rfl
  rw [e0, e1]
  linarith

lemma zeta_close {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) (hq : 0 < ‖toC q‖) (he : epsOf lam q m ≤ 2)
    {M : ℝ} (hM : 0 ≤ M) {x0 y : Z2} (hy : y ∈ win M q x0) :
    ‖zetaAt T lam θ y - zetaAt T lam θ x0‖ ≤ 4 * M := by
  have h1 : zetaAt T lam θ y - zetaAt T lam θ x0
      = mu lam q m * (starRingEnd ℂ) ((toC y - toC x0) / toC q) := by
    simp only [zetaAt, Mmap, sub_div, map_sub]; ring
  have h2 : ‖(toC y - toC x0) / toC q‖ ≤ 2 * M := by
    rw [norm_div, div_le_iff₀ hq]; exact norm_sub_le_of_win hy
  rw [h1, norm_mul, RCLike.norm_conj]
  have h3 : ‖mu lam q m‖ ≤ 2 := he
  calc ‖mu lam q m‖ * ‖(toC y - toC x0) / toC q‖ ≤ 2 * (2 * M) :=
        mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)
    _ = 4 * M := by ring

/-- The labels `k` with `|k - kc|₁ ≤ R`. -/
noncomputable def ballF (R : ℕ) (kc : Z2) : Finset Z2 :=
  (Fintype.piFinset fun i => Finset.Icc (kc i - R) (kc i + R)).filter fun k => |k 0 - kc 0| + |k 1 - kc 1| ≤ (R : ℤ)

lemma mem_ballF {R : ℕ} {kc k : Z2} : k ∈ ballF R kc ↔ InBall R kc k := by
  unfold ballF InBall
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have a := abs_nonneg (k 0 - kc 0)
  have b := abs_nonneg (k 1 - kc 1)
  have : |k i - kc i| ≤ (R : ℤ) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> omega
  rw [abs_le] at this
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

lemma card_ballF (R : ℕ) (kc : Z2) : (ballF R kc).card ≤ (2 * R + 1) ^ 2 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_two]
  have : ∀ a : ℤ, (Finset.Icc (a - R) (a + R)).card = 2 * R + 1 := fun a => by
    rw [Int.card_Icc]; omega
  rw [this, this, sq]

/-- The slowly varying phase: the labels of a point of the tile are within `R + 10` of the central label. -/
lemma ball_drift {ζ ζ0 : ℂ} (h : ‖ζ - ζ0‖ ≤ 4) {R : ℕ} {k : Z2} (hk : InBall R (kstar ζ) k) :
    InBall (R + 10) (kstar ζ0) k := by
  have key : ∀ a b : ℝ, |a - b| ≤ 4 → |round a - round b| ≤ (5 : ℤ) := by
    intro a b hab
    have h1 := abs_sub_round a
    have h2 := abs_sub_round b
    have : |((round a - round b : ℤ) : ℝ)| ≤ 5 := by
      push_cast
      rw [abs_le] at h1 h2 hab ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hab.1, hab.2]
    exact_mod_cast this
  have hre : |ζ.re - ζ0.re| ≤ 4 := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h
  have him : |ζ.im - ζ0.im| ≤ 4 := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h
  have a := key _ _ hre
  have b := key _ _ him
  unfold InBall at hk ⊢
  have e0 : kstar ζ 0 = round ζ.re := rfl
  have e1 : kstar ζ 1 = round ζ.im := rfl
  have f0 : kstar ζ0 0 = round ζ0.re := rfl
  have f1 : kstar ζ0 1 = round ζ0.im := rfl
  rw [e0, e1] at hk
  rw [f0, f1]
  have t0 := abs_sub_le (k 0) (round ζ.re) (round ζ0.re)
  have t1 := abs_sub_le (k 1) (round ζ.im) (round ζ0.im)
  push_cast
  omega

/-- The weights at scale 32 in the enlarged tile. -/
lemma weight_exp {ζ ζ0 : ℂ} {D : ℝ} (h : ‖ζ - ζ0‖ ≤ D) {R : ℕ} {k : Z2} (hk : InBall R (kstar ζ0) k) :
    Real.exp (-(((R : ℝ) + 1 + 2 * D) / 32)) ≤ Wtail (1 / 32) ζ (toC k) := by
  unfold Wtail
  refine Real.exp_le_exp.2 ?_
  have hre : |ζ.re - ζ0.re| ≤ D := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h
  have him : |ζ.im - ζ0.im| ≤ D := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h
  have h1 := abs_sub_round ζ0.re
  have h2 := abs_sub_round ζ0.im
  have hk' : |(k 0 : ℝ) - round ζ0.re| + |(k 1 : ℝ) - round ζ0.im| ≤ R := by
    have : |k 0 - round ζ0.re| + |k 1 - round ζ0.im| ≤ (R : ℤ) := hk
    exact_mod_cast this
  have t0 : |(toC k).re - ζ.re| ≤ |(k 0 : ℝ) - round ζ0.re| + 1 / 2 + D := by
    have e : (toC k).re = (k 0 : ℝ) := rfl
    have a := abs_sub_le (k 0 : ℝ) (round ζ0.re) ζ.re
    have b := abs_sub_le (round ζ0.re : ℝ) ζ0.re ζ.re
    rw [abs_sub_comm] at h1 hre
    rw [e]; linarith
  have t1 : |(toC k).im - ζ.im| ≤ |(k 1 : ℝ) - round ζ0.im| + 1 / 2 + D := by
    have e : (toC k).im = (k 1 : ℝ) := rfl
    have a := abs_sub_le (k 1 : ℝ) (round ζ0.im) ζ.im
    have b := abs_sub_le (round ζ0.im : ℝ) ζ0.im ζ.im
    rw [abs_sub_comm] at h2 him
    rw [e]; linarith
  linarith

lemma pair_dot_le (R : ℕ) (kc k k' ℓ ℓ' : Z2) (hk : InBall R kc k) (hk' : InBall R kc k')
    (hℓ : Compatible k ℓ) (hℓ' : Compatible k' ℓ') :
    (((k 0 - k' 0) * (ℓ 0 - ℓ' 0) + (k 1 - k' 1) * (ℓ 1 - ℓ' 1) : ℤ) : ℝ) ≤ 2 * (2 * (R : ℝ) + 1) ^ 2 := by
  have one : ∀ i : Fin 2, (k i - k' i) * (ℓ i - ℓ' i) ≤ (2 * (R : ℤ) + 1) ^ 2 := by
    intro i
    have hi : |k i - kc i| ≤ (R : ℤ) ∧ |k' i - kc i| ≤ (R : ℤ) := by
      unfold InBall at hk hk'
      have a := abs_nonneg (k 0 - kc 0)
      have b := abs_nonneg (k 1 - kc 1)
      have c := abs_nonneg (k' 0 - kc 0)
      have d := abs_nonneg (k' 1 - kc 1)
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> constructor <;> omega
    rw [abs_le, abs_le] at hi
    have a := hℓ i
    have b := hℓ' i
    have x : |k i - k' i| ≤ 2 * (R : ℤ) + 1 := abs_le.2 ⟨by omega, by omega⟩
    have y : |ℓ i - ℓ' i| ≤ 2 * (R : ℤ) + 1 := abs_le.2 ⟨by omega, by omega⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul x y (abs_nonneg _) (by positivity)
  have : (k 0 - k' 0) * (ℓ 0 - ℓ' 0) + (k 1 - k' 1) * (ℓ 1 - ℓ' 1) ≤ 2 * (2 * (R : ℤ) + 1) ^ 2 := by
    have := one 0
    have := one 1
    omega
  exact_mod_cast this

/-! ### The bad-site bound from the statements -/

set_option maxHeartbeats 1000000 in
theorem corBad_of (h_good : j4_diskGood) (h_nat : j4_costNat) (h_pay : j4_pay) (h_true : j4_costTrue)
    (h_ref : j4_costRef) (h_pc : j4_periodCost) (h_ts : j4_torStack) (h_per : j4_periodic) (h_cov : j4_cover)
    (h_tiles : j4_tiles) (h_fin : j4_lossFinite) (h_count : diskCount) (h_place : placement) (h_jt : j1_true)
    (h_jr : j1_ref) (h_jm : j1_marks) (h_in : disk_inside) (h_cr : disk_crossed) (h_v : lemVertex)
    (h_wl : weightLower) (h_wu : weightUpper) : corBad := by
  classical
  intro c0 Cu _
  obtain ⟨N, M, hM, Hidx⟩ := index_le h_place h_good h_count h_pay h_nat h_in h_cr h_jm (max Cu 0) (le_max_right _ _)
  obtain ⟨cw, hcw, Hwl⟩ := h_wl
  obtain ⟨Cw, -, Hwu⟩ := h_wu
  obtain ⟨Kov, Htiles⟩ := h_tiles M
  obtain ⟨KM, hKM, HcovM⟩ := h_cov M
  obtain ⟨K1, hK1, Hcov1⟩ := h_cov 1
  set e0 : ℝ := Real.exp ((11 + 8 * M) / 32) with he0
  set KA : ℝ := 228 * N * 21 ^ 8 * (2 * Kov * e0 / cw + 256 * KM) with hKA
  set KS : ℝ := 512 * K1 * 21 ^ 6 with hKS
  refine ⟨KA + KS, M + 1, 8, by linarith, 1, one_pos, fun σ hσ hσ1 => ⟨0, ?_⟩⟩
  intro one lam q m hApp _ T R hU Cst θ c L hL X hX n
  obtain ⟨h5, -, -, heps, -, -⟩ := hApp
  have hq : 0 < ‖toC q‖ := by linarith
  have he2 : epsOf lam q m ≤ 2 := by
    have : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
    linarith
  have hN : 0 < NN q := by
    rw [NN, Complex.normSq_eq_norm_sq]; positivity
  -- the reference fields satisfy what `placement` asks
  have hpot : PotBound (max Cu 0) T := fun ℓ j P P' a b x => (hU.pot ℓ j P P' a b x).trans (le_max_left _ _)
  have hcyc : CycleBound (max Cu 0) T := fun ℓ j cyc hc k l hl =>
    (hU.cycle_al ℓ j cyc hc k l hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨Y, hYsub, hYcov, hYcard, hYov⟩ := Htiles q h5 c L hL
  set Sp : Set Z2 := boxAt c (L + 2 * (M + 1) * ‖toC q‖) with hSp
  set Bs : Set Z2 := boxAt c (L + 2 * (M + 1) * ‖toC q‖ + 2) with hBs
  have hSpfin : Sp.Finite := boxAt_finite _ _
  set Spf := hSpfin.toFinset with hSpf
  -- the enlarged tiles lie in the square of the system
  have hwin : ∀ x0 ∈ Y, ∀ y ∈ winF M q x0, y ∈ Sp ∧ y ∈ Bs ∧ ∀ d, y + step d ∈ Bs := by
    intro x0 hx0 y hy
    have hx := hYsub x0 hx0
    have hy' := mem_winF.1 hy
    have h0 := abs_le.1 (hy' 0)
    have h1 := abs_le.1 (hy' 1)
    obtain ⟨a, b, a', b'⟩ := hx
    have hMq : 0 ≤ M * ‖toC q‖ := mul_nonneg hM hq.le
    have key : ∀ u v : ℤ, |(u : ℝ)| ≤ 1 → |(v : ℝ)| ≤ 1 →
        c.re - (L + 2 * (M + 1) * ‖toC q‖ + 2) / 2 ≤ ((y 0 + u : ℤ) : ℝ) ∧
        ((y 0 + u : ℤ) : ℝ) < c.re + (L + 2 * (M + 1) * ‖toC q‖ + 2) / 2 ∧
        c.im - (L + 2 * (M + 1) * ‖toC q‖ + 2) / 2 ≤ ((y 1 + v : ℤ) : ℝ) ∧
        ((y 1 + v : ℤ) : ℝ) < c.im + (L + 2 * (M + 1) * ‖toC q‖ + 2) / 2 := by
      intro u v hu hv
      rw [abs_le] at hu hv
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2, hu.1, hu.2, hv.1, hv.2]
    refine ⟨?_, ?_, fun d => ?_⟩
    · show _ ∧ _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
    · show _ ∧ _ ∧ _ ∧ _
      have := key 0 0 (by simp) (by simp)
      simpa only [add_zero] using this
    · have hs : ∀ i, |((step d i : ℤ) : ℝ)| ≤ 1 := fun i => by
        have : |step d i| ≤ 1 := by revert i d; decide
        exact_mod_cast this
      exact key _ _ (hs 0) (hs 1)
  -- the third systems
  set third : Option Z2 → (Z2 → Fin 2 → Z2 → ℤ) × (Fin 2 → Z2 → ℝ) := fun o =>
    o.elim (ATrue T X lam θ, X.η) fun k2 => (fun k => ARef T k k2, etaRef T k2 k2) with hthird
  have h3 : ∀ x0 ∈ Y, ∀ o, J4Third T (↑(winF M q x0)) (third o).1 (third o).2 := by
    intro x0 hx0 o
    cases o with
    | none =>
      have := thirdTrue_of h_jt T hq lam θ Bs X hX (fun i => x0 i - ⌊M * ‖toC q‖⌋) (fun i => x0 i + ⌊M * ‖toC q‖⌋)
        (fun v hv => (hwin x0 hx0 v (Finset.mem_Icc.2 hv)).2)
      simpa [winF, hthird] using this
    | some k2 => exact thirdRef_of h_jr T hq k2 k2 (compatible_self _) _
  -- labels
  set RR : ℕ := n + 10 with hRR
  set kc : Z2 → Z2 := fun x0 => kstar (zetaAt T lam θ x0) with hkc
  set I : Z2 → Finset ((Z2 × Z2) × Option Z2) := fun x0 =>
    ((ballF RR (kc x0) ×ˢ ballF RR (kc x0)).filter fun a => Nbr a.1 a.2) ×ˢ Finset.insertNone (ballF RR (kc x0))
    with hI
  set Mi : (Z2 × Z2) × Option Z2 → Z2 → Prop := fun i x =>
    Marked (fun d => (flowZ (CtOf T i.1.1 i.1.2) x d : ℝ)) (fun d => (flowZ ((third i.2).1 i.1.1) x d : ℝ)) with hMi
  set Sk : Z2 → Finset Z2 := fun x0 =>
    (winF 1 q x0).filter fun x => StackedAt T R (zetaAt T lam θ x) x n with hSk
  -- every bad point is in one of these sets
  have hcover : {x | x ∈ boxAt c L ∧ Bad T R X lam (zetaAt T lam θ x) x n}
      ⊆ ↑(Y.biUnion fun x0 => ((I x0).biUnion fun i => (winF 1 q x0).filter (Mi i)) ∪ Sk x0) := by
    rintro x ⟨hxL, hbad⟩
    obtain ⟨x0, hx0, hxw⟩ := hYcov x hxL
    have hxF : x ∈ winF 1 q x0 := mem_winF.2 hxw
    have hz : ‖zetaAt T lam θ x - zetaAt T lam θ x0‖ ≤ 4 := by
      simpa using zeta_close T lam θ hq he2 zero_le_one hxw
    rw [Finset.coe_biUnion]
    refine Set.mem_iUnion₂.2 ⟨x0, hx0, ?_⟩
    rw [Finset.coe_union]
    rcases hbad with hmarked | hstack
    swap
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxF, hstack⟩))
    left
    obtain ⟨k0, k1, hk0, hk1, hnbr, hm⟩ := hmarked
    have b0 : k0 ∈ ballF RR (kc x0) := mem_ballF.2 (ball_drift hz hk0)
    have b1 : k1 ∈ ballF RR (kc x0) := mem_ballF.2 (ball_drift hz hk1)
    have hpair : (k0, k1) ∈ (ballF RR (kc x0) ×ˢ ballF RR (kc x0)).filter fun a => Nbr a.1 a.2 :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨b0, b1⟩, hnbr⟩
    have hC : (fun d => stepVal (T.E (zetaAt T lam θ x) k1) x d - stepVal (T.E (zetaAt T lam θ x) k0) x d)
        = fun d => (flowZ (CtOf T k0 k1) x d : ℝ) := by
      funext d
      rw [flow_cast (fun i y => CtOf_cast T (zetaAt T lam θ x) k0 k1 i y) x d, stepVal_sub_fields]
    have done : ∀ o ∈ Finset.insertNone (ballF RR (kc x0)), Mi ((k0, k1), o) x →
        x ∈ (↑((I x0).biUnion fun i => (winF 1 q x0).filter (Mi i)) : Set Z2) := by
      intro o ho hMo
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨((k0, k1), o), Finset.mem_product.2 ⟨hpair, ho⟩,
        Finset.mem_filter.2 ⟨hxF, hMo⟩⟩)
    rcases hm with hm | ⟨k2, hk2, hm⟩
    · refine done none (Finset.none_mem_insertNone) ?_
      have hA : (fun d => stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k0 d)
          = fun d => (flowZ (ATrue T X lam θ k0) x d : ℝ) := by
        funext d
        have hb : ∀ v ∈ Set.Icc x x, v ∈ Bs ∧ ∀ d, v + step d ∈ Bs := by
          intro v hv
          rw [Set.Icc_self, Set.mem_singleton_iff] at hv
          subst hv
          have h1 : v ∈ win M q x0 ∨ True := Or.inr trivial
          have hv1 : v ∈ boxAt c L := hxL
          obtain ⟨a, b, a', b'⟩ := hv1
          have hMq : 0 ≤ M * ‖toC q‖ := mul_nonneg hM hq.le
          refine ⟨?_, fun d => ?_⟩
          · show _ ∧ _ ∧ _ ∧ _
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          · have hs : ∀ i, -1 ≤ ((step d i : ℤ) : ℝ) ∧ ((step d i : ℤ) : ℝ) ≤ 1 := fun i => by
              have : -1 ≤ step d i ∧ step d i ≤ 1 := by revert i d; decide
              exact_mod_cast this
            have s0 := hs 0
            have s1 := hs 1
            show _ ∧ _ ∧ _ ∧ _
            simp only [Pi.add_apply, Int.cast_add]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [s0.1, s0.2, s1.1, s1.2]
        exact ((h_jt q m T hq lam θ Bs X hX x x hb k0).2.1 x ⟨le_rfl, le_rfl⟩ d).symm
      rw [hC, hA] at hm
      exact hm
    · refine done (some k2) (Finset.some_mem_insertNone.2 (mem_ballF.2 (ball_drift hz hk2))) ?_
      have hA : (fun d => stepVal (T.E (zetaAt T lam θ x) k2) x d - stepVal (T.E (zetaAt T lam θ x) k0) x d)
          = fun d => (flowZ (ARef T k0 k2) x d : ℝ) := by
        funext d
        rw [flow_cast (fun i y => (h_jr q m T hq k0 k2).1 (zetaAt T lam θ x) i y) x d, stepVal_sub_fields]
      rw [hC, hA] at hm
      exact hm
  -- the losses
  set g : Z2 → ℝ := fun y => (∑' a : Z2 × Z2, ENNReal.ofReal
    (wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) a.1 a.2 * lossF T X lam (zetaAt T lam θ y) y a.1 a.2)).toReal
    with hg
  set D : ℝ := (DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Sp).toReal with hD
  have hDsum : DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Sp
      = ∑ y ∈ Spf, ∑' a : Z2 × Z2, ENNReal.ofReal
        (wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) a.1 a.2 * lossF T X lam (zetaAt T lam θ y) y a.1 a.2) := by
    have hS : (Spf : Set Z2) = Sp := hSpfin.coe_toFinset
    unfold DsumOf
    rw [← hS]
    exact Finset.tsum_subtype' Spf (fun y => ∑' a : Z2 × Z2, ENNReal.ofReal
      (wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) a.1 a.2 * lossF T X lam (zetaAt T lam θ y) y a.1 a.2))
  have hfin := h_fin q m T σ hσ hσ1 Cst one lam θ X Sp hSpfin
  rw [hDsum] at hfin
  have hfin' := ENNReal.sum_ne_top.1 hfin
  have hDg : D = ∑ y ∈ Spf, g y := by
    rw [hD, hDsum, ENNReal.toReal_sum hfin']
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  -- the losses of the true system against all labels of a tile
  set E : ℝ := Real.exp ((n : ℝ) / 32) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have htrue : ∀ x0 ∈ Y, ∑ k ∈ ballF RR (kc x0), j4Phi T (ATrue T X lam θ) X.η k (winF M q x0)
      ≤ 2 * E * e0 / cw * ∑ y ∈ winF M q x0, g y := by
    intro x0 hx0
    unfold j4Phi
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hySp, hyB, hyN⟩ := hwin x0 hx0 y hy
    have hz := zeta_close T lam θ hq he2 hM (mem_winF.1 hy)
    set f : Z2 × Z2 → ℝ := fun a =>
      wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) a.1 a.2 * lossF T X lam (zetaAt T lam θ y) y a.1 a.2 with hf
    have hwt : ∀ a : Z2 × Z2, 0 ≤ wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) a.1 a.2 := fun a =>
      ((Hwu 0 σ le_rfl hσ hσ1 (by norm_num) .thirtytwo one (zetaAt T lam θ y)).1 a.1 a.2).1
    set S : Finset (Z2 × Z2) := ((ballF RR (kc x0)).sigma compatL).image fun s => (s.1, s.2) with hS
    have hsumS : ∀ F : Z2 × Z2 → ℝ, ∑ a ∈ S, F a = ∑ k ∈ ballF RR (kc x0), ∑ ℓ ∈ compatL k, F (k, ℓ) := by
      intro F
      rw [hS, Finset.sum_image, Finset.sum_sigma]
      rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have hfS : ∀ a ∈ S, 0 ≤ f a := by
      intro a ha
      obtain ⟨⟨k, ℓ⟩, hs, rfl⟩ := Finset.mem_image.1 ha
      have hc := mem_compatL.1 (Finset.mem_sigma.1 hs).2
      exact mul_nonneg (hwt _) (h_true q m T hq lam θ Bs X hX y hyB hyN k ℓ hc).1
    have hg' : ∑ a ∈ S, f a ≤ g y := by
      have h1 : ∑ a ∈ S, ENNReal.ofReal (f a) ≤ ∑' a : Z2 × Z2, ENNReal.ofReal (f a) := ENNReal.sum_le_tsum S
      have h2 := ENNReal.toReal_mono (hfin' y (hSpfin.mem_toFinset.2 hySp)) h1
      rw [← ENNReal.ofReal_sum_of_nonneg hfS, ENNReal.toReal_ofReal (Finset.sum_nonneg hfS)] at h2
      exact h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg' (by positivity))
    rw [hsumS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hc := mem_compatL.1 hℓ
    obtain ⟨hl0, hc2⟩ := h_true q m T hq lam θ Bs X hX y hyB hyN k ℓ hc
    have hw : cw / (E * e0) ≤ wt_a Cst σ .thirtytwo one (zetaAt T lam θ y) k ℓ := by
      have h1 := (Hwl 0 σ le_rfl hσ hσ1 (by norm_num) one (zetaAt T lam θ y) k ℓ hc).1
      have h2 := weight_exp hz (mem_ballF.1 hk)
      have h3 : Real.exp (-(((RR : ℝ) + 1 + 2 * (4 * M)) / 32)) = (E * e0)⁻¹ := by
        rw [hE, he0, ← Real.exp_add, ← Real.exp_neg, hRR]
        congr 1
        push_cast; ring
      rw [h3] at h2
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left h2 hcw.le).trans h1
    have hpos : 0 < E * e0 := mul_pos (by linarith) (Real.exp_pos _)
    have h4 : lossF T X lam (zetaAt T lam θ y) y k ℓ ≤ E * e0 / cw * f (k, ℓ) := by
      have := mul_le_mul_of_nonneg_right hw hl0
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hcw]
      simp only [hf]
      linarith
    refine hc2.trans ?_
    have : 2 * E * e0 / cw * f (k, ℓ) = 2 * (E * e0 / cw * f (k, ℓ)) := by ring
    rw [this]
    linarith
  -- the losses of another reference
  have href : ∀ x0 ∈ Y, ∀ k2 ∈ ballF RR (kc x0), ∀ k ∈ ballF RR (kc x0),
      j4Phi T (fun k => ARef T k k2) (etaRef T k2 k2) k (winF M q x0) ≤ 16 * KM * (2 * (RR : ℝ) + 1) ^ 2 := by
    intro x0 _ k2 hk2 k hk
    unfold j4Phi
    have hsw : ∑ x ∈ winF M q x0, ∑ i : Fin 2, ∑ ℓ ∈ compatL k,
          j4cost T (fun k => ARef T k k2) (etaRef T k2 k2) k ℓ (x, i)
        = ∑ ℓ ∈ compatL k, ∑ x ∈ winF M q x0, ∑ i : Fin 2,
          j4cost T (fun k => ARef T k k2) (etaRef T k2 k2) k ℓ (x, i) := by
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    rw [hsw]
    have hone : ∀ ℓ ∈ compatL k, ∑ x ∈ winF M q x0, ∑ i : Fin 2,
        j4cost T (fun k => ARef T k k2) (etaRef T k2 k2) k ℓ (x, i) ≤ 4 * KM * (2 * (RR : ℝ) + 1) ^ 2 := by
      intro ℓ hℓ
      have hc := mem_compatL.1 hℓ
      have hp := fun x => h_ref q m T hq 0 x k ℓ k2 k2 hc (compatible_self _)
      have h1 : ∑ x ∈ winF M q x0, ∑ i : Fin 2, j4cost T (fun k => ARef T k k2) (etaRef T k2 k2) k ℓ (x, i)
          ≤ 2 * ∑ x ∈ winF M q x0, pairF T 0 x k2 k2 k ℓ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => (hp x).2
      have hcoe : ∑ᶠ y ∈ win M q x0, pairF T 0 y k2 k2 k ℓ = ∑ x ∈ winF M q x0, pairF T 0 x k2 k2 k ℓ := by
        refine finsum_mem_eq_finite_toFinset_sum _ ((winF M q x0).finite_toSet.subset
          fun y hy => mem_winF.2 hy) |>.trans (Finset.sum_congr ?_ fun _ _ => rfl)
        ext y
        rw [Set.Finite.mem_toFinset, mem_winF]
      have h2 := HcovM q h5 x0 (fun y => pairF T 0 y k2 k2 k ℓ) (fun x => (hp x).1)
        (fun x z => (h_per q m T R 0 0 x z k2 k2 k ℓ).1)
      rw [hcoe, h_pc q m T hq 0 k2 k2 k ℓ (compatible_self _) hc] at h2
      have h3 := pair_dot_le RR (kc x0) k2 k k2 ℓ (mem_ballF.1 hk2) (mem_ballF.1 hk) (compatible_self _) hc
      have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hKM)
      linarith
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((compatL k).card : ℝ) ≤ 4 := by exact_mod_cast card_compatL k
    have h0 : 0 ≤ 4 * KM * (2 * (RR : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    linarith
  -- the marks of one tile
  set Q : ℝ := 2 * (RR : ℝ) + 1 with hQ
  have hQ1 : 1 ≤ Q := by
    have : (0 : ℝ) ≤ RR := Nat.cast_nonneg _
    linarith
  set Φt : Z2 → ℝ := fun x0 => ∑ k ∈ ballF RR (kc x0), j4Phi T (ATrue T X lam θ) X.η k (winF M q x0) with hΦt
  have hmarks : ∀ x0 ∈ Y, ∑ i ∈ I x0, (((winF 1 q x0).filter (Mi i)).card : ℝ)
      ≤ 228 * N * Q ^ 6 * (Φt x0 + 16 * KM * Q ^ 2) := by
    intro x0 hx0
    have hΦt0 : 0 ≤ Φt x0 := Finset.sum_nonneg fun k _ => j4Phi_nonneg h_nat (h3 x0 hx0 none) k (le_refl _)
    have hbig : 0 ≤ Φt x0 + 16 * KM * Q ^ 2 := by positivity
    have hone : ∀ i ∈ I x0, (((winF 1 q x0).filter (Mi i)).card : ℝ) ≤ 114 * N * (Φt x0 + 16 * KM * Q ^ 2) := by
      intro i hi
      obtain ⟨⟨k0, k1⟩, o⟩ := i
      obtain ⟨hp, ho⟩ := Finset.mem_product.1 hi
      obtain ⟨hp, hnbr⟩ := Finset.mem_filter.1 hp
      obtain ⟨b0, b1⟩ := Finset.mem_product.1 hp
      have h1 := Hidx q m T h5 hpot hcyc 0 (third o).1 (third o).2 k0 k1 x0 hnbr (h3 x0 hx0 o)
      have h2 : ∀ k ∈ ballF RR (kc x0), j4Phi T (third o).1 (third o).2 k (winF M q x0)
          ≤ Φt x0 + 16 * KM * Q ^ 2 := by
        intro k hk
        have h16 : 0 ≤ 16 * KM * Q ^ 2 := by positivity
        cases o with
        | none =>
          have := Finset.single_le_sum (f := fun k => j4Phi T (ATrue T X lam θ) X.η k (winF M q x0))
            (fun a _ => j4Phi_nonneg h_nat (h3 x0 hx0 none) a (le_refl _)) hk
          exact this.trans (le_add_of_nonneg_right h16)
        | some k2 =>
          exact (href x0 hx0 k2 (Finset.some_mem_insertNone.1 ho) k hk).trans (le_add_of_nonneg_left hΦt0)
      have a := h2 k0 b0
      have b := h2 k1 b1
      refine h1.trans ?_
      have : (N : ℝ) * (57 * (j4Phi T (third o).1 (third o).2 k0 (winF M q x0)
            + j4Phi T (third o).1 (third o).2 k1 (winF M q x0)))
          ≤ N * (57 * (2 * (Φt x0 + 16 * KM * Q ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      exact this.trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((I x0).card : ℝ) ≤ 2 * Q ^ 6 := by
      have hb : ((ballF RR (kc x0)).card : ℝ) ≤ Q ^ 2 := by
        have := card_ballF RR (kc x0)
        rw [hQ]; exact_mod_cast this
      have h1 : ((I x0).card : ℝ)
          ≤ ((ballF RR (kc x0)).card : ℝ) * (ballF RR (kc x0)).card * ((ballF RR (kc x0)).card + 1) := by
        have h2 : (I x0).card ≤ (ballF RR (kc x0)).card * (ballF RR (kc x0)).card
            * ((ballF RR (kc x0)).card + 1) := by
          rw [hI]
          simp only
          rw [Finset.card_product, Finset.card_insertNone]
          exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Finset.card_product _ _).le)
        exact_mod_cast h2
      have h3' : Q ^ 2 + 1 ≤ 2 * Q ^ 2 := by
        have : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
        linarith
      calc ((I x0).card : ℝ)
          ≤ Q ^ 2 * Q ^ 2 * (2 * Q ^ 2) := h1.trans (by
            gcongr
            linarith)
        _ = 2 * Q ^ 6 := by ring
    have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 114 * (N : ℝ) * (Φt x0 + 16 * KM * Q ^ 2) by positivity)
    exact this.trans (le_of_eq (by ring))
  -- the stacked points of one tile
  have hstack : ∀ x0 ∈ Y, ((Sk x0).card : ℝ) ≤ 32 * K1 * Q ^ 6 := by
    intro x0 _
    set S : Finset (Z2 × Z2) := ((ballF RR (kc x0)).sigma compatL).image fun s => (s.1, s.2) with hS
    have hmemS : ∀ a ∈ S, InBall RR (kc x0) a.1 ∧ Compatible a.1 a.2 := by
      intro a ha
      obtain ⟨⟨k, ℓ⟩, hs, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨mem_ballF.1 (Finset.mem_sigma.1 hs).1, mem_compatL.1 (Finset.mem_sigma.1 hs).2⟩
    set ζ0 := zetaAt T lam θ x0 with hζ0
    have hnn : ∀ (x : Z2) (a b : Z2 × Z2), 0 ≤ pairS T R ζ0 x a.1 a.2 b.1 b.2 := fun x a b => by
      obtain ⟨k, hk⟩ := stackNat_of h_v T R ζ0 x a.1 a.2 b.1 b.2
      rw [hk]; exact Nat.cast_nonneg _
    have h1 : ((Sk x0).card : ℝ) ≤ ∑ x ∈ winF 1 q x0, ∑ ab ∈ S ×ˢ S, pairS T R ζ0 x ab.1.1 ab.1.2 ab.2.1 ab.2.2 := by
      have e : ((Sk x0).card : ℝ) = ∑ x ∈ Sk x0, (1 : ℝ) := by simp
      rw [e]
      refine le_trans (Finset.sum_le_sum fun x hx => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
          Finset.sum_nonneg fun ab _ => hnn x _ _)
      obtain ⟨hxw, k, ℓ, k', ℓ', hk, hk', hc, hc', hpos⟩ := Finset.mem_filter.1 hx
      have hz : ‖zetaAt T lam θ x - ζ0‖ ≤ 4 := by
        simpa using zeta_close T lam θ hq he2 zero_le_one (mem_winF.1 hxw)
      have hmem : ∀ (k ℓ : Z2), InBall n (kstar (zetaAt T lam θ x)) k → Compatible k ℓ → (k, ℓ) ∈ S := by
        intro k ℓ hk hc
        exact Finset.mem_image.2 ⟨⟨k, ℓ⟩, Finset.mem_sigma.2 ⟨mem_ballF.2 (ball_drift hz hk), mem_compatL.2 hc⟩, rfl⟩
      have hsame : pairS T R (zetaAt T lam θ x) x k ℓ k' ℓ' = pairS T R ζ0 x k ℓ k' ℓ' := by
        have := (h_per q m T R (zetaAt T lam θ x) ζ0 x 0 k ℓ k' ℓ').2
        have e0' : x + mulG q 0 = x := by
          funext i; fin_cases i <;> simp [mulG]
        rwa [e0'] at this
      have hge : (1 : ℝ) ≤ pairS T R ζ0 x k ℓ k' ℓ' := by
        obtain ⟨j, hj⟩ := stackNat_of h_v T R ζ0 x k ℓ k' ℓ'
        rw [hsame, hj] at hpos
        rw [hj]
        have : 0 < j := by exact_mod_cast hpos
        exact_mod_cast this
      exact hge.trans (Finset.single_le_sum
        (f := fun ab : (Z2 × Z2) × (Z2 × Z2) => pairS T R ζ0 x ab.1.1 ab.1.2 ab.2.1 ab.2.2)
        (fun ab _ => hnn x _ _) (Finset.mem_product.2 ⟨hmem k ℓ hk hc, hmem k' ℓ' hk' hc'⟩ :
          ((k, ℓ), (k', ℓ')) ∈ S ×ˢ S))
    rw [Finset.sum_comm] at h1
    have h2 : ∀ ab ∈ S ×ˢ S, ∑ x ∈ winF 1 q x0, pairS T R ζ0 x ab.1.1 ab.1.2 ab.2.1 ab.2.2
        ≤ K1 * (2 * Q ^ 2) := by
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      obtain ⟨ha1, ha2⟩ := hmemS _ ha
      obtain ⟨hb1, hb2⟩ := hmemS _ hb
      have hcoe : ∑ᶠ y ∈ win 1 q x0, pairS T R ζ0 y ab.1.1 ab.1.2 ab.2.1 ab.2.2
          = ∑ x ∈ winF 1 q x0, pairS T R ζ0 x ab.1.1 ab.1.2 ab.2.1 ab.2.2 := by
        refine finsum_mem_eq_finite_toFinset_sum _ ((winF 1 q x0).finite_toSet.subset
          fun y hy => mem_winF.2 hy) |>.trans (Finset.sum_congr ?_ fun _ _ => rfl)
        ext y
        rw [Set.Finite.mem_toFinset, mem_winF]
      have h3' := Hcov1 q h5 x0 (fun y => pairS T R ζ0 y ab.1.1 ab.1.2 ab.2.1 ab.2.2) (fun x => hnn x _ _)
        (fun x z => (h_per q m T R ζ0 ζ0 x z _ _ _ _).2)
      rw [hcoe, h_ts q m T R hq ζ0 _ _ _ _ ha2 hb2] at h3'
      exact h3'.trans (mul_le_mul_of_nonneg_left (pair_dot_le RR (kc x0) _ _ _ _ ha1 hb1 ha2 hb2) hK1)
    refine h1.trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]
    have hcardS : (S.card : ℝ) ≤ 4 * Q ^ 2 := by
      have h4 : S.card ≤ (ballF RR (kc x0)).card * 4 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_sigma]
        refine (Finset.sum_le_sum fun k _ => card_compatL k).trans_eq ?_
        rw [Finset.sum_const, smul_eq_mul]
      have h5' := card_ballF RR (kc x0)
      have : S.card ≤ (2 * RR + 1) ^ 2 * 4 := h4.trans (Nat.mul_le_mul_right _ h5')
      have : (S.card : ℝ) ≤ Q ^ 2 * 4 := by rw [hQ]; exact_mod_cast this
      linarith
    push_cast
    have h6 : (S.card : ℝ) * S.card ≤ (4 * Q ^ 2) * (4 * Q ^ 2) :=
      mul_le_mul hcardS hcardS (Nat.cast_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right h6 (show 0 ≤ K1 * (2 * Q ^ 2) by positivity)
    exact this.trans (le_of_eq (by ring))
  -- the sum over the tiles
  have hover : ∑ x0 ∈ Y, ∑ y ∈ winF M q x0, g y ≤ Kov * D := by
    have h1 : ∀ x0 ∈ Y, ∑ y ∈ winF M q x0, g y = ∑ y ∈ Spf, if y ∈ winF M q x0 then g y else 0 := by
      intro x0 hx0
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2]
      exact fun y hy => hSpfin.mem_toFinset.2 (hwin x0 hx0 y hy).1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, hDg, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have e : {x0 | x0 ∈ Y ∧ y ∈ win M q x0} = ↑(Y.filter fun x0 => y ∈ winF M q x0) := by
      ext x0
      rw [Finset.coe_filter]
      simp only [Set.mem_setOf_eq, mem_winF]
    have := hYov y
    rw [e, Set.ncard_coe_finset] at this
    exact_mod_cast this
  set F : ℝ := (boxAt c L).ncard / NN q with hF
  have hF0 : 0 ≤ F := div_nonneg (Nat.cast_nonneg _) hN.le
  have hYF : (Y.card : ℝ) ≤ 16 * F := by rw [hF, ← mul_div_assoc]; exact hYcard
  -- assembly
  have hcount : ({x | x ∈ boxAt c L ∧ Bad T R X lam (zetaAt T lam θ x) x n}.ncard : ℝ)
      ≤ ∑ x0 ∈ Y, (∑ i ∈ I x0, (((winF 1 q x0).filter (Mi i)).card : ℝ)) + ∑ x0 ∈ Y, ((Sk x0).card : ℝ) := by
    have h1 := Set.ncard_le_ncard hcover (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (Y.biUnion fun x0 => ((I x0).biUnion fun i => (winF 1 q x0).filter (Mi i)) ∪ Sk x0).card
        ≤ ∑ x0 ∈ Y, ((∑ i ∈ I x0, ((winF 1 q x0).filter (Mi i)).card) + (Sk x0).card) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x0 _ =>
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
    rw [← Finset.sum_add_distrib]
    exact_mod_cast h1.trans h2
  have hA1 : ∑ x0 ∈ Y, (∑ i ∈ I x0, (((winF 1 q x0).filter (Mi i)).card : ℝ))
      ≤ 228 * N * Q ^ 6 * (2 * E * e0 / cw * (Kov * D) + Y.card * (16 * KM * Q ^ 2)) := by
    refine (Finset.sum_le_sum hmarks).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    refine (Finset.sum_le_sum htrue).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hover (by positivity)
  have hA2 : ∑ x0 ∈ Y, ((Sk x0).card : ℝ) ≤ 512 * K1 * Q ^ 6 * F := by
    refine (Finset.sum_le_sum hstack).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hYF (show 0 ≤ 32 * K1 * Q ^ 6 by positivity)
    exact this.trans (le_of_eq (by ring))
  have hQn : Q ≤ 21 * (1 + (n : ℝ)) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [hQ, hRR]; push_cast; linarith
  have hn1 : (1 : ℝ) ≤ 1 + n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hQ8 : Q ^ 8 ≤ 21 ^ 8 * (1 + (n : ℝ)) ^ 8 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hQn 8
  have hQ6 : Q ^ 6 ≤ 21 ^ 6 * (1 + (n : ℝ)) ^ 8 := by
    have h1 : Q ^ 6 ≤ 21 ^ 6 * (1 + (n : ℝ)) ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hQn 6
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by norm_num)) (by positivity))
  have hM1 : 228 * N * Q ^ 6 * (2 * E * e0 / cw * (Kov * D) + Y.card * (16 * KM * Q ^ 2))
      ≤ KA * (1 + n) ^ 8 * E * (D + F) := by
    have he0' : 0 < e0 := Real.exp_pos _
    have h1 : 2 * E * e0 / cw * (Kov * D) + Y.card * (16 * KM * Q ^ 2)
        ≤ Q ^ 2 * E * ((2 * Kov * e0 / cw + 256 * KM) * (D + F)) := by
      have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
      have a : 2 * E * e0 / cw * (Kov * D) ≤ Q ^ 2 * E * (2 * Kov * e0 / cw * D) := by
        have : 2 * E * e0 / cw * (Kov * D) = 1 * E * (2 * Kov * e0 / cw * D) := by ring
        rw [this]
        gcongr
      have b : (Y.card : ℝ) * (16 * KM * Q ^ 2) ≤ Q ^ 2 * E * (256 * KM * F) := by
        have b1 := mul_le_mul_of_nonneg_right hYF (show 0 ≤ 16 * KM * Q ^ 2 by positivity)
        have b2 : 16 * F * (16 * KM * Q ^ 2) = Q ^ 2 * 1 * (256 * KM * F) := by ring
        refine b1.trans (b2.le.trans ?_)
        gcongr
      have c1 : 0 ≤ Q ^ 2 * E * (2 * Kov * e0 / cw * F) := by
        have : 0 ≤ E := by linarith
        positivity
      have c2 : 0 ≤ Q ^ 2 * E * (256 * KM * D) := by
        have : 0 ≤ E := by linarith
        positivity
      nlinarith [a, b, c1, c2]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 228 * (N : ℝ) * Q ^ 6 by positivity)
    refine h2.trans ?_
    have h3' : 228 * (N : ℝ) * Q ^ 6 * (Q ^ 2 * E * ((2 * Kov * e0 / cw + 256 * KM) * (D + F)))
        = (228 * N * (2 * Kov * e0 / cw + 256 * KM) * E * (D + F)) * Q ^ 8 := by ring
    have h4 : KA * (1 + (n : ℝ)) ^ 8 * E * (D + F)
        = (228 * N * (2 * Kov * e0 / cw + 256 * KM) * E * (D + F)) * (21 ^ 8 * (1 + (n : ℝ)) ^ 8) := by
      rw [hKA]; ring
    rw [h3', h4]
    have : 0 ≤ E := by linarith
    exact mul_le_mul_of_nonneg_left hQ8 (by positivity)
  have hS1 : 512 * K1 * Q ^ 6 * F ≤ KS * (1 + n) ^ 8 * E * (D + F) := by
    have h1 := mul_le_mul_of_nonneg_left hQ6 (show 0 ≤ 512 * K1 by positivity)
    have h2 : F ≤ E * (D + F) := by
      have := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ D + F by positivity)
      linarith
    have h3' := mul_le_mul h1 h2 hF0 (by positivity)
    refine h3'.trans (le_of_eq ?_)
    rw [hKS]; ring
  refine hcount.trans ((add_le_add (hA1.trans hM1) (hA2.trans hS1)).trans (le_of_eq ?_))
  ring

end FinalRotors

#print axioms FinalRotors.corBad_of
