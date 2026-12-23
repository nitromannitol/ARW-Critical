/-
The orthogonality estimate: the stack test. The same boundary sums, after the half-edges are
collected into edges; the midpoint of an edge is the same from its two ends.
-/
import FinalRotors.I1a

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open I1a

theorem i1_stack_holds : i1_stack := by
  refine ⟨150, ?_⟩
  intro q m T R Cst σ C s one lam θ F B X hX c L M hL hM hB hE Ω hΩ
  obtain ⟨a, b, rfl, hab, hside, hbox⟩ := square c hL Ω hΩ
  set Q : ℝ := |C| * ‖toC q‖ ^ 2 with hQ
  set P : ℝ := M + Q with hPdef
  have hQ0 : 0 ≤ Q := mul_nonneg (abs_nonneg _) (by positivity)
  have hP : 0 ≤ P := by rw [hPdef]; linarith
  have hP1 : 1 ≤ P := by rw [hPdef]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hmem : ∀ y, Good a b y → y ∈ B := fun y hy => hB (hbox y hy)
  have hCQ : C * ‖toC q‖ ^ 2 ≤ P := by
    have : C * ‖toC q‖ ^ 2 ≤ Q := by
      rw [hQ]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    rw [hPdef]
    linarith
  have hFs : ∀ p, |F.Fs p| ≤ P := fun p => (F.Fs_bound p).trans hCQ
  have hFm : ∀ p, |F.Fm p| ≤ P := fun p => (F.Fm_bound p).trans hCQ
  have hEP : ∀ i y, Good a b y → |X.E i y| ≤ P := fun i y hy =>
    (hE i y (hbox y hy)).trans (by rw [hPdef]; linarith)
  have hgood2 : ∀ y, Near a b y → ∀ i, Good a b (y + unitStep i) := by
    intro y hy i j
    have := hy j
    rw [Pi.add_apply, unit_apply]
    split <;> omega
  have hEtP : ∀ i y, |F.Et i y| ≤ 2 * P := by
    intro i y
    unfold TrialFields.Et
    split_ifs
    · refine (abs_sub _ _).trans ?_
      linarith [hFs y, hFs (y - unitStep 1)]
    · refine (abs_sub _ _).trans ?_
      linarith [hFs (y - unitStep 0), hFs y]
  -- the two fields on half-edges
  set ρ : Z2 → Fin 4 → ℝ := fun x d => pdir d (X.arrow x) - stepVal X.E x d / 2 with hρ
  set Φ : Z2 → ℝ := fun x => F.Fm (vpos x) with hΦ
  have hρP : ∀ y d, Good a b y → (∀ j, Good a b (y - unitStep j)) → |ρ y d| ≤ 2 * P := by
    intro y d hy hy'
    have h1 : |pdir d (X.arrow y)| ≤ 1 := by
      unfold pdir
      have h : (((d - X.arrow y : Fin 4).val : ℝ)) ≤ 3 := by
        exact_mod_cast Nat.le_of_lt_succ (d - X.arrow y : Fin 4).isLt
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have h0 : ∀ i, |X.E i y| ≤ P := fun i => hEP i y hy
    have h2 : |stepVal X.E y d| ≤ P := by
      unfold stepVal
      split_ifs
      · exact h0 0
      · exact h0 1
      · rw [abs_neg]; exact hEP 0 _ (hy' 0)
      · rw [abs_neg]; exact hEP 1 _ (hy' 1)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  have hτP : ∀ y d, |F.rft y d| ≤ 2 * P := by
    intro y d
    refine (abs_sub _ _).trans ?_
    linarith [hFm (mpos y d), hFm (vpos y)]
  have hΦP : ∀ y, |Φ y| ≤ P := fun y => hFm _
  -- collected into edges, both are differences along edges
  have hmid : ∀ (y : Z2) (i : Fin 4), mpos (y + step i) (i + 2) = mpos y i := by
    intro y i
    apply Subtype.ext
    have h2 : ∀ k : Fin 4, step (k + 2) = -step k := by decide
    show 2 • (y + step i) + step (i + 2) = 2 • y + step i
    rw [h2, two_smul, two_smul]
    abel
  have st0 : step 0 = unitStep 0 := by
    funext j; fin_cases j <;> simp [step, unit_apply]
  have st1 : step 1 = unitStep 1 := by
    funext j; fin_cases j <;> simp [step, unit_apply]
  have hτ0 : ∀ x, join F.rft 0 x = Φ (x + unitStep 0) - Φ x := by
    intro x
    have h := hmid x 0
    rw [st0, show (0 : Fin 4) + 2 = 2 from rfl] at h
    simp only [join, TrialFields.rft, hΦ, if_true, h]
    ring
  have hτ1 : ∀ x, join F.rft 1 x = Φ (x + unitStep 1) - Φ x := by
    intro x
    have h := hmid x 1
    rw [st1, show (1 : Fin 4) + 2 = 3 from rfl] at h
    simp only [join, TrialFields.rft, hΦ, one_ne_zero, if_false, h]
    ring
  obtain ⟨V, hV⟩ := hX.rf_grad
  have hρ0 : ∀ x, x ∈ B → x + unitStep 0 ∈ B → join ρ 0 x = V (x + unitStep 0) - V x := by
    intro x h1 h2
    have h := hV x 0 h1 (by rw [st0]; exact h2)
    rw [st0, show (0 : Fin 4) + 2 = 2 from rfl] at h
    simp only [join, hρ, if_true]
    linarith
  have hρ1 : ∀ x, x ∈ B → x + unitStep 1 ∈ B → join ρ 1 x = V (x + unitStep 1) - V x := by
    intro x h1 h2
    have h := hV x 1 h1 (by rw [st1]; exact h2)
    rw [st1, show (1 : Fin 4) + 2 = 3 from rfl] at h
    simp only [join, hρ, one_ne_zero, if_false]
    linarith
  have hjρ : ∀ i x, x ∈ B → x + unitStep i ∈ B → join ρ i x = V (x + unitStep i) - V x := by
    intro i x h1 h2
    fin_cases i
    · exact hρ0 x h1 h2
    · exact hρ1 x h1 h2
  have hjτ : ∀ i x, join F.rft i x = Φ (x + unitStep i) - Φ x := by
    intro i x
    fin_cases i
    · exact hτ0 x
    · exact hτ1 x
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
  have hρnear : ∀ y d, Near a b y → |ρ y d| ≤ 2 * P := fun y d hy =>
    hρP y d (good_of_near hy) fun j => good_sub hy j
  have hρjP : ∀ i y, Near a b y → |join ρ i y| ≤ 4 * P := by
    intro i y hy
    have hfar : ∀ d, |ρ (y + unitStep i) d| ≤ 2 * P := by
      intro d
      refine hρP _ d (hgood2 y hy i) fun j k => ?_
      have := hy k
      rw [Pi.sub_apply, Pi.add_apply, unit_apply, unit_apply]
      split <;> split <;> omega
    unfold join
    split_ifs with h
    · subst h
      refine (abs_sub _ _).trans ?_
      linarith [hρnear y 0 hy, hfar 2]
    · have h1 : i = 1 := by
        fin_cases i
        · exact absurd rfl h
        · rfl
      subst h1
      refine (abs_sub _ _).trans ?_
      linarith [hρnear y 1 hy, hfar 3]
  have hτjP : ∀ i y, |join F.rft i y| ≤ 2 * P := by
    intro i y
    rw [hjτ]
    refine (abs_sub _ _).trans ?_
    linarith [hΦP (y + unitStep i), hΦP y]
  -- the orthogonalities and the boundary terms
  have hdiv : ∀ x ∈ rect a b, divg X.E x = 0 := by
    intro x hx
    refine hX.solenoidal x (hmem x (good_of_near (near_of_mem hx))) fun d => ?_
    refine hmem _ fun i => ?_
    have := mem_rect.1 hx i
    have hs : -1 ≤ step d i ∧ step d i ≤ 1 := by
      fin_cases d <;> fin_cases i <;> simp [step]
    rw [Pi.add_apply]
    omega
  have I1 := sol_grad hab hside X.E Φ hdiv hEP (fun y _ => hΦP y) hP hP
  have I2 := rot_grad hab hside F.Fs (join ρ) (curl_of V (join ρ) hjρ) hFs hρjP hP (by linarith)
  have I3 := rot_grad hab hside F.Fs (join F.rft) (curl_of Φ (join F.rft) fun i x _ _ => hjτ i x) hFs
    (fun i y _ => hτjP i y) hP (by linarith)
  have C1 := collect hab hside X.E F.rft hEP (fun y d _ => hτP y d) hP (by linarith)
  have C2 := collect hab hside F.Et ρ (fun i y _ => hEtP i y) hρnear (by linarith) (by linarith)
  have C3 := collect hab hside F.Et F.rft (fun i y _ => hEtP i y) (fun y d _ => hτP y d)
    (by linarith) (by linarith)
  have hEτ : ∑ x ∈ rect a b, ∑ i, X.E i x * join F.rft i x
      = ∑ x ∈ rect a b, ∑ i, X.E i x * (Φ (x + unitStep i) - Φ x) := by
    simp only [hjτ]
  have hEt : ∀ β : Fin 2 → Z2 → ℝ, ∑ x ∈ rect a b, ∑ i, F.Et i x * β i x
      = ∑ x ∈ rect a b, ((F.Fs x - F.Fs (x - unitStep 1)) * β 0 x
          + (F.Fs (x - unitStep 0) - F.Fs x) * β 1 x) := by
    intro β
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Fin.sum_univ_two, TrialFields.Et]
  rw [hEτ] at C1
  rw [hEt] at C2 C3
  have hT : F.TsumS X (rect a b) + ∑ x ∈ rect a b, pairingStack X x
      = ∑ x ∈ rect a b, ∑ d : Fin 4, stepVal X.E x d * F.rft x d
        + ∑ x ∈ rect a b, ∑ d : Fin 4, stepVal F.Et x d * ρ x d
        - ∑ x ∈ rect a b, ∑ d : Fin 4, stepVal F.Et x d * F.rft x d := by
    unfold TrialFields.TsumS pairingStack
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hρ]
    ring
  have hfin : |F.TsumS X (rect a b) + ∑ x ∈ rect a b, pairingStack X x| ≤ 136 * L * P ^ 2 := by
    rw [hT]
    rw [abs_le] at I1 I2 I3 C1 C2 C3 ⊢
    obtain ⟨I1a', I1b'⟩ := I1
    obtain ⟨I2a, I2b⟩ := I2
    obtain ⟨I3a, I3b⟩ := I3
    obtain ⟨C1a, C1b⟩ := C1
    obtain ⟨C2a, C2b⟩ := C2
    obtain ⟨C3a, C3b⟩ := C3
    constructor <;> nlinarith
  refine hfin.trans ?_
  gcongr
  norm_num

end FinalRotors

#print axioms FinalRotors.i1_stack_holds
