import FinalRotors.G1a0

/-!
# There is a phase for which every label has a field

Representatives of the fractional class have integer divergence; an integer flow cancels it, and another one
removes the mean. No premise is used: both flows are sums of walks on the lattice, made periodic, so the
statement on the flows of torus cycles (`flowFacts`) is not needed.
-/

namespace FinalRotors

open AlignedRotor Complex

namespace G1a1

open G1a0
open scoped Classical

/-- The two components of a complex number. -/
def comp (i : Fin 2) (z : ℂ) : ℝ := if i = 0 then z.re else z.im

/-- The indicator of the class of `a`. -/
noncomputable def cl (q a x : Z2) : ℝ := if ∃ z, x = a + mulG q z then 1 else 0

theorem cl_add (q a x z : Z2) : cl q a (x + mulG q z) = cl q a x := by
  unfold cl
  refine if_congr ⟨fun ⟨w, h⟩ => ⟨w - z, ?_⟩, fun ⟨w, h⟩ => ⟨w + z, ?_⟩⟩ rfl rfl
  · have e : mulG q (w - z) + mulG q z = mulG q w := by rw [← mulG_add, sub_add_cancel]
    rw [← e, ← add_assoc] at h
    exact add_right_cancel h
  · rw [h, mulG_add, add_assoc]

theorem cl_base (q z x : Z2) : cl q (mulG q z) x = cl q 0 x := by
  unfold cl
  refine if_congr ⟨fun ⟨w, h⟩ => ⟨z + w, ?_⟩, fun ⟨w, h⟩ => ⟨w - z, ?_⟩⟩ rfl rfl
  · rw [h, mulG_add, zero_add]
  · rw [h, zero_add, ← mulG_add, add_sub_cancel]

theorem red_add {q : Z2} (hq : q ≠ 0) (x z : Z2) : red q (x + mulG q z) = red q x := by
  refine fund_unique hq (red_mem hq _) (red_mem hq _)
    (z := -![ra q (x + mulG q z) / nq q, rb q (x + mulG q z) / nq q] + z
      + ![ra q x / nq q, rb q x / nq q]) ?_
  rw [mulG_add, mulG_add, mulG_neg]
  unfold red
  abel

theorem cl_eq_red {q : Z2} (hq : q ≠ 0) {S : Finset Z2} (hS : ∀ x, x ∈ S ↔ x ∈ fund q) {y x : Z2}
    (hy : y ∈ S) : cl q y x = if y = red q x then 1 else 0 := by
  unfold cl
  refine if_congr ⟨fun ⟨z, h⟩ => ?_, fun h => ?_⟩ rfl rfl
  · refine fund_unique hq ((hS y).1 hy) (red_mem hq x)
      (z := ![ra q x / nq q, rb q x / nq q] + -z) ?_
    rw [mulG_add, mulG_neg]
    unfold red
    rw [h]
    abel
  · rw [h]
    exact ⟨_, eq_red_add q x⟩

/-- An integer flow from `a` to `b` on the torus, with its total. -/
def Path (q : Z2) (S : Finset Z2) (a b : Z2) : Prop :=
  ∃ J : Fin 2 → Z2 → ℝ, Periodic q J ∧ (∀ i x, ∃ n : ℤ, J i x = n) ∧ (∀ x, divg J x = cl q a x - cl q b x) ∧
    ∀ j, ∑ x ∈ S, J j x = ((b j - a j : ℤ) : ℝ)

theorem path_refl (q : Z2) (S : Finset Z2) (a : Z2) : Path q S a a :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ => ⟨0, by simp⟩, fun x => by simp [divg], fun j => by simp⟩

theorem path_trans {q : Z2} {S : Finset Z2} {a b c : Z2} (h : Path q S a b) (h' : Path q S b c) :
    Path q S a c := by
  obtain ⟨J, p, n, d, s⟩ := h
  obtain ⟨J', p', n', d', s'⟩ := h'
  refine ⟨fun i x => J i x + J' i x, fun i x z => by simp only [p i x z, p' i x z], fun i x => ?_,
    fun x => ?_, fun j => ?_⟩
  · obtain ⟨k, hk⟩ := n i x
    obtain ⟨k', hk'⟩ := n' i x
    exact ⟨k + k', by push_cast; rw [hk, hk']⟩
  · have e1 := d x
    have e2 := d' x
    unfold divg at e1 e2 ⊢
    rw [Fin.sum_univ_two] at e1 e2 ⊢
    linarith
  · rw [Finset.sum_add_distrib, s, s']
    push_cast
    ring

theorem path_symm {q : Z2} {S : Finset Z2} {a b : Z2} (h : Path q S a b) : Path q S b a := by
  obtain ⟨J, p, n, d, s⟩ := h
  refine ⟨fun i x => -J i x, fun i x z => by simp only [p i x z], fun i x => ?_, fun x => ?_, fun j => ?_⟩
  · obtain ⟨k, hk⟩ := n i x
    exact ⟨-k, by push_cast; rw [hk]⟩
  · have e1 := d x
    unfold divg at e1 ⊢
    rw [Fin.sum_univ_two] at e1 ⊢
    linarith
  · rw [Finset.sum_neg_distrib, s]
    push_cast
    ring

theorem path_step {q : Z2} (hq : q ≠ 0) {S : Finset Z2} (hS : ∀ x, x ∈ S ↔ x ∈ fund q) (a : Z2)
    (i : Fin 2) : Path q S a (a + unitStep i) := by
  refine ⟨fun j x => if j = i then cl q a x else 0, fun j x z => by simp only [cl_add], fun j x => ?_,
    fun x => ?_, fun j => ?_⟩
  · show ∃ n : ℤ, (if j = i then cl q a x else 0) = (n : ℝ)
    unfold cl
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
  · have e : cl q a (x - unitStep i) = cl q (a + unitStep i) x := by
      unfold cl
      refine if_congr (exists_congr fun z => ?_) rfl rfl
      rw [sub_eq_iff_eq_add, add_right_comm]
    unfold divg
    rw [Finset.sum_eq_single i]
    · simp only [if_pos, e]
    · intro j _ hj
      simp [hj]
    · simp
  · have hj : (((a + unitStep i) j - a j : ℤ) : ℝ) = if j = i then 1 else 0 := by
      rw [Pi.add_apply, add_sub_cancel_left]
      unfold unitStep
      rw [Pi.single_apply]
      split_ifs <;> simp
    rw [hj]
    by_cases h : j = i
    · simp only [if_pos h]
      have hr : red q a ∈ S := (hS _).2 (red_mem hq a)
      have h1 : ∀ x ∈ S, cl q a x = if x = red q a then (1 : ℝ) else 0 := by
        intro x hx
        have hx' := (hS x).1 hx
        have key : (∃ z, x = a + mulG q z) ↔ x = red q a := by
          constructor
          · rintro ⟨z, h⟩
            refine fund_unique hq hx' (red_mem hq a) (z := ![ra q a / nq q, rb q a / nq q] + z) ?_
            rw [mulG_add, ← add_assoc, ← eq_red_add, h]
          · intro h
            refine ⟨-![ra q a / nq q, rb q a / nq q], ?_⟩
            rw [h, mulG_neg]
            unfold red
            abel
        unfold cl
        exact if_congr key rfl rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' S (red q a) (fun _ => (1 : ℝ)), if_pos hr]
    · simp only [if_neg h, Finset.sum_const_zero]

theorem path_all {q : Z2} (hq : q ≠ 0) {S : Finset Z2} (hS : ∀ x, x ∈ S ↔ x ∈ fund q) (a b : Z2) :
    Path q S a b := by
  have key : ∀ (i : Fin 2) (x : Z2), Path q S 0 (x + unitStep i) ↔ Path q S 0 x := fun i x =>
    ⟨fun h => path_trans h (path_symm (path_step hq hS x i)), fun h => path_trans h (path_step hq hS x i)⟩
  have h0 : ∀ x, Path q S 0 x := by
    intro x
    have h := lattice_const (fun x => if Path q S 0 x then (1 : ℝ) else 0)
      (fun x => if_congr (key 0 x) rfl rfl) (fun x => if_congr (key 1 x) rfl rfl) x
    simp only [path_refl, if_true] at h
    by_contra hx
    rw [if_neg hx] at h
    exact zero_ne_one h
  exact path_trans (path_symm (h0 a)) (h0 b)

/-- A periodic integer function of total zero is the divergence of a periodic integer flow. -/
theorem cancel_div {q : Z2} (hq : q ≠ 0) {S : Finset Z2} (hS : ∀ x, x ∈ S ↔ x ∈ fund q) (ρ : Z2 → ℝ)
    (hper : ∀ x z, ρ (x + mulG q z) = ρ x) (hint : ∀ x, ∃ n : ℤ, ρ x = n) (hsum : ∑ x ∈ S, ρ x = 0) :
    ∃ J : Fin 2 → Z2 → ℝ, Periodic q J ∧ (∀ i x, ∃ n : ℤ, J i x = n) ∧ ∀ x, divg J x = ρ x := by
  choose J p n d _ using fun y => path_all hq hS y 0
  refine ⟨fun i x => ∑ y ∈ S, ρ y * J y i x, fun i x z => ?_, fun i x => ?_, fun x => ?_⟩
  · exact Finset.sum_congr rfl fun y _ => by rw [p y i x z]
  · choose k hk using fun y => n y i x
    choose l hl using hint
    exact ⟨∑ y ∈ S, l y * k y, by
      push_cast
      exact Finset.sum_congr rfl fun y _ => by rw [hk, hl]⟩
  · have h1 : divg (fun i x => ∑ y ∈ S, ρ y * J y i x) x = ∑ y ∈ S, ρ y * divg (J y) x := by
      unfold divg
      simp only [Fin.sum_univ_two]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∀ y ∈ S, ρ y * divg (J y) x = (if y = red q x then ρ y else 0) - ρ y * cl q 0 x := by
      intro y hy
      rw [d, cl_eq_red hq hS hy, mul_sub]
      split_ifs <;> ring
    have hr : red q x ∈ S := (hS _).2 (red_mem hq x)
    have h3 : ρ (red q x) = ρ x := by
      conv_rhs => rw [eq_red_add q x]
      rw [hper]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero,
      Finset.sum_ite_eq' S (red q x) ρ, if_pos hr, h3]

end G1a1

open G1a0 G1a1 in
theorem classExists_holds : classExists := by
  intro q m hP
  have hq : q ≠ 0 := by
    intro h
    have h5 := hP.1
    rw [h] at h5
    have : toC 0 = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    norm_num at h5
  have hn := nq_pos hq
  have hNN : (NN q : ℂ) ≠ 0 := by
    rw [NN_eq]
    exact_mod_cast hn.ne'
  have hqc : toC q ≠ 0 := by
    intro h
    apply hNN
    unfold NN
    rw [h]
    simp
  have hqb : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hqc
  set S := (fund_finite hq).toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ x ∈ fund q := fun x => (fund_finite hq).mem_toFinset
  have hfs : ∀ g : Z2 → ℝ, ∑ᶠ x ∈ fund q, g x = ∑ x ∈ S, g x := fun g =>
    finsum_mem_eq_finite_toFinset_sum g (fund_finite hq)
  have hshift : ∀ (g : Z2 → ℝ), (∀ x z, g (x + mulG q z) = g x) → ∀ y, ∑ x ∈ S, g (x + y) = ∑ x ∈ S, g x := by
    intro g hg y
    have h := sum_shift hq g hg y
    rwa [hfs, hfs] at h
  -- representatives of the class
  set G : Fin 2 → Z2 → ℝ := fun i x => comp i (L0 q m (red q x)) with hG
  have hGper : Periodic q G := fun i x z => by simp only [hG, red_add hq]
  -- the class is periodic up to integers
  have hL : ∀ (x z : Z2), L0 q m (x + mulG q z) = L0 q m x + toC m * (starRingEnd ℂ) (toC z) := by
    intro x z
    have e : toC (x + mulG q z) = toC x + toC q * toC z := by
      apply Complex.ext <;> simp [toC, mulG] <;> ring
    unfold L0
    rw [e, map_add, map_mul]
    field_simp
  have hGcls : ∀ i x, ∃ n : ℤ, G i x - comp i (L0 q m x) = n := by
    intro i x
    set z := ![ra q x / nq q, rb q x / nq q] with hz
    have h : L0 q m x = L0 q m (red q x) + toC m * (starRingEnd ℂ) (toC z) := by
      rw [← hL, ← eq_red_add]
    simp only [hG, comp]
    rw [h]
    fin_cases i
    · refine ⟨-(m 0 * z 0 + m 1 * z 1), ?_⟩
      simp [toC, Complex.mul_re]
    · refine ⟨-(m 1 * z 0 - m 0 * z 1), ?_⟩
      simp [toC, Complex.mul_im]
      ring
  have hdiv0 : ∀ x, divg (fun i x => comp i (L0 q m x)) x = 0 := by
    intro x
    have e : ∀ i : Fin 2, L0 q m (x - unitStep i)
        = L0 q m x - toC m * (starRingEnd ℂ) (toC (unitStep i)) / (starRingEnd ℂ) (toC q) := by
      intro i
      have h : toC (x - unitStep i) = toC x - toC (unitStep i) := by
        apply Complex.ext <;> simp [toC]
      unfold L0
      rw [h, map_sub]
      ring
    have u0 : toC (unitStep 0) = 1 := by
      apply Complex.ext <;> simp [toC, unitStep]
    have u1 : toC (unitStep 1) = I := by
      apply Complex.ext <;> simp [toC, unitStep]
    unfold divg
    rw [Fin.sum_univ_two]
    dsimp only
    rw [e, e, u0, u1, map_one, Complex.conj_I]
    have h : toC m * -I / (starRingEnd ℂ) (toC q) = -I * (toC m * 1 / (starRingEnd ℂ) (toC q)) := by
      ring
    rw [h]
    simp [comp, Complex.mul_im]
  have hGdiv : ∀ x, ∃ n : ℤ, divg G x = n := by
    intro x
    choose k hk using hGcls
    refine ⟨∑ i, (k i x - k i (x - unitStep i)), ?_⟩
    have h := hdiv0 x
    unfold divg at h ⊢
    rw [Fin.sum_univ_two] at h
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    push_cast
    rw [← hk, ← hk, ← hk, ← hk]
    linarith
  have hsum : ∑ x ∈ S, divg G x = 0 := by
    unfold divg
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := hshift (G i) (fun x z => hGper i x z) (-unitStep i)
    simp only [← sub_eq_add_neg] at h
    rw [Finset.sum_sub_distrib, h, sub_self]
  have hdper : ∀ x z, divg G (x + mulG q z) = divg G x := by
    intro x z
    unfold divg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show x + mulG q z - unitStep i = x - unitStep i + mulG q z by abel, hGper, hGper]
  obtain ⟨J, Jper, Jint, Jdiv⟩ := cancel_div hq hS (divg G) hdper hGdiv hsum
  set F1 : Fin 2 → Z2 → ℝ := fun i x => G i x - J i x with hF1
  set c : ℂ := (starRingEnd ℂ) (toC q) * (((∑ x ∈ S, F1 0 x : ℝ) : ℂ) + ((∑ x ∈ S, F1 1 x : ℝ) : ℂ) * I)
    / (NN q : ℂ) with hc
  refine ⟨c, fun k => ?_⟩
  obtain ⟨W, Wper, Wint, Wdiv, Wsum⟩ := path_all hq hS 0 (mulG q k)
  set a : ℂ := (toC k - c) / (starRingEnd ℂ) (toC q) with ha
  refine ⟨fun i x => F1 i x + comp i a - W i x, ⟨fun i x z => ?_, ?_, fun x => ?_, fun x => ?_⟩⟩
  · simp only [hF1, hGper i x z, Jper i x z, Wper i x z]
  · have htot : ∀ i : Fin 2, ∑ x ∈ S, (F1 i x + comp i a - W i x)
        = ∑ x ∈ S, F1 i x + (S.card : ℝ) * comp i a - (mulG q k i : ℝ) := by
      intro i
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Wsum]
      simp
    have hcard : (S.card : ℝ) = NN q := by
      have h := fund_ncard hq
      rwa [Set.ncard_eq_toFinset_card _ (fund_finite hq), ← hSdef] at h
    unfold mean
    rw [finsum_mem_eq_finite_toFinset_sum _ (fund_finite hq), ← hSdef, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, htot, htot, hcard]
    have hw : ((mulG q k 0 : ℝ) : ℂ) + ((mulG q k 1 : ℝ) : ℂ) * I = toC q * toC k := by
      apply Complex.ext <;> simp [toC, mulG]
    have haa : ((comp 0 a : ℝ) : ℂ) + ((comp 1 a : ℝ) : ℂ) * I = a := by
      simp [comp, Complex.re_add_im]
    have hNq : (NN q : ℂ) = toC q * (starRingEnd ℂ) (toC q) := by
      rw [Complex.mul_conj]
      rfl
    have hNa : (NN q : ℂ) * a = toC q * (toC k - c) := by
      rw [ha, hNq]
      field_simp
    have hNc : (NN q : ℂ) * c = (starRingEnd ℂ) (toC q)
        * (((∑ x ∈ S, F1 0 x : ℝ) : ℂ) + ((∑ x ∈ S, F1 1 x : ℝ) : ℂ) * I) := by
      rw [hc]
      field_simp
    have hqc' : toC q * c = ((∑ x ∈ S, F1 0 x : ℝ) : ℂ) + ((∑ x ∈ S, F1 1 x : ℝ) : ℂ) * I := by
      refine mul_left_cancel₀ hqb ?_
      rw [← hNc, hNq]
      ring
    rw [div_eq_zero_iff]
    left
    push_cast at hw haa hqc' ⊢
    linear_combination (NN q : ℂ) * haa + hNa - hw - hqc'
  · have e1 := Jdiv x
    have e2 := Wdiv x
    have e3 : cl q (mulG q k) x = cl q 0 x := cl_base q k x
    rw [e3, sub_self] at e2
    unfold divg at e1 e2 ⊢
    simp only [hF1]
    rw [Fin.sum_univ_two] at e1 e2 ⊢
    rw [Fin.sum_univ_two] at e1
    linarith
  · have h : ∀ i : Fin 2, ∃ n : ℤ, F1 i x + comp i a - W i x - comp i (L0 q m x + a) = n := by
      intro i
      obtain ⟨k1, h1⟩ := hGcls i x
      obtain ⟨k2, h2⟩ := Jint i x
      obtain ⟨k3, h3⟩ := Wint i x
      refine ⟨k1 - k2 - k3, ?_⟩
      have e : comp i (L0 q m x + a) = comp i (L0 q m x) + comp i a := by
        unfold comp
        split_ifs <;> simp
      rw [e]
      simp only [hF1]
      push_cast
      rw [← h1, ← h2, ← h3]
      ring
    exact ⟨by simpa [comp] using h 0, by simpa [comp] using h 1⟩

end FinalRotors

#print axioms FinalRotors.classExists_holds
