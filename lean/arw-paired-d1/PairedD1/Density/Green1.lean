/-
The Green function of an interval and of its subsets (paired.tex l.128-132): `Green1`, by the
maximum principle with explicit barriers.
-/
import PairedD1.Density.Statements

open ArwMonotonicity ArwDensity ArwStacks Matrix

namespace ArwPaired

/-- The value of `ψ` at the integer `n`, `0` outside `V`. -/
private noncomputable def atInt (V : Finset (Site 1)) (ψ : V → ℝ) (n : ℤ) : ℝ :=
  if h : (fun _ => n : Site 1) ∈ V then ψ ⟨_, h⟩ else 0

private lemma atInt_self (V : Finset (Site 1)) (ψ : V → ℝ) (i : V) :
    atInt V ψ (i.1 0) = ψ i := by
  have e : (fun _ => i.1 0 : Site 1) = i.1 := funext fun k => by rw [Subsingleton.elim k 0]
  have h : (fun _ => i.1 0 : Site 1) ∈ V := by
    rw [e]
    exact i.2
  unfold atInt
  rw [dite_eq_left h]
  exact congrArg ψ (Subtype.ext e)

private lemma sum_at (V : Finset (Site 1)) (ψ : V → ℝ) (n : ℤ) :
    (∑ j : V, if j.1 = (fun _ => n : Site 1) then ψ j else 0) = atInt V ψ n := by
  unfold atInt
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right fun e => hj (Subtype.ext e)]
    · simp
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by
      rw [← e]
      exact j.2)

private lemma adj_iff (x y : Site 1) :
    Adj x y ↔ y = (fun _ => x 0 - 1) ∨ y = (fun _ => x 0 + 1) := by
  have h : ∀ n : ℤ, y = (fun _ => n) ↔ y 0 = n := fun n =>
    ⟨fun e => by rw [e], fun e => funext fun k => by rw [Subsingleton.elim k 0, e]⟩
  unfold Adj
  rw [Fin.sum_univ_one, h, h]
  omega

private lemma walk_apply_line (V : Finset (Site 1)) (ψ : V → ℝ) (i : V) :
    (walk 1 V).mulVec ψ i = (atInt V ψ (i.1 0 - 1) + atInt V ψ (i.1 0 + 1)) / 2 := by
  rw [← sum_at, ← sum_at, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : (fun _ => i.1 0 - 1 : Site 1) ≠ (fun _ => i.1 0 + 1) := fun e => by
    have := congrFun e 0
    omega
  simp only [walk, Matrix.of_apply, adj_iff]
  by_cases h1 : j.1 = (fun _ => i.1 0 - 1 : Site 1)
  · have h2 : j.1 ≠ (fun _ => i.1 0 + 1 : Site 1) := fun h2 => hne (h1.symm.trans h2)
    rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2]
    push_cast
    ring
  · by_cases h2 : j.1 = (fun _ => i.1 0 + 1 : Site 1)
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]
      push_cast
      ring
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]
      ring

/-- The maximum principle: superharmonicity is only needed where `ψ` is negative. -/
private lemma line_max (V : Finset (Site 1)) (ψ : V → ℝ)
    (hψ : ∀ i, ψ i < 0 → (walk 1 V).mulVec ψ i ≤ ψ i) : ∀ i, 0 ≤ ψ i := by
  intro i₀
  by_contra hneg
  obtain ⟨i₁, -, h₁⟩ := Finset.exists_min_image Finset.univ ψ ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨i, hi, h₂⟩ := Finset.exists_min_image (Finset.univ.filter fun i => ψ i = ψ i₁)
    (fun i : V => i.1 0) ⟨i₁, by simp⟩
  have hmin : ψ i = ψ i₁ := (Finset.mem_filter.1 hi).2
  have hlt : ψ i < 0 :=
    hmin ▸ lt_of_le_of_lt (h₁ i₀ (Finset.mem_univ _)) (not_le.1 hneg)
  have hge : ∀ n : ℤ, ψ i ≤ atInt V ψ n := by
    intro n
    unfold atInt
    split_ifs with h
    · exact hmin ▸ h₁ _ (Finset.mem_univ _)
    · exact hlt.le
  have hleft : ψ i < atInt V ψ (i.1 0 - 1) := by
    unfold atInt
    split_ifs with h
    · refine lt_of_le_of_ne (hmin ▸ h₁ _ (Finset.mem_univ _)) fun e => ?_
      have h3 : i.1 0 ≤ i.1 0 - 1 :=
        h₂ ⟨_, h⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm.trans hmin⟩)
      omega
    · exact hlt
  have h4 := hψ i hlt
  rw [walk_apply_line] at h4
  linarith [hge (i.1 0 + 1)]

private lemma line_det (V : Finset (Site 1)) : IsUnit (1 - walk 1 V).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hw : ∀ i, (walk 1 V).mulVec v i = v i := by
    intro i
    have := congrFun hMv i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply] at this
    linarith
  refine hv (funext fun i => le_antisymm ?_ (line_max V v (fun i _ => (hw i).le) i))
  have := line_max V (-v) (fun i _ => by rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply, hw]) i
  simpa using this

private lemma line_inv (V : Finset (Site 1)) : (1 - walk 1 V) * greenMat 1 V = 1 :=
  Matrix.mul_nonsing_inv _ (line_det V)

/-- A barrier which is nonnegative next to `V` bounds what it dominates. -/
private lemma barrier (V : Finset (Site 1)) (g : V → ℝ) (φ : ℤ → ℝ)
    (hφ : ∀ i : V, 0 ≤ φ (i.1 0 - 1) ∧ 0 ≤ φ (i.1 0) ∧ 0 ≤ φ (i.1 0 + 1))
    (hg : ∀ i : V, g i - (walk 1 V).mulVec g i
      ≤ φ (i.1 0) - (φ (i.1 0 - 1) + φ (i.1 0 + 1)) / 2) :
    ∀ i : V, g i ≤ φ (i.1 0) := by
  set f : V → ℝ := fun i => φ (i.1 0) with hf
  have hle : ∀ (i : V) (n : ℤ), 0 ≤ φ n → atInt V f n ≤ φ n := by
    intro i n hn
    unfold atInt
    split_ifs with h
    · exact le_of_eq rfl
    · exact hn
  have key := line_max V (f - g) fun i _ => by
    have h1 := hle i _ (hφ i).1
    have h2 := hle i _ (hφ i).2.2
    have h3 := hg i
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, walk_apply_line V f]
    show _ ≤ φ (i.1 0) - g i
    linarith
  intro i
  have h := key i
  rw [Pi.sub_apply] at h
  have : f i = φ (i.1 0) := rfl
  linarith

theorem Green1_holds : Green1 := by
  intro m hm Q V hQ hVQ
  obtain ⟨z, rfl⟩ := hQ
  set a : ℤ := z 0 with ha
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hin : ∀ i : V, a ≤ i.1 0 ∧ i.1 0 ≤ a + m - 1 := by
    intro i
    have h := hVQ i.2
    simp only [ArwDensity.shift, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.coe_addRight] at h
    obtain ⟨y, hy, e⟩ := h
    have h0 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hy 0)
    have e0 := congrFun e 0
    rw [Pi.add_apply] at e0
    omega
  -- the column of `G` at `j`
  have hcol : ∀ j i : V, greenMat 1 V i j - (walk 1 V).mulVec (fun k => greenMat 1 V k j) i
      = if i = j then 1 else 0 := by
    intro j i
    have h := congrFun (congrFun (line_inv V) i) j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply] at h
    exact h
  have hnonneg : ∀ i j : V, 0 ≤ greenMat 1 V i j := by
    intro i j
    refine line_max V (fun k => greenMat 1 V k j) (fun k _ => ?_) i
    have h := hcol j k
    have : (0 : ℝ) ≤ if k = j then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have hrow : ∀ i : V, ∑ k, walk 1 V i k ≤ 1 := by
    intro i
    have h := walk_apply_line V (fun _ => 1) i
    have h1 : ∀ n : ℤ, atInt V (fun _ => 1) n ≤ 1 := by
      intro n
      unfold atInt
      split_ifs <;> norm_num
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    linarith [h1 (i.1 0 - 1), h1 (i.1 0 + 1)]
  have hmax : ∀ i j : V, greenMat 1 V i j ≤ greenMat 1 V j j := by
    intro i j
    have key := line_max V (fun k => greenMat 1 V j j - greenMat 1 V k j) (fun k hk => by
      have hkj : k ≠ j := by
        rintro rfl
        simp at hk
      have h := hcol j k
      rw [ite_eq_right hkj] at h
      have e : (walk 1 V).mulVec (fun k => greenMat 1 V j j - greenMat 1 V k j) k
          = (∑ l, walk 1 V k l) * greenMat 1 V j j
            - (walk 1 V).mulVec (fun k => greenMat 1 V k j) k := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      have h2 := mul_le_mul_of_nonneg_right (hrow k) (hnonneg j j)
      rw [one_mul] at h2
      rw [e]
      linarith) i
    linarith
  have hdiag : ∀ j : V, greenMat 1 V j j ≤ 2 * (m : ℝ) := by
    intro j
    set c : ℤ := j.1 0 - a + 1 with hc
    set φ : ℤ → ℝ := fun x => 2 * ((min (x - a + 1) c : ℤ) : ℝ) with hφ
    have hφ0 : ∀ x : ℤ, a - 1 ≤ x → 0 ≤ φ x := by
      intro x hx
      have := hin j
      have : (0 : ℤ) ≤ min (x - a + 1) c := by omega
      have : (0 : ℝ) ≤ ((min (x - a + 1) c : ℤ) : ℝ) := by exact_mod_cast this
      simp only [hφ]
      linarith
    have h := barrier V (fun k => greenMat 1 V k j) φ
      (fun i => by
        have := hin i
        exact ⟨hφ0 _ (by omega), hφ0 _ (by omega), hφ0 _ (by omega)⟩)
      (fun i => by
        rw [hcol j i]
        have hij : i = j ↔ i.1 0 = j.1 0 := by
          refine ⟨fun e => by rw [e], fun e => Subtype.ext (funext fun k => ?_)⟩
          rw [Subsingleton.elim k 0, e]
        have key : (if i = j then (2 : ℤ) else 0)
            ≤ 4 * min (i.1 0 - a + 1) c - 2 * min (i.1 0 - 1 - a + 1) c
              - 2 * min (i.1 0 + 1 - a + 1) c := by
          simp only [hij]
          split_ifs <;> omega
        have keyR : ((if i = j then (2 : ℤ) else 0 : ℤ) : ℝ)
            ≤ ((4 * min (i.1 0 - a + 1) c - 2 * min (i.1 0 - 1 - a + 1) c
              - 2 * min (i.1 0 + 1 - a + 1) c : ℤ) : ℝ) := by exact_mod_cast key
        have e1 : ((if i = j then (2 : ℤ) else 0 : ℤ) : ℝ)
            = 2 * (if i = j then 1 else 0) := by split_ifs <;> norm_num
        rw [e1] at keyR
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at keyR
        simp only [hφ]
        linarith) j
    refine h.trans ?_
    have := hin j
    have h5 : min (j.1 0 - a + 1) c ≤ (m : ℤ) := by omega
    have h6 : ((min (j.1 0 - a + 1) c : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h5
    simp only [hφ]
    linarith
  refine ⟨?_, fun i j => ⟨hnonneg i j, hmax i j, hdiag j⟩⟩
  -- the potential of `1`
  have hpot : ∀ i : V, pot 1 V (fun _ => 1) i
      - (walk 1 V).mulVec (pot 1 V (fun _ => 1)) i = 1 := by
    intro i
    have h : (1 - walk 1 V).mulVec (pot 1 V (fun _ => 1)) = fun _ => 1 := by
      rw [pot, Matrix.mulVec_mulVec, line_inv, Matrix.one_mulVec]
    have := congrFun h i
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at this
  intro i
  set φ : ℤ → ℝ := fun x => ((x - a + 1 : ℤ) : ℝ) * ((a + m - x : ℤ) : ℝ) with hφ
  have hφ0 : ∀ x : ℤ, a - 1 ≤ x → x ≤ a + m → 0 ≤ φ x := by
    intro x h1 h2
    have h3 : (0 : ℝ) ≤ ((x - a + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ x - a + 1)
    have h4 : (0 : ℝ) ≤ ((a + m - x : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ a + m - x)
    exact mul_nonneg h3 h4
  have h := barrier V (pot 1 V (fun _ => 1)) φ
    (fun i => by
      have := hin i
      exact ⟨hφ0 _ (by omega) (by omega), hφ0 _ (by omega) (by omega),
        hφ0 _ (by omega) (by omega)⟩)
    (fun i => by
      rw [hpot i]
      refine le_of_eq ?_
      simp only [hφ]
      push_cast
      ring) i
  refine h.trans ?_
  have := hin i
  have h1 : (0 : ℝ) ≤ ((i.1 0 - a + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ i.1 0 - a + 1)
  have h2 : (0 : ℝ) ≤ ((a + m - i.1 0 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ a + m - i.1 0)
  have h3 : ((i.1 0 - a + 1 : ℤ) : ℝ) + ((a + m - i.1 0 : ℤ) : ℝ) = m + 1 := by
    push_cast
    ring
  simp only [hφ]
  nlinarith [sq_nonneg (((i.1 0 - a + 1 : ℤ) : ℝ) - ((a + m - i.1 0 : ℤ) : ℝ))]

end ArwPaired
