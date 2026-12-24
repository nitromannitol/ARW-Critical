import PeriodicBall.Root

/-!
# Row 20: every finite source has exactly one finished sandpile, and the translation

A finite stabilizer of `D n` chips, `D n ≥ N`, also stabilizes `N` chips at the same vertex, and least
action gives the finished sandpile. For the hub the stabilizer is the encoded finished run of the
rule, for the ordinary vertices it is that of row 15. Other cells follow by translation.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

noncomputable section

variable {d : ℕ}

/-! ### Translation -/

private theorem shift_neg_shift (z : Cell d) (v : Vertex d) : shift (-z) (shift z v) = v := by
  simp [shift]

private theorem shift_shift_neg (z : Cell d) (v : Vertex d) : shift z (shift (-z) v) = v := by
  simp [shift]

private theorem shift_injective (z : Cell d) : Function.Injective (shift z : Vertex d → Vertex d) :=
  Function.LeftInverse.injective (shift_neg_shift z)

private theorem neighborSet_shift {Γ : DetectorGraphs d}
    (hΓ : ∀ (z : Cell d) (v w : Vertex d),
      (graph Γ).Adj (shift z v) (shift z w) ↔ (graph Γ).Adj v w) (z : Cell d) (v : Vertex d) :
    (graph Γ).neighborSet (shift z v) = shift z '' (graph Γ).neighborSet v := by
  ext w
  constructor
  · intro h
    refine ⟨shift (-z) w, ?_, shift_shift_neg z w⟩
    have h1 : (graph Γ).Adj (shift z v) w := h
    rw [← shift_shift_neg z w] at h1
    exact (hΓ z v _).1 h1
  · rintro ⟨w', h, rfl⟩
    exact (hΓ z v w').2 h

private theorem deg_shift {Γ : DetectorGraphs d}
    (hΓ : ∀ (z : Cell d) (v w : Vertex d),
      (graph Γ).Adj (shift z v) (shift z w) ↔ (graph Γ).Adj v w) (z : Cell d) (v : Vertex d) :
    deg Γ (shift z v) = deg Γ v := by
  unfold deg
  rw [neighborSet_shift hΓ, Set.ncard_image_of_injective _ (shift_injective z)]

private theorem chips_shift {Γ : DetectorGraphs d}
    (hΓ : ∀ (z : Cell d) (v w : Vertex d),
      (graph Γ).Adj (shift z v) (shift z w) ↔ (graph Γ).Adj v w) (z : Cell d)
    (σ u : Vertex d → ℤ) (v : Vertex d) :
    chips Γ (fun w => σ (shift (-z) w)) (fun w => u (shift (-z) w)) (shift z v) =
      chips Γ σ u v := by
  unfold chips
  rw [deg_shift hΓ, neighborSet_shift hΓ, finsum_mem_image (shift_injective z).injOn]
  simp only [shift_neg_shift]

private theorem legal_shift {Γ : DetectorGraphs d}
    (hΓ : ∀ (z : Cell d) (v w : Vertex d),
      (graph Γ).Adj (shift z v) (shift z w) ↔ (graph Γ).Adj v w) (z : Cell d)
    {σ u : Vertex d → ℤ} (h : Legal Γ σ u) :
    Legal Γ (fun w => σ (shift (-z) w)) (fun w => u (shift (-z) w)) := by
  induction h with
  | zero => exact Legal.zero
  | @topple u h v hv ih =>
    have h1 := Legal.topple ih (shift z v) (by rw [chips_shift hΓ, deg_shift hΓ]; exact hv)
    have h2 : (fun w => (u + Pi.single v 1 : Vertex d → ℤ) (shift (-z) w)) =
        (fun w => u (shift (-z) w)) + Pi.single (shift z v) 1 := by
      funext w
      rw [Pi.add_apply, Pi.add_apply]
      congr 1
      by_cases hw : w = shift z v
      · subst hw
        rw [shift_neg_shift, Pi.single_eq_same, Pi.single_eq_same]
      · have hw' : shift (-z) w ≠ v := fun e => hw (by rw [← e, shift_shift_neg])
        rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw']
    rw [h2]
    exact h1

private theorem source_shift (z : Cell d) (s : Vertex d) (N : ℕ) :
    (fun w => source s N (shift (-z) w)) = source (shift z s) N := by
  funext w
  unfold source
  by_cases hw : w = shift z s
  · subst hw
    rw [shift_neg_shift, Pi.single_eq_same, Pi.single_eq_same]
  · have hw' : shift (-z) w ≠ s := fun e => hw (by rw [← e, shift_shift_neg])
    rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw']

private theorem shiftPile (h7 : Row07) : ShiftPile := by
  intro d hd Γ z s N u hu
  obtain ⟨-, -, -, -, -, hΓ, -⟩ := h7.1 d hd Γ
  rw [← source_shift]
  refine ⟨legal_shift hΓ z hu.legal, fun v => ?_⟩
  have h := chips_shift hΓ z (source s N) u (shift (-z) v)
  have h' := deg_shift hΓ z (shift (-z) v)
  rw [shift_shift_neg] at h h'
  rw [h, h']
  exact hu.stable _

/-! ### Existence -/

/-- A stabilizer of the larger source gives the finished sandpile of the smaller one. -/
private theorem exists_pile (h11 : Row11) (hd : 2 ≤ d) (Γ : DetectorGraphs d) (s : Vertex d)
    {N N' : ℕ} (hN : N ≤ N') {w : Vertex d → ℤ} (hw : (Function.support w).Finite)
    (hw0 : ∀ v, 0 ≤ w v) (hws : Stable Γ (source s N') w) : ∃ u, Pile Γ (source s N) u := by
  have h : Stable Γ (source s N) w := by
    intro v
    have h1 := hws v
    have h2 : source s N v ≤ source s N' v := by
      unfold source
      by_cases hv : v = s
      · subst hv
        simpa using hN
      · simp [hv]
    unfold chips at h1 ⊢
    linarith
  obtain ⟨u, hu, -⟩ := (h11 d hd Γ).2.2.1 _ _ hw hw0 h
  exact ⟨u, hu⟩

/-- The stabilizer of `D n` chips at the hub. -/
private theorem hub_stabilizer (h8 : Row08) (h9 : Row09) (hd : 2 ≤ d) (Γ : DetectorGraphs d)
    (n : ℕ) : ∃ w : Vertex d → ℤ, (Function.support w).Finite ∧ (∀ v, 0 ≤ w v) ∧
      Stable Γ (source (0, .H) (bigD d * n)) w := by
  have ha : (Function.support (point n : Cell d → ℤ)).Finite :=
    (Set.finite_singleton (0 : Cell d)).subset fun x hx => by
      by_contra h
      have h' : x ≠ 0 := h
      exact hx (by simp [point, h'])
  obtain ⟨⟨F, hF⟩, hrun⟩ := (h8 d hd).2.1 _ ha
  have F0 := (h8 d hd).1 _ _ hF.run
  have hfin := (hrun F hF.run).2.1
  obtain ⟨-, -, -, hsource, hstable⟩ := h9 d hd Γ (point n) F
  have point0 : ∀ x, 0 ≤ (point n : Cell d → ℤ) x := fun x => by
    unfold point
    by_cases h : x = 0 <;> simp [h]
  have hq : ∀ x, 0 ≤ full F x := fun x => Int.ediv_nonneg (F0 x) (by positivity)
  have hsent : ∀ (x : Cell d) (i : Dir d), 0 ≤ sent (F x) i := fun x i => by
    have h1 : 0 ≤ bitR (F x) i := by unfold bitR; split <;> norm_num
    exact add_nonneg (hq x) h1
  refine ⟨encode (point n) F, ?_, ?_, fun v => ?_⟩
  · refine ((ha.union hfin).prod (Set.finite_univ (α := Kind d))).subset
      fun v hv => ⟨?_, Set.mem_univ _⟩
    obtain ⟨x, k⟩ := v
    by_contra h
    have h1 : (point n : Cell d → ℤ) x = 0 := by
      by_contra h2
      exact h (Or.inl h2)
    have h2 : F x = 0 := le_antisymm (not_lt.1 fun h3 => h (Or.inr h3)) (F0 x)
    refine hv ?_
    cases k <;> simp [encode, full, sent, bitR, h1, h2]
  · rintro ⟨x, k⟩
    cases k with
    | H => exact add_nonneg (point0 x) (hq x)
    | A i l => exact hsent x i
    | B i l j => exact hsent x i
  · rw [hsource n]
    exact hstable hF v

/-- **Row 20 from rows 7, 8, 9, 11 and 15.** -/
theorem row20_of (h7 : Row07) (h8 : Row08) (h9 : Row09) (h11 : Row11) (h15 : Row15) : Row20 := by
  refine ⟨fun d hd Γ N s => ?_, shiftPile h7⟩
  have hD : 0 < bigD d := by unfold bigD; positivity
  obtain ⟨C, N₀, -, H⟩ := h15 d hd
  obtain ⟨z, k⟩ := s
  have h0 : ∃ u, Pile Γ (source (0, k) N) u := by
    have hle : N ≤ bigD d * max N₀ N :=
      le_trans (le_max_right N₀ N) (Nat.le_mul_of_pos_left _ hD)
    by_cases hk : k = .H
    · subst hk
      obtain ⟨w, hw, hw0, hws⟩ := hub_stabilizer h8 h9 hd Γ (max N₀ N)
      exact exists_pile h11 hd Γ _ hle hw hw0 hws
    · obtain ⟨w, hw, hw0, hws⟩ := (H Γ).1 k hk (max N₀ N) (le_max_left _ _)
      exact exists_pile h11 hd Γ _ hle hw hw0 hws
  obtain ⟨u, hu⟩ := h0
  have h1 := shiftPile h7 d hd Γ z (0, k) N u hu
  have h2 : shift z ((0, k) : Vertex d) = (z, k) := by simp [shift]
  rw [h2] at h1
  exact ⟨_, h1, fun u' hu' => (h11 d hd Γ).2.2.2.1 _ _ _ hu' h1⟩

end

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row20_of
