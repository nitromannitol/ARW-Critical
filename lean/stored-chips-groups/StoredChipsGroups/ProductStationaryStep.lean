import StoredChipsGroups.Claims

/-!
The product law is stationary (S l.431-434): it is a law, and it is unchanged by an addition at
every single site, hence by an addition at a uniform site.
-/

namespace StoredChips.Groups

theorem productStationaryStep : ProductStationaryStep := by
  intro hb hc q a ha d _ hq V hV p0 p hp0 hp
  have hbij := hb q a ha d hq V
  refine ⟨fun y => ?_, ?_, ?_⟩
  · obtain ⟨⟨η, ξ⟩, rfl⟩ := hbij.2 y
    rw [hp]
    exact div_nonneg (hp0.1 η) (by positivity)
  · rw [← (Equiv.ofBijective _ hbij).sum_comp p, Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun η _ => ?_) hp0.2.1
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h : ∀ ξ : V → Fin q, p (Equiv.ofBijective _ hbij (η, ξ)) = p0 η / (q : ℝ) ^ V.card :=
      fun ξ => hp η ξ
    rw [Finset.sum_congr rfl fun ξ _ => h ξ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hq0)
  · funext y
    have h := hc q a ha d hq V hV p0 p hp0 hp
    have hV0 : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hV).ne'
    unfold driven
    rw [Finset.sum_congr rfl fun i _ => h i y, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hV0

end StoredChips.Groups
