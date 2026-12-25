import StoredChipsGroups.Claims

/-!
The stable configurations of the groups are the pairs of heights of the cyclic rule and remainders:
quotient and remainder by `q` at every site.
-/

namespace StoredChips.Groups

theorem heightsAndRemainders : HeightsAndRemainders := by
  intro q a ha d hq V
  have hq0 : 0 < q := hq
  constructor
  · rintro ⟨η, ξ⟩ ⟨η', ξ'⟩ h
    have key : ∀ i, η i = η' i ∧ ξ i = ξ' i := by
      intro i
      have h1 : q * (η i : ℕ) + (ξ i : ℕ) = q * (η' i : ℕ) + (ξ' i : ℕ) :=
        congrArg Fin.val (congrFun h i)
      have h2 := congrArg (· % q) h1
      have h3 := congrArg (· / q) h1
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (ξ i).isLt,
        Nat.mod_eq_of_lt (ξ' i).isLt] at h2
      simp only [Nat.mul_add_div hq0, Nat.div_eq_of_lt (ξ i).isLt,
        Nat.div_eq_of_lt (ξ' i).isLt, Nat.add_zero] at h3
      exact ⟨Fin.ext h3, Fin.ext h2⟩
    exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)
  · intro y
    have hlt : ∀ i, (y i : ℕ) / q < a - 1 + 1 := by
      intro i
      have := Nat.div_lt_of_lt_mul (y i).isLt
      omega
    refine ⟨(fun i => ⟨(y i : ℕ) / q, hlt i⟩, fun i => ⟨(y i : ℕ) % q, Nat.mod_lt _ hq0⟩), ?_⟩
    funext i
    exact Fin.ext (Nat.div_add_mod _ _)

end StoredChips.Groups
