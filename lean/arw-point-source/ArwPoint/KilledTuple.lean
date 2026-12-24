/-
The stabilization of a cube, with no particles from outside, is a tuple which satisfies the
domain, vanishing, growth, balance and stability conditions.
-/
import ArwPoint.PiecesB
import ArwPoint.Toppling

open ArwMonotonicity ArwDensity

namespace ArwPoint

theorem KilledTuple_holds : KilledTuple := by
  intro hbal hsub d _ _ lam _ W hW h ins hfin N R M hcap
  have hinput : ∀ z, input h ∅ z = h z := fun z => by simp [input]
  refine ⟨Or.inl ⟨W, hW, rfl⟩, Or.inl rfl, fun x hx => ?_, hcap, fun x _ hx => ?_,
    fun Q _ hQW _ x hx => ?_⟩
  · have h0 : (arwModel d lam).jumps W h ins x = 0 := by
      change (if odoV d W (h, ins) x = ⊤ then ⊤
        else (jumpsOut d (h, ins) x (odoV d W (h, ins) x).toNat : ℕ∞)) = 0
      rw [odoV_eq_zero_of_notMem (h, ins) (by simpa using hx)]
      simp [jumpsOut]
    change ((arwModel d lam).jumps W h ins x).toNat = 0
    rw [h0]
    rfl
  · rw [hinput]
    exact hbal d lam W h ins hfin x (by simpa using hx)
  · have hsubset : Q ⊆ W := by exact_mod_cast hQW
    have h1 := hsub d lam W Q hsubset h ins hfin x hx
    simp only [hinput]
    rw [h1.1, h1.2]
    refine ⟨ENat.natCast_toNat ?_, rfl⟩
    change (if odoV d W (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d W (h, ins) x).toNat : ℕ∞)) ≠ ⊤
    rw [ite_eq_right (hfin x)]
    exact ENat.natCast_ne_top _

end ArwPoint
