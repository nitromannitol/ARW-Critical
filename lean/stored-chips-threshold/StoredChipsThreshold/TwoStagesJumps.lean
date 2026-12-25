import StoredChipsThreshold.RequiredJumps
import StoredChipsThreshold.Claims

/-!
`TwoStagesJumps`. If the first stage fills every site and the walks of the second end, then a site
has had `B` more arrivals than jumps in the two stages. If the whole stabilization is finite, it and
the run that goes on after the two stages read the height of a site at the same time.
-/

open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold

open TwoStage

theorem twoStagesJumps_holds : TwoStagesLegal → TwoStagesJumps := by
  intro twoStagesLegal d _ V B b h e hb hF hS
  refine ⟨fun x hx => (bothA_eq hF hS hx).symm, fun hfin x hx => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = excess V (after b (bothA B V h e)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Site d → ℕ, ρ = madeJumps V (deliver V (after e (bothJ B V h e)) E)
    (after (after e (bothJ B V h e)) E, after b (bothA B V h e)) := ⟨_, rfl⟩
  have hu : madeJumps V h (e, b) = fun y => bothJ B V h e y + (E y + ρ y) := by
    funext y
    have h1 := (twoStagesLegal d V B b h e hb hF).2 hS y
    change jumps V h e b y = ((bothJ B V h e y + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞)
      + jumps V (deliver V (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
        (after (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
        (after b (bothA B V h e)) y at h1
    rw [← hE] at h1
    have h2 : jumps V (deliver V (after e (bothJ B V h e)) E)
        (after (after e (bothJ B V h e)) E) (after b (bothA B V h e)) y ≠ ⊤ := fun htop =>
      hfin y (by rw [h1, htop, add_top])
    have h3 : (ρ y : ℕ∞) = jumps V (deliver V (after e (bothJ B V h e)) E)
        (after (after e (bothJ B V h e)) E) (after b (bothA B V h e)) y := by
      rw [hρ]
      exact ENat.natCast_toNat h2
    rw [← h3, ← Nat.cast_add, add_assoc] at h1
    change (jumps V h e b y).toNat = _
    rw [h1, ENat.toNat_natCast]
  have hA : arrived V h (e, b) x = bothA B V h e x
      + arrived V (deliver V (after e (bothJ B V h e)) E)
        (after (after e (bothJ B V h e)) E, after b (bothA B V h e)) x := by
    have h1 : bothA B V h e x = h x + deliver V e (bothJ B V h e) x := ite_eq_left hx
    unfold arrived
    rw [ite_eq_left hx, ite_eq_left hx, ← hρ, hu, deliver_add, deliver_add, h1]
    change h x + (deliver V e (bothJ B V h e) x
        + (deliver V (after e (bothJ B V h e)) E x
          + deliver V (after (after e (bothJ B V h e)) E) ρ x))
      = h x + deliver V e (bothJ B V h e) x
        + (deliver V (after e (bothJ B V h e)) E x
          + deliver V (after (after e (bothJ B V h e)) E) ρ x)
    omega
  change b x (arrived V h (e, b) x) = b x (bothA B V h e x
    + arrived V (deliver V (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
      (after (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))),
        after b (bothA B V h e)) x)
  rw [← hE, hA]

end HeightStacks.Threshold
