/-
The least mass of an input which visits every site is at most the number of sites, and it is
subadditive under gluing two intervals.
-/
import ExtremalInterval.Pieces

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private lemma mem_cube {n : ℕ} {x : Site 1} : x ∈ cube 1 n ↔ 0 ≤ x 0 ∧ x 0 < n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico]
  exact ⟨fun h => h 0, fun h k => by rw [Subsingleton.elim k 0]; exact h⟩

/-- One particle on every site of the interval. -/
private lemma one_each (n : ℕ) (I : Instrs) :
    ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = n ∧ Covers (cube 1 n) I z := by
  refine ⟨fun x => if x ∈ cube 1 n then 1 else 0, fun x hx => ite_eq_right hx,
    ?_, fun x hx => ⟨[], fun k hk => by simp at hk, by simp [runList, actives, hx]⟩⟩
  have hc : (cube 1 n).card = n := by simp [cube]
  unfold mass
  rw [Finset.sum_congr rfl (g := fun _ => 1) fun x hx => ite_eq_left hx]
  simpa using hc

private lemma attained (n : ℕ) (I : Instrs) :
    ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = Xn n I ∧ Covers (cube 1 n) I z :=
  Nat.sInf_mem (s := {k | ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = k ∧
    Covers (cube 1 n) I z}) ⟨n, one_each n I⟩

/-- `X_n ≤ n` and the first gluing inequality. -/
theorem pXGlue_holds : pXGlue := by
  intro hmono htr
  refine ⟨fun n I => Nat.sInf_le (one_each n I), fun m n I => ?_⟩
  obtain ⟨z1, hs1, hm1, hc1⟩ := attained m I
  obtain ⟨z2, hs2, hm2, hc2⟩ := attained n (shiftI m I)
  set z : Site 1 → ℕ := fun x => z1 x + z2 (x - site m) with hz
  have hsub1 : cube 1 m ⊆ cube 1 (m + n) := fun x hx => by
    rw [mem_cube] at hx ⊢
    push_cast
    omega
  have hmem2 : ∀ x : Site 1, x + site m ∈ shift 1 (site m) (cube 1 n) ↔ x ∈ cube 1 n := fun x => by
    simp [shift]
  have hsub2 : shift 1 (site m) (cube 1 n) ⊆ cube 1 (m + n) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ cube 1 n, y + site m = x :=
      ⟨x - site m, (hmem2 _).1 (by rwa [sub_add_cancel]), sub_add_cancel _ _⟩
    rw [mem_cube] at hy ⊢
    simp only [Pi.add_apply, site]
    push_cast
    omega
  have hsupp : Supported (cube 1 (m + n)) z := fun x hx => by
    have h1 : z1 x = 0 := hs1 x fun h => hx (hsub1 h)
    have h2 : z2 (x - site m) = 0 := hs2 _ fun h => hx (hsub2 (by
      have := (hmem2 _).2 h
      rwa [sub_add_cancel] at this))
    simp [hz, h1, h2]
  have hmass : mass (cube 1 (m + n)) z = Xn m I + Xn n (shiftI m I) := by
    unfold mass
    rw [hz, Finset.sum_add_distrib, ← hm1, ← hm2]
    unfold mass
    congr 1
    · exact (Finset.sum_subset hsub1 fun x _ hx => hs1 x hx).symm
    · rw [← Finset.sum_subset hsub2 fun x _ hx => hs2 _ fun h => hx (by
        have := (hmem2 _).2 h
        rwa [sub_add_cancel] at this), shift, Finset.sum_map]
      simp
  refine Nat.sInf_le ⟨z, hsupp, hmass, fun x hx => ?_⟩
  rw [mem_cube] at hx
  push_cast at hx
  rcases lt_or_ge (x 0) m with h | h
  · have hx1 : x ∈ cube 1 m := mem_cube.2 ⟨hx.1, h⟩
    exact hmono _ _ I z1 z hsub1 (fun y => Nat.le_add_right _ _) x (hc1 x hx1)
  · have hx2 : x - site m ∈ cube 1 n := mem_cube.2 (by
      simp only [Pi.sub_apply, site]
      omega)
    have hv := (htr n m I z2 _).1 (hc2 _ hx2)
    rw [sub_add_cancel] at hv
    exact hmono _ _ I _ z hsub2 (fun y => Nat.le_add_left _ _) x hv

end ArwExtremal
