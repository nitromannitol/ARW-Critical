import LongRange.Release.LevelTwoPiece

/-!
# The coefficient measure after one release

After one release from the root `v` the only term is `({v}, {v}, B)` with `v ∉ B`, and its weight is
the coefficient of `B` in the function of rule (1) (lines 217-219 of the text).
-/

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- After one release the measure is the sum over the roots of what `put` produces. -/
private lemma mu_one (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (τ' : Term V) :
    mu P s p r D 1 τ' = ∑ v, put r ∅ v (phiOne P s p r D ∅ ∅ {v} v) τ' := by
  have hstep : ∀ v : V, step P s p r D (∅, ∅, {v}) τ' =
      put r ∅ v (phiOne P s p r D ∅ ∅ {v} v) τ' := by
    intro v
    unfold step
    dsimp only
    rw [ite_eq_right (Finset.singleton_ne_empty v)]
    simp [stepOne]
  have hinj : Set.InjOn (fun v : V => ((∅, ∅, {v}) : Term V)) (Finset.univ : Finset V) :=
    fun a _ b _ h => Finset.singleton_injective (congrArg (fun τ : Term V => τ.2.2) h)
  simp only [← hstep]
  change ∑ τ : Term V, mu P s p r D 0 τ * step P s p r D τ τ' = _
  have h0 : ∀ τ : Term V, mu P s p r D 0 τ * step P s p r D τ τ' =
      if τ ∈ Finset.univ.image (fun v : V => ((∅, ∅, {v}) : Term V))
        then step P s p r D τ τ' else 0 := by
    intro τ
    simp only [mu, Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := τ), ite_mul, one_mul,
      zero_mul]
  rw [Finset.sum_congr rfl fun τ _ => h0 τ, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_image hinj]

/-- `put` from the empty held set: the held site is the released one. -/
private lemma put_empty (r : ℝ) (u : V) (f : (V → Bool) → ℝ) (τ' : Term V) :
    put r ∅ u f τ' =
      ∑ B : Finset V, if τ' = ({u}, {u}, B \ {u}) then cf (fun _ => r) f B else 0 := by
  have hr : rho (∅ : Finset V) r = fun _ => r := by
    funext i
    simp [rho]
  unfold put
  simp [hr]

/-- The two sets which give the term of `(v, B)`. -/
private lemma put_root (r : ℝ) (u v : V) (B : Finset V) (hv : v ∉ B) (f : (V → Bool) → ℝ) :
    put r ∅ u f ({v}, {v}, B) =
      if u = v then cf (fun _ => r) f B + cf (fun _ => r) f (insert v B) else 0 := by
  rw [put_empty]
  split_ifs with huv
  · subst huv
    have hne : B ≠ insert u B := fun h => hv (h ▸ Finset.mem_insert_self _ _)
    have hf : Finset.univ.filter (fun B' : Finset V => (({u}, {u}, B) : Term V) =
        ({u}, {u}, B' \ {u})) = {B, insert u B} := by
      ext B'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        by_cases hu : u ∈ B'
        · right
          rw [h, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu]
        · left
          rw [h, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hu]
      · rintro (rfl | rfl)
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv]
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hv]
    rw [← Finset.sum_filter, hf, Finset.sum_pair hne]
  · refine Finset.sum_eq_zero fun B' _ => ite_eq_right fun h => huv ?_
    exact (Finset.singleton_injective (congrArg (fun τ : Term V => τ.1) h)).symm

theorem LevelOnePiece_holds : LevelOnePiece := by
  intro V _ _ P s p r D
  refine ⟨fun v B hv => ?_, fun τ hτ => ?_⟩
  · rw [mu_one]
    simp only [put_root r _ v B hv, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    rw [LevelTwo.cf_free _ _ (insert v B) v (Finset.mem_insert_self _ _)
      (LevelTwo.phi_free _ _ _ _ (Finset.notMem_empty v)), add_zero]
  · rw [mu_one] at hτ
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    rw [put_empty] at hu
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hB
    exact ⟨u, rfl, rfl, fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self u)⟩

end Release
end StageB
end ArwLongrange
