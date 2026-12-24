/-
A cube of side `n` in `ℤ^d` has at least `d (n - 1) n^(d - 1)` nearest-neighbour edges: for each
axis, join every site which is not on the last face to its neighbour one step up that axis.
Lines of the text: l.251 of driven.tex.
-/
import HighDim.Strict.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-- The sites of the cube which are not on the last face of the axis `a`. -/
private def lower (d n : ℕ) (a : Fin d) : Finset (Site d) :=
  Fintype.piFinset (Function.update (fun _ => Finset.Ico (0 : ℤ) n) a
    (Finset.Ico (0 : ℤ) (n - 1 : ℕ)))

private lemma card_lower (d n : ℕ) (a : Fin d) :
    (lower d n a).card = (n - 1) * n ^ (d - 1) := by
  rw [lower, Fintype.card_piFinset]
  simp only [Function.apply_update (fun _ s => Finset.card s)]
  rw [Finset.prod_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
  simp

/-- The edge from a site one step up an axis. -/
private def up {d : ℕ} (p : Σ _ : Fin d, Site d) : Sym2 (Site d) :=
  s(p.2, nbr p.2 (p.1, true))

private lemma nbr_up {d : ℕ} (x : Site d) (a : Fin d) : nbr x (a, true) a = x a + 1 := by
  simp [nbr]

private lemma le_nbr_up {d : ℕ} (x : Site d) (a b : Fin d) : x a ≤ nbr x (b, true) a := by
  simp only [nbr, Function.update_apply]
  split_ifs with h
  · subst h; omega
  · exact le_rfl

private lemma up_injective (d : ℕ) : Function.Injective (up (d := d)) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2
    subst h1
    have hab : a = b := by
      by_contra hab
      have := congrFun h2 a
      simp [nbr, hab] at this
    subst hab
    rfl
  · dsimp only at h1 h2
    have h3 : x a + 1 = y a := (nbr_up x a).symm.trans (congrFun h2 a)
    have h4 : y a ≤ x a := (le_nbr_up y a b).trans_eq (congrFun h1 a).symm
    omega

theorem CubeEdges_holds : CubeEdges := by
  intro d _ n
  have hsub : (Finset.univ.sigma (lower d n)).image up ⊆
      (gridG d (cube d n)).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨⟨a, x⟩, hx, rfl⟩ := Finset.mem_image.1 he
    have hx' := Fintype.mem_piFinset.1 (Finset.mem_sigma.1 hx).2
    have h1 : x ∈ cube d n := Fintype.mem_piFinset.2 fun i => by
      have := hx' i
      rcases eq_or_ne i a with rfl | hi
      · simp only [Function.update_self, Finset.mem_Ico] at this ⊢
        omega
      · simpa only [Function.update_of_ne hi] using this
    have h2 : nbr x (a, true) ∈ cube d n := Fintype.mem_piFinset.2 fun i => by
      have := hx' i
      rcases eq_or_ne i a with rfl | hi
      · simp only [Function.update_self, Finset.mem_Ico, nbr_up] at this ⊢
        omega
      · simpa [nbr, hi] using this
    refine Finset.mem_image.2 ⟨s(⟨x, h1⟩, ⟨_, h2⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    refine ⟨fun h => ?_, Or.inl ⟨(a, true), rfl⟩⟩
    have h3 : x a = nbr x (a, true) a := congrFun (congrArg Subtype.val h) a
    rw [nbr_up] at h3
    omega
  have hle : d * ((n - 1) * n ^ (d - 1)) ≤ edges d (cube d n) := by
    have hcard : (Finset.univ.sigma (lower d n)).card = d * ((n - 1) * n ^ (d - 1)) := by
      simp [Finset.card_sigma, card_lower]
    rw [← hcard, ← Finset.card_image_of_injective _ (up_injective d)]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_zero, zero_sub, mul_neg_one]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d))
      (pow_nonneg le_rfl _)
  · calc (d : ℝ) * (n - 1) * (n : ℝ) ^ (d - 1)
        = ((d * ((n - 1) * n ^ (d - 1)) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pred hn, Nat.cast_pow, mul_assoc]
      _ ≤ (edges d (cube d n) : ℝ) := Nat.cast_le.2 hle

end ArwHighDim.Strict
