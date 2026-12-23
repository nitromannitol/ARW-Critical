/-
Independent wired configurations on cubes of side `R` are stochastically below the wired
configuration on a large cube, restricted to translated copies of the small one. Also the sites of a cube, and that the copies
together hold at most all the particles.
-/
import Incompressibility.Pieces
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

lemma mem_cube {d w : ℕ} {x : Site d} : x ∈ cube d w ↔ ∀ k, 0 ≤ x k ∧ x k < (w : ℤ) := by
  simp [cube, Fintype.mem_piFinset]

lemma card_cube (d w : ℕ) : (cube d w).card = w ^ d := by
  simp [cube]

/-- The restriction of a pattern on the cube of side `n` to the copies of the cube of side `R`,
each read on the cube of side `R`. -/
def copyRes {d : ℕ} (R n : ℕ) (h : ∀ j ∈ cube d (n / (R + 1)), Th.copy d R j ⊆ cube d n)
    (y : cube d n → Bool) (j : cube d (n / (R + 1))) (v : cube d R) : Bool :=
  y ⟨v.1 + (fun i => ((R : ℤ) + 1) * j.1 i + 1),
    h j j.2 (Finset.mem_map.2 ⟨v.1, v.2, rfl⟩)⟩

/-- The copies together hold at most all the particles. -/
lemma copies_le (geo : Th.GridFacts) {d R n : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    (h : ∀ j ∈ cube d (n / (R + 1)), Th.copy d R j ⊆ cube d n) (y : cube d n → Bool) :
    ∑ j, ArwDensity.occ (copyRes R n h y j) ≤ ArwDensity.occ y := by
  have : NeZero d := ⟨by omega⟩
  unfold ArwDensity.occ
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨p.2.1 + (fun i => ((R : ℤ) + 1) * p.1.1 i + 1),
    h _ p.1.2 (Finset.mem_map.2 ⟨p.2.1, p.2.2, rfl⟩)⟩) (fun p hp => ?_) fun p _ q _ hpq => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2⟩
  obtain ⟨j, v⟩ := p
  obtain ⟨k, w⟩ := q
  have hv := congrArg Subtype.val hpq
  dsimp only at hv
  have hjk : j = k := by
    by_contra hne
    exact ((geo d hd R n hR).2.1 _ j.2 _ k.2 (fun hh => hne (Subtype.ext hh)) _
      (Finset.mem_map.2 ⟨v.1, v.2, rfl⟩) _ (Finset.mem_map.2 ⟨w.1, w.2, rfl⟩)).1 hv
  subst hjk
  obtain rfl : v = w := Subtype.ext (add_right_cancel hv)
  rfl

/-- Independent wired configurations on the cube of side `R`, one for each copy, are below the
wired configuration on the cube of side `n` restricted to the copies. -/
theorem wired_copies (geo : Th.GridFacts) (dom : BlockDomination) {d : ℕ} {lam : ℝ}
    (hd : 2 ≤ d) (hlam : 0 < lam) {R n : ℕ} (hR : 1 ≤ R)
    (h : ∀ j ∈ cube d (n / (R + 1)), Th.copy d R j ⊆ cube d n)
    (F : (cube d (n / (R + 1)) → cube d R → Bool) → ℝ) (hF : Monotone F) :
    (∑ x : cube d (n / (R + 1)) → cube d R → Bool, (∏ j, wired d lam (cube d R) (x j)) * F x)
      ≤ ∑ y : cube d n → Bool, wired d lam (cube d n) y * F (copyRes R n h y) := by
  have : NeZero d := ⟨by omega⟩
  set z : cube d (n / (R + 1)) → Site d := fun j i => ((R : ℤ) + 1) * j.1 i + 1 with hz
  set e := (cube d (n / (R + 1))).equivFin with he
  set A : Fin (cube d (n / (R + 1))).card → Finset (Site d) :=
    fun k => Th.copy d R (e.symm k).1 with hA
  have G := geo d hd R n hR
  have hsub : ∀ k, A k ⊆ cube d n := fun k => h _ (e.symm k).2
  have hfar : ∀ k l, k ≠ l → ∀ x ∈ A k, ∀ y ∈ A l, x ≠ y ∧ ¬ Adj x y := fun k l hkl =>
    G.2.1 _ (e.symm k).2 _ (e.symm l).2 fun hh => hkl (e.symm.injective (Subtype.ext hh))
  have hmem : ∀ j (v : Site d), v ∈ cube d R ↔ v + z j ∈ A (e j) := by
    intro j v
    simp only [hA, Equiv.symm_apply_apply]
    exact (Finset.mem_map' (Equiv.addRight (z j)).toEmbedding).symm
  let ψ : ∀ j, cube d R ≃ A (e j) := fun j => (Equiv.addRight (z j)).subtypeEquiv (hmem j)
  let Φ := Equiv.piCongr (W := fun _ : cube d (n / (R + 1)) => cube d R → Bool)
    (Z := fun k => A k → Bool) e fun j => Equiv.arrowCongr (ψ j) (Equiv.refl Bool)
  have hΦ : ∀ x j v, Φ x (e j) (ψ j v) = x j v := by
    intro x j v
    simp only [Φ, Equiv.piCongr_apply_apply]
    simp [Equiv.arrowCongr]
  refine le_of_eq_of_le ?_ (dom d lam (by omega) hlam _ A (cube d n) hsub hfar
    (fun w => F fun j v => w (e j) (ψ j v)) fun a b hab => hF fun j v => hab (e j) (ψ j v))
  refine Fintype.sum_equiv Φ _ _ fun x => ?_
  simp only [hΦ]
  congr 1
  refine Fintype.prod_equiv e _ _ fun j => ?_
  have cov := (family_wired (d := d) (lam := lam) (by omega) hlam).cov (z (e.symm (e j)))
    (cube d R) (Φ x (e j))
  refine (cov.trans (congrArg _ (funext fun v => ?_))).symm
  rw [← hΦ x j v]
  refine congrArg (Φ x (e j)) (Subtype.ext ?_)
  change v.1 + z (e.symm (e j)) = v.1 + z j
  rw [e.symm_apply_apply]

end ArwIncompressibility
