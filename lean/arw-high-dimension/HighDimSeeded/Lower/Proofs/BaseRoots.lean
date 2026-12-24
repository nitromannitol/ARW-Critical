/-
The sum over the roots in the piece `BasePiece` of the cut `Poly` (o.393): every root is moved to
`0`, the lattice is mapped to the torus without wrap, and the sum over the roots becomes the
indicator that `F` is a translate of the set.
-/
import HighDimSeeded.Lower.Proofs.Shared.BaseDefs

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut.Base

/-- A placed set is the image of the set placed on the lattice. -/
lemma place0_eq {m d n : ℕ} (B : Finset (Fin m → ℤ)) :
    place0 d n B = (placeZ d B).image (toT n) := by
  unfold place0 placeZ
  rw [Finset.image_image]
  refine Finset.image_congr fun y _ => ?_
  funext i
  simp only [Function.comp_apply, toT]
  split <;> simp

/-- After `R` steps from `0` every coordinate is at most `R`. -/
lemma reach_abs {d R : ℕ} {x : Site d} (h : x ∈ reachV nbr (0 : Site d) R) (i : Fin d) :
    |x i| ≤ (R : ℤ) := by
  obtain ⟨l, hl, rfl⟩ := h
  have walk : ∀ (l : List (Fin d × Bool)) (y : Site d),
      |(l.foldl nbr y) i| ≤ |y i| + l.length := by
    intro l
    induction l with
    | nil => intro y; simp
    | cons e l ih =>
      intro y
      have h1 : |(nbr y e) i| ≤ |y i| + 1 := by
        unfold nbr
        rw [Function.update_apply]
        split
        · rename_i h
          rw [h]
          refine (abs_add_le _ _).trans ?_
          split <;> simp
        · omega
      rw [List.foldl_cons, List.length_cons]
      push_cast
      linarith [ih (nbr y e)]
  have h2 := walk l 0
  simp only [Pi.zero_apply, abs_zero, zero_add] at h2
  exact h2.trans (by exact_mod_cast hl)

/-- The lattice box of radius `n` is mapped injectively to the torus. -/
lemma toT_inj {d n : ℕ} {x y : Site d} (hx : ∀ i, |x i| ≤ (n : ℤ)) (hy : ∀ i, |y i| ≤ (n : ℤ))
    (h : (toT n x : Torus d n) = toT n y) : x = y := by
  funext i
  have h1 : ((x i : ZMod (2 * n + 2))) = (y i : ZMod (2 * n + 2)) := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 : |y i - x i| < ((2 * n + 2 : ℕ) : ℤ) := by
    have := abs_sub (y i) (x i)
    push_cast
    linarith [hx i, hy i]
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

private lemma toT_add {d n : ℕ} (x y : Site d) :
    (toT n (x + y) : Torus d n) = toT n x + toT n y := by
  funext i
  simp [toT]

/-- The root can be moved to `0` on the torus. -/
lemma phiW_shift (tr : TransportStmt) {d n : ℕ} (lam : ℝ) (b₀ k : ℕ) (v : Torus d n)
    (σ : Fin k → Steps d (b₀ + 1)) :
    phiW lam tstep b₀ v k σ
      = Finsupp.mapDomain (mapT (· + v)) (phiW lam tstep b₀ (0 : Torus d n) k σ) := by
  have h := tr (Torus d n) (Torus d n) d d tstep tstep id (· + v) lam b₀ k 0
    (add_left_injective v).injOn (fun x e => by
      funext i
      simp only [tstep, id_eq, Pi.add_apply, Function.update_apply]
      split_ifs with h <;> (try subst h) <;> ring) σ
  simpa only [zero_add, id_eq] using h

/-- From the root `0` the torus run is the image of the lattice run, for a large torus. -/
lemma phiW_toT (tr : TransportStmt) {d n : ℕ} (lam : ℝ) (b₀ k : ℕ)
    (σ : Fin k → Steps d (b₀ + 1)) (hn : k * (b₀ + 1) ≤ n) :
    phiW lam tstep b₀ (0 : Torus d n) k σ
      = Finsupp.mapDomain (mapT (toT n)) (phiW lam nbr b₀ (0 : Site d) k σ) := by
  have hinj : Set.InjOn (toT n : Site d → Torus d n) (reachV nbr (0 : Site d) (k * (b₀ + 1))) :=
    fun x hx y hy h => toT_inj (fun i => (reach_abs hx i).trans (by exact_mod_cast hn))
      (fun i => (reach_abs hy i).trans (by exact_mod_cast hn)) h
  have h0 : (toT n (0 : Site d) : Torus d n) = 0 := funext fun i => by simp [toT]
  have h := tr (Site d) (Torus d n) d d nbr tstep id (toT n) lam b₀ k 0 hinj (fun x e => by
    funext i
    simp only [toT, nbr, tstep, id_eq, Function.update_apply]
    split_ifs <;> push_cast <;> ring) σ
  rw [h0] at h
  simpa only [id_eq] using h

/-- No wrap: the roots which carry `F` to `B` on the torus. -/
lemma roots_count {d n R M : ℕ} {B F : Finset (Site d)} (hB : B.Nonempty)
    (hBM : ∀ y ∈ B, ∀ i, |y i| ≤ (M : ℤ)) (hF : ∀ x ∈ F, ∀ i, |x i| ≤ (R : ℤ))
    (hn : R + 2 * M ≤ n) :
    open scoped Classical in
    (Finset.univ.filter fun v : Torus d n =>
        (F.image (toT n)).image (· + v) = B.image (toT n)).card
      = if IsTr B F then 1 else 0 := by
  classical
  have box : ∀ A A' : Finset (Site d), (∀ x ∈ A, ∀ i, |x i| ≤ (n : ℤ)) →
      (∀ x ∈ A', ∀ i, |x i| ≤ (n : ℤ)) →
      A.image (toT n : Site d → Torus d n) = A'.image (toT n) → A = A' := by
    intro A A' hA hA' h
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem (toT n) hx)
      exact toT_inj (hA' y hy) (hA x hx) hyx ▸ hy
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (h.symm ▸ Finset.mem_image_of_mem (toT n) hx)
      exact toT_inj (hA y hy) (hA' x hx) hyx ▸ hy
  have back : ∀ u y : Site d, (toT n (y + u) : Torus d n) + -toT n u = toT n y := by
    intro u y
    rw [toT_add, add_neg_cancel_right]
  have key : ∀ v : Torus d n, (F.image (toT n)).image (· + v) = B.image (toT n) →
      ∃ u : Site d, F = B.image (· + u) ∧ v = -toT n u := by
    intro v h
    have hFne : F.Nonempty := by
      have := hB.image (toT n : Site d → Torus d n)
      rw [← h, Finset.image_nonempty, Finset.image_nonempty] at this
      exact this
    obtain ⟨f, hf⟩ := hFne
    obtain ⟨b, hb, hbf⟩ := Finset.mem_image.1
      (h ▸ Finset.mem_image_of_mem (· + v) (Finset.mem_image_of_mem (toT n) hf))
    have hv : v = -toT n (f - b) := by
      have h1 : (toT n (f - b) : Torus d n) + toT n b = toT n f := by
        rw [← toT_add, sub_add_cancel]
      exact eq_neg_of_add_eq_zero_right (add_right_cancel (b := toT n b) (by
        rw [zero_add, add_right_comm, h1, ← hbf]))
    refine ⟨f - b, box F _ (fun x hx i => (hF x hx i).trans (by omega)) ?_ ?_, hv⟩
    · intro x hx i
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have h1 := abs_le.1 (hBM y hy i)
      have h2 := abs_le.1 (hF f hf i)
      have h3 := abs_le.1 (hBM b hb i)
      rw [abs_le, Pi.add_apply, Pi.sub_apply]
      omega
    · apply Finset.image_injective (add_left_injective v)
      rw [h, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun y _ => ?_
      simp only [Function.comp_apply, hv, back]
  have uniq : ∀ u u' : Site d, B.image (· + u) = B.image (· + u') → u = u' := by
    intro u u' h
    have h1 := congrArg (fun A : Finset (Site d) => ∑ x ∈ A, x) h
    simp only [Finset.sum_image fun a _ b _ h => add_right_cancel h, Finset.sum_add_distrib,
      Finset.sum_const, add_right_inj] at h1
    funext i
    have h2 := congrFun h1 i
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at h2
    exact mul_left_cancel₀ (by exact_mod_cast Finset.card_ne_zero.2 hB) h2
  split_ifs with htr
  · obtain ⟨u, hu⟩ := htr
    refine Finset.card_eq_one.2 ⟨-toT n u, Finset.ext fun v => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨u', hu', hv⟩ := key v h
      rw [hv, uniq u u' (hu.symm.trans hu')]
    · rintro rfl
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hu, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun y _ => ?_
      simp only [Function.comp_apply, back]
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ h => htr ?_)
    obtain ⟨u, hu, -⟩ := key v h
    exact ⟨u, hu⟩

/-- The sum over the roots, from the average over histories (`haC`) and the range of the terms
(`hreach`). -/
lemma sum_roots_of (tr : TransportStmt) {b₀ d n k m M : ℕ} {lam r p : ℝ}
    (B : Finset (Fin m → ℤ)) (hB : B.Nonempty) (hBM : ∀ y ∈ B, ∀ i, |y i| ≤ (M : ℤ))
    (hn : k * (b₀ + 1) + 2 * M ≤ n)
    (haC : ∀ (v : Torus d n) (A : Finset (Torus d n)),
      aC lam r p b₀ v k A
        = (∑ σ : Fin k → Steps d (b₀ + 1), ev (rd (· = A) (phiW lam tstep b₀ v k σ)) r p 0)
            / Fintype.card (Fin k → Steps d (b₀ + 1)))
    (hreach : ∀ (σ : Fin k → Steps d (b₀ + 1)) (t : TermV (Site d)),
      t ∈ (phiW lam nbr b₀ (0 : Site d) k σ).support →
      ∀ x ∈ t.1 ∪ t.2.1 ∪ t.2.2, x ∈ reachV nbr (0 : Site d) (k * (b₀ + 1))) :
    ∑ v : Torus d n, aC lam r p b₀ v k (place0 d n B)
      = (∑ σ : Fin k → Steps d (b₀ + 1),
          ev (rd (IsTr (placeZ d B)) (phiW lam nbr b₀ (0 : Site d) k σ)) r p 0)
          / Fintype.card (Fin k → Steps d (b₀ + 1)) := by
  classical
  simp only [haC]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have poly : ∑ v : Torus d n, rd (· = place0 d n B) (phiW lam tstep b₀ v k σ)
      = rd (IsTr (placeZ d B)) (phiW lam nbr b₀ (0 : Site d) k σ) := by
    have moved : ∀ v : Torus d n, rd (· = place0 d n B) (phiW lam tstep b₀ v k σ)
        = rd (fun F => (F.image (toT n)).image (· + v) = place0 d n B)
            (phiW lam nbr b₀ (0 : Site d) k σ) := by
      intro v
      rw [phiW_shift tr lam b₀ k v σ, rd_mapDomain, phiW_toT tr lam b₀ k σ (by omega),
        rd_mapDomain]
    rw [Finset.sum_congr rfl fun v _ => moved v]
    simp only [rd, Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hC : t.2.2 = ∅
    swap
    · simp [hC]
    simp only [hC, true_and]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
    have hcount := roots_count (d := d) (n := n) (R := k * (b₀ + 1)) (M := M)
      (B := placeZ d B) (F := t.2.1) (hB.image _)
      (fun y hy i => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        dsimp only
        split
        · exact hBM z hz _
        · simp)
      (fun x hx i => reach_abs (hreach σ t ht x (by simp [hx])) i) hn
    rw [← place0_eq] at hcount
    split_ifs with htr
    · rw [ite_eq_left htr] at hcount
      convert one_smul ℕ _
    · rw [ite_eq_right htr] at hcount
      convert zero_smul ℕ _
  have h := congrArg (fun P => ev P r p 0) poly
  simpa only [ev, map_sum] using h

end ArwHighDim.Seeded.Lower.LowerCut.Base
