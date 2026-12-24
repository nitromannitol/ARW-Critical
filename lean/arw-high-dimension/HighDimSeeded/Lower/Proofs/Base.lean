import HighDimSeeded.Lower.Proofs.BaseRoots
import HighDimSeeded.Lower.Proofs.Shared.PhiReach

/-!
The assembly for one placed finite set: the family on the integer lattice is coherent under
renaming the axes, so its average over all words is a polynomial in `1 / (2 d)`.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut.Base

variable {m d : ℕ}

private lemma axisE_at (ι : Fin m ↪ Fin d) (flip : Fin m → Bool) (x : Site m) (a : Fin m) :
    axisE ι flip x (ι a) = if flip a then -x a else x a := by
  unfold axisE
  rw [Finset.sum_eq_single a (fun b _ hb => ite_eq_right fun e => hb (ι.injective e))
    (fun h => absurd (Finset.mem_univ a) h), ite_eq_left rfl]

private lemma axisE_add (ι : Fin m ↪ Fin d) (flip : Fin m → Bool) (x y : Site m) :
    axisE ι flip (x + y) = axisE ι flip x + axisE ι flip y := by
  funext i
  simp only [axisE, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private lemma axisE_injective (ι : Fin m ↪ Fin d) (flip : Fin m → Bool) :
    Function.Injective (axisE ι flip) := by
  intro x y h
  funext a
  have e := congrFun h (ι a)
  rw [axisE_at, axisE_at] at e
  split at e
  · exact neg_injective e
  · exact e

private lemma axisE_nbr (ι : Fin m ↪ Fin d) (flip : Fin m → Bool) (x : Site m)
    (e : Fin m × Bool) :
    axisE ι flip (nbr x e) = nbr (axisE ι flip x) (ι e.1, xor (flip e.1) e.2) := by
  have h : ∀ {k : ℕ} (z : Site k) (p : Fin k × Bool),
      nbr z p = z + Pi.single p.1 (if p.2 then (1 : ℤ) else -1) := by
    intro k z p
    funext i
    rw [nbr, Function.update_apply, Pi.add_apply, Pi.single_apply]
    split
    · next hi => rw [hi]
    · rw [add_zero]
  have one : axisE ι flip (Pi.single e.1 (if e.2 then (1 : ℤ) else -1))
      = Pi.single (ι e.1) (if xor (flip e.1) e.2 then (1 : ℤ) else -1) := by
    funext i
    unfold axisE
    rw [Finset.sum_eq_single e.1 (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
      Pi.single_apply]
    by_cases hi : i = ι e.1
    · rw [ite_eq_left hi.symm, ite_eq_left hi]
      cases flip e.1 <;> cases e.2 <;> rfl
    · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]
  rw [h, h, axisE_add, one]

private lemma axisE_placeZ {m' : ℕ} (ι : Fin m' ↪ Fin d) (flip : Fin m' → Bool) (hm : m ≤ m')
    (h : ∀ a : Fin m', a.val < m → (ι a).val = a.val ∧ flip a = false)
    (B : Finset (Fin m → ℤ)) : (placeZ m' B).image (axisE ι flip) = placeZ d B := by
  unfold placeZ
  rw [Finset.image_image]
  refine Finset.image_congr fun y _ => ?_
  funext i
  simp only [Function.comp_apply]
  by_cases hi : i.val < m
  · have ha := h ⟨i.val, hi.trans_le hm⟩ hi
    have e : ι ⟨i.val, hi.trans_le hm⟩ = i := Fin.ext ha.1
    rw [dite_eq_left hi]
    conv_lhs => rw [← e]
    rw [axisE_at, ha.2]
    simp [hi]
  · rw [dite_eq_right hi]
    unfold axisE
    refine Finset.sum_eq_zero fun a _ => ?_
    split
    · next e =>
      have ha : ¬a.val < m := fun c => hi (by rw [← e, (h a c).1]; exact c)
      simp [ha]
    · rfl

private lemma isTr_image {d' : ℕ} (φ : Site d → Site d') (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hinj : Function.Injective φ) {B : Finset (Site d)} (hB : B.Nonempty) (F : Finset (Site d)) :
    IsTr (B.image φ) (F.image φ) ↔ IsTr B F := by
  have shift : ∀ u : Site d, (B.image (· + u)).image φ = (B.image φ).image (· + φ u) := by
    intro u
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hadd x u
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨b, hb⟩ := hB
    have hm : φ b + v ∈ F.image φ := by
      rw [hv]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb)
    obtain ⟨f, -, hf⟩ := Finset.mem_image.1 hm
    have e : φ (f - b) = v := by
      have h := hadd (f - b) b
      rw [sub_add_cancel, hf, add_comm (φ b)] at h
      exact (add_right_cancel h).symm
    exact ⟨f - b, Finset.image_injective hinj (by rw [shift, e, hv])⟩
  · rintro ⟨u, rfl⟩
    exact ⟨φ u, shift u⟩

/-- The family is the same for every `d` up to renaming the unmarked axes. -/
private lemma fW_relab (tr : TransportStmt) (lam : ℝ) (b₀ k : ℕ) (B : Finset (Fin m → ℤ))
    (hB : B.Nonempty)
    (ι : Fin (m + Fintype.card (Fin k × Node (b₀ + 1))) ↪ Fin d)
    (flip : Fin (m + Fintype.card (Fin k × Node (b₀ + 1))) → Bool)
    (h : ∀ a, a.val < m → (ι a).val = a.val ∧ flip a = false)
    (w : Fin k × Node (b₀ + 1) → Fin (m + Fintype.card (Fin k × Node (b₀ + 1))) × Bool) :
    fW lam b₀ k B d (relab ι flip w) = fW lam b₀ k B _ w := by
  have zero : axisE ι flip 0 = 0 := by
    funext i
    simp [axisE]
  have t := tr (Site (m + Fintype.card (Fin k × Node (b₀ + 1)))) (Site d) _ d nbr nbr
    (fun e => (ι e.1, xor (flip e.1) e.2)) (axisE ι flip) lam b₀ k 0
    (axisE_injective ι flip).injOn (axisE_nbr ι flip) fun i u => w (i, u)
  rw [zero] at t
  unfold fW
  rw [show (fun i u => relab ι flip w (i, u))
      = fun i u => (ι (w (i, u)).1, xor (flip (w (i, u)).1) (w (i, u)).2) from rfl, t,
    rd_mapDomain, ← axisE_placeZ ι flip (Nat.le_add_right _ _) h B]
  congr 1
  funext F
  refine propext (isTr_image _ (axisE_add ι flip) (axisE_injective ι flip) ?_ F)
  exact hB.image _

/-- The histories are the words on `Fin k × Node (b₀ + 1)`. -/
private lemma sum_words (lam r p : ℝ) (b₀ k d : ℕ) (B : Finset (Fin m → ℤ)) :
    (∑ σ : Fin k → Steps d (b₀ + 1),
        ev (rd (IsTr (placeZ d B)) (phiW lam nbr b₀ (0 : Site d) k σ)) r p 0)
        / Fintype.card (Fin k → Steps d (b₀ + 1))
      = (∑ w, ev (fW lam b₀ k B d w) r p 0)
          / (2 * d : ℝ) ^ Fintype.card (Fin k × Node (b₀ + 1)) := by
  congr 1
  · exact ((Equiv.curry (Fin k) (Node (b₀ + 1)) (Fin d × Bool)).sum_comp fun σ =>
      ev (rd (IsTr (placeZ d B)) (phiW lam nbr b₀ (0 : Site d) k σ)) r p 0).symm
  · rw [← Fintype.card_congr (Equiv.curry (Fin k) (Node (b₀ + 1)) (Fin d × Bool)),
      Fintype.card_fun, Fintype.card_prod (Fin d), Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [mul_comm (d : ℝ)]

/-- **The assembly for one placed finite set**, from the sum over the roots on the lattice. -/
theorem BasePiece_of
    (roots : HistStmt → TransportStmt → ∀ {b₀ d n k m M : ℕ} {lam r p : ℝ},
      0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
      ∀ B : Finset (Fin m → ℤ), B.Nonempty → (∀ y ∈ B, ∀ i, |y i| ≤ (M : ℤ)) →
      k * (b₀ + 1) + 2 * M ≤ n →
      ∑ v : Torus d n, aC lam r p b₀ v k (place0 d n B)
        = (∑ σ : Fin k → Steps d (b₀ + 1),
            ev (rd (IsTr (placeZ d B)) (phiW lam nbr b₀ (0 : Site d) k σ)) r p 0)
            / Fintype.card (Fin k → Steps d (b₀ + 1))) :
    BasePiece := by
  intro hist tr count lam hlam q _ m B hB
  have P : ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℝ, ∀ d : ℕ,
      m + Fintype.card (Fin k × Node (2 * q + 1)) ≤ d → 0 < d → ∀ r p : ℝ,
        (∑ w, ev (fW lam (2 * q) k B d w) r p 0)
          / (2 * d : ℝ) ^ Fintype.card (Fin k × Node (2 * q + 1)) = ev P r p (tauOf d) :=
    fun k => count (Fin k × Node (2 * q + 1)) m (fun d w => fW lam (2 * q) k B d w)
      fun d ι flip h w => fW_relab tr lam (2 * q) k B hB ι flip h w
  choose c hc using P
  refine ⟨∑ k ∈ Finset.range q, c k, fun p₀ hp₀ => ?_⟩
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  refine ⟨max d₁ (m + Fintype.card (Fin q × Node (2 * q + 1))), fun d hd => ?_⟩
  obtain ⟨hd0, hr⟩ := h₁ d (le_trans (le_max_left _ _) hd)
  set M := ∑ y ∈ B, ∑ i, (y i).natAbs with hM
  have hBM : ∀ y ∈ B, ∀ i, |y i| ≤ (M : ℤ) := by
    intro y hy i
    rw [Int.abs_eq_natAbs, Int.ofNat_le]
    exact (Finset.single_le_sum (f := fun i => (y i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun y => ∑ i, (y i).natAbs)
      (fun _ _ => Nat.zero_le _) hy)
  refine ⟨q * (2 * q + 1) + 2 * M, fun n hn z p hz hp => ?_⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  unfold cT
  rw [Finset.sum_comm]
  simp only [ev, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkq : k < q := Finset.mem_range.1 hk
  have hkn : k * (2 * q + 1) + 2 * M ≤ n :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hkq.le) _) hn
  have hkd : m + Fintype.card (Fin k × Node (2 * q + 1)) ≤ d := by
    refine le_trans (Nat.add_le_add_left ?_ m) (le_trans (le_max_right _ _) hd)
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hkq.le
  rw [roots hist tr hd0 hlam (hr z hz) hp' B hB hBM hkn, sum_words]
  exact hc k d hkd hd0 _ _

/-- **The assembly for one placed finite set** (o.383, o.393). -/
theorem BasePiece_holds : BasePiece :=
  BasePiece_of fun hist tr {b₀ _ _ k _ _ lam _ _} hd hlam hr hp B hB hBM hn =>
    sum_roots_of tr B hB hBM hn (fun v A => aC_eq hist hd hlam hr hp v k A)
      fun σ t ht => phiW_reach lam nbr b₀ 0 k σ t ht

end ArwHighDim.Seeded.Lower.LowerCut.Base
