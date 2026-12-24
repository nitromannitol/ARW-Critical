/-
The inputs of a small cube. Its input is the initial field plus the particles arriving through the
edges that leave the cube and the two particles of each seeded site, so it takes one of
polynomially many values for every power of `R`, whatever the field, the instructions and the tuple.
-/
import ArwPoint.PiecesB
import ArwPoint.PieceHigh
import ArwStacks.S1c1
import Batteries.Tactic.OpenPrivate

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

open private run_congr finalOcc_congr from ArwPoint.PieceHigh

variable {d : ℕ}

/-- The jumps and the occupation on `Q` depend on the input only through its values on `Q`. -/
lemma jumps_occ_congr [NeZero d] (lam : ℝ) (Q : Finset (Site d)) {h h' : Site d → ℕ}
    (hh : ∀ x ∈ Q, h x = h' x) (ins : Site d → ℕ → Instr d) {x : Site d} (hx : x ∈ Q) :
    (arwModel d lam).jumps Q h ins x = (arwModel d lam).jumps Q h' ins x ∧
      (arwModel d lam).occ Q h ins x = (arwModel d lam).occ Q h' ins x := by
  have leg : ∀ g g' : Site d → ℕ, (∀ x ∈ Q, g x = g' x) → ∀ l,
      Legal d Q (g, ins) l → Legal d Q (g', ins) l := by
    intro g g' hg l hl k hk
    have hmem : ∀ y ∈ l.take k, y ∈ Q := fun y hy => by
      obtain ⟨n, hn, e⟩ := List.getElem_of_mem (List.mem_of_mem_take hy)
      exact e ▸ (hl n hn).1
    refine ⟨(hl k hk).1, ?_⟩
    rw [← (run_congr Q hg ins _ hmem).2 _ (hl k hk).1]
    exact (hl k hk).2
  have hodo : odoV d Q (h, ins) = odoV d Q (h', ins) := by
    funext y
    exact le_antisymm (iSup₂_le fun l hl => le_iSup₂_of_le l (leg h h' hh l hl) le_rfl)
      (iSup₂_le fun l hl => le_iSup₂_of_le l (leg h' h (fun x hx => (hh x hx).symm) l hl) le_rfl)
  refine ⟨?_, finalOcc_congr Q hh ins hx⟩
  show (if odoV d Q (h, ins) x = ⊤ then (⊤ : ℕ∞)
      else (jumpsOut d (h, ins) x (odoV d Q (h, ins) x).toNat : ℕ∞))
    = if odoV d Q (h', ins) x = ⊤ then ⊤
      else (jumpsOut d (h', ins) x (odoV d Q (h', ins) x).toNat : ℕ∞)
  rw [hodo]
  rfl

private lemma mem_shift_cube {z x : Site d} {s : ℕ} :
    x ∈ ArwDensity.shift d z (cube d s) ↔ ∀ i, z i ≤ x i ∧ x i < z i + s := by
  simp only [ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  have : (Equiv.addRight z).symm x i = x i - z i := by
    simp [sub_eq_add_neg]
  rw [this]
  omega

/-- The edges `(y, e)` with `y` in the cube and `y + e` outside. -/
private def outEdges (z : Site d) (s : ℕ) : Finset (Site d × (Fin d × Bool)) :=
  (ArwDensity.shift d z (cube d s) ×ˢ Finset.univ).filter
    fun p => nbr p.1 p.2 ∉ ArwDensity.shift d z (cube d s)

private lemma face_card (z : Site d) (s : ℕ) (e : Fin d × Bool) :
    ((ArwDensity.shift d z (cube d s)).filter
      fun y => nbr y e ∉ ArwDensity.shift d z (cube d s)).card ≤ s ^ (d - 1) := by
  classical
  set T : Finset ({j : Fin d // j ≠ e.1} → ℤ) :=
    Fintype.piFinset fun j => Finset.Ico (z j.1) (z j.1 + s)
  have hT : T.card = s ^ (d - 1) := by
    simp [T, Finset.prod_const]
  rw [← hT]
  have face : ∀ y ∈ ArwDensity.shift d z (cube d s), nbr y e ∉ ArwDensity.shift d z (cube d s) →
      y e.1 = if e.2 then z e.1 + s - 1 else z e.1 := by
    intro y hy hn
    rw [mem_shift_cube] at hy
    have h1 : ¬ (z e.1 ≤ nbr y e e.1 ∧ nbr y e e.1 < z e.1 + s) := by
      intro h
      refine hn (mem_shift_cube.2 fun i => ?_)
      by_cases hi : i = e.1
      · rw [hi]; exact h
      · simpa only [nbr, Function.update_of_ne hi] using hy i
    have h2 := hy e.1
    simp only [nbr, Function.update_self] at h1
    cases e2 : e.2 <;> simp [e2] at h1 ⊢ <;> omega
  refine Finset.card_le_card_of_injOn (fun y j => y j.1) (fun y hy => ?_) (fun y hy y' hy' h => ?_)
  · have hy' := mem_shift_cube.1 (Finset.mem_filter.1 hy).1
    exact Fintype.mem_piFinset.2 fun j => Finset.mem_Ico.2 (hy' j.1)
  · have a := Finset.mem_filter.1 hy
    have b := Finset.mem_filter.1 hy'
    funext i
    by_cases hi : i = e.1
    · rw [hi, face y a.1 a.2, face y' b.1 b.2]
    · exact congrFun h ⟨i, hi⟩

private lemma outEdges_card (z : Site d) (s : ℕ) :
    (outEdges z s).card ≤ 2 * d * s ^ (d - 1) := by
  have h : (outEdges z s).card ≤ ∑ e : Fin d × Bool,
      (((ArwDensity.shift d z (cube d s)).filter
        fun y => nbr y e ∉ ArwDensity.shift d z (cube d s)).image fun y => (y, e)).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_biUnion.2 ⟨p.2, Finset.mem_univ _, Finset.mem_image.2
      ⟨p.1, Finset.mem_filter.2 ⟨(Finset.mem_product.1 h1).1, h2⟩, rfl⟩⟩
  refine h.trans ((Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (face_card z s e)).trans
    (le_of_eq ?_))
  simp [mul_comm d 2]

/-- The seeds seen by the cube, for the pairs `b` of relative endpoints. -/
private def seedBox (z : Site d) (s : ℕ) (b : Fin d → Fin (s + 1) × Fin (s + 1)) (y : Site d) : ℕ :=
  if ∀ i, ((b i).1 : ℤ) ≤ y i - z i ∧ y i - z i < ((b i).2 : ℤ) then 2 else 0

private lemma seed_eq [NeZero d] (z : Site d) (s : ℕ) (S : Finset (Site d))
    (hS : S = ∅ ∨ IsCube S) :
    ∃ b : Fin d → Fin (s + 1) × Fin (s + 1), ∀ y ∈ ArwDensity.shift d z (cube d s),
      (if y ∈ S then 2 else 0) = seedBox z s b y := by
  rcases hS with rfl | ⟨z', m, _, rfl⟩
  · refine ⟨fun _ => (0, 0), fun y hy => ?_⟩
    rw [ite_eq_right (Finset.notMem_empty y), seedBox, ite_eq_right]
    intro h
    have := h 0
    simp at this
    omega
  · let cl : ℤ → Fin (s + 1) := fun a => ⟨min a.toNat s, by omega⟩
    refine ⟨fun i => (cl (z' i - z i), cl (z' i - z i + m)), fun y hy => ?_⟩
    rw [seedBox]
    refine if_congr ?_ rfl rfl
    rw [mem_shift_cube]
    refine forall_congr' fun i => ?_
    have := mem_shift_cube.1 hy i
    simp only [cl]
    omega

/-- **T5Cover.** -/
theorem T5Cover_holds : T5Cover := by
  intro d _ hd lam M _ _ R s _ hs z
  classical
  set Q := ArwDensity.shift d z (cube d s) with hQ
  set K := ⌊M * (R : ℝ) ^ 2⌋₊ with hK
  set w : (Fin d → Fin (s + 1) × Fin (s + 1)) × (outEdges z s → Fin (K + 1)) → Site d → ℕ :=
    fun p y => if y ∈ Q then seedBox z s p.1 y +
      ∑ e : Fin d × Bool, (if h : (y, e) ∈ outEdges z s then (p.2 ⟨(y, e), h⟩ : ℕ) else 0)
    else 0 with hw
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    have h1 : ((s + 1) * (s + 1)) ^ d = (s + 1) ^ (2 * d) := by rw [pow_mul, sq]
    rw [h1]
    refine Nat.mul_le_mul_left _ ?_
    have h2 : K + 1 ≤ 2 * d * K + 3 := by
      have : K ≤ 2 * d * K := Nat.le_mul_of_pos_left K (by omega)
      omega
    exact (Nat.pow_le_pow_left h2 _).trans
      (Nat.pow_le_pow_right (by omega) (outEdges_card z s))
  · intro N ν0 ω t hst hbox hV
    have hQc : IsCube Q := ⟨z, s, hs, rfl⟩
    have hsub : Q ⊆ nbox (0 : Site d) (N - 1) := fun x hx => hbox x hx
    have hstab := hst.stab Q hQc hV hsub
    obtain ⟨b, hb⟩ := seed_eq z s t.S hst.seed
    set a := (arwModel d lam).arrow ω with ha
    let cnt : Site d × (Fin d × Bool) → ℕ := fun p =>
      ((Finset.range (t.u (nbr p.1 p.2))).filter
        fun k => nbr (nbr p.1 p.2) (a (nbr p.1 p.2) k) = p.1).card
    have hcnt : ∀ p ∈ outEdges z s, cnt p < K + 1 := by
      intro p hp
      obtain ⟨h1, _⟩ := Finset.mem_filter.1 hp
      have hp1 := hbox p.1 (Finset.mem_product.1 h1).1
      have hn : nbr p.1 p.2 ∈ nbox (0 : Site d) (N + 1) := by
        rw [nbox, Fintype.mem_piFinset] at hp1 ⊢
        intro i
        have := Finset.mem_Icc.1 (hp1 i)
        rw [Finset.mem_Icc]
        simp only [nbr, Function.update_apply]
        split_ifs with h h' <;> subst_vars <;> push_cast at * <;> omega
      have hu : t.u (nbr p.1 p.2) ≤ K := Nat.le_floor (hst.cap _ hn)
      exact Nat.lt_succ_of_le
        (((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)).trans hu)
    let c : outEdges z s → Fin (K + 1) := fun p => ⟨cnt p.1, hcnt p.1 p.2⟩
    refine ⟨w (b, c), Finset.mem_image_of_mem _ (Finset.mem_univ _), fun x hx => ?_⟩
    have key : ∀ y ∈ Q, input ν0 t.S y
        + arrivals a t.u ((Finset.univ.image (nbr y)).filter fun v => v ∉ Q) y
        = ν0 y + w (b, c) y := by
      intro y hy
      have harr : arrivals a t.u ((Finset.univ.image (nbr y)).filter fun v => v ∉ Q) y
          = ∑ e : Fin d × Bool,
            (if h : (y, e) ∈ outEdges z s then (c ⟨(y, e), h⟩ : ℕ) else 0) := by
        rw [arrivals, Finset.sum_filter,
          Finset.sum_image fun _ _ _ _ h => ArwStacks.Trap.nbr_inj y h]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : (y, e) ∈ outEdges z s ↔ nbr y e ∉ Q := by
          simp [outEdges, ← hQ, hy]
        by_cases h : nbr y e ∉ Q
        · rw [ite_eq_left h, dite_eq_left (hiff.2 h)]
        · rw [ite_eq_right h, dite_eq_right (mt hiff.1 h)]
      simp only [hw, ite_eq_left hy, input, harr, hb y hy]
      omega
    obtain ⟨h1, h2⟩ := hstab x hx
    have hc := jumps_occ_congr lam Q key ω hx
    exact ⟨h1.trans hc.1, h2.trans hc.2⟩

end ArwPoint
