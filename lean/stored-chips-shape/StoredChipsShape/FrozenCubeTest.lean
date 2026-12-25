import StoredChipsShape.Claims
import StoredChipsThreshold.Claims

/-!
`AnnulusSilent` (S l.420): the frozen test in a cube. If all counts in a cube are below `k`,
the input is `0` there and the centre jumps, then the centre jumps in the frozen process with the
input `2 d k` on the inner boundary of the cube.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape.CubeTest

variable {d : ℕ}

/-! ### Cubes and neighbours -/

lemma natAbs_le_sup (x : Site d) (k : Fin d) : (x k).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)

lemma mem_centred_of {x y : Site d} {L : ℕ} (h : supNorm (y - x) < L) : y ∈ centred x L := by
  refine Fintype.mem_piFinset.2 fun k => Finset.mem_Ioo.2 ?_
  have h1 : (y k - x k).natAbs < L := (natAbs_le_sup (y - x) k).trans_lt h
  omega

lemma lt_of_mem {x y : Site d} {L : ℕ} (hL : 1 ≤ L) (h : y ∈ centred x L) :
    supNorm (y - x) < L := by
  refine (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)).2 fun k _ => ?_
  have h1 := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 h k)
  change (y k - x k).natAbs < L
  omega

private lemma nbr_near' (x : Site d) (a : Fin d × Bool) (i : Fin d) :
    x i - 1 ≤ nbr x a i ∧ nbr x a i ≤ x i + 1 := by
  obtain ⟨k, s⟩ := a
  by_cases h : i = k
  · subst h
    cases s <;> simp [nbr]; omega
  · simp [nbr, Function.update_of_ne h]

private lemma nbr_back' {y z : Site d} {a : Fin d × Bool} (h : nbr y a = z) :
    nbr z (a.1, !a.2) = y := by
  subst h
  obtain ⟨i, s⟩ := a
  funext l
  by_cases hl : l = i
  · subst hl
    cases s <;> simp [nbr]
  · simp [nbr, hl]

private lemma supNorm_nbr (x z : Site d) (a : Fin d × Bool) :
    supNorm (nbr z a - x) ≤ supNorm (z - x) + 1 := by
  refine Finset.sup_le fun k _ => ?_
  have h1 : (z k - x k).natAbs ≤ supNorm (z - x) := natAbs_le_sup (z - x) k
  have h2 := nbr_near' z a k
  change (nbr z a k - x k).natAbs ≤ _
  omega

/-! ### What comes into the cube -/

private lemma exists_of_sent {e : DirSt d} {y z : Site d} {n : ℕ} (h : sentTo e y z n ≠ 0) :
    ∃ a, nbr z a = y := by
  unfold sentTo at h
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨_, nbr_back' (Finset.mem_filter.1 hk).2⟩

private lemma sent_le (e : DirSt d) (y z : Site d) (n : ℕ) : sentTo e y z n ≤ n := by
  unfold sentTo
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- What comes from sites that make at most `k` jumps is at most `2 d k`. -/
private lemma deliver_le {W : Finset (Site d)} (e : DirSt d) {u : Site d → ℕ} {k : ℕ} {z : Site d}
    (h : ∀ a, nbr z a ∈ W → u (nbr z a) ≤ k) : deliver W e u z ≤ 2 * d * k := by
  unfold Threshold.deliver
  calc ∑ y ∈ W, sentTo e y z (u y)
      = ∑ y ∈ W with ∃ a, nbr z a = y, sentTo e y z (u y) :=
        (Finset.sum_filter_of_ne fun y _ hne => exists_of_sent hne).symm
    _ ≤ (W.filter fun y => ∃ a, nbr z a = y).card • k := by
        refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
        obtain ⟨hyW, a, rfl⟩ := Finset.mem_filter.1 hy
        exact (sent_le e _ z _).trans (h a hyW)
    _ ≤ 2 * d * k := by
        rw [smul_eq_mul]
        refine Nat.mul_le_mul_right k ?_
        calc (W.filter fun y => ∃ a, nbr z a = y).card
            ≤ (Finset.univ.image (nbr z)).card := Finset.card_le_card fun y hy => by
              obtain ⟨-, a, ha⟩ := Finset.mem_filter.1 hy
              exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩
          _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
          _ = 2 * d := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
                mul_comm]

/-- The input of the test: `2 d k` particles at every site of the inner boundary. -/
noncomputable def edge (k : ℕ) (x : Site d) (L : ℕ) (y : Site d) : ℕ :=
  if OnInner x L y then 2 * d * k else 0

private lemma deliver_le_edge {V : Finset (Site d)} (e : DirSt d) {u : Site d → ℕ} {k L : ℕ}
    {x z : Site d} (hL : 1 ≤ L) (hu : ∀ y, supNorm (y - x) ≤ L → u y ≤ k) (hz : z ∈ centred x L) :
    deliver (V \ centred x L) e u z ≤ edge k x L z := by
  have hzL := lt_of_mem hL hz
  by_cases h0 : deliver (V \ centred x L) e u z = 0
  · rw [h0]
    exact Nat.zero_le _
  · have hin : OnInner x L z := by
      unfold Threshold.deliver at h0
      obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      obtain ⟨a, rfl⟩ := exists_of_sent hne
      have h1 : ¬ supNorm (nbr z a - x) < L := fun h =>
        (Finset.mem_sdiff.1 hy).2 (mem_centred_of h)
      have h2 := supNorm_nbr x z a
      change supNorm (z - x) + 1 = L
      omega
    unfold edge
    rw [ite_eq_left hin]
    refine deliver_le e fun a _ => hu _ ?_
    have h2 := supNorm_nbr x z a
    omega

/-! ### The comparison -/

private lemma frozen_congr {B k : ℕ} {V : Finset (Site d)} {t t' : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} (h : ∀ y ∈ V, t y = t' y) :
    frozenJumps k V t e b = frozenJumps k V t' e b := by
  have h1 : frozenReq k V t e b = frozenReq k V t' e b := by
    funext u x
    unfold frozenReq required
    by_cases hx : x ∈ V
    · rw [h x hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
  unfold frozenJumps
  rw [h1]

/-- If the input is `0` in the closed cube, all counts there are below `k` and the centre jumps,
then it jumps in the test. -/
lemma test_pos {R : Rule} [NeZero d] (h1d : RestrictionAndTranslation) (h11 : FrozenProcessFacts)
    {V : Finset (Site d)}
    {t : Site d → ℕ} {e : DirSt d} {b : HtSt R d} {k L : ℕ} {x : Site d} (hL : 1 ≤ L)
    (hfin : ∀ y, jumps V t e b y ≠ ⊤)
    (hbox : ∀ y, supNorm (y - x) ≤ L → y ∈ V ∧ t y = 0 ∧ jumps V t e b y < k)
    (hx : jumps V t e b x ≠ 0) :
    0 < frozenMade k (centred x L) (edge k x L) (e, b) x := by
  have hQ : ∀ y ∈ centred x L, supNorm (y - x) ≤ L := fun y hy => (lt_of_mem hL hy).le
  have hxQ : x ∈ centred x L := mem_centred_of (by
    rw [sub_self]
    refine (Finset.sup_lt_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)).2 fun k _ => ?_
    change (0 : ℤ).natAbs < L
    omega)
  obtain ⟨t', ht'⟩ : ∃ t' : Site d → ℕ,
      t' = fun y => t y + deliver (V \ centred x L) e (madeJumps V t (e, b)) y := ⟨_, rfl⟩
  have hres : ∀ y ∈ centred x L, jumps (centred x L) t' e b y = jumps V t e b y := by
    rw [ht']
    exact (h1d R d).1 V (centred x L) t e b (fun y hy => (hbox y (hQ y hy)).1) hfin
  obtain ⟨-, -, -, -, -, -, hle, heq⟩ := (h11 R d k).1 (centred x L) t' e b
  have hfr : frozenJumps k (centred x L) t' e b = jumps (centred x L) t' e b :=
    heq fun y hy => (hle y).trans_lt (by
      rw [hres y hy]
      exact (hbox y (hQ y hy)).2.2)
  have hmade : ∀ y, supNorm (y - x) ≤ L → madeJumps V t (e, b) y ≤ k := fun y hy => by
    have h1 : ((madeJumps V t (e, b) y : ℕ) : ℕ∞) = jumps V t e b y :=
      ENat.natCast_toNat (hfin y)
    have h2 := (hbox y hy).2.2.le
    rw [← h1] at h2
    exact_mod_cast h2
  have hcmp : frozenJumps k (centred x L) t' e b ≤
      frozenJumps k (centred x L) (edge k x L) e b := by
    rw [frozen_congr (t' := fun y => if y ∈ centred x L then t' y else 0)
      fun y hy => (ite_eq_left hy).symm]
    refine (h11 R d k).2.1 _ _ _ _ e b subset_rfl fun y => ?_
    change (if y ∈ centred x L then t' y else 0) ≤ edge k x L y
    by_cases hy : y ∈ centred x L
    · rw [ite_eq_left hy, ht']
      change t y + deliver (V \ centred x L) e (madeJumps V t (e, b)) y ≤ edge k x L y
      rw [(hbox y (hQ y hy)).2.1, zero_add]
      exact deliver_le_edge e hL hmade hy
    · rw [ite_eq_right hy]
      exact Nat.zero_le _
  have h1 : 0 < frozenJumps k (centred x L) (edge k x L) e b x := by
    refine lt_of_lt_of_le ?_ (hcmp x)
    rw [hfr, hres x hxQ]
    exact pos_iff_ne_zero.2 hx
  have h2 : frozenJumps k (centred x L) (edge k x L) e b x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) (((h11 R d k).1 _ _ e b).2.2.1 x)
  refine Nat.pos_of_ne_zero fun h => ?_
  rcases ENat.toNat_eq_zero.1 h with h3 | h3
  · exact h1.ne' h3
  · exact h2 h3

end HeightStacks.Shape.CubeTest
