import ArwStacks.S1c1
import StoredChipsThreshold.JumpCountFacts
import StoredChipsThreshold.Claims

/-!
`BoundaryInputCount`: what a small cube receives from outside comes to its inner boundary. If no
site receives more than `L^A` particles, this additional input is one of at most
`(L^A + 1)^(2d m^(d-1))` functions, whatever the stabilization outside does.
-/

open ArwMonotonicity ArwDensity ArwStacks
open scoped Classical
open StoredChips (Rule)
open ArwStacks.Trap (rev nbr_eq_iff)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### The inner boundary of a cube -/

private lemma mem_shift_cube {z x : Site d} {s : ℕ} :
    x ∈ ArwDensity.shift d z (cube d s) ↔ ∀ i, z i ≤ x i ∧ x i < z i + s := by
  simp only [ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  have : (Equiv.addRight z).symm x i = x i - z i := by
    simp [sub_eq_add_neg]
  rw [this]
  omega

private lemma face_card (z : Site d) (s : ℕ) (e : Fin d × Bool) :
    ((ArwDensity.shift d z (cube d s)).filter
      fun y => nbr y e ∉ ArwDensity.shift d z (cube d s)).card ≤ s ^ (d - 1) := by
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

/-- The sites of `Q` with a neighbour outside `Q`. -/
noncomputable def innerBd (Q : Finset (Site d)) : Finset (Site d) :=
  Q.filter fun x => ∃ a, nbr x a ∉ Q

private lemma innerBd_card (z : Site d) (s : ℕ) :
    (innerBd (ArwDensity.shift d z (cube d s))).card ≤ 2 * d * s ^ (d - 1) := by
  have h : innerBd (ArwDensity.shift d z (cube d s)) ⊆ Finset.univ.biUnion fun a : Fin d × Bool =>
      (ArwDensity.shift d z (cube d s)).filter
        fun y => nbr y a ∉ ArwDensity.shift d z (cube d s) := by
    intro x hx
    obtain ⟨h1, a, ha⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, Finset.mem_filter.2 ⟨h1, ha⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun a _ => face_card z s a).trans (le_of_eq ?_)))
  simp [mul_comm d 2]

/-- What sites outside `Q` deliver inside `Q` comes to the inner boundary. -/
private lemma deliver_outside {W Q : Finset (Site d)} {e : DirSt d} {u : Site d → ℕ} {y : Site d}
    (hy : y ∈ Q) (h : deliver (W \ Q) e u y ≠ 0) : y ∈ innerBd Q := by
  obtain ⟨w, hw, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 hn
  refine Finset.mem_filter.2 ⟨hy, rev (e w k), ?_⟩
  rw [(nbr_eq_iff y w (e w k) (rev (e w k)) (Finset.mem_filter.1 hk).2).2 rfl]
  exact (Finset.mem_sdiff.1 hw).2

/-! ### The additional inputs -/

/-- The functions that vanish off `S` and have values up to `K`. -/
private noncomputable def boxFns (S : Finset (Site d)) (K : ℕ) : Finset (Site d → ℕ) :=
  Finset.univ.image fun (p : S → Fin (K + 1)) y => if hy : y ∈ S then (p ⟨y, hy⟩ : ℕ) else 0

private lemma boxFns_card (S : Finset (Site d)) (K : ℕ) :
    (boxFns S K).card ≤ (K + 1) ^ S.card := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private lemma mem_boxFns {S : Finset (Site d)} {K : ℕ} {f : Site d → ℕ} (h0 : ∀ y ∉ S, f y = 0)
    (hK : ∀ y ∈ S, f y ≤ K) : f ∈ boxFns S K := by
  refine Finset.mem_image.2
    ⟨fun y => ⟨f y, Nat.lt_succ_of_le (hK y y.2)⟩, Finset.mem_univ _, funext fun y => ?_⟩
  by_cases hy : y ∈ S
  · exact dite_eq_left hy
  · exact (dite_eq_right hy).trans (h0 y hy).symm

private lemma eq_zero_of_mem_boxFns {S : Finset (Site d)} {K : ℕ} {f : Site d → ℕ}
    (hf : f ∈ boxFns S K) {y : Site d} (hy : y ∉ S) : f y = 0 := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
  exact dite_eq_right hy

/-- The number of the functions with values up to `L^A` on at most `2d m^(d-1)` sites. -/
private lemma count_le {L A n N : ℕ} (hL : 2 ≤ L) (hn : n ≤ N) :
    (((L ^ A + 1) ^ n : ℕ) : ℝ) ≤ Real.exp (((A + 1) * N : ℕ) * Real.log L) := by
  have h1 : L ^ A + 1 ≤ L ^ (A + 1) := by
    have h2 : 1 ≤ L ^ A := Nat.one_le_pow _ _ (by omega)
    have h3 : L ^ A * 2 ≤ L ^ A * L := Nat.mul_le_mul_left _ hL
    rw [pow_succ]
    omega
  have h4 : (L ^ A + 1) ^ n ≤ L ^ ((A + 1) * N) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 n).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hn)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [Real.exp_nat_mul, Real.exp_log hL0]
  exact_mod_cast h4

/-! ### The input is read on the cube only -/

private lemma jumps_congr {B : ℕ} {Q : Finset (Site d)} {t t' : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} (h : ∀ x ∈ Q, t x = t' x) :
    jumps Q t e b = jumps Q t' e b := by
  have h1 : required Q t e b = required Q t' e b := by
    funext u x
    unfold required
    split_ifs with hx
    · rw [h x hx]
    · rfl
  unfold jumps
  rw [h1]

theorem boundaryInputCount_holds : RestrictionAndTranslation → BoundaryInputCount := by
  intro hT R d _ A
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(A + 1) * (2 * d), by positivity, fun L hL z => ?_⟩
  intro Q
  refine ⟨boxFns (innerBd Q) (L ^ A), ?_, fun s hs x hx => ?_, fun W t e b hQW hfin hle => ?_⟩
  · refine le_trans (by exact_mod_cast boxFns_card (innerBd Q) (L ^ A))
      ((count_le hL (innerBd_card z (side d L))).trans (le_of_eq ?_))
    push_cast
    ring_nf
  · have h1 : x ∈ innerBd Q := by_contra fun h => hx (eq_zero_of_mem_boxFns hs h)
    exact Finset.mem_filter.1 h1
  obtain ⟨u, hu⟩ : ∃ u, u = madeJumps W t (e, b) := ⟨_, rfl⟩
  rw [← hu] at hle
  let s : Site d → ℕ := fun y => if y ∈ innerBd Q then deliver (W \ Q) e u y else 0
  have hsQ : ∀ y ∈ Q, s y = deliver (W \ Q) e u y := fun y hy => by
    by_cases h : y ∈ innerBd Q
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (by_contra fun h' => h (deliver_outside hy (Ne.symm h')))
  have hj : ∀ x ∈ Q, jumps W t e b x = jumps Q (t + s) e b x := by
    intro x hx
    have h1 : jumps Q (fun y => t y + deliver (W \ Q) e u y) e b x = jumps W t e b x := by
      rw [hu]
      exact (hT R d).1 W Q t e b hQW hfin x hx
    rw [← h1]
    refine congrFun (jumps_congr fun y hy => ?_) x
    rw [Pi.add_apply, hsQ y hy]
  refine ⟨s, mem_boxFns (fun y hy => ite_eq_right hy) (fun y hy => ?_), fun x hx => ⟨hj x hx, ?_⟩⟩
  · exact (ite_eq_left hy).trans_le (hle y (Finset.mem_filter.1 hy).1)
  have hm : ∀ y ∈ Q, madeJumps Q (t + s) (e, b) y = u y := fun y hy => by
    rw [hu]
    exact congrArg ENat.toNat (hj y hy).symm
  have h1 : arrived W t (e, b) x = t x + deliver W e u x := by
    rw [hu]
    exact ite_eq_left (hQW hx)
  have h2 : arrived Q (t + s) (e, b) x
      = t x + s x + deliver Q e (madeJumps Q (t + s) (e, b)) x := ite_eq_left hx
  have h3 : deliver Q e (madeJumps Q (t + s) (e, b)) x = deliver Q e u x :=
    Finset.sum_congr rfl fun y hy => congrArg (sentTo e y x) (hm y hy)
  have h4 : deliver (W \ Q) e u x + deliver Q e u x = deliver W e u x := Finset.sum_sdiff hQW
  refine congrArg (b x) ?_
  rw [h1, h2, h3, hsQ x hx, ← h4, add_assoc]

end HeightStacks.Threshold
