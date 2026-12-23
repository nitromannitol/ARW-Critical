/-
The derivative bound in every direction at every time, the terminal odometer as a value of the
parallel one, and the lower bound by the square of the distance to the exterior.
-/
module

public import DimRed.Later.Root
public import DimRed.Later.Compare
public import DimRed.MainTheorems
public import DimRed.Support.Symmetry
public import DimRed.Support.Stabilize

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

lemma odoUnif_perm' (d N t : ℕ) (π : Equiv.Perm (Fin d)) (x : Site d) :
    odoUnif d N t (fun i => x (π i)) = odoUnif d N t x := by
  have h := DimRed.odo_cubeSym d N (fun _ => 2 * (d : ℤ)) (fun _ _ _ => rfl) t π
    (fun _ => true) x
  exact h

/-- Reflection in one coordinate leaves the counts unchanged. -/
lemma odoUnif_reflect (d N t : ℕ) (k : Fin d) (y : Site d) :
    odoUnif d N t (Function.update y k (loCoord N + hiCoord N - y k)) = odoUnif d N t y := by
  have h := DimRed.odo_cubeSym d N (fun _ => 2 * (d : ℤ)) (fun _ _ _ => rfl) t (Equiv.refl _)
    (fun l => decide (l ≠ k)) y
  have e : cubeSym d N (Equiv.refl _) (fun l => decide (l ≠ k)) y
      = Function.update y k (loCoord N + hiCoord N - y k) := by
    funext l
    by_cases hl : l = k
    · subst hl; simp [cubeSym]
    · simp [cubeSym, hl]
  rw [e] at h
  exact h

lemma odoUnif_eq_zero_of_out {N : ℕ} (t : ℕ) {y : Site d} (hy : ¬ inCube d N y) :
    odoUnif d N t y = 0 := by
  cases t with
  | zero => rfl
  | succ t => exact odoUnif_eq_zero_of_not hy

lemma unit_self (i : Fin d) : (unit i : Site d) i = 1 := by simp [unit]

lemma unit_ne {i k : Fin d} (h : k ≠ i) : (unit i : Site d) k = 0 := by
  simp only [unit]; exact Pi.single_eq_of_ne h _

theorem edgeBound_holds : AxisAntitone → UpperBarrier → LibCubeSym → EdgeBound := by
  intro hanti hbar _ d N t
  induction t with
  | zero =>
    intro x i hx
    have := (hx i).1
    change (0 : ℤ) - 0 ≤ x i
    omega
  | succ t ih =>
    intro x i hx
    set M : ℤ := (sideHalf N : ℤ) with hM
    have hhi : hiCoord N = M := rfl
    have hlo : loCoord N ≤ 1 := by simp only [loCoord]; omega
    have hxi := hx i
    have hcube : ∀ y : Site d, (∀ k, 1 ≤ y k ∧ y k ≤ M) → inCube d N y := fun y hy k => by
      rw [hhi]; exact ⟨le_trans hlo (hy k).1, (hy k).2⟩
    -- the face `x i = M`
    have hface : ∀ (s : ℕ) (z : Site d), Folded N z → z i = M →
        odoUnif d N s z ≤ M := by
      intro s z hz hzi
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
      have h := hbar n N s (fun k => z (Equiv.swap 0 i k)) (fun k => hz _)
      rw [odoUnif_perm'] at h
      simp only [Equiv.swap_apply_left, hzi] at h
      have h1 := tri_mul_two_aux (sideHalf N : ℤ)
      have h2 := tri_mul_two_aux ((sideHalf N : ℤ) - 1)
      rw [← hM] at h h1 h2
      have e : (M - 1) * (M - 1 + 1) = M * (M + 1) - 2 * M := by ring
      omega
    have hzero : ∀ (s : ℕ) (z : Site d), z i = M → odoUnif d N s (z + unit i) = 0 := by
      intro s z hzi
      refine odoUnif_eq_zero_of_out s fun h => ?_
      have := (h i).2
      rw [Pi.add_apply, unit_self, hhi, hzi] at this
      omega
    rcases lt_or_eq_of_le hxi.2 with hlt | heq
    swap
    · rw [← hM] at heq
      rw [hzero (t + 1) x heq, sub_zero, heq]
      exact hface (t + 1) x hx heq
    rw [← hM] at hlt
    have hxi' : Folded N (x + unit i) := by
      intro k
      by_cases hk : k = i
      · subst hk; rw [Pi.add_apply, unit_self, ← hM]; omega
      · rw [Pi.add_apply, unit_ne hk, add_zero]; exact hx k
    have hc1 := hcube x hx
    have hc2 := hcube (x + unit i) hxi'
    rw [odoUnif_succ_of hc1, odoUnif_succ_of hc2]
    set v : Site d → ℤ := odoUnif d N t with hv
    have hcur : v x - v (x + unit i) ≤ x i := ih x i hx
    rcases lt_or_eq_of_le hcur with h | h
    · split_ifs <;> omega
    -- equality: if `x` fires, so does its outer neighbour
    have key : nbrSum v x - nbrSum v (x + unit i) ≤ 2 * (d : ℤ) * x i := by
      have hsplit : nbrSum v x - nbrSum v (x + unit i)
          = ∑ k : Fin d, ((v (x + unit k) + v (x - unit k))
              - (v (x + unit i + unit k) + v (x + unit i - unit k))) := by
        unfold DimRed.nbrSum
        rw [Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin d, (v (x + unit k) + v (x - unit k))
          - (v (x + unit i + unit k) + v (x + unit i - unit k)) ≤ 2 * x i := by
        intro k
        by_cases hk : k = i
        · rw [hk]
          -- the two normal pairs
          have h1 : v (x + unit i) - v (x + unit i + unit i) ≤ x i + 1 := by
            have := ih (x + unit i) i hxi' 
            rw [Pi.add_apply, unit_self] at this
            exact this
          have h2 : v (x - unit i) - v x ≤ x i - 1 := by
            rcases lt_or_eq_of_le hxi.1 with h2 | h2
            · have hz : Folded N (x - unit i) := by
                intro l
                by_cases hl : l = i
                · subst hl; rw [Pi.sub_apply, unit_self, ← hM]; omega
                · rw [Pi.sub_apply, unit_ne hl, sub_zero]; exact hx l
              have := ih (x - unit i) i hz
              rw [sub_add_cancel, Pi.sub_apply, unit_self] at this
              exact this
            · have hr := odoUnif_reflect d N t i (x - unit i)
              rw [← hv] at hr
              have h0 : (x - unit i : Site d) i = 0 := by rw [Pi.sub_apply, unit_self]; omega
              rw [h0, sub_zero, hhi] at hr
              rcases (by simp only [loCoord, hM, sideHalf]; omega :
                loCoord N + M = 1 ∨ loCoord N + M = 2) with e | e
              · have : Function.update (x - unit i) i (loCoord N + M) = x := by
                  funext l
                  by_cases hl : l = i
                  · subst hl; rw [Function.update_self]; omega
                  · rw [Function.update_of_ne hl, Pi.sub_apply, unit_ne hl, sub_zero]
                rw [this] at hr
                omega
              · have : Function.update (x - unit i) i (loCoord N + M) = x + unit i := by
                  funext l
                  by_cases hl : l = i
                  · subst hl; rw [Function.update_self, Pi.add_apply, unit_self]; omega
                  · rw [Function.update_of_ne hl, Pi.sub_apply, Pi.add_apply, unit_ne hl,
                      sub_zero, add_zero]
                rw [this] at hr
                have := hanti d N (2 * (d : ℤ)) t x i hxi.1
                change v (x + unit i) ≤ v x at this
                omega
          rw [add_sub_cancel_right]
          omega
        · -- a tangential direction: both pairs differ by at most `x i`
          have hpair : ∀ y : Site d, (∀ l, l ≠ k → y l = x l) → y k = x k + 1 ∨ y k = x k - 1 →
              v y - v (y + unit i) ≤ x i := by
            intro y hy hyk
            have hyi : y i = x i := hy i (Ne.symm hk)
            have hxk := hx k
            by_cases hfy : 1 ≤ y k ∧ y k ≤ M
            · have hfold : Folded N y := by
                intro l
                by_cases hl : l = k
                · rw [hl, ← hM]; exact hfy
                · rw [hy l hl]; exact hx l
              have := ih y i hfold
              rwa [hyi] at this
            have h0 : y k = M + 1 ∨ y k = 0 := by rw [← hM] at hxk; omega
            have hyk' : (y + unit i : Site d) k = y k := by
              rw [Pi.add_apply, unit_ne hk, add_zero]
            have hout : ∀ z : Site d, z k = M + 1 → v z = 0 := fun z hz => by
              refine odoUnif_eq_zero_of_out t fun h => ?_
              have := (h k).2
              rw [hhi, hz] at this
              omega
            rcases h0 with h0 | h0
            · rw [hout y h0, hout (y + unit i) (hyk'.trans h0)]
              omega
            · have r1 := odoUnif_reflect d N t k y
              have r2 := odoUnif_reflect d N t k (y + unit i)
              rw [← hv] at r1 r2
              rw [hyk'] at r2
              rw [h0, sub_zero, hhi] at r1 r2
              set z := Function.update y k (loCoord N + M) with hz
              have e2 : Function.update (y + unit i) k (loCoord N + M) = z + unit i := by
                funext l
                by_cases hl : l = k
                · rw [hl, Function.update_self, Pi.add_apply, unit_ne hk, add_zero, hz,
                    Function.update_self]
                · rw [Function.update_of_ne hl, Pi.add_apply, Pi.add_apply, hz,
                    Function.update_of_ne hl]
              rw [e2] at r2
              rw [← r1, ← r2]
              have hzk : z k = loCoord N + M := by rw [hz, Function.update_self]
              have hzfold : Folded N z := by
                intro l
                by_cases hl : l = k
                · rw [hl, hzk, ← hM]
                  have := hx i
                  rw [← hM] at this
                  simp only [loCoord, hM, sideHalf] at hlt this ⊢
                  omega
                · rw [hz, Function.update_of_ne hl, hy l hl]; exact hx l
              have hzi : z i = x i := by
                rw [hz, Function.update_of_ne (Ne.symm hk), hyi]
              have := ih z i hzfold
              rwa [hzi] at this
          have h1 := hpair (x + unit k)
            (fun l hl => by rw [Pi.add_apply, unit_ne hl, add_zero])
            (Or.inl (by rw [Pi.add_apply, unit_self]))
          have h2 := hpair (x - unit k)
            (fun l hl => by rw [Pi.sub_apply, unit_ne hl, sub_zero])
            (Or.inr (by rw [Pi.sub_apply, unit_self]))
          rw [show x + unit k + unit i = x + unit i + unit k by abel] at h1
          rw [show x - unit k + unit i = x + unit i - unit k by abel] at h2
          omega
      rw [hsplit]
      refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have himp : 2 * (d : ℤ) * v x ≤ nbrSum v x →
        2 * (d : ℤ) * v (x + unit i) ≤ nbrSum v (x + unit i) := by
      intro hf
      have e : v (x + unit i) = v x - x i := by omega
      rw [e, mul_sub]
      omega
    split_ifs with h1 h2 h2
    · omega
    · exact absurd (himp h1) h2
    · omega
    · omega

/-- The terminal odometer is the parallel one from some time on. -/
lemma exists_termOdo (d N : ℕ) (hd : 1 ≤ d) :
    ∃ T : ℕ, ∀ t, T ≤ t → ∀ y : Site d,
      odoUnif d N t y = termOdo d N (fun _ => 2 * (d : ℤ)) y := by
  have hle : ∀ (t : ℕ) (y : Site d),
      odoUnif d N t y ≤ termOdo d N (fun _ => 2 * (d : ℤ)) y := by
    intro t y
    have hfin : odoInf d N (fun _ => 2 * (d : ℤ)) y ≠ ⊤ :=
      DimRed.terminal_odometer_finite d N hd y
    have h : ((odoUnif d N t y).toNat : ℕ∞) ≤ odoInf d N (fun _ => 2 * (d : ℤ)) y :=
      le_iSup (fun s => ((odo d N (fun _ => 2 * (d : ℤ)) s y).toNat : ℕ∞)) t
    have h' := ENat.toNat_le_toNat h hfin
    rw [ENat.toNat_natCast] at h'
    have := odoUnif_nonneg d N t y
    unfold termOdo
    omega
  have hatt : ∀ y : Site d, ∃ T : ℕ,
      termOdo d N (fun _ => 2 * (d : ℤ)) y ≤ odoUnif d N T y := by
    intro y
    by_contra hcon
    push Not at hcon
    have hpos : 0 < termOdo d N (fun _ => 2 * (d : ℤ)) y :=
      lt_of_le_of_lt (odoUnif_nonneg d N 0 y) (hcon 0)
    set m : ℕ := (odoInf d N (fun _ => 2 * (d : ℤ)) y).toNat with hm
    have htm : termOdo d N (fun _ => 2 * (d : ℤ)) y = (m : ℤ) := rfl
    have hb : odoInf d N (fun _ => 2 * (d : ℤ)) y ≤ ((m - 1 : ℕ) : ℕ∞) := by
      refine iSup_le fun s => ?_
      have h1 := hcon s
      have h2 := odoUnif_nonneg d N s y
      unfold odoUnif at h1 h2
      exact_mod_cast (by omega :
        (odo d N (fun _ => 2 * (d : ℤ)) s y).toNat ≤ m - 1)
    have := ENat.toNat_le_toNat hb (ENat.natCast_ne_top _)
    rw [ENat.toNat_natCast, ← hm] at this
    omega
  choose T hT using hatt
  refine ⟨(cube d N).sup T, fun t ht y => le_antisymm (hle t y) ?_⟩
  by_cases hy : inCube d N y
  · have hmem : y ∈ cube d N := by
      unfold cube
      rw [Finset.mem_Icc]
      exact ⟨fun k => (hy k).1, fun k => (hy k).2⟩
    refine (hT y).trans ?_
    exact DimRed.odo_mono d N _ ((Finset.le_sup hmem).trans ht) y
  · have h := hT y
    rw [odoUnif_eq_zero_of_out _ hy] at h
    rwa [odoUnif_eq_zero_of_out _ hy]

theorem squareLower_holds : MinPrinciple → UpperBarrier → SquareLower := by
  intro hmin _ d N hd x hx s hs0 hs
  set u : Site d → ℤ := termOdo d N (fun _ => 2 * (d : ℤ)) with hu
  have hu0 : ∀ y, 0 ≤ u y := fun y => by
    change (0 : ℤ) ≤ ((odoInf d N (fun _ => 2 * (d : ℤ)) y).toNat : ℤ)
    positivity
  have hdr : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rcases eq_or_lt_of_le hs0 with h | hspos
  · subst h
    have e : ((0 : ℤ) : ℝ) ^ 2 / (2 * (d : ℝ)) = 0 := by simp
    rw [e]
    exact_mod_cast hu0 x
  obtain ⟨T, hT⟩ := exists_termOdo d N hd
  have hstable : ∀ y, inCube d N y → nbrSum u y + 1 ≤ 2 * (d : ℤ) * u y := by
    intro y hy
    have h1 := hT (T + 1) (Nat.le_succ T) y
    have h2 : odoUnif d N T = u := funext fun z => hT T le_rfl z
    rw [odoUnif_succ_of hy, h2, ← hu] at h1
    by_contra hc
    rw [ite_eq_left (by omega)] at h1
    omega
  set q : Site d → ℤ := fun y => ∑ k, (y k - x k) ^ 2 with hq
  have hq0 : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set g : Site d → ℝ := fun y => (u y : ℝ) - ((s : ℝ) ^ 2 - (q y : ℝ)) / (2 * (d : ℝ)) with hg
  have hcube : ∀ y : Site d, q y < s ^ 2 → inCube d N y := by
    intro y hy k
    have hk : (y k - x k) ^ 2 < s ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun k => (y k - x k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) hy
    have hk' := abs_lt_of_sq_lt_sq' hk hs0
    have h1 := hs k
    unfold extDist at h1
    have h2 := hx k
    have h3 : hiCoord N = (sideHalf N : ℤ) := rfl
    rw [h3]
    simp only [loCoord, sideHalf] at h1 h2 ⊢
    omega
  set V : Finset (Site d) := (cube d N).filter fun y => q y < s ^ 2 with hV
  have hmemV : ∀ y, y ∈ V ↔ q y < s ^ 2 := by
    intro y
    rw [hV, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hy := hcube y h
    unfold cube
    rw [Finset.mem_Icc]
    exact ⟨fun k => (hy k).1, fun k => (hy k).2⟩
  have hgnn : ∀ z, z ∉ V → 0 ≤ g z := by
    intro z hz
    rw [hmemV, not_lt] at hz
    have h1 : (s : ℝ) ^ 2 ≤ (q z : ℝ) := by exact_mod_cast hz
    have h2 : ((s : ℝ) ^ 2 - (q z : ℝ)) / (2 * (d : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
    have h3 : (0 : ℝ) ≤ (u z : ℝ) := by exact_mod_cast hu0 z
    simp only [hg]
    linarith
  have hqpm : ∀ (y : Site d) (k : Fin d), q (y + unit k) + q (y - unit k) = 2 * q y + 2 := by
    intro y k
    have e : ∀ z : Site d, (∀ l, l ≠ k → z l = y l) →
        q z = (z k - x k) ^ 2 + ∑ l ∈ Finset.univ.erase k, (y l - x l) ^ 2 := by
      intro z hz
      simp only [hq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [hz l (Finset.mem_erase.1 hl).1]
    rw [e (y + unit k) (fun l hl => by rw [Pi.add_apply, unit_ne hl, add_zero]),
      e (y - unit k) (fun l hl => by rw [Pi.sub_apply, unit_ne hl, sub_zero]),
      e y (fun _ _ => rfl), Pi.add_apply, Pi.sub_apply, unit_self]
    ring
  have hlap : ∀ y ∈ V, nbrSumR g y ≤ 2 * (d : ℝ) * g y := by
    intro y hy
    have hyc := hcube y ((hmemV y).1 hy)
    have h1 := hstable y hyc
    have hsum : nbrSumR g y = (nbrSum u y : ℝ) - ((s : ℝ) ^ 2 - (q y : ℝ) - 1) := by
      have hk : ∀ k : Fin d, g (y + unit k) + g (y - unit k)
          = ((u (y + unit k) : ℝ) + (u (y - unit k) : ℝ))
            - ((s : ℝ) ^ 2 - (q y : ℝ) - 1) / (d : ℝ) := by
        intro k
        have h2 : (q (y + unit k) : ℝ) + (q (y - unit k) : ℝ) = 2 * (q y : ℝ) + 2 := by
          exact_mod_cast hqpm y k
        have h3 : (q (y - unit k) : ℝ) = 2 * (q y : ℝ) + 2 - (q (y + unit k) : ℝ) := by linarith
        have hd0 : (d : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (d : ℝ) := by linarith
          exact this.ne'
        simp only [hg, h3]
        field_simp
        ring
      unfold nbrSumR DimRed.nbrSum
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd0 : (d : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (d : ℝ) := by linarith
        exact this.ne'
      push_cast
      field_simp
    have e : 2 * (d : ℝ) * g y = 2 * (d : ℝ) * (u y : ℝ) - ((s : ℝ) ^ 2 - (q y : ℝ)) := by
      simp only [hg]
      field_simp
    have h2 : (nbrSum u y : ℝ) + 1 ≤ 2 * (d : ℝ) * (u y : ℝ) := by exact_mod_cast h1
    rw [hsum, e]
    linarith
  have hqx : q x = 0 := by simp [hq]
  have hxV : x ∈ V := by
    rw [hmemV, hqx]
    positivity
  have h := hmin d hd V g hlap (fun y _ i => ⟨hgnn _, hgnn _⟩) x hxV
  simp only [hg, hqx, Int.cast_zero, sub_zero] at h
  linarith

end DimRed.Later
