/-
The terminal reduction near a face (Problem 1.3 of the paper): at one face, at all faces, and
the size of the region.
-/
module

public import DimRed.Later.Corner

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- The terminal count on the segment. -/
lemma termOdo_line (hline : LineDynamic) (N : ℕ) (y : Site 1) (h1 : 1 ≤ y 0)
    (h2 : y 0 ≤ (sideHalf N : ℤ)) :
    termOdo 1 N (fun _ => 2 * ((1 : ℕ) : ℤ)) y = tri (sideHalf N) - tri (y 0 - 1) := by
  obtain ⟨T, hT⟩ := exists_termOdo 1 N le_rfl
  set i : ℤ := (sideHalf N : ℤ) + 1 - y 0 with hi
  have hl := hline N (max T ((sideHalf N) ^ 2)) i (by omega) (by omega)
  rw [lineFormula_stable (le_max_right _ _)] at hl
  unfold lineOdo at hl
  have e : (fun _ : Fin 1 => (sideHalf N : ℤ) + 1 - i) = y := by
    funext k
    rw [Subsingleton.elim k 0]
    omega
  rw [e, hT _ (le_max_left _ _)] at hl
  rw [hl]
  have t1 := tri_mul_two_aux (sideHalf N : ℤ)
  have t2 := tri_mul_two_aux (y 0 - 1)
  have t3 : linP (sideHalf N) i * 2 = 2 * (sideHalf N : ℤ) * i - i * (i - 1) := by
    have := Int.ediv_mul_cancel (Int.even_mul_pred_self i).two_dvd
    unfold linP
    linear_combination (-1 : ℤ) * this
  have e2 : (sideHalf N : ℤ) * ((sideHalf N : ℤ) + 1) - (y 0 - 1) * (y 0 - 1 + 1)
      = 2 * (sideHalf N : ℤ) * i - i * (i - 1) := by
    rw [hi]; ring
  omega

/-- The terminal count near the face, in every dimension. -/
lemma termOdo_region (hcz : CornerZero) (hline : LineDynamic) (n : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ x : Site (n + 1),
      Region n N b x →
      termOdo (n + 1) N (fun _ => 2 * ((n + 1 : ℕ) : ℤ)) x
        = tri (sideHalf N) - tri (x 0 - 1) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, one_pos, le_rfl, 0, fun N _ x hx =>
      termOdo_line hline N x (hx.1 0).1 (hx.1 0).2⟩
  · exact hcz n hn

/-- The coordinates near the face. -/
def faceCoord (N : ℕ) {n : ℕ} (x : Site (n + 1)) : Site (n + 1) :=
  fun i => if i = 0 then (sideHalf N : ℤ) + 1 - x 0 else x i - 1

lemma sum_faceCoord (N : ℕ) {n : ℕ} (x : Site (n + 1)) :
    ∑ i, faceCoord N x i = (sideHalf N : ℤ) + 1 - x 0 + ∑ i : Fin n, (x i.succ - 1) := by
  rw [Fin.sum_univ_succ]
  simp [faceCoord, Fin.succ_ne_zero]

lemma region_iff {n N : ℕ} {c : ℝ} {x : Site (n + 1)} :
    Region n N c x ↔
      Folded N x ∧ ((∑ i, faceCoord N x i : ℤ) : ℝ) ≤ c * (sideHalf N : ℝ) := by
  rw [sum_faceCoord]
  rfl

lemma region_mono {n N : ℕ} {c c' : ℝ} (h : c ≤ c') {x : Site (n + 1)}
    (hx : Region n N c x) : Region n N c' x :=
  ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

lemma faceCoord_nonneg {n N : ℕ} {x : Site (n + 1)} (hx : Folded N x) (i : Fin (n + 1)) :
    0 ≤ faceCoord N x i := by
  unfold faceCoord
  split_ifs
  · have := (hx 0).2; omega
  · have := (hx i).1; omega

/-- A folded neighbour of a site of the half region lies in the region. -/
lemma region_nbr {n N : ℕ} {b : ℝ} (hbM : 2 ≤ b * (sideHalf N : ℝ)) {x z : Site (n + 1)}
    (hx : Region n N (b / 2) x) (k : Fin (n + 1)) (hz : ∀ l, l ≠ k → z l = x l)
    (hk : z k = x k + 1 ∨ z k = x k - 1) (hfz : Folded N z) : Region n N b z := by
  rw [region_iff] at hx ⊢
  refine ⟨hfz, ?_⟩
  have h : ∑ i, faceCoord N z i ≤ (∑ i, faceCoord N x i) + 1 := by
    have h1 : ∀ l, faceCoord N z l ≤ faceCoord N x l + (if l = k then 1 else 0) := by
      intro l
      unfold faceCoord
      by_cases hl : l = k
      · subst hl
        rw [ite_eq_left rfl]
        split_ifs with h0
        · subst h0; omega
        · omega
      · rw [ite_eq_right hl, add_zero]
        split_ifs with h0
        · subst h0; rw [hz 0 hl]
        · rw [hz l hl]
    refine (Finset.sum_le_sum fun l _ => h1 l).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k (fun _ => (1 : ℤ))]
    simp
  have h' : ((∑ i, faceCoord N z i : ℤ) : ℝ)
      ≤ ((∑ i, faceCoord N x i : ℤ) : ℝ) + 1 := by exact_mod_cast h
  have := hx.2
  linarith

/-- The terminal height in the half region. -/
lemma sandp_region {n N : ℕ} {b : ℝ} (hb1 : b ≤ 1) (hbM : 2 ≤ b * (sideHalf N : ℝ))
    (hM : 4 ≤ sideHalf N)
    (hval : ∀ z : Site (n + 1), Region n N b z →
      termOdo (n + 1) N (fun _ => 2 * ((n + 1 : ℕ) : ℤ)) z
        = tri (sideHalf N) - tri (z 0 - 1))
    (x : Site (n + 1)) (hx : Region n N (b / 2) x) :
    sandpInfUnif (n + 1) N x = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by
  have hd : 1 ≤ n + 1 := by omega
  obtain ⟨T, hT⟩ := exists_termOdo (n + 1) N hd
  set U : Site (n + 1) → ℤ :=
    termOdo (n + 1) N (fun _ => 2 * ((n + 1 : ℕ) : ℤ)) with hU
  set M : ℤ := (sideHalf N : ℤ) with hMdef
  have hM4 : 4 ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hfx : Folded N x := hx.1
  have hsmall : 2 * ∑ i, faceCoord N x i ≤ M := by
    have h := (region_iff.1 hx).2
    have h2 : b / 2 * (sideHalf N : ℝ) ≤ 1 / 2 * (sideHalf N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h3 : (2 : ℝ) * ((∑ i, faceCoord N x i : ℤ) : ℝ) ≤ ((sideHalf N : ℤ) : ℝ) := by
      push_cast at h ⊢
      linarith
    exact_mod_cast h3
  have hco : ∀ l, 2 * faceCoord N x l ≤ M := fun l => by
    have := Finset.single_le_sum (f := faceCoord N x)
      (fun i _ => faceCoord_nonneg hfx i) (Finset.mem_univ l)
    omega
  have hin : ∀ (z : Site (n + 1)) (k : Fin (n + 1)), (∀ l, l ≠ k → z l = x l) →
      (z k = x k + 1 ∨ z k = x k - 1) → 1 ≤ z k → z k ≤ M →
      U z = tri M - tri (z 0 - 1) := by
    intro z k hz hk h1 h2
    have hfz : Folded N z := by
      intro l
      by_cases hl : l = k
      · rw [hl]; exact ⟨h1, h2⟩
      · rw [hz l hl]; exact hfx l
    exact hval z (region_nbr hbM hx k hz hk hfz)
  have hUx : U x = tri M - tri (x 0 - 1) :=
    hval x (region_mono (by
      have : 0 ≤ b := by
        by_contra h
        have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 h))
          (Nat.cast_nonneg (α := ℝ) (sideHalf N))
        linarith
      linarith) hx)
  have hplus : ∀ (k l : Fin (n + 1)), l ≠ k → (x + unit k) l = x l := fun k l h => by
    rw [Pi.add_apply, unit_ne h, add_zero]
  have hminus : ∀ (k l : Fin (n + 1)), l ≠ k → (x - unit k) l = x l := fun k l h => by
    rw [Pi.sub_apply, unit_ne h, sub_zero]
  have hkp : ∀ k : Fin (n + 1), (x + unit k) k = x k + 1 := fun k => by
    rw [Pi.add_apply, unit_self]
  have hkm : ∀ k : Fin (n + 1), (x - unit k) k = x k - 1 := fun k => by
    rw [Pi.sub_apply, unit_self]
  -- the transverse pairs
  have htrans : ∀ k : Fin (n + 1), k ≠ 0 →
      U (x + unit k) + U (x - unit k) = 2 * (tri M - tri (x 0 - 1)) := by
    intro k hk
    have h0p : (x + unit k) 0 = x 0 := hplus k 0 (Ne.symm hk)
    have h0m : (x - unit k) 0 = x 0 := hminus k 0 (Ne.symm hk)
    have hsmallk : 2 * (x k - 1) ≤ M := by
      have := hco k
      rwa [faceCoord, ite_eq_right hk] at this
    have hxk := hfx k
    rw [← hMdef] at hxk
    have hp : U (x + unit k) = tri M - tri (x 0 - 1) := by
      have := hin _ k (hplus k) (Or.inl (hkp k)) (by rw [hkp]; omega) (by rw [hkp]; omega)
      rwa [h0p] at this
    have hm : U (x - unit k) = tri M - tri (x 0 - 1) := by
      rcases lt_or_eq_of_le hxk.1 with h | h
      · have := hin _ k (hminus k) (Or.inr (hkm k)) (by rw [hkm]; omega)
          (by rw [hkm]; omega)
        rwa [h0m] at this
      have hz0 : (x - unit k : Site (n + 1)) k = 0 := by rw [hkm]; omega
      have hr := odoUnif_reflect (n + 1) N T k (x - unit k)
      have hhi : hiCoord N = M := rfl
      rw [hz0, sub_zero, hhi, hT T le_rfl, hT T le_rfl] at hr
      rcases (by simp only [loCoord, hMdef, sideHalf]; omega :
        loCoord N + M = 1 ∨ loCoord N + M = 2) with e | e
      · have : Function.update (x - unit k) k (loCoord N + M) = x := by
          funext l
          by_cases hl : l = k
          · rw [hl, Function.update_self]; omega
          · rw [Function.update_of_ne hl, hminus k l hl]
        rw [this] at hr
        rw [← hr]
        exact hUx
      · have : Function.update (x - unit k) k (loCoord N + M) = x + unit k := by
          funext l
          by_cases hl : l = k
          · rw [hl, Function.update_self, hkp]; omega
          · rw [Function.update_of_ne hl, hminus k l hl, hplus k l hl]
        rw [this] at hr
        rw [← hr]
        exact hp
    rw [hp, hm]; ring
  -- the pair towards the face
  have hnormal : U (x + unit 0) + U (x - unit 0) = 2 * (tri M - tri (x 0 - 1)) - 1 := by
    have hx0 := hfx 0
    rw [← hMdef] at hx0
    have hsmall0 : 2 * (M + 1 - x 0) ≤ M := by
      have := hco 0
      rwa [faceCoord, ite_eq_left rfl] at this
    have hp : U (x + unit 0) = tri M - tri (x 0) := by
      rcases lt_or_eq_of_le hx0.2 with h | h
      · have := hin _ 0 (hplus 0) (Or.inl (hkp 0)) (by rw [hkp]; omega) (by rw [hkp]; omega)
        rwa [hkp, add_sub_cancel_right] at this
      have hout : ¬ inCube (n + 1) N (x + unit 0) := by
        intro hc
        have h2 := (hc 0).2
        have hhi : hiCoord N = M := rfl
        rw [hkp, hhi] at h2
        omega
      rw [hU, termOdo_eq_zero_of_out hd hout, h, sub_self]
    have hm : U (x - unit 0) = tri M - tri (x 0 - 2) := by
      have := hin _ 0 (hminus 0) (Or.inr (hkm 0)) (by rw [hkm]; omega) (by rw [hkm]; omega)
      rw [hkm] at this
      rwa [show x 0 - 1 - 1 = x 0 - 2 by ring] at this
    have t1 := tri_mul_two_aux (x 0)
    have t2 := tri_mul_two_aux (x 0 - 1)
    have t3 := tri_mul_two_aux (x 0 - 2)
    have e : x 0 * (x 0 + 1) + (x 0 - 2) * (x 0 - 2 + 1)
        = 2 * ((x 0 - 1) * (x 0 - 1 + 1)) + 2 := by ring
    rw [hp, hm]
    omega
  have hsum : nbrSum U x
      = 2 * ((n + 1 : ℕ) : ℤ) * (tri M - tri (x 0 - 1)) - 1 := by
    unfold DimRed.nbrSum
    rw [Fin.sum_univ_succ, hnormal,
      Finset.sum_congr rfl fun i _ => htrans i.succ (Fin.succ_ne_zero i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have e : sandpInfUnif (n + 1) N x
      = 2 * ((n + 1 : ℕ) : ℤ) + (-(2 * ((n + 1 : ℕ) : ℤ)) * U x + nbrSum U x) := rfl
  rw [e, hsum, hUx]
  ring

lemma odoInfUnif_eq_termOdo (d N : ℕ) (hd : 1 ≤ d) (y : Site d) :
    odoInfUnif d N y = ((termOdo d N (fun _ => 2 * (d : ℤ)) y).toNat : ℕ∞) := by
  unfold termOdo
  rw [Int.toNat_natCast]
  exact (ENat.natCast_toNat (DimRed.terminal_odometer_finite d N hd y)).symm

theorem codimZeroTerminal_holds :
    CornerZero → CentralAll → LineDynamic → LibCubeSym → CodimZeroTerminal := by
  intro hcz _ hline _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b1, h1, h1', N1, H1⟩ := termOdo_region hcz hline (m + 1)
  obtain ⟨b2, h2, _, N2, H2⟩ := termOdo_region hcz hline m
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min b1 b2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact lt_min h1 h2
  have hbb1 : b ≤ b1 := by rw [hb]; exact min_le_left _ _
  have hbb2 : b ≤ b2 := by rw [hb]; exact min_le_right _ _
  have hb1 : b ≤ 1 := hbb1.trans h1'
  refine ⟨b / 2, by positivity, max (max N1 N2) (2 * (⌈2 / b⌉₊ + 4)),
    fun N hN x hx j hj => ?_⟩
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hM : ⌈2 / b⌉₊ + 4 ≤ sideHalf N := by
    have := le_trans (le_max_right _ _) hN
    unfold sideHalf
    omega
  have hbM : 2 ≤ b * (sideHalf N : ℝ) := by
    have h := Nat.le_ceil (2 / b)
    rw [div_le_iff₀ hb0] at h
    have h' : (⌈2 / b⌉₊ : ℝ) ≤ (sideHalf N : ℝ) := by exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_right h' hb0.le
    linarith
  have h00 : j.succAbove (0 : Fin (m + 1)) = 0 := Fin.succAbove_ne_zero_zero hj
  obtain ⟨x', hx'def⟩ : ∃ x' : Site (m + 1), x' = fun i => x (j.succAbove i) := ⟨_, rfl⟩
  have hx'0 : x' 0 = x 0 := by rw [hx'def]; exact congrArg x h00
  have hx' : Region m N (b / 2) x' := by
    rw [region_iff] at hx ⊢
    refine ⟨fun i => by rw [hx'def]; exact hx.1 _, le_trans ?_ hx.2⟩
    have e : ∀ k, faceCoord N x' k = faceCoord N x (j.succAbove k) := by
      intro k
      unfold faceCoord
      by_cases hk : k = 0
      · rw [ite_eq_left hk, hk, h00, ite_eq_left rfl, hx'0]
      · have hk' : j.succAbove k ≠ 0 := fun h =>
          hk (Fin.succAbove_right_injective (h.trans h00.symm))
        rw [ite_eq_right hk, ite_eq_right hk', hx'def]
    have h := Fin.sum_univ_succAbove (faceCoord N x) j
    have h0 := faceCoord_nonneg hx.1 j
    rw [Finset.sum_congr rfl fun k _ => e k]
    exact_mod_cast (by omega :
      ∑ k, faceCoord N x (j.succAbove k) ≤ ∑ i, faceCoord N x i)
  have hv1 : ∀ z : Site (m + 1 + 1), Region (m + 1) N b z →
      termOdo (m + 1 + 1) N (fun _ => 2 * ((m + 1 + 1 : ℕ) : ℤ)) z
        = tri (sideHalf N) - tri (z 0 - 1) :=
    fun z hz => H1 N hNN1 z (region_mono hbb1 hz)
  have hv2 : ∀ z : Site (m + 1), Region m N b z →
      termOdo (m + 1) N (fun _ => 2 * ((m + 1 : ℕ) : ℤ)) z
        = tri (sideHalf N) - tri (z 0 - 1) :=
    fun z hz => H2 N hNN2 z (region_mono hbb2 hz)
  have hhalf : b / 2 ≤ b := by linarith
  have s1 := sandp_region hb1 hbM (by omega) hv1 x hx
  have s2 := sandp_region hb1 hbM (by omega) hv2 x' hx'
  rw [← hx'def]
  refine ⟨?_, ?_, ?_, s1⟩
  · rw [odoInfUnif_eq_termOdo _ _ (by omega), hv1 x (region_mono hhalf hx)]
  · rw [odoInfUnif_eq_termOdo _ _ (by omega), hv2 x' (region_mono hhalf hx'), hx'0]
  · rw [s1, s2]
    push_cast
    ring

lemma odoInfUnif_sym (hsym : LibCubeSym) (d N : ℕ) (π : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) (x : Site d) :
    odoInfUnif d N (cubeSym d N π ε x) = odoInfUnif d N x := by
  unfold odoInfUnif DimRed.odoInf
  refine iSup_congr fun t => ?_
  rw [hsym d N (fun _ => 2 * (d : ℤ)) (fun _ _ _ => rfl) t π ε x]

lemma sandpInfUnif_sym (hsym : LibCubeSym) (d N : ℕ) (π : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) (x : Site d) :
    sandpInfUnif d N (cubeSym d N π ε x) = sandpInfUnif d N x := by
  obtain ⟨f, hf⟩ : ∃ f : Site d → ℤ, f = fun y => ((odoInfUnif d N y).toNat : ℤ) := ⟨_, rfl⟩
  have hinv : ∀ y, f (cubeSym d N π ε y) = f y := fun y => by
    rw [hf]; simp only [odoInfUnif_sym hsym]
  have hsum : nbrSum f (cubeSym d N π ε x) = nbrSum f x := by
    unfold DimRed.nbrSum
    rw [← Equiv.sum_comp π (fun i => f (x + unit i) + f (x - unit i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : ∀ l, (unit (π i) : Site d) (π l) = (unit i : Site d) l := by
      intro l
      simp only [unit, Pi.single_apply, π.injective.eq_iff]
    cases hε : ε i
    · have e1 : cubeSym d N π ε (x + unit (π i)) = cubeSym d N π ε x - unit i := by
        funext l
        rw [Pi.sub_apply]
        simp only [cubeSym, Pi.add_apply, hu]
        by_cases hl : l = i
        · subst hl; rw [hε, unit_self]; simp; ring
        · rw [unit_ne hl]; simp
      have e2 : cubeSym d N π ε (x - unit (π i)) = cubeSym d N π ε x + unit i := by
        funext l
        rw [Pi.add_apply]
        simp only [cubeSym, Pi.sub_apply, hu]
        by_cases hl : l = i
        · subst hl; rw [hε, unit_self]; simp; ring
        · rw [unit_ne hl]; simp
      rw [← hinv (x + unit (π i)), ← hinv (x - unit (π i)), e1, e2, add_comm]
    · have e1 : cubeSym d N π ε (x + unit (π i)) = cubeSym d N π ε x + unit i := by
        funext l
        rw [Pi.add_apply]
        simp only [cubeSym, Pi.add_apply, hu]
        by_cases hl : l = i
        · subst hl; rw [hε, unit_self]; simp
        · rw [unit_ne hl]; simp
      have e2 : cubeSym d N π ε (x - unit (π i)) = cubeSym d N π ε x - unit i := by
        funext l
        rw [Pi.sub_apply]
        simp only [cubeSym, Pi.sub_apply, hu]
        by_cases hl : l = i
        · subst hl; rw [hε, unit_self]; simp
        · rw [unit_ne hl]; simp
      rw [← hinv (x + unit (π i)), ← hinv (x - unit (π i)), e1, e2]
  unfold sandpInfUnif DimRed.lap
  rw [← hf, hsum, hinv]

theorem codimZeroAllFaces_holds :
    CornerZero → CentralAll → LineDynamic → LibCubeSym → CodimZeroAllFaces := by
  intro hcz hcen hline hsym n hn
  obtain ⟨c, hc, N0, H⟩ := codimZeroTerminal_holds hcz hcen hline hsym n hn
  refine ⟨c, hc, N0, fun N hN x hx π ε k hk => ?_⟩
  intro y
  obtain ⟨h1, h2, h3, h4⟩ := H N hN x hx (π k) hk
  have hcond : ∀ a : Fin (n + 1), a ≠ k ↔ π a ≠ π k := fun a =>
    (π.injective.ne_iff).symm
  obtain ⟨π', hπ'⟩ : ∃ π' : Equiv.Perm (Fin n),
      ∀ i, (π k).succAbove (π' i) = π (k.succAbove i) := by
    refine ⟨(finSuccAboveEquiv k).trans
      ((π.subtypeEquiv hcond).trans (finSuccAboveEquiv (π k)).symm), fun i => ?_⟩
    have := (finSuccAboveEquiv (π k)).apply_symm_apply
      (π.subtypeEquiv hcond (finSuccAboveEquiv k i))
    exact congrArg Subtype.val this
  have hy' : (fun i => y (k.succAbove i))
      = cubeSym n N π' (fun i => ε (k.succAbove i)) (fun i => x ((π k).succAbove i)) := by
    funext i
    simp only [y, cubeSym, hπ']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [odoInfUnif_sym hsym, h1]
  · rw [hy', odoInfUnif_sym hsym, h2]
  · rw [hy', sandpInfUnif_sym hsym, sandpInfUnif_sym hsym, h3]
  · rw [sandpInfUnif_sym hsym, h4]

theorem regionLarge_holds :
    CornerZero → CentralAll → LineDynamic → LibCubeSym → RegionLarge := by
  intro _ _ _ _ n _ c hc
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = min c 1 := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; exact lt_min hc one_pos
  have hc1c : c1 ≤ c := by rw [hc1]; exact min_le_left _ _
  have hc11 : c1 ≤ 1 := by rw [hc1]; exact min_le_right _ _
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨(c1 / (4 * ((n : ℝ) + 1))) ^ (n + 1), by positivity,
    2 * (⌈2 * ((n : ℝ) + 1) / c1⌉₊ + 1), fun N hN => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊c1 * (sideHalf N : ℝ) / ((n : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
  have hM : ⌈2 * ((n : ℝ) + 1) / c1⌉₊ ≤ sideHalf N := by unfold sideHalf; omega
  have h2 : 2 ≤ c1 * (sideHalf N : ℝ) / ((n : ℝ) + 1) := by
    have h := Nat.le_ceil (2 * ((n : ℝ) + 1) / c1)
    rw [div_le_iff₀ hc10] at h
    have h' : (⌈2 * ((n : ℝ) + 1) / c1⌉₊ : ℝ) ≤ (sideHalf N : ℝ) := by exact_mod_cast hM
    rw [le_div_iff₀ hn1]
    have := mul_le_mul_of_nonneg_right h' hc10.le
    linarith
  have hKle : (K : ℝ) ≤ c1 * (sideHalf N : ℝ) / ((n : ℝ) + 1) := by
    rw [hK]; exact Nat.floor_le (by linarith)
  have hKge : c1 * (sideHalf N : ℝ) / ((n : ℝ) + 1) / 2 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one (c1 * (sideHalf N : ℝ) / ((n : ℝ) + 1))
    rw [← hK] at this
    linarith
  have hKM : K ≤ sideHalf N := by
    have h : c1 * (sideHalf N : ℝ) / ((n : ℝ) + 1) ≤ (sideHalf N : ℝ) := by
      rw [div_le_iff₀ hn1]
      refine mul_le_mul_of_nonneg_right (le_trans hc11 ?_) (Nat.cast_nonneg _) |>.trans
        (le_of_eq (mul_comm _ _))
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast hKle.trans h
  have hKN : c1 / (4 * ((n : ℝ) + 1)) * (N : ℝ) ≤ (K : ℝ) := by
    have h2M : (N : ℝ) ≤ 2 * (sideHalf N : ℝ) := by
      exact_mod_cast (by unfold sideHalf; omega : N ≤ 2 * sideHalf N)
    refine le_trans ?_ hKge
    have h := mul_le_mul_of_nonneg_left h2M
      (show 0 ≤ c1 / (4 * ((n : ℝ) + 1)) by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  set f : (Fin (n + 1) → Fin K) → Site (n + 1) := fun s i =>
    if i = 0 then (sideHalf N : ℤ) - ((s 0 : ℕ) : ℤ) else ((s i : ℕ) : ℤ) + 1 with hf
  have hinj : Function.Injective f := by
    intro s t hst
    funext i
    have h := congrFun hst i
    simp only [hf] at h
    split_ifs at h with hi
    · subst hi; exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  have hsub : Set.range f ⊆ {x : Site (n + 1) | Region n N c x} := by
    rintro _ ⟨s, rfl⟩
    have hs : ∀ i, (s i : ℕ) < K := fun i => (s i).isLt
    change Region n N c (f s)
    rw [region_iff]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hf]
      split_ifs
      · have := hs 0; omega
      · have := hs i; omega
    have hco : ∀ i, faceCoord N (f s) i ≤ (K : ℤ) := by
      intro i
      unfold faceCoord
      simp only [hf, ite_eq_left]
      split_ifs
      · have := hs 0; omega
      · have := hs i; omega
    have hsum : ∑ i, faceCoord N (f s) i ≤ ((n + 1 : ℕ) : ℤ) * (K : ℤ) := by
      refine (Finset.sum_le_sum fun i _ => hco i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumR : ((∑ i, faceCoord N (f s) i : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * (K : ℝ) := by
      exact_mod_cast hsum
    have h3 := mul_le_mul_of_nonneg_left hKle hn1.le
    rw [mul_div_cancel₀ _ hn1.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hc1c (Nat.cast_nonneg (α := ℝ) (sideHalf N))
    linarith
  have hfin : {x : Site (n + 1) | Region n N c x}.Finite := by
    refine Set.Finite.subset (Finset.Icc (fun _ => (1 : ℤ) : Site (n + 1))
      (fun _ => (sideHalf N : ℤ))).finite_toSet fun x hx => ?_
    rw [Finset.coe_Icc]
    exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hcard
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hKN _).trans ?_
  exact_mod_cast hcard

end DimRed.Later
