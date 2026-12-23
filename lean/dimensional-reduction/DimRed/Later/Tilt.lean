/-
The tilted maximum on the diagonals of an integer simplex and its two uses.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

lemma sum_add_unit (a : Site d) (i : Fin d) : ∑ l, (a + unit i) l = (∑ l, a l) + 1 := by
  simp [unit, Finset.sum_add_distrib, Finset.sum_pi_single']

lemma sum_sub_unit (a : Site d) (i : Fin d) : ∑ l, (a - unit i) l = (∑ l, a l) - 1 := by
  simp [unit, Finset.sum_sub_distrib, Finset.sum_pi_single']

theorem tiltStep_holds : TiltStep := by
  intro d hd K D hsub hface α hα0 hα j a ha0 haK _hmax hpos P Q hP hQ
  have hapos : ∀ i, 0 < a i := by
    intro i
    rcases lt_or_eq_of_le (ha0 i) with h | h
    · exact h
    · exfalso
      have h0 : D a = 0 := hface a ha0 (le_of_lt haK) ⟨i, h.symm⟩
      have : (0 : ℝ) ≤ α * (a j : ℝ) := mul_nonneg hα0.le (by exact_mod_cast ha0 j)
      rw [h0] at hpos
      simp only [Int.cast_zero, zero_sub, Left.neg_pos_iff] at hpos
      linarith
  have hS := hsub a hapos haK
  -- values on the neighbouring diagonals
  have hup : ∀ i, (D (a + unit i) : ℝ) ≤ P + α * (a j : ℝ) + α * ((unit i : Site d) j : ℝ) := by
    intro i
    have h := hP (a + unit i) (fun l => by
      have := ha0 l
      have h1 : (0 : ℤ) ≤ (unit i : Site d) l := by
        rw [unit, Pi.single_apply]; split <;> norm_num
      simp only [Pi.add_apply]; omega) (sum_add_unit a i)
    simp only [Pi.add_apply, Int.cast_add] at h
    linarith
  have hdown : ∀ i, (D (a - unit i) : ℝ) ≤ Q + α * (a j : ℝ) - α * ((unit i : Site d) j : ℝ) := by
    intro i
    have h := hQ (a - unit i) (fun l => by
      have := hapos l
      have h1 : (unit i : Site d) l ≤ 1 := by
        rw [unit, Pi.single_apply]; split <;> norm_num
      simp only [Pi.sub_apply]; omega) (sum_sub_unit a i)
    simp only [Pi.sub_apply, Int.cast_sub] at h
    linarith
  obtain ⟨l, hl⟩ : ∃ l : Fin d, l ≠ j := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    exact exists_ne j
  have hjj : (unit j : Site d) j = 1 := by simp [unit]
  have hlj : (unit l : Site d) j = 0 := by simp [unit, Pi.single_eq_of_ne (Ne.symm hl)]
  -- two of the neighbours differ by `α` modulo one
  have hnext : (D (a + unit l) : ℝ) + (D (a + unit j) : ℝ) ≤ 2 * (P + α * (a j : ℝ)) := by
    have h1 := hup l
    have h2 := hup j
    rw [hlj] at h1
    rw [hjj] at h2
    simp only [Int.cast_zero, mul_zero, add_zero] at h1
    simp only [Int.cast_one, mul_one] at h2
    rcases le_or_gt (D (a + unit j)) (D (a + unit l)) with h | h
    · have : (D (a + unit j) : ℝ) ≤ (D (a + unit l) : ℝ) := by exact_mod_cast h
      linarith
    · have : (D (a + unit l) : ℝ) + 1 ≤ (D (a + unit j) : ℝ) := by
        exact_mod_cast Int.add_one_le_of_lt h
      linarith
  have hprev : (D (a - unit j) : ℝ) + (D (a - unit l) : ℝ)
      ≤ 2 * (Q + α * (a j : ℝ)) - 2 * α := by
    have h1 := hdown j
    have h2 := hdown l
    rw [hjj] at h1
    rw [hlj] at h2
    simp only [Int.cast_one, mul_one] at h1
    simp only [Int.cast_zero, mul_zero, sub_zero] at h2
    rcases le_or_gt (D (a - unit l)) (D (a - unit j)) with h | h
    · have : (D (a - unit l) : ℝ) ≤ (D (a - unit j) : ℝ) := by exact_mod_cast h
      linarith
    · have : (D (a - unit j) : ℝ) + 1 ≤ (D (a - unit l) : ℝ) := by
        exact_mod_cast Int.add_one_le_of_lt h
      linarith
  -- sum over the directions
  set B : ℝ := P + Q + 2 * (α * (a j : ℝ)) with hB
  set e : Fin d → ℝ := fun i => B - ((D (a + unit i) : ℝ) + (D (a - unit i) : ℝ)) with he
  have he0 : ∀ i, 0 ≤ e i := by
    intro i
    have h1 := hup i
    have h2 := hdown i
    simp only [he, hB]
    linarith
  have htwo : e l + e j ≤ ∑ i, e i := by
    rw [← Finset.sum_pair hl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => he0 i)
  have hel : 2 * α ≤ e l + e j := by
    simp only [he, hB]
    linarith
  have hsum : ∑ i, e i = (d : ℝ) * B - (nbrSum D a : ℝ) := by
    simp only [he, DimRed.nbrSum]
    rw [Finset.sum_sub_distrib]
    push_cast
    simp
  have hS' : 2 * (d : ℝ) * (D a : ℝ) ≤ (nbrSum D a : ℝ) := by exact_mod_cast hS
  have : 2 * α ≤ (d : ℝ) * B - 2 * (d : ℝ) * (D a : ℝ) := by linarith
  calc 2 * α ≤ (d : ℝ) * B - 2 * (d : ℝ) * (D a : ℝ) := this
    _ = (d : ℝ) * (P - 2 * ((D a : ℝ) - α * (a j : ℝ)) + Q) := by rw [hB]; ring

/-- The sites of the orthant on the diagonal `k`. -/
def diagSet (d k : ℕ) : Finset (Site d) :=
  (Finset.Icc (0 : Site d) (fun _ => (k : ℤ))).filter fun a => ∑ i, a i = (k : ℤ)

lemma mem_diagSet {k : ℕ} {a : Site d} :
    a ∈ diagSet d k ↔ (∀ i, 0 ≤ a i) ∧ ∑ i, a i = (k : ℤ) := by
  unfold diagSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h, -⟩, hs⟩
    exact ⟨fun i => h i, hs⟩
  · rintro ⟨h, hs⟩
    refine ⟨⟨fun i => h i, fun i => ?_⟩, hs⟩
    rw [← hs]
    exact Finset.single_le_sum (fun l _ => h l) (Finset.mem_univ i)

theorem tiltLemma_holds : TiltStep → TiltLemma := by
  intro hstep d hd K D hsub hface α hα0 hα j k hkK a ha0 hak hpos
  set F : Site d → ℝ := fun b => (D b : ℝ) - α * (b j : ℝ) with hF
  obtain ⟨l, hl⟩ : ∃ l : Fin d, l ≠ j := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    exact exists_ne j
  have hsingle : ∀ n : ℕ, (Pi.single l (n : ℤ) : Site d) ∈ diagSet d n := by
    intro n
    rw [mem_diagSet]
    refine ⟨fun i => ?_, by simp [Finset.sum_pi_single']⟩
    rw [Pi.single_apply]; split <;> simp
  have hne : ∀ n : ℕ, (diagSet d n).Nonempty := fun n => ⟨_, hsingle n⟩
  set G : ℕ → ℝ := fun n => (diagSet d n).sup' (hne n) F with hG
  have hle : ∀ (n : ℕ) (b : Site d), (∀ i, 0 ≤ b i) → ∑ i, b i = (n : ℤ) → F b ≤ G n :=
    fun n b hb hs => Finset.le_sup' F (mem_diagSet.2 ⟨hb, hs⟩)
  have hG0 : ∀ n, n ≤ K → 0 ≤ G n := by
    intro n hn
    have hm := mem_diagSet.1 (hsingle n)
    have hj : (Pi.single l (n : ℤ) : Site d) j = 0 := by
      rw [Pi.single_eq_of_ne (Ne.symm hl)]
    have hD : D (Pi.single l (n : ℤ)) = 0 :=
      hface _ hm.1 (by rw [hm.2]; exact_mod_cast hn) ⟨j, hj⟩
    have h := hle n _ hm.1 hm.2
    simp only [hF, hD, hj] at h
    simpa using h
  have hGzero : G 0 = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun b hb => ?_) (hG0 0 (Nat.zero_le _))
    rw [mem_diagSet] at hb
    have hb0 : ∀ i, b i = 0 := by
      intro i
      have h1 := Finset.single_le_sum (fun l _ => hb.1 l) (Finset.mem_univ i)
      have h2 := hb.1 i
      rw [hb.2] at h1
      push_cast at h1
      omega
    have hD : D b = 0 := hface b hb.1 (by rw [hb.2]; push_cast; positivity) ⟨j, hb0 j⟩
    simp only [hF, hD, hb0 j]
    simp
  have hconv : ∀ n, n + 1 < K → 0 < G (n + 1) →
      2 * α / (d : ℝ) ≤ G (n + 2) - 2 * G (n + 1) + G n := by
    intro n hn hGp
    obtain ⟨b, hb, hbG⟩ := Finset.exists_mem_eq_sup' (hne (n + 1)) F
    rw [mem_diagSet] at hb
    have hbG' : G (n + 1) = F b := hbG
    have h := hstep d hd K D hsub hface α hα0 hα j b hb.1
      (by rw [hb.2]; exact_mod_cast hn)
      (fun c hc hcs => by
        have := hle (n + 1) c hc (hcs.trans hb.2)
        rw [hbG'] at this
        exact this)
      (by rw [hbG'] at hGp; exact hGp) (G (n + 2)) (G n)
      (fun c hc hcs => hle (n + 2) c hc (by rw [hcs, hb.2]; push_cast; ring))
      (fun c hc hcs => hle n c hc (by rw [hcs, hb.2]; push_cast; ring))
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [div_le_iff₀ hd0, hbG']
    have e : F b = (D b : ℝ) - α * (b j : ℝ) := rfl
    rw [e]
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmono : ∀ n, n < K → G n ≤ G (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro h0
      rw [hGzero]
      exact hG0 1 h0
    | succ n ih =>
      intro hn
      rcases le_or_gt (G (n + 1)) 0 with h | h
      · exact h.trans (hG0 (n + 2) hn)
      · have h1 := hconv n hn h
        have h2 := ih (by omega)
        have h3 : (0 : ℝ) ≤ 2 * α / (d : ℝ) := by positivity
        linarith
  have hGk : 0 < G k := lt_of_lt_of_le hpos (hle k a ha0 hak)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, hGzero] at hGk; exact absurd hGk (lt_irrefl _)
    · exact h
  have hgrow : ∀ m : ℕ, k + m ≤ K →
      α / (d : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) ≤ G (k + m) ∧ G k ≤ G (k + m) ∧
        2 * α / (d : ℝ) * (m : ℝ) ≤ G (k + m) - G (k + m - 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, le_rfl, ?_⟩
      · simpa using hGk.le
      · have := hmono (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at this
        simp only [add_zero, Nat.cast_zero, mul_zero]
        linarith
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hc := hconv (k + m - 1) (by omega)
        (by rw [show k + m - 1 + 1 = k + m by omega]; exact lt_of_lt_of_le hGk h2)
      rw [show k + m - 1 + 1 = k + m by omega, show k + m - 1 + 2 = k + (m + 1) by omega] at hc
      have hq : (0 : ℝ) ≤ α / (d : ℝ) := by positivity
      have h4 : 2 * α / (d : ℝ) * ((m : ℝ) + 1) ≤ G (k + (m + 1)) - G (k + m) := by
        have e : 2 * α / (d : ℝ) * ((m : ℝ) + 1)
            = 2 * α / (d : ℝ) * (m : ℝ) + 2 * α / (d : ℝ) := by ring
        linarith
      have h5 : (0 : ℝ) ≤ 2 * α / (d : ℝ) * ((m : ℝ) + 1) := by positivity
      refine ⟨?_, by linarith, ?_⟩
      · have e : α / (d : ℝ) * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))
            = α / (d : ℝ) * ((m : ℝ) * ((m : ℝ) + 1))
              + 2 * α / (d : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
        rw [e]
        linarith
      · rw [show k + (m + 1) - 1 = k + m by omega]
        push_cast
        exact h4
  have h := (hgrow (K - k) (by omega)).1
  rw [show k + (K - k) = K by omega, Nat.cast_sub hkK] at h
  obtain ⟨b, hb, hbG⟩ := Finset.exists_mem_eq_sup' (hne K) F
  rw [mem_diagSet] at hb
  refine ⟨b, hb.1, hb.2, ?_⟩
  have e : G K = F b := hbG
  rw [e] at h
  exact h

lemma tri_mul_two (n : ℤ) : tri n * 2 = n * (n + 1) := by
  have h : (2 : ℤ) ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
  exact Int.ediv_mul_cancel h

lemma tri_cast (n : ℤ) : (tri n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h : (tri n : ℝ) * 2 = (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast tri_mul_two n
  linarith

theorem tiltHalfTwo_holds : TiltLemma → TiltHalfTwo := by
  intro hlem
  refine ⟨1000, fun K hK D hsub hface hlast a ha0 ha64 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hs0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ∑ i, a i := ⟨(∑ i, a i).toNat, Int.toNat_of_nonneg hs0⟩
  have hk64 : 64 * k ≤ K := by omega
  obtain ⟨b, hb0, hbs, hb⟩ := hlem 2 le_rfl K D hsub hface (1 / 2) (by norm_num) le_rfl 1 k
    (by omega) a ha0 hk.symm (by linarith)
  rw [Fin.sum_univ_two] at hbs
  have hbeq : b = ![b 0, (K : ℤ) - b 0] := by
    funext i
    fin_cases i
    · rfl
    · simp; omega
  have hb00 := hb0 0
  have hb01 := hb0 1
  obtain ⟨h1, h2⟩ := hlast (b 0) hb00 (by omega)
  rw [← hbeq] at h1 h2
  have hb1 : b 1 = (K : ℤ) - b 0 := by omega
  have h1' : (D b : ℝ) ≤ (tri ((K : ℤ) - b 0) : ℝ) := by exact_mod_cast h1
  rw [hb1] at hb
  rw [tri_cast] at h1'
  rw [Int.cast_sub, tri_cast, tri_cast] at h2
  push_cast at h1' h2 hb
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (b 0 : ℝ) := ⟨_, rfl⟩
  rw [← hs] at h1' h2 hb
  have hsnn : 0 ≤ s := by rw [hs]; exact_mod_cast hb00
  have hsK : s ≤ (K : ℝ) := by
    rw [hs]; exact_mod_cast (by omega : b 0 ≤ (K : ℤ))
  have hKr : (1000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hkr : 64 * (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk64
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlow : (63 / 64 * (K : ℝ)) ^ 2 / 4 ≤ (D b : ℝ) - 1 / 2 * ((K : ℝ) - s) := by
    refine le_trans ?_ hb
    have h63 : 63 / 64 * (K : ℝ) ≤ (K : ℝ) - (k : ℝ) := by linarith
    have h63n : (0 : ℝ) ≤ 63 / 64 * (K : ℝ) := by positivity
    have hsq := mul_le_mul h63 h63 h63n (le_trans h63n h63)
    nlinarith
  have hbig : 6 / 25 * (K : ℝ) ^ 2 + (K : ℝ) < (63 / 64 * (K : ℝ)) ^ 2 / 4 := by nlinarith
  rcases le_or_gt (5 * (K : ℝ)) (16 * s) with hc | hc
  · have hw : (K : ℝ) - s ≤ 11 / 16 * (K : ℝ) := by linarith
    have hwn : (0 : ℝ) ≤ (K : ℝ) - s := by linarith
    have hsq := mul_le_mul hw hw hwn (by positivity)
    nlinarith
  · have hf : 0 ≤ (5 / 16 * (K : ℝ) - s) * ((K : ℝ) - 3 / 4 * (5 / 16 * (K : ℝ) + s)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem tiltHalfStep_holds : TiltLemma → TiltHalfStep := by
  intro hlem m hm
  refine ⟨1, fun K hK D hsub hface hlast a ha0 ha64 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hs0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ∑ i, a i := ⟨(∑ i, a i).toNat, Int.toNat_of_nonneg hs0⟩
  have hk64 : 64 * k ≤ K := by omega
  obtain ⟨b, hb0, hbs, hb⟩ := hlem (m + 2) (by omega) K D hsub hface (1 / 2) (by norm_num)
    le_rfl 1 k (by omega) a ha0 hk.symm (by linarith)
  -- the smallest transverse coordinate of `b`
  have hne : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty :=
    ⟨1, Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ b hne
  have hi00 : i0 ≠ 0 := (Finset.mem_erase.1 hi0).1
  have hsum : ((m : ℤ) + 1) * b i0 ≤ (K : ℤ) := by
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase (0 : Fin (m + 2))) b (b i0) hmin
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 2)), b i ≤ ∑ i, b i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => hb0 i)
    rw [hbs] at h2
    have e : ((m + 2 - 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    rw [e] at h1
    exact h1.trans h2
  have hD := hlast b hb0 hbs i0 hi00
  have hb1 : b i0 ≤ b 1 := hmin 1 (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩)
  have hD' : (D b : ℝ) ≤ (b i0 : ℝ) * ((b i0 : ℝ) + 1) / 2 := by
    rw [← tri_cast]; exact_mod_cast hD
  have hb1' : (b i0 : ℝ) ≤ (b 1 : ℝ) := by exact_mod_cast hb1
  have hsum' : ((m : ℝ) + 1) * (b i0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsum
  have hbn : (0 : ℝ) ≤ (b i0 : ℝ) := by exact_mod_cast hb0 i0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (b i0 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at hD' hb1' hsum' hbn
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hkr : 64 * (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk64
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hF : (D b : ℝ) - 1 / 2 * (b 1 : ℝ) ≤ t ^ 2 / 2 := by nlinarith
  have h63 : 63 / 64 * (K : ℝ) ≤ (K : ℝ) - (k : ℝ) := by linarith
  have h63n : (0 : ℝ) ≤ 63 / 64 * (K : ℝ) := by positivity
  have hsq := mul_le_mul h63 h63 h63n (le_trans h63n h63)
  have hlow : (63 / 64 * (K : ℝ)) ^ 2 ≤ ((m : ℝ) + 2) * t ^ 2 := by
    have h1 := le_trans hb hF
    push_cast at h1
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : 1 / 2 / ((m : ℝ) + 2) * (((K : ℝ) - k) * ((K : ℝ) - k + 1))
        = (((K : ℝ) - k) * ((K : ℝ) - k + 1)) / (2 * ((m : ℝ) + 2)) := by
      field_simp
    rw [h2, div_le_iff₀ (by positivity)] at h1
    nlinarith
  have htK : (((m : ℝ) + 1) * t) ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum' 2
  have h3 : (63 / 64 * (K : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 2) * (K : ℝ) ^ 2 := by
    calc (63 / 64 * (K : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2
        ≤ (((m : ℝ) + 2) * t ^ 2) * ((m : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = ((m : ℝ) + 2) * (((m : ℝ) + 1) * t) ^ 2 := by ring
      _ ≤ ((m : ℝ) + 2) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left htK (by positivity)
  have h4 : (63 / 64 : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ (m : ℝ) + 2 := by
    have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hK2
    calc (63 / 64 : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2
        = (63 / 64 * (K : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2 := by ring
      _ ≤ ((m : ℝ) + 2) * (K : ℝ) ^ 2 := h3
  nlinarith

theorem tiltZero_holds : TiltLemma → TiltZero := by
  intro hlem d hd
  refine ⟨2 * d, fun L hL D hsub hface hnn j hhalf a ha0 haL => ?_⟩
  have hs0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ∑ i, a i := ⟨(∑ i, a i).toNat, Int.toNat_of_nonneg hs0⟩
  have hdk : 2 * d * k ≤ L := by
    rw [← hk] at haL; exact_mod_cast haL
  have hkL : k ≤ L := le_trans (Nat.le_mul_of_pos_left k (by omega)) hdk
  have hLr : 2 * (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdkr : 2 * (d : ℝ) * (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdk
  have hL0 : (0 : ℝ) < (L : ℝ) := by linarith
  have hα0 : (0 : ℝ) < (d : ℝ) / L := div_pos (by linarith) hL0
  have hα : (d : ℝ) / L ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]; linarith
  have hDnn : 0 ≤ D a := by
    refine hnn a ha0 ?_
    rw [← hk]; exact_mod_cast hkL
  have hF : (D a : ℝ) - (d : ℝ) / L * (a j : ℝ) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb0, hbs, hb⟩ := hlem d hd L D hsub hface _ hα0 hα j k hkL a ha0 hk.symm hcon
    have h1 := hhalf b hb0 (le_of_eq hbs)
    have hbj : b j ≤ (L : ℤ) := by
      rw [← hbs]
      exact Finset.single_le_sum (fun l _ => hb0 l) (Finset.mem_univ j)
    have hbj' : (b j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hbj
    have hbj0 : (0 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb0 j
    have h2 : (D b : ℝ) - (d : ℝ) / L * (b j : ℝ) ≤ (L : ℝ) / 2 - d := by
      have e : (L : ℝ) / 2 - d = (L : ℝ) * (1 / 2 - (d : ℝ) / L) := by field_simp
      rw [e]
      have h3 : (b j : ℝ) * (1 / 2 - (d : ℝ) / L) ≤ (L : ℝ) * (1 / 2 - (d : ℝ) / L) :=
        mul_le_mul_of_nonneg_right hbj' (by linarith)
      nlinarith
    have h4 : (d : ℝ) / L / d * (((L : ℝ) - k) * ((L : ℝ) - k + 1))
        = (((L : ℝ) - k) * ((L : ℝ) - k + 1)) / L := by
      have : (d : ℝ) ≠ 0 := by positivity
      field_simp
    have h5 := le_trans hb h2
    rw [h4, div_le_iff₀ hL0] at h5
    have hk4 : 4 * (k : ℝ) ≤ (L : ℝ) := by
      have : 4 * (k : ℝ) ≤ 2 * (d : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have h34 : 3 / 4 * (L : ℝ) ≤ (L : ℝ) - k := by linarith
    have h34n : (0 : ℝ) ≤ 3 / 4 * (L : ℝ) := by positivity
    have hsq := mul_le_mul h34 h34 h34n (le_trans h34n h34)
    nlinarith
  have hD : (D a : ℝ) ≤ 1 / 2 := by
    have haj : a j ≤ ∑ i, a i := Finset.single_le_sum (fun l _ => ha0 l) (Finset.mem_univ j)
    have haj' : (a j : ℝ) ≤ (k : ℝ) := by
      rw [← hk] at haj; exact_mod_cast haj
    have h1 : (d : ℝ) / L * (a j : ℝ) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
      have : (d : ℝ) * (a j : ℝ) ≤ (d : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left haj' (by positivity)
      linarith
    linarith
  have : D a < 1 := by exact_mod_cast (lt_of_le_of_lt hD (by norm_num) : (D a : ℝ) < 1)
  omega

end DimRed.Later
