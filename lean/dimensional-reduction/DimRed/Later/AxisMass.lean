module

public import DimRed.Later.Pieces

@[expose] public section

/-! The mass of `T_s - u(s, z)` in squares at the corner. -/

namespace DimRed.Later

open LatticeProb DimRed Finset

lemma podo_source_nonneg (n t : ℕ) (x : Site 2) : 0 ≤ Sandpile.podo (source 2 n) t x := by
  induction t with
  | zero => simp [Sandpile.podo]
  | succ t ih =>
    rw [Sandpile.podo_succ]
    split_ifs <;> omega

lemma pv_nonneg (n : ℕ) (x : Site 2) : 0 ≤ pv n x := podo_source_nonneg n _ x

lemma sig_eq_source_add (n : ℕ) (x : Site 2) :
    sig 2 n x = source 2 n x + Sandpile.lap (pv n) x := rfl

lemma lap_pv_le (hR : RadFacts) (n : ℕ) (x : Site 2) : DimRed.lap (pv n) x ≤ 1 := by
  have h := (hR n).1 x
  rw [sig_eq_source_add] at h
  have hs : 2 ≤ source 2 n x := by
    have hd : 0 ≤ Sandpile.dirac (0 : Site 2) x := by
      unfold Sandpile.dirac
      split_ifs <;> norm_num
    have := mul_nonneg (Int.natCast_nonneg n) hd
    simp only [source]
    push_cast
    omega
  have e : DimRed.lap (pv n) x = Sandpile.lap (pv n) x := by
    simp only [DimRed.lap, DimRed.nbrSum, Sandpile.lap, Sandpile.nbrSumZ]
    ring
  omega

/-- The odometer seen from the point `(R, 0)`, reflected in the first coordinate. -/
noncomputable def cornerOdo (n : ℕ) : Site 2 → ℤ :=
  fun x => pv n ![(rad 2 n : ℤ) - x 0, x 1]

lemma lap_cornerOdo (n : ℕ) (x : Site 2) :
    DimRed.lap (cornerOdo n) x = DimRed.lap (pv n) ![(rad 2 n : ℤ) - x 0, x 1] := by
  set y : Site 2 := ![(rad 2 n : ℤ) - x 0, x 1] with hy
  have h1 : cornerOdo n (x + unit 0) = pv n (y - unit 0) := by
    unfold cornerOdo
    congr 1
    ext i
    fin_cases i <;> simp [hy, unit]
    ring
  have h2 : cornerOdo n (x - unit 0) = pv n (y + unit 0) := by
    unfold cornerOdo
    congr 1
    ext i
    fin_cases i <;> simp [hy, unit]
    ring
  have h3 : cornerOdo n (x + unit 1) = pv n (y + unit 1) := by
    unfold cornerOdo
    congr 1
    ext i
    fin_cases i <;> simp [hy, unit]
  have h4 : cornerOdo n (x - unit 1) = pv n (y - unit 1) := by
    unfold cornerOdo
    congr 1
    ext i
    fin_cases i <;> simp [hy, unit]
  have h0 : cornerOdo n x = pv n y := rfl
  simp only [DimRed.lap, DimRed.nbrSum, Fin.sum_univ_two, h0, h1, h2, h3, h4]
  ring

theorem axisMass_holds : MassBound → RadFacts → AxisMass := by
  intro hM hR
  obtain ⟨C, hM⟩ := hM
  refine ⟨1 + C, fun n b hb => ?_⟩
  have h00 : cornerOdo n 0 = 0 := by
    by_contra h
    have hpos : 0 < cornerOdo n 0 := lt_of_le_of_ne (pv_nonneg _ _) (Ne.symm h)
    have := (hR n).2.1 _ hpos 0
    simp at this
  have hmass := hM (cornerOdo n) (fun x => pv_nonneg _ _) h00
    (fun x => by rw [lap_cornerOdo]; exact lap_pv_le hR n _) b hb
  set box := Icc (fun _ : Fin 2 => -(b : ℤ)) (fun _ => (b : ℤ)) with hbox
  have hsub : ∑ s ∈ Icc 1 b, ∑ z ∈ Icc 1 b, (pu n s z : ℝ)
      ≤ ((∑ x ∈ box, cornerOdo n x : ℤ) : ℝ) := by
    set φ : ℕ × ℕ → Site 2 := fun y => ![(y.1 : ℤ), (y.2 : ℤ)] with hφ
    have hinj : Set.InjOn φ (Icc 1 b ×ˢ Icc 1 b : Finset (ℕ × ℕ)) := by
      intro y _ y' _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [hφ] at h0 h1
      exact Prod.ext h0 h1
    have himg : (Icc 1 b ×ˢ Icc 1 b).image φ ⊆ box := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simp only [mem_product, mem_Icc] at hy
      rw [hbox, mem_Icc]
      constructor <;> intro i <;> fin_cases i <;> simp [hφ] <;> omega
    rw [Int.cast_sum, ← sum_product']
    calc ∑ y ∈ Icc 1 b ×ˢ Icc 1 b, (pu n y.1 y.2 : ℝ)
        = ∑ y ∈ Icc 1 b ×ˢ Icc 1 b, (cornerOdo n (φ y) : ℝ) :=
          sum_congr rfl fun y _ => by simp [pu, cornerOdo, hφ]
      _ = ∑ x ∈ (Icc 1 b ×ˢ Icc 1 b).image φ, (cornerOdo n x : ℝ) :=
          (sum_image (f := fun x => (cornerOdo n x : ℝ)) hinj).symm
      _ ≤ ∑ x ∈ box, (cornerOdo n x : ℝ) :=
          sum_le_sum_of_subset_of_nonneg himg fun x _ _ => by exact_mod_cast pv_nonneg _ _
  have hterm : ∀ s ∈ Icc 1 b, ∀ z ∈ Icc 1 b,
      |((tri s - pu n s z : ℤ) : ℝ)| ≤ (b : ℝ) ^ 2 + (pu n s z : ℝ) := by
    intro s hs z _
    rw [mem_Icc] at hs
    have hu : 0 ≤ pu n s z := pv_nonneg _ _
    have ht0 : 0 ≤ tri s := by
      unfold tri
      exact Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by norm_num)
    have ht1 : tri s ≤ (b : ℤ) ^ 2 := by
      unfold tri
      have h1 : (1 : ℤ) ≤ s := by exact_mod_cast hs.1
      have h2 : (s : ℤ) ≤ b := by exact_mod_cast hs.2
      have h3 : (s : ℤ) * (s + 1) ≤ (b : ℤ) ^ 2 * 2 := by nlinarith
      exact Int.ediv_le_of_le_mul (by norm_num) h3
    have h : |tri s - pu n s z| ≤ (b : ℤ) ^ 2 + pu n s z := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (b : ℤ)]
    exact_mod_cast h
  refine (sum_le_sum fun s hs => sum_le_sum fun z hz => hterm s hs z hz).trans ?_
  simp only [sum_add_distrib]
  have hconst : ∑ _s ∈ Icc 1 b, ∑ _z ∈ Icc 1 b, (b : ℝ) ^ 2 = (b : ℝ) ^ 4 := by
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [add_tsub_cancel_right]
    ring
  rw [hconst]
  linarith

end DimRed.Later
