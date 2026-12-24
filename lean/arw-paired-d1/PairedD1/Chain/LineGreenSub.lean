/-
`LineGreenSub` (l.128-132): the walk on any set `S` of sites of the interval. One minimum principle,
with `(x + 1) (n - x)` as the positive strictly superharmonic function, gives that `1 - P` on `S`
has an inverse with nonnegative entries, that a column is largest on the diagonal, and that the
entries are at most those of the whole interval.
-/
import PairedD1.Chain.LineGreen

open MeasureTheory ArwStacks ArwDensity ArwHyper
open scoped Matrix

namespace ArwPaired

namespace LineGreenProof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma one_sub_mulVec (P : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) :
    ((1 - P) *ᵥ w) i = w i - ∑ k, P i k * w k := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

lemma min_principle (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (hMv : ∀ i, 0 < ((1 - P) *ᵥ v) i) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∨ 0 ≤ ((1 - P) *ᵥ w) i) (i₀ : ι) : 0 ≤ w i₀ := by
  by_contra h0
  rw [not_le] at h0
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => w i / v i)
    ⟨i₀, Finset.mem_univ _⟩
  set t := w i / v i with ht
  have ht0 : t < 0 := (hi i₀ (Finset.mem_univ _)).trans_lt (div_neg_of_neg_of_pos h0 (hv i₀))
  have hwi : w i = t * v i := by rw [ht, div_mul_cancel₀ _ (hv i).ne']
  have hMw : 0 ≤ ((1 - P) *ᵥ w) i := by
    refine (hw i).resolve_left ?_
    rw [not_le, hwi]
    exact mul_neg_of_neg_of_pos ht0 (hv i)
  have hz : ∀ k, 0 ≤ w k - t * v k := fun k => by
    have := (le_div_iff₀ (hv k)).1 (hi k (Finset.mem_univ _))
    linarith
  have h1 : ((1 - P) *ᵥ (w - t • v)) i ≤ 0 := by
    rw [one_sub_mulVec]
    have : 0 ≤ ∑ k, P i k * (w - t • v) k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hP i k) (hz k)
    have e : (w - t • v) i = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwi, sub_self]
    linarith
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
  have := mul_neg_of_neg_of_pos ht0 (hMv i)
  linarith

lemma isUnit_of_super (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (hMv : ∀ i, 0 < ((1 - P) *ᵥ v) i) : IsUnit (1 - P) := by
  refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab => funext fun i => ?_
  have h : ∀ x y : ι → ℝ, (1 - P) *ᵥ x = (1 - P) *ᵥ y → 0 ≤ (x - y) i := fun x y e => by
    refine min_principle P hP v hv hMv (x - y) (fun k => Or.inr ?_) i
    rw [Matrix.mulVec_sub, e, sub_self]
    exact le_rfl
  have h1 := h a b hab
  have h2 := h b a hab.symm
  simp only [Pi.sub_apply] at h1 h2
  linarith

lemma lineZ_P_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ (lineZ n).P i j := by
  rw [LineAux.lineZ_P]
  split_ifs <;> norm_num

lemma lineZ_P_row (n : ℕ) (i : Fin n) : ∑ j, (lineZ n).P i j ≤ 1 := by
  have h1 : (∑ j : Fin n, if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
    rw [LineAux.sum_ite_val (m := n) (fun _ => (1 / 2 : ℝ))]
    split_ifs <;> norm_num
  have h2 : (∑ j : Fin n, if j.1 + 1 = i.1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
    by_cases h : i.1 = 0
    · simp [h]
    · have e : ∀ j : Fin n, (j.1 + 1 = i.1) = (j.1 = i.1 - 1) := fun j => propext (by omega)
      simp only [e]
      rw [LineAux.sum_ite_val (m := n) (fun _ => (1 / 2 : ℝ))]
      split_ifs <;> norm_num
  simp only [LineAux.lineZ_P, Finset.sum_add_distrib]
  linarith

lemma restrict_P (n : ℕ) (S : Finset (Fin n)) (i k : S) :
    ((lineZ n).restrict S).P i k = (lineZ n).P i.1 k.1 := by
  simp only [Net.P, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ((lineZ n).restrict S).head i a = some k ↔ (lineZ n).head i.1 a = some k.1 := by
    change ((lineZ n).head i.1 a).bind (fun j => if h : j ∈ S then some ⟨j, h⟩ else none) = some k
      ↔ _
    cases (lineZ n).head i.1 a with
    | none => simp
    | some j =>
      simp only [Option.bind_some, Option.some_inj]
      split_ifs with hj
      · rw [Option.some_inj, Subtype.ext_iff]
      · simp only [false_iff]
        intro e
        exact hj (e ▸ k.2)
  exact if_congr h rfl rfl

lemma sum_sub_le {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k : S, f k.1 ≤ ∑ k, f k := by
  rw [Finset.sum_coe_sort S f]
  exact Finset.sum_le_univ_sum_of_nonneg hf

lemma total_pos (n : ℕ) (i : Fin n) : 0 < total n i.1 := by
  have h : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  exact mul_pos (by linarith) (by linarith)

end LineGreenProof

open LineGreenProof in
theorem LineGreenSub_holds : LineGreen → LineGreenSub := by
  intro hLG n S i j
  obtain ⟨-, hrow, hb⟩ := hLG n
  set Q := ((lineZ n).restrict S).P with hQ
  have hQ0 : ∀ a b : S, 0 ≤ Q a b := fun a b => by
    rw [hQ, restrict_P]
    exact lineZ_P_nonneg n _ _
  have hQrow : ∀ a : S, ∑ b, Q a b ≤ 1 := fun a => by
    simp only [hQ, restrict_P]
    exact (sum_sub_le S _ (lineZ_P_nonneg n a.1)).trans (lineZ_P_row n a.1)
  have hv : ∀ a : S, 0 < total n a.1.1 := fun a => total_pos n a.1
  have hMv : ∀ a : S, 0 < ((1 - Q) *ᵥ fun b : S => total n b.1.1) a := fun a => by
    have h1 := one_sub_P_total n a.1
    rw [one_sub_mulVec] at h1 ⊢
    have h2 : ∑ b : S, Q a b * total n b.1.1
        ≤ ∑ k, (lineZ n).P a.1 k * total n k.1 := by
      simp only [hQ, restrict_P]
      exact sum_sub_le S (fun k => (lineZ n).P a.1 k * total n k.1)
        fun k => mul_nonneg (lineZ_P_nonneg n _ _) (total_pos n k).le
    linarith
  have hu : IsUnit (1 - Q) := isUnit_of_super Q hQ0 _ hv hMv
  have hMG : (1 - Q) * ((lineZ n).restrict S).green = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  set G := ((lineZ n).restrict S).green with hG
  have hcol : ∀ c a : S, ((1 - Q) *ᵥ fun b => G b c) a = if a = c then 1 else 0 := fun c a => by
    change ((1 - Q) * G) a c = _
    rw [hMG, Matrix.one_apply]
  have hG0 : ∀ a c : S, 0 ≤ G a c := fun a c => by
    refine min_principle Q hQ0 _ hv hMv (fun b => G b c) (fun b => Or.inr ?_) a
    rw [hcol]
    split_ifs <;> norm_num
  have hdiag : G i j ≤ G j j := by
    have h := min_principle Q hQ0 _ hv hMv (fun b => G j j - G b j) (fun a => ?_) i
    · linarith
    by_cases e : a = j
    · exact Or.inl (by rw [e, sub_self])
    refine Or.inr ?_
    have h1 := hcol j a
    rw [ite_eq_right e, one_sub_mulVec] at h1
    rw [one_sub_mulVec]
    have h2 : ∑ b, Q a b * (G j j - G b j) = (∑ b, Q a b) * G j j - ∑ b, Q a b * G b j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h3 := mul_le_mul_of_nonneg_right (hQrow a) (hG0 j j)
    linarith
  have hfull : (1 - (lineZ n).P) * (lineZ n).green = 1 := by
    have h : IsUnit (1 - (lineZ n).P) :=
      isUnit_of_super _ (lineZ_P_nonneg n) (fun k => total n k.1) (total_pos n)
        fun k => by rw [one_sub_P_total]; exact zero_lt_one
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have hle : ∀ a c : S, G a c ≤ (lineZ n).green a.1 c.1 := fun a c => by
    have h := min_principle Q hQ0 _ hv hMv (fun b => (lineZ n).green b.1 c.1 - G b c)
      (fun b => Or.inr ?_) a
    · linarith
    have h1 := hcol c b
    rw [one_sub_mulVec] at h1
    have h2 : ((1 - (lineZ n).P) *ᵥ fun k => (lineZ n).green k c.1) b.1
        = if b.1 = c.1 then 1 else 0 := by
      change ((1 - (lineZ n).P) * (lineZ n).green) b.1 c.1 = _
      rw [hfull, Matrix.one_apply]
    rw [one_sub_mulVec] at h2
    have h3 : ∑ d : S, Q b d * (lineZ n).green d.1 c.1
        ≤ ∑ k, (lineZ n).P b.1 k * (lineZ n).green k c.1 := by
      simp only [hQ, restrict_P]
      exact sum_sub_le S (fun k => (lineZ n).P b.1 k * (lineZ n).green k c.1)
        fun k => mul_nonneg (lineZ_P_nonneg n _ _) (hb k c.1).1
    have h4 : ∑ d, Q b d * ((lineZ n).green d.1 c.1 - G d c)
        = ∑ d, Q b d * (lineZ n).green d.1 c.1 - ∑ d, Q b d * G d c := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    have h5 : (if b = c then (1 : ℝ) else 0) = if b.1 = c.1 then 1 else 0 :=
      if_congr Subtype.ext_iff rfl rfl
    rw [one_sub_mulVec]
    linarith
  refine ⟨hG0 i j, hdiag, (hle j j).trans ((hb j.1 j.1).2.2), ?_⟩
  calc ∑ k, G i k ≤ ∑ k : S, (lineZ n).green i.1 k.1 := Finset.sum_le_sum fun k _ => hle i k
    _ ≤ ∑ k, (lineZ n).green i.1 k :=
        sum_sub_le S (fun k => (lineZ n).green i.1 k) fun k => (hb i.1 k).1
    _ = ((i.1.1 : ℝ) + 1) * ((n : ℝ) - (i.1.1 : ℝ)) := hrow i.1
    _ ≤ (n : ℝ) * n := by
        have h : (i.1.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.1.2
        have h0 : (0 : ℝ) ≤ i.1.1 := Nat.cast_nonneg _
        exact mul_le_mul h (by linarith) (by linarith) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := (sq _).symm

end ArwPaired

#print axioms ArwPaired.LineGreenSub_holds
