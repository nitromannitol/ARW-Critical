/-
Symmetry in final rotors, the centre lemma, the two pairings (`cen_pair` of H3.lean). On a
square of side `L` the half-edges of `E ⋄ rf` collect into edges up to a rim of length `O(L)`. Both
pairings are then `∑ E · ∇h` with `|∇h| ≤ 2M`. Replacing `h` by its average costs a sum by parts
against the solenoidal `E`, of size `M² l L`; the average then moves from `h` onto `E`, where it is
at most `N`.
-/
import FinalRotors.H3

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace CenPair

/-- The integer points of a half-open rectangle. -/
noncomputable def rect (lo hi : Z2) : Finset Z2 :=
  Fintype.piFinset fun k => Finset.Ico (lo k) (hi k)

lemma mem_rect {lo hi x : Z2} : x ∈ rect lo hi ↔ ∀ k, lo k ≤ x k ∧ x k < hi k := by
  simp [rect, Fintype.mem_piFinset]

noncomputable def low (c : ℂ) (L : ℝ) : Z2 := ![⌈c.re - L / 2⌉, ⌈c.im - L / 2⌉]

noncomputable def up (c : ℂ) (L : ℝ) : Z2 := ![⌈c.re + L / 2⌉, ⌈c.im + L / 2⌉]

lemma box_rect (c : ℂ) (L : ℝ) : (Cen.box_finite c L).toFinset = rect (low c L) (up c L) := by
  ext x
  rw [Set.Finite.mem_toFinset, mem_rect, Fin.forall_fin_two]
  simp only [low, up, Matrix.cons_val_zero, Matrix.cons_val_one, Int.ceil_le, Int.lt_ceil]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  tauto

lemma side (c : ℂ) (L : ℝ) (k : Fin 2) :
    L - 1 < ((up c L k - low c L k : ℤ) : ℝ) ∧ ((up c L k - low c L k : ℤ) : ℝ) < L + 1 := by
  have h : ∀ a : ℝ, L - 1 < ((⌈a + L / 2⌉ - ⌈a - L / 2⌉ : ℤ) : ℝ) ∧
      ((⌈a + L / 2⌉ - ⌈a - L / 2⌉ : ℤ) : ℝ) < L + 1 := fun a => by
    have h1 := Int.le_ceil (a + L / 2)
    have h2 := Int.ceil_lt_add_one (a + L / 2)
    have h3 := Int.le_ceil (a - L / 2)
    have h4 := Int.ceil_lt_add_one (a - L / 2)
    push_cast
    exact ⟨by linarith, by linarith⟩
  fin_cases k
  · exact h c.re
  · exact h c.im

lemma side_toNat (c : ℂ) {L : ℝ} (hL : 1 ≤ L) (k : Fin 2) :
    (((up c L k - low c L k).toNat : ℕ) : ℝ) = ((up c L k - low c L k : ℤ) : ℝ) := by
  have h := (side c L k).1
  have : (0 : ℝ) ≤ ((up c L k - low c L k : ℤ) : ℝ) := by linarith
  have h0 : (0 : ℤ) ≤ up c L k - low c L k := by exact_mod_cast this
  exact_mod_cast Int.toNat_of_nonneg h0

lemma card_low (c : ℂ) {L : ℝ} (hL : 2 ≤ L) : L ^ 2 / 4 ≤ ((boxAt c L).ncard : ℝ) := by
  have e : (boxAt c L).ncard = (up c L 0 - low c L 0).toNat * (up c L 1 - low c L 1).toNat := by
    rw [Set.ncard_eq_toFinset_card _ (Cen.box_finite c L), box_rect, rect, Fintype.card_piFinset,
      Fin.prod_univ_two, Int.card_Ico, Int.card_Ico]
  have h : ∀ k, L / 2 ≤ (((up c L k - low c L k).toNat : ℕ) : ℝ) := fun k => by
    rw [side_toNat c (by linarith)]
    linarith [(side c L k).1]
  rw [e, Nat.cast_mul]
  have := mul_le_mul (h 0) (h 1) (by linarith) (Nat.cast_nonneg _)
  nlinarith

lemma near {c : ℂ} {L L' r : ℝ} {z : Z2} (hz : z ∈ boxAt c L) (t : Z2)
    (ht : |(t 0 : ℝ)| + |(t 1 : ℝ)| ≤ r) (h : L + 2 * r ≤ L') : z + t ∈ boxAt c L' := by
  obtain ⟨a, b, d, e⟩ := hz
  have h0 := abs_le.1 (show |(t 0 : ℝ)| ≤ r by linarith [abs_nonneg (t 1 : ℝ)])
  have h1 := abs_le.1 (show |(t 1 : ℝ)| ≤ r by linarith [abs_nonneg (t 0 : ℝ)])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Pi.add_apply, Int.cast_add] <;>
    linarith [h0.1, h0.2, h1.1, h1.2]

lemma unit_norm (i : Fin 2) : |(unitStep i 0 : ℝ)| + |(unitStep i 1 : ℝ)| ≤ 1 := by
  fin_cases i <;> simp [unitStep]

lemma neg_norm {t : Z2} {r : ℝ} (h : |(t 0 : ℝ)| + |(t 1 : ℝ)| ≤ r) :
    |((-t) 0 : ℝ)| + |((-t) 1 : ℝ)| ≤ r := by
  simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using h

/-! ### Shifting a sum over a square -/

lemma card_one (a b t : ℤ) : (Finset.Ico (a + t) (b + t) \ Finset.Ico a b).card ≤ t.natAbs := by
  rcases le_total 0 t with h | h
  · have s : Finset.Ico (a + t) (b + t) \ Finset.Ico a b ⊆ Finset.Ico b (b + t) := fun x hx => by
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
      omega
    refine (Finset.card_le_card s).trans ?_
    rw [Int.card_Ico]
    omega
  · have s : Finset.Ico (a + t) (b + t) \ Finset.Ico a b ⊆ Finset.Ico (a + t) a := fun x hx => by
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
      omega
    refine (Finset.card_le_card s).trans ?_
    rw [Int.card_Ico]
    omega

lemma card_shift (lo hi t : Z2) : (rect (lo + t) (hi + t) \ rect lo hi).card
    ≤ (t 0).natAbs * (hi 1 - lo 1).toNat + (t 1).natAbs * (hi 0 - lo 0).toNat := by
  set I : Fin 2 → Finset ℤ := fun k => Finset.Ico (lo k) (hi k) with hI
  set J : Fin 2 → Finset ℤ := fun k => Finset.Ico (lo k + t k) (hi k + t k) with hJ
  have s : rect (lo + t) (hi + t) \ rect lo hi
      ⊆ Fintype.piFinset (![J 0 \ I 0, J 1]) ∪ Fintype.piFinset (![J 0, J 1 \ I 1]) :=
    fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    have a : ∀ k, x k ∈ J k := fun k => by
      have := mem_rect.1 h1 k
      simpa [hJ] using this
    rw [Finset.mem_union, Fintype.mem_piFinset, Fintype.mem_piFinset, Fin.forall_fin_two,
      Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_sdiff]
    by_cases b : x 0 ∈ I 0
    · refine Or.inr ⟨a 0, a 1, fun b1 => h2 (mem_rect.2 fun k => ?_)⟩
      fin_cases k
      · simpa [hI] using b
      · simpa [hI] using b1
    · exact Or.inl ⟨⟨a 0, b⟩, a 1⟩
  have len : ∀ k, (J k).card = (hi k - lo k).toNat := fun k => by
    rw [hJ]
    simp only [Int.card_Ico]
    congr 1
    ring
  refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [len 0, len 1, mul_comm (t 1).natAbs]
  exact add_le_add (Nat.mul_le_mul_right _ (card_one _ _ _))
    (Nat.mul_le_mul_left _ (card_one _ _ _))

lemma shift (c : ℂ) {L s B : ℝ} (hL : 1 ≤ L) (t : Z2) (f : Z2 → ℝ)
    (ht : |(t 0 : ℝ)| + |(t 1 : ℝ)| ≤ s) (hf : ∀ x ∈ boxAt c (L + 2 * s), |f x| ≤ B) :
    |(∑ x ∈ (Cen.box_finite c L).toFinset, f (x + t)) - ∑ x ∈ (Cen.box_finite c L).toFinset, f x|
      ≤ 4 * B * L * s := by
  have s0 : 0 ≤ s := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) ht
  set lo := low c L with hlo
  set hi := up c L with hhi
  set Ω := rect lo hi with hΩ
  set Ω' := rect (lo + t) (hi + t) with hΩ'
  have inΩ : ∀ x ∈ Ω, x ∈ boxAt c L := fun x hx => by
    rwa [hΩ, hlo, hhi, ← box_rect, Set.Finite.mem_toFinset] at hx
  have moved : ∑ x ∈ Ω, f (x + t) = ∑ x ∈ Ω', f x := by
    refine Finset.sum_nbij' (· + t) (· - t) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => add_sub_cancel_right x t) (fun x _ => sub_add_cancel x t) (fun _ _ => rfl)
    · refine mem_rect.2 fun k => ?_
      have := mem_rect.1 hx k
      simp only [Pi.add_apply]
      omega
    · refine mem_rect.2 fun k => ?_
      have := mem_rect.1 hx k
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
  have bΩ : ∀ x ∈ Ω, |f x| ≤ B := fun x hx =>
    hf x (Cen.box_mono (by linarith) (inΩ x hx))
  have bΩ' : ∀ x ∈ Ω', |f x| ≤ B := fun x hx => by
    have m : x - t ∈ Ω := by
      refine mem_rect.2 fun k => ?_
      have := mem_rect.1 hx k
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
    have := near (inΩ _ m) t ht le_rfl
    rw [sub_add_cancel] at this
    exact hf x this
  have B0 : 0 ≤ B := by
    have ne := Cen.box_nonempty c hL
    obtain ⟨x, hx⟩ := ne
    exact (abs_nonneg _).trans (hf x (Cen.box_mono (by linarith) hx))
  have part : ∀ (U : Finset Z2), (∀ x ∈ U, |f x| ≤ B) → |∑ x ∈ U, f x| ≤ (U.card : ℝ) * B :=
    fun U h => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B h).trans_eq (nsmul_eq_mul _ _))
  have one : ∀ (a b u : Z2), (∀ k, b k - a k = hi k - lo k) →
      |(u 0 : ℝ)| + |(u 1 : ℝ)| ≤ s →
      ((rect (a + u) (b + u) \ rect a b).card : ℝ) ≤ s * (L + 1) := by
    intro a b u hab hu
    have h := card_shift a b u
    rw [hab 0, hab 1] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_natAbs] at h'
    rw [hlo, hhi, side_toNat c hL 0, side_toNat c hL 1] at h'
    refine h'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (by linarith)))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (side c L 1).2.le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (side c L 0).2.le (abs_nonneg _))
  have c1 : ((Ω' \ Ω).card : ℝ) ≤ s * (L + 1) := one lo hi t (fun _ => rfl) ht
  have c2 : ((Ω \ Ω').card : ℝ) ≤ s * (L + 1) := by
    have h := one (lo + t) (hi + t) (-t) (fun k => by simp only [Pi.add_apply]; ring) (neg_norm ht)
    rwa [add_neg_cancel_right, add_neg_cancel_right] at h
  rw [box_rect, ← hlo, ← hhi, ← hΩ, moved, ← Finset.sum_sdiff_sub_sum_sdiff]
  refine (abs_sub _ _).trans ?_
  have p1 := part (Ω' \ Ω) fun x hx => bΩ' x (Finset.mem_sdiff.1 hx).1
  have p2 := part (Ω \ Ω') fun x hx => bΩ x (Finset.mem_sdiff.1 hx).1
  refine (add_le_add (p1.trans (mul_le_mul_of_nonneg_right c1 B0))
    (p2.trans (mul_le_mul_of_nonneg_right c2 B0))).trans ?_
  nlinarith [mul_nonneg (mul_nonneg B0 s0) (sub_nonneg.2 hL)]

/-! ### A potential on a square -/

lemma line (f : ℤ → ℝ) (K : ℝ) (a b : ℤ)
    (h : ∀ n, min a b ≤ n → n < max a b → |f (n + 1) - f n| ≤ K) :
    |f b - f a| ≤ K * |(b : ℝ) - a| := by
  have mono : ∀ (a : ℤ) (m : ℕ), (∀ n, a ≤ n → n < a + m → |f (n + 1) - f n| ≤ K) →
      |f (a + m) - f a| ≤ K * m := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      have h1 := h (a + m) (by omega) (by push_cast; omega)
      have h2 := ih fun n hn hn' => h n hn (by push_cast; omega)
      have e : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
      rw [e, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have := abs_sub_le (f (a + m + 1)) (f (a + m)) (f a)
      linarith
  rcases le_total a b with hab | hab
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
    have := mono a m fun n hn hn' => h n (by omega) (by omega)
    push_cast
    rwa [add_sub_cancel_left, Nat.abs_cast]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = b + m := ⟨(a - b).toNat, by omega⟩
    have := mono b m fun n hn hn' => h n (by omega) (by omega)
    push_cast
    rwa [sub_add_cancel_left, abs_neg, Nat.abs_cast, abs_sub_comm]

lemma walk {c : ℂ} {L K : ℝ} (h : Z2 → ℝ)
    (hK : ∀ z i, z ∈ boxAt c L → z + unitStep i ∈ boxAt c L → |h (z + unitStep i) - h z| ≤ K)
    {a b : Z2} (ha : a ∈ boxAt c L) (hb : b ∈ boxAt c L) :
    |h b - h a| ≤ K * (|(b 0 : ℝ) - a 0| + |(b 1 : ℝ) - a 1|) := by
  have mem : ∀ u v : ℤ, min (a 0) (b 0) ≤ u → u ≤ max (a 0) (b 0) → min (a 1) (b 1) ≤ v →
      v ≤ max (a 1) (b 1) → (![u, v] : Z2) ∈ boxAt c L := by
    intro u v u1 u2 v1 v2
    obtain ⟨a1, a2, a3, a4⟩ := ha
    obtain ⟨b1, b2, b3, b4⟩ := hb
    have x1 : min (a 0 : ℝ) (b 0) ≤ u := by exact_mod_cast u1
    have x2 : (u : ℝ) ≤ max (a 0 : ℝ) (b 0) := by exact_mod_cast u2
    have y1 : min (a 1 : ℝ) (b 1) ≤ v := by exact_mod_cast v1
    have y2 : (v : ℝ) ≤ max (a 1 : ℝ) (b 1) := by exact_mod_cast v2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact (le_min a1 b1).trans x1
    · exact x2.trans_lt (max_lt a2 b2)
    · exact (le_min a3 b3).trans y1
    · exact y2.trans_lt (max_lt a4 b4)
  have s0 : ∀ n v : ℤ, (![n, v] : Z2) + unitStep 0 = ![n + 1, v] := fun n v => by
    ext k
    fin_cases k <;> simp [unitStep]
  have s1 : ∀ u n : ℤ, (![u, n] : Z2) + unitStep 1 = ![u, n + 1] := fun u n => by
    ext k
    fin_cases k <;> simp [unitStep]
  have h0 := line (fun n => h ![n, a 1]) K (a 0) (b 0) fun n n1 n2 => by
    have := hK ![n, a 1] 0 (mem n (a 1) n1 n2.le (min_le_left _ _) (le_max_left _ _))
      (by rw [s0]; exact mem _ _ (by omega) (by omega) (min_le_left _ _) (le_max_left _ _))
    rwa [s0] at this
  have h1 := line (fun n => h ![b 0, n]) K (a 1) (b 1) fun n n1 n2 => by
    have := hK ![b 0, n] 1 (mem (b 0) n (min_le_right _ _) (le_max_right _ _) n1 n2.le)
      (by rw [s1]; exact mem _ _ (min_le_right _ _) (le_max_right _ _) (by omega) (by omega))
    rwa [s1] at this
  have ea : (![a 0, a 1] : Z2) = a := by
    ext k
    fin_cases k <;> rfl
  have eb : (![b 0, b 1] : Z2) = b := by
    ext k
    fin_cases k <;> rfl
  simp only [ea] at h0
  simp only [eb] at h1
  have := abs_sub_le (h b) (h ![b 0, a 1]) (h a)
  rw [mul_add]
  linarith

/-! ### The average over the small square -/

lemma av_eq (l : ℕ) (f : Z2 → ℝ) (x : Z2) :
    boxAv l f x = (∑ y ∈ (Cen.box_finite 0 l).toFinset, f (x + y))
      / ((Cen.box_finite 0 l).toFinset.card : ℝ) := by
  have mem : ∀ y : Z2, x + y ∈ boxAt (toC x) l ↔ y ∈ boxAt 0 (l : ℝ) := fun y => by
    have r0 : (toC x).re = (x 0 : ℝ) := rfl
    have r1 : (toC x).im = (x 1 : ℝ) := rfl
    simp only [boxAt, Set.mem_setOf_eq, Pi.add_apply, Int.cast_add, r0, r1, Complex.zero_re,
      Complex.zero_im]
    constructor <;> rintro ⟨a, b, d, e⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have s : ∀ g : Z2 → ℝ, ∑ z ∈ (Cen.box_finite (toC x) l).toFinset, g z
      = ∑ y ∈ (Cen.box_finite 0 l).toFinset, g (x + y) := by
    intro g
    refine (Finset.sum_nbij' (x + ·) (· - x) (fun y hy => ?_) (fun z hz => ?_)
      (fun y _ => add_sub_cancel_left x y) (fun z _ => add_sub_cancel x z) (fun _ _ => rfl)).symm
    · rw [Set.Finite.mem_toFinset] at hy ⊢
      exact (mem y).2 hy
    · rw [Set.Finite.mem_toFinset] at hz ⊢
      exact (mem _).1 (by rwa [add_sub_cancel])
  have n : ((boxAt (toC x) l).ncard : ℝ) = ((Cen.box_finite 0 l).toFinset.card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (Cen.box_finite (toC x) l)]
    have := s fun _ => 1
    simpa using this
  unfold boxAv
  rw [Cen.avg_sum, s f, n]

lemma mean_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (B : ℝ)
    (h : ∀ y ∈ s, |f y| ≤ B) : |(∑ y ∈ s, f y) / (s.card : ℝ)| ≤ B := by
  have n : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [abs_div, abs_of_pos n, div_le_iff₀ n, mul_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ B h).trans_eq (nsmul_eq_mul _ _))

/-! ### The pairing of the current with a gradient -/

lemma core {c : ℂ} {S L M N : ℝ} {l : ℕ} (hS : 10 ≤ S) (hl : 1 ≤ l) (hlS : (l : ℝ) ≤ S)
    (hLS : S ≤ L) (hL8 : L ≤ 8 * S) (hM : 1 ≤ M) (E : Fin 2 → Z2 → ℝ) (h : Z2 → ℝ)
    (hE : ∀ i, ∀ x ∈ boxAt c (16 * S), |E i x| ≤ M)
    (hh : ∀ z i, z ∈ boxAt c (16 * S) → z + unitStep i ∈ boxAt c (16 * S) →
      |h (z + unitStep i) - h z| ≤ 2 * M)
    (hdiv : ∀ x ∈ boxAt c L, divg E x = 0)
    (hN : ∀ i, ∀ x ∈ boxAt c (10 * S), |boxAv l (E i) x| ≤ N) :
    |∑ x ∈ (Cen.box_finite c L).toFinset, ∑ i, E i x * (h (x + unitStep i) - h x)|
      ≤ 32 * M ^ 2 * L * l + 4 * M * N * (boxAt c L).ncard := by
  set Ω := (Cen.box_finite c L).toFinset with hΩ
  set Q := (Cen.box_finite 0 l).toFinset with hQ
  have lR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have L1 : 1 ≤ L := by linarith
  have M0 : 0 ≤ M := by linarith
  have inΩ : ∀ x ∈ Ω, x ∈ boxAt c L := fun x hx => (Cen.box_finite c L).mem_toFinset.1 hx
  have Qne : Q.Nonempty := by
    refine ⟨0, (Cen.box_finite 0 l).mem_toFinset.2 ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [Complex.zero_re, Complex.zero_im, Pi.zero_apply, Int.cast_zero] <;> linarith
  have n0 : (0 : ℝ) < Q.card := by exact_mod_cast Qne.card_pos
  have small : ∀ y ∈ Q, |(y 0 : ℝ)| + |(y 1 : ℝ)| ≤ l := fun y hy => by
    obtain ⟨a, b, d, e⟩ := (Cen.box_finite 0 l).mem_toFinset.1 hy
    simp only [Complex.zero_re, Complex.zero_im, zero_sub, zero_add] at a b d e
    have h0 : |(y 0 : ℝ)| ≤ l / 2 := abs_le.2 ⟨by linarith, b.le⟩
    have h1 : |(y 1 : ℝ)| ≤ l / 2 := abs_le.2 ⟨by linarith, e.le⟩
    linarith
  set hb : Z2 → ℝ := fun x => (∑ y ∈ Q, h (x - y)) / Q.card with hhb
  set φ : Z2 → ℝ := fun x => h x - hb x with hφ
  set D : Fin 2 → Z2 → ℝ := fun i z => h (z + unitStep i) - h z with hD
  -- the difference from the average is small
  have phi : ∀ z ∈ boxAt c (L + 2 * 1), |φ z| ≤ 2 * M * l := by
    intro z hz
    have e : φ z = (∑ y ∈ Q, (h z - h (z - y))) / Q.card := by
      rw [hφ, hhb, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [e]
    refine mean_le Q Qne _ _ fun y hy => ?_
    have z16 : z ∈ boxAt c (16 * S) := Cen.box_mono (by linarith) hz
    have w16 : z - y ∈ boxAt c (16 * S) := by
      rw [sub_eq_add_neg]
      exact near hz (-y) (neg_norm (small y hy)) (by linarith)
    refine (walk h hh w16 z16).trans ?_
    have d : ∀ k, |(z k : ℝ) - ((z - y) k : ℤ)| = |(y k : ℝ)| := fun k => by
      rw [Pi.sub_apply, Int.cast_sub, sub_sub_cancel]
    rw [d 0, d 1]
    exact mul_le_mul_of_nonneg_left (small y hy) (by linarith)
  -- summing by parts against the current
  have A : |∑ i, ∑ x ∈ Ω, E i x * (φ (x + unitStep i) - φ x)| ≤ 16 * M ^ 2 * L * l := by
    set H : Fin 2 → Z2 → ℝ := fun i z => E i (z - unitStep i) * φ z with hH
    have e : ∑ i, ∑ x ∈ Ω, E i x * (φ (x + unitStep i) - φ x)
        = ∑ i, ((∑ x ∈ Ω, H i (x + unitStep i)) - ∑ x ∈ Ω, H i x) := by
      have z : ∑ i, ∑ x ∈ Ω, (E i x - E i (x - unitStep i)) * φ x = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [← Finset.sum_mul]
        have := hdiv x (inΩ x hx)
        unfold divg at this
        rw [this, zero_mul]
      rw [← add_zero (∑ i, ∑ x ∈ Ω, E i x * (φ (x + unitStep i) - φ x)), ← z,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hH, add_sub_cancel_right]
      ring
    have each : ∀ i, |(∑ x ∈ Ω, H i (x + unitStep i)) - ∑ x ∈ Ω, H i x| ≤ 8 * M ^ 2 * L * l := by
      intro i
      have := shift c (B := M * (2 * M * l)) L1 (unitStep i) (H i) (unit_norm i) fun z hz => by
        rw [hH, abs_mul]
        have w : z - unitStep i ∈ boxAt c (16 * S) := by
          rw [sub_eq_add_neg]
          exact near hz _ (neg_norm (unit_norm i)) (by linarith)
        exact mul_le_mul (hE i _ w) (phi z hz) (abs_nonneg _) M0
      exact this.trans_eq (by ring)
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => each i).trans_eq ?_
    rw [Fin.sum_univ_two]
    ring
  -- the average moves from the potential to the current
  have B : ∀ i, |∑ x ∈ Ω, E i x * (hb (x + unitStep i) - hb x)|
      ≤ 8 * M ^ 2 * L * l + 2 * M * N * (boxAt c L).ncard := by
    intro i
    have Db : ∀ z ∈ boxAt c (L + 2 * l), |D i z| ≤ 2 * M := fun z hz =>
      hh z i (Cen.box_mono (by linarith) hz) (near hz _ (unit_norm i) (by linarith))
    have e1 : ∑ x ∈ Ω, E i x * (hb (x + unitStep i) - hb x)
        = (∑ y ∈ Q, ∑ x ∈ Ω, E i x * D i (x - y)) / Q.card := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hhb, ← Finset.mul_sum]
      simp only [hD]
      rw [Finset.sum_sub_distrib, mul_div_assoc, sub_div]
      congr 3
      exact Finset.sum_congr rfl fun y _ => by rw [sub_add_eq_add_sub]
    have e2 : ∑ x ∈ Ω, boxAv l (E i) x * D i x
        = (∑ y ∈ Q, ∑ x ∈ Ω, E i (x + y) * D i x) / Q.card := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [av_eq, ← hQ, ← Finset.sum_mul, div_mul_eq_mul_div]
    have moved : |(∑ x ∈ Ω, E i x * (hb (x + unitStep i) - hb x))
        - ∑ x ∈ Ω, boxAv l (E i) x * D i x| ≤ 8 * M ^ 2 * L * l := by
      rw [e1, e2, ← sub_div, ← Finset.sum_sub_distrib]
      refine mean_le Q Qne _ _ fun y hy => ?_
      have := shift c (B := M * (2 * M)) L1 (-y) (fun z => E i (z + y) * D i z)
        (neg_norm (small y hy)) fun z hz => by
          rw [abs_mul]
          have w : z + y ∈ boxAt c (16 * S) := near hz y (small y hy) (by linarith)
          exact mul_le_mul (hE i _ w) (Db z hz) (abs_nonneg _) M0
      simp only [← sub_eq_add_neg, sub_add_cancel] at this
      exact this.trans_eq (by ring)
    have last : |∑ x ∈ Ω, boxAv l (E i) x * D i x| ≤ 2 * M * N * (boxAt c L).ncard := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (N * (2 * M)) fun x hx => ?_).trans_eq ?_
      · have x10 : x ∈ boxAt c (10 * S) := Cen.box_mono (by linarith) (inΩ x hx)
        have d := Db x (Cen.box_mono (by linarith) (inΩ x hx))
        rw [abs_mul]
        exact mul_le_mul (hN i x x10) d (abs_nonneg _) ((abs_nonneg _).trans (hN i x x10))
      · rw [nsmul_eq_mul, hΩ, ← Set.ncard_eq_toFinset_card _ (Cen.box_finite c L)]
        ring
    have := abs_sub_abs_le_abs_sub (∑ x ∈ Ω, E i x * (hb (x + unitStep i) - hb x))
      (∑ x ∈ Ω, boxAv l (E i) x * D i x)
    linarith
  have split : ∑ x ∈ Ω, ∑ i, E i x * (h (x + unitStep i) - h x)
      = (∑ i, ∑ x ∈ Ω, E i x * (φ (x + unitStep i) - φ x))
        + ∑ i, ∑ x ∈ Ω, E i x * (hb (x + unitStep i) - hb x) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hφ]
    ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  have B' := (Finset.abs_sum_le_sum_abs (fun i => ∑ x ∈ Ω, E i x * (hb (x + unitStep i) - hb x))
    Finset.univ).trans (Finset.sum_le_sum fun i _ => B i)
  rw [Fin.sum_univ_two
    (f := fun _ : Fin 2 => 8 * M ^ 2 * L * l + 2 * M * N * (boxAt c L).ncard)] at B'
  linarith

end CenPair

open CenPair in
theorem cen_pair_holds : cen_pair := by
  refine ⟨320, 10, fun S l hS hl hlS c lam θ X M N hX hM hN0 hE hN j hj => ?_⟩
  have j18 : (1 : ℝ) ≤ j ∧ (j : ℝ) ≤ 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> norm_num
  set L : ℝ := j * S with hL
  have S0 : 0 < S := by linarith
  have LS : S ≤ L := le_mul_of_one_le_left S0.le j18.1
  have L8 : L ≤ 8 * S := mul_le_mul_of_nonneg_right j18.2 S0.le
  have L1 : 1 ≤ L := by linarith
  have lR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have M0 : 0 ≤ M := by linarith
  have big : 16 * S ≤ 20 * S ^ 2 := by nlinarith
  have inB : ∀ x ∈ boxAt c (16 * S), x ∈ boxAt c (20 * S ^ 2) := fun x hx => Cen.box_mono big hx
  have hE16 : ∀ i, ∀ x ∈ boxAt c (16 * S), |X.E i x| ≤ M := fun i x hx => hE i x (inB x hx)
  have hdiv : ∀ x ∈ boxAt c L, divg X.E x = 0 := fun x hx => by
    refine hX.solenoidal x (inB x (Cen.box_mono (by linarith) hx)) fun d => ?_
    exact inB _ (Cen.box_mono (by linarith) (Cen.box_dir d hx))
  obtain ⟨g, hg⟩ := hX.al_grad
  obtain ⟨V, hV⟩ := hX.rf_grad
  set ρ : Z2 → Fin 4 → ℝ := fun x d => pdir d (X.arrow x) - stepVal X.E x d / 2 with hρ
  set a : Fin 2 → Fin 4 := ![0, 1] with ha
  set b : Fin 2 → Fin 4 := ![2, 3] with hb
  have sa : ∀ i, step (a i) = unitStep i := by
    intro i
    fin_cases i <;> ext k <;> fin_cases k <;> simp [ha, step, unitStep]
  have ab : ∀ i, a i + 2 = b i := by
    intro i
    fin_cases i <;> rfl
  have pr : ∀ d t : Fin 4, -(3 / 4) ≤ pdir d t ∧ pdir d t ≤ 0 := fun d t => by
    have h3 : (((d - t : Fin 4).val : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast Nat.lt_succ_iff.1 (d - t).isLt
    have h0 : (0 : ℝ) ≤ (((d - t : Fin 4).val : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold pdir
    exact ⟨by linarith, by linarith⟩
  have sva : ∀ i x, stepVal X.E x (a i) = X.E i x := by
    intro i x
    fin_cases i <;> simp [ha, stepVal]
  have svb : ∀ i x, stepVal X.E x (b i) = -X.E i (x - unitStep i) := by
    intro i x
    fin_cases i <;> simp [hb, stepVal]
  have gradV : ∀ z i, z ∈ boxAt c (16 * S) → z + unitStep i ∈ boxAt c (16 * S) →
      V (z + unitStep i) - V z = ρ z (a i) - ρ (z + unitStep i) (b i) := by
    intro z i hz hz'
    have h := hV z (a i) (inB z hz) (by rw [sa]; exact inB _ hz')
    rw [sa, ab] at h
    simp only [hρ]
    linarith
  have dg : ∀ z i, z ∈ boxAt c (16 * S) → z + unitStep i ∈ boxAt c (16 * S) →
      |g (z + unitStep i) - g z| ≤ 2 * M := by
    intro z i hz hz'
    rw [← hg i z (inB z hz) (inB _ hz')]
    have h1 := hX.half i z (inB z hz) (inB _ hz')
    have h2 : |X.η i z| = 1 / 2 := by
      rcases h1 with h | h <;> rw [h] <;> norm_num
    have := abs_sub (X.η i z) (X.E i z)
    linarith [hE16 i z hz]
  have dV : ∀ z i, z ∈ boxAt c (16 * S) → z + unitStep i ∈ boxAt c (16 * S) →
      |V (z + unitStep i) - V z| ≤ 2 * M := by
    intro z i hz hz'
    rw [gradV z i hz hz']
    simp only [hρ, sva, svb, add_sub_cancel_right]
    have p1 := pr (a i) (X.arrow z)
    have p2 := pr (b i) (X.arrow (z + unitStep i))
    have e := abs_le.1 (hE16 i z hz)
    exact abs_le.2 ⟨by linarith [p1.1, p2.2, e.2], by linarith [p1.2, p2.1, e.1]⟩
  set Ω := (Cen.box_finite c L).toFinset with hΩ
  have inΩ : ∀ x ∈ Ω, x ∈ boxAt c L := fun x hx => (Cen.box_finite c L).mem_toFinset.1 hx
  have x16 : ∀ x ∈ Ω, x ∈ boxAt c (16 * S) ∧ ∀ i, x + unitStep i ∈ boxAt c (16 * S) := fun x hx =>
    ⟨Cen.box_mono (by linarith) (inΩ x hx), fun i => near (inΩ x hx) _ (unit_norm i) (by linarith)⟩
  set T : ℝ := 32 * M ^ 2 * L * l + 4 * M * N * (boxAt c L).ncard with hT
  have Cg : |∑ x ∈ Ω, pairingDot X x| ≤ T := by
    have e : ∑ x ∈ Ω, pairingDot X x = ∑ x ∈ Ω, ∑ i, X.E i x * (g (x + unitStep i) - g x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg i x (inB _ (x16 x hx).1) (inB _ ((x16 x hx).2 i))]
    rw [e]
    exact core hS hl hlS LS L8 hM X.E g hE16 dg hdiv hN
  have Cs : |∑ x ∈ Ω, pairingStack X x| ≤ T + 16 * M ^ 2 * L := by
    set G : Fin 2 → Z2 → ℝ := fun i z => X.E i (z - unitStep i) * ρ z (b i) with hG
    have pt : ∀ x ∈ Ω, pairingStack X x = (∑ i, X.E i x * (V (x + unitStep i) - V x))
        + ∑ i, (G i (x + unitStep i) - G i x) := by
      intro x hx
      have e : pairingStack X x = ∑ i, (X.E i x * ρ x (a i) - G i x) := by
        have f : pairingStack X x = ∑ d : Fin 4, stepVal X.E x d * ρ x d := rfl
        rw [f, Fin.sum_univ_four, Fin.sum_univ_two]
        have a0 : a 0 = 0 := rfl
        have a1 : a 1 = 1 := rfl
        have b0 : b 0 = 2 := rfl
        have b1 : b 1 = 3 := rfl
        have s0 := sva 0 x
        have s1 := sva 1 x
        have s2 := svb 0 x
        have s3 := svb 1 x
        rw [a0] at s0
        rw [a1] at s1
        rw [b0] at s2
        rw [b1] at s3
        simp only [hG, a0, a1, b0, b1, s0, s1, s2, s3]
        ring
      rw [e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gradV x i (x16 x hx).1 ((x16 x hx).2 i)]
      simp only [hG, add_sub_cancel_right]
      ring
    have rim : ∀ i, |(∑ x ∈ Ω, G i (x + unitStep i)) - ∑ x ∈ Ω, G i x| ≤ 8 * M ^ 2 * L := by
      intro i
      have := shift c (B := M * (2 * M)) L1 (unitStep i) (G i) (unit_norm i) fun z hz => by
        rw [hG, abs_mul]
        have w : z - unitStep i ∈ boxAt c (16 * S) := by
          rw [sub_eq_add_neg]
          exact near hz _ (neg_norm (unit_norm i)) (by linarith)
        refine mul_le_mul (hE16 i _ w) ?_ (abs_nonneg _) M0
        simp only [hρ, svb]
        have p := pr (b i) (X.arrow z)
        have e := abs_le.1 (hE16 i _ w)
        exact abs_le.2 ⟨by linarith [p.1, e.1], by linarith [p.2, e.2]⟩
      exact this.trans_eq (by ring)
    rw [Finset.sum_congr rfl pt, Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans (add_le_add (core hS hl hlS LS L8 hM X.E V hE16 dV hdiv hN) ?_)
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (show ∑ _i : Fin 2, 8 * M ^ 2 * L = 16 * M ^ 2 * L by rw [Fin.sum_univ_two]; ring)
    rw [Finset.sum_sub_distrib]
    exact rim i
  have card := card_low c (L := L) (by linarith)
  set n : ℝ := ((boxAt c L).ncard : ℝ) with hn
  have n0 : 0 < n := Cen.ncard_pos L1
  have L0 : 0 < L := by linarith
  have P : 0 ≤ M ^ 2 * l / S := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) S0.le
  have MN : 0 ≤ M * N := mul_nonneg M0 hN0
  have key : 2 * T + 16 * M ^ 2 * L ≤ 320 * (M ^ 2 * l / S + M * N) * n := by
    have h1 : M ^ 2 * l * L ≤ 4 * (M ^ 2 * l / S) * n := by
      have e : M ^ 2 * l * L = M ^ 2 * l / S * (S * L) := by field_simp
      have h : S * L ≤ 4 * n := by
        have : S * L ≤ L * L := mul_le_mul_of_nonneg_right LS L0.le
        nlinarith
      rw [e]
      exact (mul_le_mul_of_nonneg_left h P).trans_eq (by ring)
    have h2 : M ^ 2 * L ≤ M ^ 2 * l * L := by
      have := mul_le_mul_of_nonneg_left lR (mul_nonneg (sq_nonneg M) L0.le)
      nlinarith
    have h3 := mul_nonneg MN n0.le
    have h4 := mul_nonneg P n0.le
    rw [hT]
    nlinarith
  rw [Cen.avg_sum, Cen.avg_sum, ← hΩ, ← hn, abs_div, abs_div, abs_of_pos n0, ← add_div,
    div_le_iff₀ n0]
  linarith

end FinalRotors

#print axioms FinalRotors.cen_pair_holds
