/-
The inequality (a) (lines 183-211), by induction on the number of deliveries. The one new term is a
delivery at `j` which turns the bit `0` into `1`: it emits no jump and has weight `P x j s ≤ δ s`; the
bit is then flipped back, and the delivery which was spent is paid for by one more pending jump.
-/
import LongRange.StepOne.ValMore
import LongRange.StepOne.ValZeroEnd
import LongRange.StepOne.ValFlip

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

theorem ValEnds_holds : ValEnds.{u} := by
  have hS : ValStable.{u} := ValStable_holds
  have hM : ValMono.{u} := ValMono_holds
  have hZ : ValZeroEnd.{u} := ValZeroEnd_holds
  have hF : ValFlip.{u} := ValFlip_holds
  intro V _ _ P s p δ D j g h hδ n hn a q hq hq1
  have hμ : 0 < muOf s := lt_min h.s_pos (by linarith [h.s_lt])
  have hc : 0 < p * muOf s := mul_pos h.p_pos hμ
  have hc1 : p * muOf s ≤ 1 :=
    (mul_le_of_le_one_left hμ.le h.p_le).trans ((min_le_left _ _).trans h.s_lt.le)
  have hκ : 1 ≤ kappa s := le_max_left _ _
  have hC : 0 ≤ cOne s p D := by
    unfold cOne
    exact mul_nonneg (mul_nonneg h.s_pos.le (pow_nonneg (zero_le_one.trans hκ) _))
      (pow_nonneg (inv_nonneg.2 hc.le) _)
  have hδ0 : 0 ≤ δ := (h.nonneg j j).trans (hδ j j)
  have hval : ∀ (w : V → Bool → ℝ) (g' : (V → Bool) → List (V × ℕ) → ℝ), (∀ y b, 0 ≤ w y b) →
      (∀ a q, 0 ≤ g' a q) → ∀ n a q, 0 ≤ val P s p D w g' n a q := by
    intro w g' hw hg n a q
    exact (hM V P s p D h.nonneg h.s_pos.le h.s_lt.le h.p_pos.le h.p_le w w g' g'
      (fun y b => ⟨hw y b, le_rfl⟩) (fun a q => ⟨hg a q, le_rfl⟩) n a q).1
  have hAll : ∀ (y : V) (b : Bool), (0 : ℝ) ≤ wAll y b := fun _ _ => zero_le_one
  have hOne : ∀ (y : V) (b : Bool), 0 ≤ wOne j y b := by
    intro y b
    unfold wOne
    split_ifs <;> norm_num
  have hZero : ∀ (y : V) (b : Bool), 0 ≤ wZero j y b ∧ wZero j y b ≤ wAll y b := by
    intro y b
    unfold wZero wAll
    split_ifs <;> norm_num
  have hg0 : ∀ a q, 0 ≤ end0 j g a q := by
    intro a q
    unfold end0
    split
    · exact le_rfl
    · exact h.g_nonneg a q
  induction n generalizing a q with
  | zero =>
    constructor <;> intro ha <;> simp [val, end1, ha]
  | succ n ih =>
    have hV0 := hval wAll (end0 j g) hAll hg0 (n + 1) a q
    have hE : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * cOne s p D * δ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hδ0
    rcases hf : q.find? (fun e => decide (e.2 ≤ D)) with _ | ⟨x, m⟩
    · constructor <;> intro ha
      · have h0 : val P s p D wAll (end1 j g) (n + 1) a q = 0 := by simp [val, hf, end1, ha]
        rw [h0]
        exact mul_nonneg hE hV0
      · have h1 : val P s p D wAll (end1 j g) (n + 1) a q = g a q := by
          simp [val, hf, end1, ha]
        have h2 : val P s p D (wOne j) g (n + 1) a q = g a q := by simp [val, hf]
        rw [h1, h2]
        exact le_add_of_nonneg_right (mul_nonneg hE hV0)
    obtain ⟨hmD, q₁, q₂, hq12, h1⟩ := List.find?_eq_some_iff_append.1 hf
    have hmD : m ≤ D := by simpa using hmD
    have herase : q.eraseP (fun e => decide (e.2 ≤ D)) = q₁ ++ q₂ := by
      rw [hq12, List.eraseP_append_right _ (fun b hb => by simpa using h1 b hb),
        List.eraseP_cons_of_pos (by simpa using hmD)]
    have hfe := fuel_erase D q _ hf
    rw [herase] at hfe
    change fuel D q = fuel D (q₁ ++ q₂) + (2 ^ (D + 1 - m) - 1) at hfe
    have h2 : 2 ^ (D + 1 - m) = 2 * 2 ^ (D - m) := by
      rw [show D + 1 - m = (D - m) + 1 by omega, pow_succ, mul_comm]
    have h1le := Nat.one_le_two_pow (n := D - m)
    have hm1 : 1 ≤ m := hq1 (x, m) (by rw [hq12]; simp)
    have hchild : ∀ (y : V), ∀ i ∈ Finset.range 3,
        fuel D (q₁ ++ q₂ ++ List.replicate i (y, m + 1)) ≤ n ∧
        ∀ e ∈ q₁ ++ q₂ ++ List.replicate i (y, m + 1), 1 ≤ e.2 := by
      intro y i hi
      constructor
      · have hrep : fuel D (List.replicate i (y, m + 1)) = i * (2 ^ (D - m) - 1) := by
          simp [fuel, Nat.add_sub_add_right]
        have hi2 : i * (2 ^ (D - m) - 1) ≤ 2 * (2 ^ (D - m) - 1) :=
          Nat.mul_le_mul_right _ (by have := Finset.mem_range.1 hi; omega)
        rw [fuel_append, hrep]
        omega
      · intro e he
        rcases List.mem_append.1 he with he | he
        · refine hq1 e ?_
          rw [hq12]
          rcases List.mem_append.1 he with he | he
          · exact List.mem_append_left _ he
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
        · rw [List.eq_of_mem_replicate he]
          exact Nat.le_add_left 1 m
    -- one delivery
    let K : V → Bool → ℕ → ℝ := fun y b i => P x y * (if b then s else 1 - s) *
      (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
      (1 - p) ^ (1 + (a y).toNat - b.toNat - i)
    have hK : ∀ y b i, 0 ≤ K y b i := by
      intro y b i
      have h3 : 0 ≤ (if b then s else 1 - s) := by
        split <;> linarith [h.s_pos, h.s_lt]
      have h4 : 0 ≤ 1 - p := by linarith [h.p_le]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.nonneg x y) h3) (Nat.cast_nonneg _))
        (pow_nonneg h.p_pos.le _)) (pow_nonneg h4 _)
    have hexp : ∀ (w : V → Bool → ℝ) (g' : (V → Bool) → List (V × ℕ) → ℝ),
        val P s p D w g' (n + 1) a q = ∑ y, ∑ b : Bool, ∑ i ∈ Finset.range 3,
          K y b i * (w y b * val P s p D w g' n (Function.update a y b)
            (q₁ ++ q₂ ++ List.replicate i (y, m + 1))) := by
      intro w g'
      simp only [val, hf, herase]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => ?_
      simp only [K]
      ring
    set B : ℝ := (n : ℝ) * cOne s p D * δ with hB
    have hsucc : ((n + 1 : ℕ) : ℝ) * cOne s p D * δ = B + cOne s p D * δ := by
      rw [hB]
      push_cast
      ring
    have hIH : ∀ y b, ∀ i ∈ Finset.range 3, _ := fun y (b : Bool) i hi =>
      ih (by omega) (Function.update a y b) _ (hchild y i hi).1 (hchild y i hi).2
    constructor
    · intro ha
      -- the new term: the delivery at `j` which stores one
      have hnew : s * val P s p D (wOne j) g n (Function.update a j true) (q₁ ++ q₂)
          ≤ cOne s p D * val P s p D wAll (end0 j g) (n + 1) a q := by
        have haf : Function.update a j false = a := by rw [← ha, Function.update_eq_self]
        have hflip := hF V P s p D j g h n a (q₁ ++ q₂)
        rw [haf] at hflip
        set Z := val P s p D (wZero j) g n a (q₁ ++ q₂) with hZdef
        have hZ0 : 0 ≤ Z := hval _ _ (fun y b => (hZero y b).1) h.g_nonneg _ _ _
        have hst : val P s p D (wZero j) g (n + 1) a (q₁ ++ q₂) = Z := by
          rw [hZdef, hS V P s p D (wZero j) g (n + 1) a (q₁ ++ q₂) (by omega),
            hS V P s p D (wZero j) g n a (q₁ ++ q₂) (by omega)]
        have hmore := ValMore_holds V P s p D j g h a ha q₁ q₂ x m (by omega) (n + 1)
          (by rw [← hq12]; omega)
        rw [← hq12, hst, hZ V P s p D j g (n + 1) a q ha] at hmore
        have hmono := (hM V P s p D h.nonneg h.s_pos.le h.s_lt.le h.p_pos.le h.p_le (wZero j) wAll
          (end0 j g) (end0 j g) hZero (fun a q => ⟨hg0 a q, le_rfl⟩) (n + 1) a q).2
        have hD : (p * muOf s) ^ D * Z ≤ val P s p D wAll (end0 j g) (n + 1) a q :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hc1 (by omega)) hZ0).trans
            (hmore.trans hmono)
        have hZle : Z ≤ (p * muOf s)⁻¹ ^ D * val P s p D wAll (end0 j g) (n + 1) a q := by
          rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hc _), mul_comm]
          exact hD
        have hpow : kappa s ^ n ≤ kappa s ^ (2 ^ D - 1) := pow_le_pow_right₀ hκ (by omega)
        calc s * val P s p D (wOne j) g n (Function.update a j true) (q₁ ++ q₂)
            ≤ s * (kappa s ^ (2 ^ D - 1) *
                ((p * muOf s)⁻¹ ^ D * val P s p D wAll (end0 j g) (n + 1) a q)) := by
              refine mul_le_mul_of_nonneg_left (hflip.trans ?_) h.s_pos.le
              exact mul_le_mul hpow hZle hZ0 (pow_nonneg (zero_le_one.trans hκ) _)
          _ = _ := by
              unfold cOne
              ring
      set c : ℝ := P x j * (s * val P s p D (wOne j) g n (Function.update a j true) (q₁ ++ q₂))
        with hcdef
      have hsum : ∑ y, ∑ b : Bool, ∑ i ∈ Finset.range 3,
          (if y = j ∧ b = true ∧ i = 0 then c else 0) = c := by
        have : ∀ y : V, (∑ b : Bool, ∑ i ∈ Finset.range 3,
            (if y = j ∧ b = true ∧ i = 0 then c else 0)) = if y = j then c else 0 := by
          intro y
          by_cases hy : y = j <;> simp [hy, Finset.sum_range_succ]
        rw [Finset.sum_congr rfl fun y _ => this y]
        simp
      have hterm : val P s p D wAll (end1 j g) (n + 1) a q
          ≤ B * val P s p D wAll (end0 j g) (n + 1) a q + c := by
        rw [← hsum, hexp, hexp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [wAll, one_mul]
        have hc0 : 0 ≤ (if y = j ∧ b = true ∧ i = 0 then c else 0) := by
          split
          · exact mul_nonneg (h.nonneg x j)
              (mul_nonneg h.s_pos.le (hval _ _ hOne h.g_nonneg _ _ _))
          · exact le_rfl
        by_cases hyb : y = j ∧ b = true
        · obtain ⟨hy, hb⟩ := hyb
          subst y b
          by_cases hi0 : i = 0
          · subst hi0
            have hKj : K j true 0 = P x j * s := by simp [K, ha]
            have haj : Function.update a j true j = true := Function.update_self ..
            have := (hIH j true 0 hi).2 haj
            simp only [List.replicate_zero, List.append_nil] at this ⊢
            rw [ite_eq_left ⟨trivial, trivial, trivial⟩, hKj, hcdef]
            refine (mul_le_mul_of_nonneg_left this (mul_nonneg (h.nonneg x j) h.s_pos.le)).trans
              (le_of_eq ?_)
            change P x j * s * (_ + B * _) = _
            ring
          · have hKj : K j true i = 0 := by
              have : (0 : ℕ).choose i = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)
              simp [K, ha, this]
            rw [hKj, zero_mul, zero_mul, mul_zero, zero_add]
            exact hc0
        · have haf : Function.update a y b j = false := by
            by_cases hy : j = y
            · subst hy
              rw [Function.update_self]
              simpa using hyb
            · rwa [Function.update_of_ne hy]
          refine le_add_of_le_of_nonneg ?_ hc0
          refine (mul_le_mul_of_nonneg_left ((hIH y b i hi).1 haf) (hK y b i)).trans (le_of_eq ?_)
          ring
      have hcle : c ≤ cOne s p D * δ * val P s p D wAll (end0 j g) (n + 1) a q := by
        refine (mul_le_mul (hδ x j) hnew
          (mul_nonneg h.s_pos.le (hval _ _ hOne h.g_nonneg _ _ _)) hδ0).trans (le_of_eq ?_)
        ring
      rw [hsucc, add_mul]
      linarith
    · intro ha
      have hterm : val P s p D wAll (end1 j g) (n + 1) a q
          ≤ val P s p D (wOne j) g (n + 1) a q
            + B * val P s p D wAll (end0 j g) (n + 1) a q := by
        rw [hexp, hexp, hexp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hyb : y = j ∧ b = false
        · obtain ⟨hy, hb⟩ := hyb
          subst y b
          have haf : Function.update a j false j = false := Function.update_self ..
          have hw : wOne j j false = 0 := by simp [wOne]
          simp only [wAll, one_mul, hw, zero_mul, mul_zero, zero_add]
          refine (mul_le_mul_of_nonneg_left ((hIH j false i hi).1 haf) (hK j false i)).trans
            (le_of_eq ?_)
          ring
        · have haf : Function.update a y b j = true := by
            by_cases hy : j = y
            · subst hy
              rw [Function.update_self]
              simpa using hyb
            · rwa [Function.update_of_ne hy]
          have hw : wOne j y b = 1 := by
            unfold wOne
            split
            · rename_i hy
              have : b = true := by simpa [hy] using hyb
              simp [this]
            · rfl
          simp only [wAll, one_mul, hw]
          refine (mul_le_mul_of_nonneg_left ((hIH y b i hi).2 haf) (hK y b i)).trans (le_of_eq ?_)
          ring
      refine hterm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hV0))
      rw [hsucc]
      exact le_add_of_nonneg_right (mul_nonneg hC hδ0)

end ArwLongrange.StepOne
