/-
Symmetry in final rotors: a lift that the boundary crosses twice is
inside exactly between the crossings, and the cuts and the stretches of the sides stay near their
crossings.
-/
import FinalRotors.J3
import FinalRotors.J20

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

/-- A lift that the circuit does not cross is outside; one that it crosses at two bonds is inside
exactly between them. -/
theorem lineInOut_holds : lineInOut := by
  intro hcr m _ Γ L
  set P : Placed :=
    { p := 0, q := 0, m := m, Γ := Γ, n := 0, c := fun _ => 0, d := fun _ => 0 } with hP
  have mem : ∀ e, e ∈ loopCrossed Γ ↔
      ¬ (e.1 ∈ loopInside Γ ↔ e.1 + unitStep e.2 ∈ loopInside Γ) := by
    intro e
    have h := hcr P.data e
    have h1 : e ∈ P.data.crossed ↔ e ∈ loopCrossed Γ := by
      unfold DiskData.crossed loopCrossed
      rw [Finset.mem_image]
      exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, Finset.mem_univ _, hk⟩⟩
    exact h1.symm.trans h
  have bond : ∀ n, edgeOf (L.X n) (L.D n) ∉ loopCrossed Γ →
      (L.X n ∈ loopInside Γ ↔ L.X (n + 1) ∈ loopInside Γ) := by
    intro n hn
    rw [mem, not_not] at hn
    rw [L.next]
    rcases edgeOf_ends (L.X n) (L.D n) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b, a] at hn
    · exact hn
    · exact hn.symm
  have flip : ∀ n, edgeOf (L.X n) (L.D n) ∈ loopCrossed Γ →
      ¬ (L.X n ∈ loopInside Γ ↔ L.X (n + 1) ∈ loopInside Γ) := by
    intro n hn
    rw [mem] at hn
    rw [L.next]
    rcases edgeOf_ends (L.X n) (L.D n) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b, a] at hn
    · exact hn
    · exact fun h => hn h.symm
  have const : ∀ a b : ℤ, a ≤ b → (∀ n, a ≤ n → n < b → edgeOf (L.X n) (L.D n) ∉ loopCrossed Γ) →
      (L.X a ∈ loopInside Γ ↔ L.X b ∈ loopInside Γ) := by
    intro a b hab
    induction b, hab using Int.leInduction with
    | base => exact fun _ => Iff.rfl
    | succ b hab ih =>
      intro h
      exact (ih fun n h1 h2 => h n h1 (by omega)).trans (bond b (h b hab (by omega)))
  have fin : (loopInside Γ).Finite := by
    obtain ⟨p, hp⟩ := (Set.finite_range Γ.x).bddBelow
    obtain ⟨q, hq⟩ := (Set.finite_range Γ.x).bddAbove
    refine ((Set.finite_Icc p q).image fun f => f + unitStep 0 + unitStep 1).subset fun v hv => ?_
    have hw : Γ.wind (v - unitStep 0 - unitStep 1) ≠ 0 := by
      rw [show Γ.wind (v - unitStep 0 - unitStep 1) = 1 from hv]
      decide
    refine ⟨_, Γ.wind_box (p := p) (q := q) (fun k => ⟨hp ⟨k, rfl⟩, hq ⟨k, rfl⟩⟩) hw, ?_⟩
    show v - unitStep 0 - unitStep 1 + unitStep 0 + unitStep 1 = v
    abel
  have finZ : (L.X ⁻¹' loopInside Γ).Finite := fin.preimage L.inj.injOn
  obtain ⟨hi, hhi⟩ := finZ.bddAbove
  obtain ⟨lo, hlo⟩ := finZ.bddBelow
  have above : ∀ n, hi < n → L.X n ∉ loopInside Γ := fun n hn h => not_le.2 hn (hhi h)
  have below : ∀ n, n < lo → L.X n ∉ loopInside Γ := fun n hn h => not_le.2 hn (hlo h)
  constructor
  · intro h n
    have h1 := const n (max n (hi + 1)) (le_max_left _ _) (fun k _ _ => h k)
    rw [h1]
    exact above _ (by omega)
  · intro n1 n2 h12 h n
    have first : ∀ k ≤ n1, L.X k ∉ loopInside Γ := by
      intro k hk
      have h1 := const (min k (lo - 1)) k (min_le_left _ _) (fun j _ hj => by
        rw [h]
        omega)
      rw [← h1]
      exact below _ (by omega)
    have last : ∀ k, n2 < k → L.X k ∉ loopInside Γ := by
      intro k hk
      have h1 := const k (max k (hi + 1)) (le_max_left _ _) (fun j hj _ => by
        rw [h]
        omega)
      rw [h1]
      exact above _ (by omega)
    rcases le_or_gt n n1 with hn | hn
    · exact iff_of_false (first n hn) (by omega)
    rcases le_or_gt n n2 with hn' | hn'
    swap
    · exact iff_of_false (last n hn') (by omega)
    refine iff_of_true ?_ ⟨hn, hn'⟩
    have h1 := const (n1 + 1) n (by omega) (fun j hj hj' => by
      rw [h]
      omega)
    rw [← h1]
    by_contra h2
    exact flip n1 ((h n1).2 (Or.inl rfl)) (iff_of_false (first n1 le_rfl) h2)

private lemma toC_add'' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub'' (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_zsmul'' (n : ℤ) (a : Z2) : toC (n • a) = (n : ℂ) * toC a := by
  apply Complex.ext <;> simp [toC]

/-- A line returns, moved by a multiple of its period, after that multiple of its length. -/
private lemma line_periods (S : LatticeLine) (c n : ℤ) : S.X (n + c * S.len) = S.X n + c • S.p := by
  induction c using Int.induction_on generalizing n with
  | zero => simp
  | succ i ih =>
    rw [show n + ((i : ℤ) + 1) * S.len = n + (i : ℤ) * S.len + S.len by ring, S.per, ih, add_smul,
      one_smul, add_assoc]
  | pred i ih =>
    have h := S.per (n + (-(i : ℤ) - 1) * S.len)
    rw [show n + (-(i : ℤ) - 1) * S.len + S.len = n + -(i : ℤ) * S.len by ring, ih] at h
    rw [sub_smul, one_smul, ← add_sub_assoc, h, add_sub_cancel_right]

/-- The cuts stay near their crossing; a stretch of a side line over `c` periods stays within `|c
p|` and the diameter of one period. -/
theorem boxBounds_holds : boxBounds := by
  constructor
  · intro C q m T hq ζ k ℓ j h hjh F G hF hG a g x y hx hy gx gy
    have hq0 : toC q ≠ 0 := by
      intro e
      rw [e, norm_zero] at hq
      norm_num at hq
    have coord : ∀ (i : Fin 2) (H : Z2 → ℤ), IsStripOf C T ζ k ℓ i H → ∀ B : ℤ, |H x - H y| ≤ B →
        |xi q x i - xi q y i| ≤ (B : ℝ) + 2 * C := by
      intro i H hH B hB
      have odd : (1 : ℤ) ≤ |flipL k ℓ i i - ℓ i| := by
        have e : flipL k ℓ i i = 2 * k i - 1 - ℓ i := by simp [flipL]
        rw [e]
        exact Int.one_le_abs (by omega)
      have odd' : (1 : ℝ) ≤ |((flipL k ℓ i i - ℓ i : ℤ) : ℝ)| := by exact_mod_cast odd
      have hB' : |((H x - H y : ℤ) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB
      have s := hH.size x y
      calc |xi q x i - xi q y i|
          ≤ |((flipL k ℓ i i - ℓ i : ℤ) : ℝ)| * |xi q x i - xi q y i| :=
            le_mul_of_one_le_left (abs_nonneg _) odd'
        _ = |((flipL k ℓ i i - ℓ i : ℤ) : ℝ) * (xi q x i - xi q y i)| := (abs_mul _ _).symm
        _ ≤ (B : ℝ) + 2 * C := by
          rw [abs_le] at s hB' ⊢
          constructor <;> linarith [s.1, s.2, hB'.1, hB'.2]
    have dF : |F x - F y| ≤ 1 := by
      rw [abs_le]
      omega
    have dG : |G x - G y| ≤ 2 := by
      rw [abs_le] at gx gy ⊢
      omega
    have cF := coord j F hF 1 dF
    have cG := coord h G hG 2 dG
    have both : |xi q x 0 - xi q y 0| + |xi q x 1 - xi q y 1| ≤ 4 * C + 3 := by
      have two : ∀ a b : Fin 2, b ≠ a → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide
      push_cast at cF cG
      rcases two j h hjh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have e : toC (x - y) = (toC x / toC q - toC y / toC q) * toC q := by
      rw [toC_sub'', ← sub_div, div_mul_cancel₀ _ hq0]
    have n1 : ‖toC x / toC q - toC y / toC q‖ ≤ 4 * C + 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have r : (toC x / toC q - toC y / toC q).re = xi q x 0 - xi q y 0 := by
        rw [Complex.sub_re]
        rfl
      have i : (toC x / toC q - toC y / toC q).im = xi q x 1 - xi q y 1 := by
        rw [Complex.sub_im]
        rfl
      rw [r, i]
      linarith
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
  · intro S B hB s c t h1 h2
    have hlen : (0 : ℤ) < S.len := by exact_mod_cast S.pos
    set c' : ℤ := (t - s) / S.len with hc'
    set r : ℤ := (t - s) % S.len with hr
    have r0 : 0 ≤ r := Int.emod_nonneg _ hlen.ne'
    have r1 : r < S.len := Int.emod_lt_of_pos _ hlen
    have et : t = s + r + c' * S.len := by
      have := Int.emod_add_mul_ediv (t - s) S.len
      rw [← hr, ← hc', mul_comm] at this
      omega
    have le : ∀ a : ℤ, a * S.len ≤ t - s → a ≤ c' := fun a ha => (Int.le_ediv_iff_mul_le hlen).2 ha
    have ge : ∀ a : ℤ, t - s ≤ a * S.len → c' ≤ a := by
      intro a ha
      have : c' < a + 1 := (Int.ediv_lt_iff_lt_mul hlen).2 (by
        rw [add_mul, one_mul]
        omega)
      omega
    have cc : |c'| ≤ |c| := by
      rcases le_total 0 c with hc | hc
      · have p : 0 ≤ c * (S.len : ℤ) := mul_nonneg hc hlen.le
        rw [min_eq_left (by omega)] at h1
        rw [max_eq_right (by omega)] at h2
        have a := le 0 (by omega)
        have b := ge c (by omega)
        rw [abs_of_nonneg a, abs_of_nonneg hc]
        exact b
      · have p : c * (S.len : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hlen.le
        rw [min_eq_right (by omega)] at h1
        rw [max_eq_left (by omega)] at h2
        have a := le c (by omega)
        have b := ge 0 (by omega)
        rw [abs_of_nonpos b, abs_of_nonpos hc]
        omega
    have split : S.X t - S.X s = (S.X (s + r) - S.X s) + c' • S.p := by
      conv_lhs => rw [et]
      rw [line_periods]
      abel
    have rest : ‖toC (S.X (s + r) - S.X s)‖ ≤ B := by
      have h := hB s r.toNat (by omega)
      rwa [Int.toNat_of_nonneg r0] at h
    have mult : ‖toC (c' • S.p)‖ ≤ ‖toC (c • S.p)‖ := by
      rw [toC_zsmul'', toC_zsmul'', norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) (norm_nonneg _)
    rw [split, toC_add'']
    refine (norm_add_le _ _).trans ?_
    linarith

end FinalRotors

#print axioms FinalRotors.lineInOut_holds
#print axioms FinalRotors.boxBounds_holds
