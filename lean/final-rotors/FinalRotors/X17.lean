/-
A short medial walk surrounds the fundamental square (`walkBound`). The lines of the two walks around the
square keep every medial path that avoids them in, and the values on them differ by a bounded amount.
-/
import FinalRotors.F
import FinalRotors.X24a
import FinalRotors.X24d

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace X17

private theorem toC_sub' (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private theorem toC_zsmul' (k : ℤ) (a : Z2) : toC (k • a) = (k : ℂ) * toC a := by
  apply Complex.ext <;> simp [toC]

private theorem mulG_sub' (q a b : Z2) : mulG q (a - b) = mulG q a - mulG q b := by
  rw [sub_eq_add_neg, X24a.mulG_add, X24a.mulG_neg, ← sub_eq_add_neg]

/-- The two ends of the edge through a midpoint. -/
private theorem ends {x y : Z2} {d e : Fin 4} (h : mpos x d = mpos y e) :
    (x = y ∧ d = e) ∨ (y = x + step d ∧ e = d + 2) := by
  have h' : 2 • x + step d = 2 • y + step e := congrArg Subtype.val h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  fin_cases d <;> fin_cases e <;>
    simp [step, Pi.add_apply, Pi.smul_apply] at h0 h1 <;>
    first
      | (left; refine ⟨?_, rfl⟩; ext i; fin_cases i <;> simp <;> omega)
      | (right; refine ⟨?_, by decide⟩; ext i; fin_cases i <;> simp [step] <;> omega)
      | omega

private theorem mpos_back (z : Z2) (d : Fin 4) : mpos z d = mpos (z + step d) (d + 2) := by
  apply Subtype.ext
  show 2 • z + step d = 2 • (z + step d) + step (d + 2)
  have h : step (d + 2) = -step d := by fin_cases d <;> decide
  rw [h, smul_add, two_nsmul (step d)]
  abel

/-- Two adjacent sites have a face in common. -/
private theorem adj (d : Fin 4) : ∃ d1 d2 : Fin 4, ∀ v : Z2, Loop.face (v + step d) d1 = Loop.face v d2 := by
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d
  · refine ⟨1, 0, fun v => ?_⟩
    show Loop.face (v + step 0) 1 = Loop.face v 0
    rw [Loop.face_one, Loop.face_zero, add_sub_cancel_right]
  · refine ⟨3, 0, fun v => ?_⟩
    show Loop.face (v + step 1) 3 = Loop.face v 0
    rw [Loop.face_three, Loop.face_zero, add_sub_cancel_right]
  · refine ⟨0, 1, fun v => ?_⟩
    show Loop.face (v + step 2) 0 = Loop.face v 1
    rw [Loop.face_zero, Loop.face_one, s2, ← sub_eq_add_neg]
  · refine ⟨0, 3, fun v => ?_⟩
    show Loop.face (v + step 3) 0 = Loop.face v 3
    rw [Loop.face_zero, Loop.face_three, s3, ← sub_eq_add_neg]

private theorem face_near (v : Z2) (d : Fin 4) (i : Fin 2) : |(v i : ℝ) - (Loop.face v d) i| ≤ 1 := by
  fin_cases d
  · show |(v i : ℝ) - (Loop.face v 0) i| ≤ 1
    rw [Loop.face_zero]; simp
  · show |(v i : ℝ) - (Loop.face v 1) i| ≤ 1
    rw [Loop.face_one]; fin_cases i <;> simp [step]
  · show |(v i : ℝ) - (Loop.face v 2) i| ≤ 1
    rw [Loop.face_two]; fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]
  · show |(v i : ℝ) - (Loop.face v 3) i| ≤ 1
    rw [Loop.face_three]; fin_cases i <;> simp [step]

variable {q h : Z2} (c : TorusCycle q h)

private theorem mod_eq {a b : ℕ} {u v : Z2} (H : c.x a + mulG q u = c.x b + mulG q v) :
    a % c.len = b % c.len := by
  refine c.simple _ _ (Nat.mod_lt _ c.pos) (Nat.mod_lt _ c.pos)
    ⟨(((b / c.len : ℕ) : ℤ) • h + v) - (((a / c.len : ℕ) : ℤ) • h + u), ?_⟩
  rw [X24a.x_mod c a, X24a.x_mod c b, ← X24a.mulG_zsmul, ← X24a.mulG_zsmul] at H
  rw [mulG_sub', X24a.mulG_add, X24a.mulG_add]
  apply add_right_cancel (b := mulG q (((a / c.len : ℕ) : ℤ) • h) + mulG q u)
  rw [← add_assoc, H]
  abel

/-- A line that reads the times of the cycle one at a time follows the cycle. -/
private theorem follow (L : LatticeLine)
    (hL : ∀ m : ℤ, ∃ (n : ℕ) (z : Z2), L.X (m + 1) = c.x (n + 1) + mulG q z ∧ L.D m = c.d n ∧
      L.D (m + 1) = c.d (n + 1)) (m : ℤ) :
    ∃ (n : ℕ) (z : Z2), ∀ l : ℕ, L.X (m + l) = c.x (n + l) + mulG q z ∧ L.D (m + l) = c.d (n + l) := by
  obtain ⟨n, z, h1, _, h3⟩ := hL (m - 1)
  rw [sub_add_cancel] at h1 h3
  refine ⟨n + 1, z, fun l => ?_⟩
  induction l with
  | zero => simpa using And.intro h1 h3
  | succ l ih =>
    obtain ⟨hx, hd⟩ := ih
    have e1 : (m + ((l + 1 : ℕ) : ℤ)) = m + l + 1 := by push_cast; ring
    have hx' : L.X (m + l + 1) = c.x (n + 1 + l + 1) + mulG q z := by
      rw [L.next, hx, hd, c.next (n + 1 + l)]; abel
    obtain ⟨n2, z2, k1, k2, k3⟩ := hL (m + l)
    have hn : n2 % c.len = (n + 1 + l) % c.len := by
      apply mod_eq c (u := z2) (v := z)
      rw [L.next, k2, hx, c.next n2] at k1
      apply add_right_cancel (b := step (c.d n2))
      rw [add_right_comm (c.x n2), ← k1]
    refine ⟨by rw [e1]; exact hx', ?_⟩
    have h2 : (n2 + 1) % c.len = (n + 1 + l + 1) % c.len := Nat.ModEq.add_right 1 hn
    rw [e1, k3, X24a.d_mod c (n2 + 1), h2, ← X24a.d_mod]
    rfl

/-- Values along an arc of the line that stays in a square differ by a bounded amount. -/
private theorem along (L : LatticeLine)
    (hL : ∀ m : ℤ, ∃ (n : ℕ) (z : Z2), L.X (m + 1) = c.x (n + 1) + mulG q z ∧ L.D m = c.d n ∧
      L.D (m + 1) = c.d (n + 1))
    (f : Z2 → Fin 4 → ℝ) (K1 : ℝ)
    (hosc : ∀ (z : Z2) (n n' : ℕ) (d d' : Fin 4), n ≤ n' → n' ≤ n + c.len →
      |f (c.x n' + mulG q z) d' - f (c.x n + mulG q z) d| ≤ K1)
    (Cf K' : ℝ) (hs : ShortCycle Cf c) (hh : ‖toC (mulG q h)‖ = ‖toC q‖) (hq : 0 < ‖toC q‖) (x0 : Z2)
    (m m' : ℤ) (hm : m ≤ m') (w1 : L.X m ∈ win K' q x0) (w2 : L.X m' ∈ win K' q x0) (d d' : Fin 4) :
    |f (L.X m') d' - f (L.X m) d| ≤ (4 * K' + Cf + 2) * K1 := by
  obtain ⟨n, z, hp⟩ := follow c L hL m
  obtain ⟨r, k, hr, hl⟩ : ∃ r k : ℕ, r ≤ c.len ∧ m' = m + ((r + k * c.len : ℕ) : ℤ) := by
    refine ⟨(m' - m).toNat % c.len, (m' - m).toNat / c.len, (Nat.mod_lt _ c.pos).le, ?_⟩
    rw [Nat.mul_comm, Nat.mod_add_div]; omega
  have hx : L.X m = c.x n + mulG q z := by simpa using (hp 0).1
  have hx' : L.X m' = c.x (n + r + k * c.len) + mulG q z := by
    rw [hl, (hp _).1]; congr 2; ring
  have chain : ∀ (j : ℕ) (d'' : Fin 4),
      |f (c.x (n + j * c.len) + mulG q z) d'' - f (c.x n + mulG q z) d| ≤ ((j : ℝ) + 1) * K1 := by
    intro j
    induction j with
    | zero =>
      intro d''
      simpa using hosc z n n d d'' le_rfl (Nat.le_add_right _ _)
    | succ j ih =>
      intro d''
      have s := hosc z (n + j * c.len) (n + (j + 1) * c.len) d d'' (by rw [Nat.add_one_mul]; omega)
        (by rw [Nat.add_one_mul]; omega)
      refine le_trans (abs_sub_le _ (f (c.x (n + j * c.len) + mulG q z) d) _) ?_
      refine le_trans (add_le_add s (ih d)) (le_of_eq ?_)
      push_cast; ring
  have last := hosc z (n + k * c.len) (n + r + k * c.len) d d' (by omega) (by omega)
  have total : |f (L.X m') d' - f (L.X m) d| ≤ ((k : ℝ) + 2) * K1 := by
    rw [hx, hx']
    refine le_trans (abs_sub_le _ (f (c.x (n + k * c.len) + mulG q z) d) _) ?_
    refine le_trans (add_le_add last (chain k d)) (le_of_eq ?_)
    ring
  have hK1 : 0 ≤ K1 := le_trans (abs_nonneg _) (hosc z n n d d le_rfl (Nat.le_add_right _ _))
  have hk : (k : ℝ) * ‖toC q‖ ≤ (4 * K' + Cf) * ‖toC q‖ := by
    have e : L.X m' - L.X m = (c.x (n + r) - c.x n) + (k : ℤ) • mulG q h := by
      rw [hx', hx, X24a.x_add c (n + r) k]; abel
    have e' : toC ((k : ℤ) • mulG q h) = toC (L.X m' - L.X m) - toC (c.x (n + r) - c.x n) := by
      rw [e]
      simp only [toC_sub', X24a.toC_injective.eq_iff]
      have : ∀ a b : Z2, toC (a + b) = toC a + toC b := fun a b => by
        apply Complex.ext <;> simp [toC]
      rw [this, toC_sub']; ring
    have n1 : ‖toC ((k : ℤ) • mulG q h)‖ = (k : ℝ) * ‖toC q‖ := by
      rw [toC_zsmul', norm_mul, hh]; simp
    have n2 : ‖toC (L.X m' - L.X m)‖ ≤ 2 * (2 * (K' * ‖toC q‖)) := by
      refine X24d.norm_le_of_coord _ _ _ fun i => ?_
      have a1 := w1 i
      have a2 := w2 i
      rw [abs_sub_comm] at a1
      refine le_trans (abs_sub_le _ (x0 i : ℝ) _) ?_
      linarith
    have n3 : ‖toC (c.x (n + r) - c.x n)‖ ≤ Cf * ‖toC q‖ := by
      rw [toC_sub']; exact hs n r hr
    have := norm_sub_le (toC (L.X m' - L.X m)) (toC (c.x (n + r) - c.x n))
    rw [← e', n1] at this
    linarith
  have hk' := le_of_mul_le_mul_right hk hq
  exact total.trans (mul_le_mul_of_nonneg_right (by linarith) hK1)

/-- The centre of the fundamental square, rounded down. -/
private def centre (q : Z2) : Z2 := ![(q 0 - q 1) / 2, (q 0 + q 1) / 2]

private theorem fund_near (q v : Z2) (hq : 5 ≤ ‖toC q‖) (hv : v ∈ fund q) :
    v ∈ win 1 q (centre q) := by
  intro i
  set C : ℂ := toC q * ⟨1 / 2, 1 / 2⟩ with hC
  have hN : NN q = ‖toC q‖ ^ 2 := by rw [NN, Complex.normSq_eq_norm_sq]
  have hNpos : 0 < NN q := by rw [hN]; positivity
  have hD : ‖toC v - C‖ ≤ 3 / 4 * ‖toC q‖ := by
    have e : (toC v - C) * (starRingEnd ℂ) (toC q)
        = toC v * (starRingEnd ℂ) (toC q) - (NN q : ℂ) * ⟨1 / 2, 1 / 2⟩ := by
      rw [sub_mul, hC, mul_right_comm, Complex.mul_conj, NN]
    have s := congrArg Complex.normSq e
    rw [Complex.normSq_mul, Complex.normSq_conj] at s
    obtain ⟨h1, h2, h3, h4⟩ := hv
    have t : Complex.normSq (toC v * (starRingEnd ℂ) (toC q) - (NN q : ℂ) * ⟨1 / 2, 1 / 2⟩)
        ≤ NN q ^ 2 / 2 := by
      have r1 : ((NN q : ℂ) * ⟨1 / 2, 1 / 2⟩).re = NN q / 2 := by
        rw [Complex.re_ofReal_mul]; ring
      have r2 : ((NN q : ℂ) * ⟨1 / 2, 1 / 2⟩).im = NN q / 2 := by
        rw [Complex.im_ofReal_mul]; ring
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, r1, r2]
      nlinarith [mul_nonneg h1 (sub_nonneg.2 h2.le), mul_nonneg h3 (sub_nonneg.2 h4.le)]
    rw [← s] at t
    have t' : Complex.normSq (toC v - C) ≤ NN q / 2 := by
      have : Complex.normSq (toC v - C) * NN q ≤ (NN q / 2) * NN q := by
        refine le_trans t (le_of_eq ?_); ring
      exact le_of_mul_le_mul_right this hNpos
    rw [Complex.normSq_eq_norm_sq, hN] at t'
    nlinarith [norm_nonneg (toC v - C), norm_nonneg (toC q)]
  have hR : |(v i : ℝ) - (centre q) i| ≤ ‖toC v - C‖ + 1 / 2 := by
    fin_cases i
    · have a1 : 2 * ((q 0 - q 1) / 2) ≤ q 0 - q 1 := by omega
      have a2 : q 0 - q 1 ≤ 2 * ((q 0 - q 1) / 2) + 1 := by omega
      have b1 : (2 : ℝ) * (((q 0 - q 1) / 2 : ℤ) : ℝ) ≤ (q 0 : ℝ) - q 1 := by exact_mod_cast a1
      have b2 : (q 0 : ℝ) - q 1 ≤ 2 * (((q 0 - q 1) / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast a2
      have r : (toC v - C).re = (v 0 : ℝ) - ((q 0 : ℝ) - q 1) / 2 := by
        simp [hC, toC, Complex.mul_re]; ring
      have := Complex.abs_re_le_norm (toC v - C)
      rw [r, abs_le] at this
      show |(v 0 : ℝ) - (((q 0 - q 1) / 2 : ℤ) : ℝ)| ≤ _
      rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have a1 : 2 * ((q 0 + q 1) / 2) ≤ q 0 + q 1 := by omega
      have a2 : q 0 + q 1 ≤ 2 * ((q 0 + q 1) / 2) + 1 := by omega
      have b1 : (2 : ℝ) * (((q 0 + q 1) / 2 : ℤ) : ℝ) ≤ (q 0 : ℝ) + q 1 := by exact_mod_cast a1
      have b2 : (q 0 : ℝ) + q 1 ≤ 2 * (((q 0 + q 1) / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast a2
      have r : (toC v - C).im = (v 1 : ℝ) - ((q 0 : ℝ) + q 1) / 2 := by
        simp [hC, toC, Complex.mul_im]; ring
      have := Complex.abs_im_le_norm (toC v - C)
      rw [r, abs_le] at this
      show |(v 1 : ℝ) - (((q 0 + q 1) / 2 : ℤ) : ℝ)| ≤ _
      rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  linarith

private def pairC {q : Z2} (c0 : TorusCycle q (-unitStep 0)) (c1 : TorusCycle q (-unitStep 1)) :
    ∀ j : Fin 2, TorusCycle q (-unitStep j)
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1

private theorem norm_wind (q : Z2) (j : Fin 2) : ‖toC (mulG q (-unitStep j))‖ = ‖toC q‖ := by
  have h : ‖toC (-unitStep j)‖ = 1 := by
    fin_cases j <;> simp [unitStep, toC, Complex.norm_def, Complex.normSq_apply]
  rw [X24a.toC_mulG, norm_mul, h, mul_one]

end X17

open X17 in
theorem walkBound_holds : walkBound := by
  intro Cf K1
  obtain ⟨K, K', hK, hKK, H⟩ := fourLines_holds Cf
  set M : ℝ := (4 * K' + Cf + 2) * |K1| with hM
  refine ⟨max (4 * M) (2 * K + 3), fun q hq c0 c1 h0 h1 f hf hb0 hb1 => ?_⟩
  have hq0 : 0 < ‖toC q‖ := by linarith
  set x0 : Z2 := centre q with hx0
  obtain ⟨L, hL, hdet, hin, hmw, harc⟩ := H q x0 hq (pairC c0 c1) (by
    intro j; fin_cases j
    exacts [h0, h1])
  choose a e har hav using harc
  have arc : ∀ j b n n', a j b ≤ n → n ≤ e j b → a j b ≤ n' → n' ≤ e j b → ∀ d d' : Fin 4,
      |f ((L j b).X n') d' - f ((L j b).X n) d| ≤ M := by
    intro j b
    have key : ∀ n n', n ≤ n' → (L j b).X n ∈ win K' q x0 → (L j b).X n' ∈ win K' q x0 → ∀ d d' : Fin 4,
        |f ((L j b).X n') d' - f ((L j b).X n) d| ≤ M := by
      intro n n' hnn w1 w2 d d'
      have hs : ShortCycle Cf (pairC c0 c1 j) := by fin_cases j; exacts [h0, h1]
      have hosc : ∀ (z : Z2) (n n' : ℕ) (d d' : Fin 4), n ≤ n' → n' ≤ n + (pairC c0 c1 j).len →
          |f ((pairC c0 c1 j).x n' + mulG q z) d' - f ((pairC c0 c1 j).x n + mulG q z) d| ≤ |K1| := by
        fin_cases j
        · exact fun z n n' d d' u v => (hb0 z n n' d d' u v).trans (le_abs_self _)
        · exact fun z n n' d d' u v => (hb1 z n n' d d' u v).trans (le_abs_self _)
      exact along (pairC c0 c1 j) (L j b) (hL j b) f |K1| hosc Cf K' hs (norm_wind q j) hq0 x0 n n' hnn
        w1 w2 d d'
    intro n n' u1 u2 v1 v2 d d'
    rcases le_total n n' with t | t
    · exact key n n' t (har j b n u1 u2) (har j b n' v1 v2) d d'
    · rw [abs_sub_comm]
      exact key n' n t (har j b n' v1 v2) (har j b n u1 u2) d' d
  have meet : ∀ b b', ∃ n m, (a 0 b ≤ n ∧ n ≤ e 0 b) ∧ (a 1 b' ≤ m ∧ m ≤ e 1 b') ∧
      (L 0 b).X n = (L 1 b').X m := by
    intro b b'
    obtain ⟨n, m, t⟩ := linesMeet_holds (L 0 b) (L 1 b') (hdet b b')
    obtain ⟨n, m, t⟩ : ∃ n m, (L 0 b).X n = (L 1 b').X m := by
      rcases t with ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ <;> exact ⟨_, _, t⟩
    have w := hmw b b' n m t
    have p := hav 0 b n w
    have p' := hav 1 b' m (t ▸ w)
    exact ⟨n, m, ⟨p.1.le, p.2.le⟩, ⟨p'.1.le, p'.2.le⟩, t⟩
  obtain ⟨n0, m0, i0, j0, t0⟩ := meet true true
  set p0 : Z2 := (L 0 true).X n0 with hp0
  have val : ∀ j b n, a j b ≤ n → n ≤ e j b → ∀ d : Fin 4, |f ((L j b).X n) d - f p0 0| ≤ 2 * M := by
    intro j b n u1 u2 d
    fin_cases j
    · show |f ((L 0 b).X n) d - f p0 0| ≤ 2 * M
      obtain ⟨n1, m1, i1, j1, t1⟩ := meet b true
      have s1 := arc 0 b n1 n i1.1 i1.2 u1 u2 0 d
      have s2 := arc 1 true m0 m1 j0.1 j0.2 j1.1 j1.2 0 0
      rw [t1] at s1
      rw [← t0] at s2
      linarith [abs_sub_le (f ((L 0 b).X n) d) (f ((L 1 true).X m1) 0) (f p0 0)]
    · show |f ((L 1 b).X n) d - f p0 0| ≤ 2 * M
      obtain ⟨n1, m1, i1, j1, t1⟩ := meet true b
      have s1 := arc 1 b m1 n j1.1 j1.2 u1 u2 0 d
      have s2 := arc 0 true n0 n1 i0.1 i0.2 i1.1 i1.2 0 0
      rw [← t1] at s1
      linarith [abs_sub_le (f ((L 1 b).X n) d) (f ((L 0 true).X n1) 0) (f p0 0)]
  set S : Set MidPos := {p | ∃ j b n, a j b ≤ n ∧ n ≤ e j b ∧ ∃ d : Fin 4, p = mpos ((L j b).X n) d} with hS
  refine ⟨S, ⟨mpos p0 0, 0, true, n0, i0.1, i0.2, 0, rfl⟩, ?_, ?_, ?_⟩
  · rintro p ⟨j, b, n, _, _, d, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro x d y e' ⟨j, b, n, u1, u2, d1, t1⟩ ⟨j', b', n', v1, v2, d2, t2⟩
    rw [height_mpos hf t1, height_mpos hf t2]
    have s1 := val j b n u1 u2 d1
    have s2 := val j' b' n' v1 v2 d2
    rw [abs_sub_comm] at s2
    refine le_trans ?_ (le_max_left _ _)
    linarith [abs_sub_le (f ((L j b).X n) d1) (f p0 0) (f ((L j' b').X n') d2)]
  intro x hx d y e' hpath
  let Off : Z2 → Prop := fun v => ∀ j b n, a j b ≤ n → n ≤ e j b → (L j b).X n ≠ v
  let Good : Z2 → Prop := fun v => v ∈ win K q x0 ∧ ∀ d : Fin 4, Loop.face v d ∈ inside L q x0
  have offS : ∀ (z : Z2) (d' : Fin 4), mpos z d' ∉ S → Off z ∧ Off (z + step d') := by
    intro z d' hz
    constructor
    · intro j b n u1 u2 t
      exact hz ⟨j, b, n, u1, u2, d', by rw [t]⟩
    · intro j b n u1 u2 t
      exact hz ⟨j, b, n, u1, u2, d' + 2, by rw [t]; exact mpos_back z d'⟩
  have free : ∀ v, v ∈ win K q x0 → Off v → ∀ j b n, (L j b).X n ≠ v := by
    intro v w o j b n t
    have p := hav j b n (t ▸ w)
    exact o j b n p.1.le p.2.le t
  have around : ∀ u : Z2, (∀ j b n, (L j b).X n ≠ u) → ∀ d1 : Fin 4, Loop.face u d1 ∈ inside L q x0 →
      ∀ d2 : Fin 4, Loop.face u d2 ∈ inside L q x0 := by
    intro u hu d1 h1 d2
    have dn : ∀ d : Fin 4, Loop.face u d ∈ inside L q x0 → Loop.face u (d - 1) ∈ inside L q x0 := by
      rintro d ⟨g, hg, hr⟩
      refine ⟨g, hg, hr.tail ⟨u, d, ?_, Or.inl ⟨rfl, rfl⟩⟩⟩
      rintro j b ⟨n, ⟨t, _⟩ | ⟨t, _⟩⟩
      · exact hu j b n t.symm
      · exact hu j b (n + 1) t.symm
    have all : ∀ a b : Fin 4, b = a ∨ b = a - 1 ∨ b = a - 1 - 1 ∨ b = a - 1 - 1 - 1 := by decide
    rcases all d1 d2 with t | t | t | t <;> rw [t]
    exacts [h1, dn _ h1, dn _ (dn _ h1), dn _ (dn _ (dn _ h1))]
  have move : ∀ u v : Z2, Good v → Off u → (∃ d : Fin 4, u = v + step d ∨ v = u + step d) → Good u := by
    rintro u v hv ou ⟨d0, t⟩
    obtain ⟨d1, d2, hface⟩ : ∃ d1 d2 : Fin 4, Loop.face u d1 = Loop.face v d2 := by
      obtain ⟨d1, d2, g⟩ := adj d0
      rcases t with rfl | rfl
      · exact ⟨d1, d2, g v⟩
      · exact ⟨d2, d1, (g u).symm⟩
    have hf1 : Loop.face u d1 ∈ inside L q x0 := hface ▸ hv.2 d2
    have wu : u ∈ win K q x0 := by
      intro i
      refine le_trans (abs_sub_le _ ((Loop.face u d1) i : ℝ) _) ?_
      linarith [face_near u d1 i, hin _ hf1 i]
    exact ⟨wu, around u (free u wu ou) d1 hf1⟩
  have wK : ∀ v ∈ fund q, v ∈ win K q x0 := by
    intro v hv i
    refine le_trans (fund_near q v hq hv i) ?_
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have start : ∀ v ∈ fund q, Off v → Good v := by
    intro v hv o
    refine ⟨wK v hv, fun d => ⟨Loop.face v d, ⟨v, fund_near q v hq hv, d, rfl⟩, Relation.ReflTransGen.refl⟩⟩
  have inv : ∀ p, Relation.ReflTransGen (fun a b => MedArc a b ∧ a ∉ S) (mpos x d) p →
      p = mpos x d ∨ ∃ v d', p = mpos v d' ∧ Good v := by
    intro p hp
    induction hp with
    | refl => exact Or.inl rfl
    | tail _ st ih =>
      obtain ⟨⟨z, d', hb, hc⟩, hnS⟩ := st
      rw [hb] at hnS ih
      obtain ⟨o1, o2⟩ := offS z d' hnS
      have gz : Good z := by
        rcases ih with t | ⟨v, e1, t, hv⟩
        · rcases ends t with ⟨t1, _⟩ | ⟨t1, _⟩
          · rw [t1] at o1 ⊢; exact start x hx o1
          · have gx : Good x := start x hx (t1 ▸ o2)
            exact move z x gx o1 ⟨d', Or.inr t1⟩
        · rcases ends t with ⟨t1, _⟩ | ⟨t1, _⟩
          · rw [t1]; exact hv
          · exact move z v hv o1 ⟨d', Or.inr t1⟩
      exact Or.inr ⟨z, d' - 1, hc, gz⟩
  have near : ∀ (v : Z2) (d' : Fin 4), v ∈ win K q x0 → mpos v d' = mpos y e' →
      ‖toC y‖ ≤ max (4 * M) (2 * K + 3) * ‖toC q‖ := by
    intro v d' w t
    have cy : ∀ i, |(y i : ℝ) - x0 i| ≤ K * ‖toC q‖ + 1 := by
      intro i
      rcases ends t with ⟨t1, _⟩ | ⟨t1, _⟩
      · rw [← t1]; linarith [w i]
      · have s1 : |((step d') i : ℝ)| ≤ 1 := by
          have : ∀ d : Fin 4, ∀ i : Fin 2, |(step d) i| ≤ 1 := by decide
          exact_mod_cast this d' i
        rw [t1]
        have : (((v + step d') i : ℤ) : ℝ) - x0 i = ((v i : ℝ) - x0 i) + ((step d') i : ℝ) := by
          rw [Pi.add_apply]; push_cast; ring
        rw [this]
        exact (abs_add_le _ _).trans (add_le_add (w i) s1)
    have n1 := X24d.norm_le_of_coord y x0 _ cy
    have c0' : ∀ i, |(x0 i : ℝ) - (0 : Z2) i| ≤ ‖toC q‖ + 1 := by
      intro i
      have hq' : ∀ j, |(q j : ℝ)| ≤ ‖toC q‖ := by
        intro j
        have := X24d.abs_coord q 0 j
        simpa using this
      have i0 := abs_le.1 (hq' 0)
      have i1 := abs_le.1 (hq' 1)
      have gen : ∀ m : ℤ, -(2 * (‖toC q‖)) ≤ (m : ℝ) → (m : ℝ) ≤ 2 * ‖toC q‖ →
          |((m / 2 : ℤ) : ℝ)| ≤ ‖toC q‖ + 1 := by
        intro m l u
        have a1 : 2 * (m / 2) ≤ m := by omega
        have a2 : m ≤ 2 * (m / 2) + 1 := by omega
        have b1 : (2 : ℝ) * ((m / 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast a1
        have b2 : (m : ℝ) ≤ 2 * ((m / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast a2
        rw [abs_le]; constructor <;> linarith
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
      fin_cases i
      · refine gen (q 0 - q 1) ?_ ?_ <;> push_cast <;> linarith [i0.1, i0.2, i1.1, i1.2]
      · refine gen (q 0 + q 1) ?_ ?_ <;> push_cast <;> linarith [i0.1, i0.2, i1.1, i1.2]
    have n2 := X24d.norm_le_of_coord x0 0 _ c0'
    rw [sub_zero] at n2
    have n3 : ‖toC y‖ ≤ ‖toC (y - x0)‖ + ‖toC x0‖ := by
      rw [toC_sub']
      exact (norm_le_norm_sub_add _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    nlinarith
  rcases inv _ hpath with t | ⟨v, d', t, hv⟩
  · exact near x d (wK x hx) t.symm
  · exact near v d' hv.1 t.symm

end FinalRotors

#print axioms FinalRotors.walkBound_holds
