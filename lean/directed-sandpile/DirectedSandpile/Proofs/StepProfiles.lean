-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The moving steps of the critical example: a step down and a step up of period `40`
(l. 172–180).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

/-- `η₀` as a function of the phase `p` in a period and of the site `s`. -/
private def step_eta (p s : ℤ) : ℤ :=
  if p < 48 ∧ (8 : ℤ) ∣ s + p then 2
  else if 48 ≤ p ∧ p < 96 ∧ (8 : ℤ) ∣ s - p then 2
  else if p < 96 then 1
  else 0

private lemma step_eta_shift (Y : Pt 1) (z : Pt 1) :
    shift Y eta0 z = step_eta ((z.1 + Y.1) % 132) (z.2 0 + Y.2 0) := rfl

private lemma step_eta_le (p s : ℤ) (hp : p < 96) : 1 ≤ step_eta p s ∧ step_eta p s ≤ 2 := by
  unfold step_eta
  split_ifs <;> omega

private lemma step_eta_zero (p s : ℤ) (hp : 96 ≤ p) : step_eta p s = 0 := by
  unfold step_eta
  split_ifs <;> omega

private lemma step_eta_period (p s s' : ℤ) (h : (s - s') % 8 = 0) :
    step_eta p s = step_eta p s' := by
  have h1 : (8 : ℤ) ∣ s + p ↔ (8 : ℤ) ∣ s' + p := by omega
  have h2 : (8 : ℤ) ∣ s - p ↔ (8 : ℤ) ∣ s' - p := by omega
  simp only [step_eta, h1, h2]

private lemma step_eta_first (p s : ℤ) (hp : p < 48) : step_eta p s = 2 ↔ (s + p) % 8 = 0 := by
  unfold step_eta
  split_ifs <;> omega

private lemma step_eta_second (p s : ℤ) (hp : 48 ≤ p) (hp' : p < 96) :
    step_eta p s = 2 ↔ (s - p) % 8 = 0 := by
  unfold step_eta
  split_ifs <;> omega

/-- The part of a period in which the step moves once in seven units of time. -/
private lemma step_slow (f : ℕ → ℤ) (c : ℤ)
    (h : ∀ n : ℕ, n < 48 → f (n + 1) = f n + if (f n + c + n) % 8 = 0 then 1 else 0) :
    f 0 + 6 ≤ f 48 := by
  have key : ∀ n : ℕ, n ≤ 48 →
      (n : ℤ) + (if (f 0 + c) % 8 = 0 then 8 else (f 0 + c) % 8) ≤
        7 * (f n - f 0) + (if (f n + c + n) % 8 = 0 then 8 else (f n + c + n) % 8) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := h n (by omega)
      push_cast
      split_ifs at h1 h2 ⊢ <;> omega
  have h48 := key 48 le_rfl
  split_ifs at h48 <;> omega

/-- The part of a period in which the step moves in every unit of time. -/
private lemma step_fast (f : ℕ → ℤ) (c : ℤ)
    (h : ∀ n : ℕ, n < 48 → f (n + 1) = f n + if (f n + c - n) % 8 = 0 then 1 else 0) :
    f 0 + 41 ≤ f 48 := by
  have key : ∀ n : ℕ, n ≤ 48 → f n - n - (f n + c - n) % 8 = f 0 - (f 0 + c) % 8 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := h n (by omega)
      push_cast
      split_ifs at h2 <;> omega
  have h48 := key 48 le_rfl
  omega

/-- Counting over the periods: the common part of the two statements. -/
private lemma step_count (f : ℕ → ℤ) (s : ℤ)
    (hup : ∀ k : ℕ, (s + k) % 132 < 96 → f k ≤ f (k + 1))
    (hdown : ∀ k : ℕ, 96 ≤ (s + k) % 132 → f (k + 1) = f k - 1)
    (h96 : ∀ a : ℕ, (s + a) % 132 = 0 → f a + 47 ≤ f (a + 96))
    (a b : ℕ) (hab : a ≤ b) :
    -36 ≤ f b - f a ∧ (b : ℤ) - a - 696 ≤ 12 * (f b - f a) := by
  have hM : ∀ a n : ℕ, (s + a) % 132 + n ≤ 96 → f a ≤ f (a + n) := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      refine (ih (by omega)).trans (hup (a + n) ?_)
      push_cast at hn ⊢
      omega
  have hD : ∀ a n : ℕ, 96 ≤ (s + a) % 132 → (s + a) % 132 + n ≤ 132 → f (a + n) = f a - n := by
    intro a n ha
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [← add_assoc, hdown (a + n) (by push_cast at hn ⊢; omega), ih (by omega)]
      push_cast
      ring
  have hW : ∀ a n : ℕ, (s + a) % 132 + n ≤ 132 → -36 ≤ f (a + n) - f a := by
    intro a n hn
    by_cases h1 : (s + a) % 132 + n ≤ 96
    · have := hM a n h1
      omega
    by_cases h2 : 96 ≤ (s + a) % 132
    · rw [hD a n h2 hn]
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = 96 - (s + a) % 132 :=
      ⟨(96 - (s + a) % 132).toNat, by omega⟩
    have h3 := hM a m (by omega)
    have h4 := hD (a + m) (n - m) (by push_cast; omega) (by push_cast; omega)
    rw [show a + m + (n - m) = a + n by omega] at h4
    omega
  have hB : ∀ a n : ℕ, (s + a) % 132 = 0 → n ≤ 132 →
      0 ≤ f (a + n) - f a ∧ (n = 132 → 11 ≤ f (a + n) - f a) := by
    intro a n ha hn
    by_cases h1 : n ≤ 96
    · have := hM a n (by omega)
      omega
    have h2 := h96 a ha
    have h3 := hD (a + 96) (n - 96) (by push_cast; omega) (by push_cast; omega)
    rw [show a + 96 + (n - 96) = a + n by omega] at h3
    omega
  have hP : ∀ a j : ℕ, (s + a) % 132 = 0 → f a + 11 * j ≤ f (a + 132 * j) := by
    intro a j ha
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := (hB (a + 132 * j) 132 (by push_cast; omega) le_rfl).2 rfl
      rw [show a + 132 * (j + 1) = a + 132 * j + 132 by ring]
      push_cast at ih ⊢
      omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (132 - (s + a) % 132) % 132 :=
    ⟨((132 - (s + a) % 132) % 132).toNat, by omega⟩
  by_cases hbc : b ≤ a + m
  · have h1 := hW a (b - a) (by omega)
    rw [show a + (b - a) = b by omega] at h1
    omega
  have h1 := hW a m (by omega)
  have hc : (s + ((a + m : ℕ) : ℤ)) % 132 = 0 := by push_cast; omega
  obtain ⟨j, r, hr, hjr⟩ : ∃ j r : ℕ, r < 132 ∧ b = a + m + 132 * j + r :=
    ⟨(b - (a + m)) / 132, (b - (a + m)) % 132, by omega, by omega⟩
  have h2 := hP (a + m) j hc
  have h3 := (hB (a + m + 132 * j) r (by push_cast; omega) hr.le).1
  rw [← hjr] at h3
  omega

/-- The bounds of `eq. step-moves` from the integer form of the count. -/
private lemma step_bounds (f : ℕ → ℤ) (t0 t t' : ℤ) (h0 : t0 ≤ t') (ht : t' ≤ t)
    (h : -36 ≤ f (t - t0).toNat - f (t' - t0).toNat ∧
      ((t - t0).toNat : ℤ) - (t' - t0).toNat - 696 ≤
        12 * (f (t - t0).toNat - f (t' - t0).toNat)) :
    -36 ≤ f (t - t0).toNat - f (t' - t0).toNat ∧
      ((t : ℝ) - t') / 12 - 58 ≤
        (f (t - t0).toNat : ℝ) - (f (t' - t0).toNat : ℝ) := by
  refine ⟨h.1, ?_⟩
  have h1 : t - t' - 696 ≤ 12 * (f (t - t0).toNat - f (t' - t0).toNat) := by
    have := h.2
    omega
  have h2 := (Int.cast_le (R := ℝ)).2 h1
  push_cast at h2
  linarith

private lemma step_ceil (u v : ℤ) : ⌈((u : ℝ) - v) / 40⌉ = -((v - u) / 40) := by
  rw [Int.ceil_eq_iff]
  have h1 : 40 * ((v - u) / 40) ≤ v - u := by omega
  have h2 : v - u < 40 * ((v - u) / 40) + 40 := by omega
  have h1' := (Int.cast_le (R := ℝ)).2 h1
  have h2' := (Int.cast_lt (R := ℝ)).2 h2
  push_cast at h1' h2' ⊢
  constructor <;> linarith

private lemma step_T (g : Pt 1 → ℤ) (z : Pt 1) :
    T g z = -3 * g z + g (z.1 - 1, z.2) +
      (g (z.1 - 1, z.2 + unit 0) + g (z.1 - 1, z.2 - unit 0)) := by
  unfold T nbr
  rw [Fin.sum_univ_one]
  norm_num

private lemma step_unit_add (x : Site 1) : (x + unit 0 : Site 1) 0 = x 0 + 1 := by
  simp [unit]

private lemma step_unit_sub (x : Site 1) : (x - unit 0 : Site 1) 0 = x 0 - 1 := by
  simp [unit]

theorem step_down (Y : Pt 1) (t0 X0 : ℤ) (_ht0 : 0 ≤ t0) :
    ∃ X : ℤ → ℤ, X t0 = X0 ∧
      (∀ t t' : ℤ, t0 ≤ t' → t' ≤ t →
        -36 ≤ X t - X t' ∧ ((t : ℝ) - t') / 12 - 58 ≤ (X t : ℝ) - X t') ∧
      ∀ g : Pt 1 → ℤ, (∀ z, g z = -⌈((z.2 0 : ℝ) - X z.1) / 40⌉) →
        ∀ z : Pt 1, t0 < z.1 → 0 ≤ T g z + shift Y eta0 z ∧ T g z + shift Y eta0 z ≤ 2 := by
  let mv : ℤ → ℤ → ℤ := fun t x =>
    if (t + Y.1) % 132 < 96 then
      (if step_eta ((t + Y.1) % 132) (x + 1 + Y.2 0) = 2 then 1 else 0)
    else -1
  let f : ℕ → ℤ := fun k => Nat.rec X0 (fun k x => x + mv (t0 + k + 1) x) k
  have hf : ∀ k : ℕ, f (k + 1) = f k + mv (t0 + k + 1) (f k) := fun _ => rfl
  set s : ℤ := t0 + 1 + Y.1 with hs
  have hph : ∀ k : ℕ, (t0 + k + 1 + Y.1) % 132 = (s + k) % 132 := fun k => by
    rw [hs]
    ring_nf
  have hup : ∀ k : ℕ, (s + k) % 132 < 96 → f k ≤ f (k + 1) := by
    intro k hk
    rw [hf]
    simp only [mv, hph, ite_eq_left hk]
    split_ifs <;> omega
  have hdown : ∀ k : ℕ, 96 ≤ (s + k) % 132 → f (k + 1) = f k - 1 := by
    intro k hk
    rw [hf]
    simp only [mv, hph, ite_eq_right (not_lt.2 hk)]
    ring
  have h96 : ∀ a : ℕ, (s + a) % 132 = 0 → f a + 47 ≤ f (a + 96) := by
    intro a ha
    have h1 : f (a + 0) + 6 ≤ f (a + 48) := by
      refine step_slow (fun n => f (a + n)) (1 + Y.2 0) fun n hn => ?_
      have hp : (s + ((a + n : ℕ) : ℤ)) % 132 = n := by push_cast; omega
      change f (a + n + 1) = f (a + n) + _
      rw [hf]
      simp only [mv, hph, hp, ite_eq_left (show (n : ℤ) < 96 by omega),
        step_eta_first (n : ℤ) _ (show (n : ℤ) < 48 by omega)]
      congr 1
      refine if_congr ?_ rfl rfl
      omega
    have h2 : f (a + 48 + 0) + 41 ≤ f (a + 48 + 48) := by
      refine step_fast (fun n => f (a + 48 + n)) (1 + Y.2 0 - 48) fun n hn => ?_
      have hp : (s + ((a + 48 + n : ℕ) : ℤ)) % 132 = 48 + n := by push_cast; omega
      change f (a + 48 + n + 1) = f (a + 48 + n) + _
      rw [hf]
      simp only [mv, hph, hp, ite_eq_left (show (48 : ℤ) + n < 96 by omega),
        step_eta_second (48 + (n : ℤ)) _ (show (48 : ℤ) ≤ 48 + n by omega)
          (show (48 : ℤ) + n < 96 by omega)]
      congr 1
      refine if_congr ?_ rfl rfl
      omega
    rw [add_zero] at h1 h2
    rw [show a + 96 = a + 48 + 48 by ring]
    omega
  refine ⟨fun t => f (t - t0).toNat, ?_, ?_, ?_⟩
  · change f (t0 - t0).toNat = X0
    rw [sub_self]
    rfl
  · intro t t' h0 ht
    exact step_bounds f t0 t t' h0 ht
      (step_count f s hup hdown h96 _ _ (Int.toNat_le_toNat (by omega)))
  · intro g hg z hz
    obtain ⟨k, hk⟩ : ∃ k : ℕ, z.1 = t0 + k + 1 := ⟨(z.1 - t0 - 1).toNat, by omega⟩
    have hg' : ∀ w : Pt 1, g w = (f (w.1 - t0).toNat - w.2 0) / 40 := fun w => by
      rw [hg, step_ceil, neg_neg]
    have e1 : (z.1 - t0).toNat = k + 1 := by omega
    have e2 : (z.1 - 1 - t0).toNat = k := by omega
    rw [step_T, hg' z, hg' (z.1 - 1, z.2), hg' (z.1 - 1, z.2 + unit 0),
      hg' (z.1 - 1, z.2 - unit 0), step_eta_shift]
    simp only [e1, e2, step_unit_add, step_unit_sub, hf, mv, ← hk]
    set p : ℤ := (z.1 + Y.1) % 132 with hp
    by_cases h : p < 96
    · have hb := step_eta_le p (z.2 0 + Y.2 0) h
      have hper : (f k - z.2 0 + 1) % 40 = 0 →
          step_eta p (z.2 0 + Y.2 0) = step_eta p (f k + 1 + Y.2 0) := fun h' =>
        step_eta_period _ _ _ (by omega)
      rw [ite_eq_left h]
      split_ifs <;> omega
    · rw [ite_eq_right h, step_eta_zero p _ (not_lt.1 h)]
      omega

theorem step_up (Y : Pt 1) (t0 X0 : ℤ) (_ht0 : 0 ≤ t0) :
    ∃ X : ℤ → ℤ, X t0 = X0 ∧
      (∀ t t' : ℤ, t0 ≤ t' → t' ≤ t →
        -36 ≤ X t' - X t ∧ ((t : ℝ) - t') / 12 - 58 ≤ (X t' : ℝ) - X t) ∧
      ∀ g : Pt 1 → ℤ, (∀ z, g z = ⌈((z.2 0 : ℝ) - X z.1) / 40⌉) →
        ∀ z : Pt 1, t0 < z.1 → 0 ≤ T g z + shift Y eta0 z ∧ T g z + shift Y eta0 z ≤ 2 := by
  -- `f` is minus the position of the step
  let mv : ℤ → ℤ → ℤ := fun t x =>
    if (t + Y.1) % 132 < 96 then
      (if step_eta ((t + Y.1) % 132) (-x + Y.2 0) = 2 then 1 else 0)
    else -1
  let f : ℕ → ℤ := fun k => Nat.rec (-X0) (fun k x => x + mv (t0 + k + 1) x) k
  have hf : ∀ k : ℕ, f (k + 1) = f k + mv (t0 + k + 1) (f k) := fun _ => rfl
  set s : ℤ := t0 + 1 + Y.1 with hs
  have hph : ∀ k : ℕ, (t0 + k + 1 + Y.1) % 132 = (s + k) % 132 := fun k => by
    rw [hs]
    ring_nf
  have hup : ∀ k : ℕ, (s + k) % 132 < 96 → f k ≤ f (k + 1) := by
    intro k hk
    rw [hf]
    simp only [mv, hph, ite_eq_left hk]
    split_ifs <;> omega
  have hdown : ∀ k : ℕ, 96 ≤ (s + k) % 132 → f (k + 1) = f k - 1 := by
    intro k hk
    rw [hf]
    simp only [mv, hph, ite_eq_right (not_lt.2 hk)]
    ring
  have h96 : ∀ a : ℕ, (s + a) % 132 = 0 → f a + 47 ≤ f (a + 96) := by
    intro a ha
    have h1 : f (a + 0) + 41 ≤ f (a + 48) := by
      refine step_fast (fun n => f (a + n)) (-Y.2 0) fun n hn => ?_
      have hp : (s + ((a + n : ℕ) : ℤ)) % 132 = n := by push_cast; omega
      change f (a + n + 1) = f (a + n) + _
      rw [hf]
      simp only [mv, hph, hp, ite_eq_left (show (n : ℤ) < 96 by omega),
        step_eta_first (n : ℤ) _ (show (n : ℤ) < 48 by omega)]
      congr 1
      refine if_congr ?_ rfl rfl
      omega
    have h2 : f (a + 48 + 0) + 6 ≤ f (a + 48 + 48) := by
      refine step_slow (fun n => f (a + 48 + n)) (48 - Y.2 0) fun n hn => ?_
      have hp : (s + ((a + 48 + n : ℕ) : ℤ)) % 132 = 48 + n := by push_cast; omega
      change f (a + 48 + n + 1) = f (a + 48 + n) + _
      rw [hf]
      simp only [mv, hph, hp, ite_eq_left (show (48 : ℤ) + n < 96 by omega),
        step_eta_second (48 + (n : ℤ)) _ (show (48 : ℤ) ≤ 48 + n by omega)
          (show (48 : ℤ) + n < 96 by omega)]
      congr 1
      refine if_congr ?_ rfl rfl
      omega
    rw [add_zero] at h1 h2
    rw [show a + 96 = a + 48 + 48 by ring]
    omega
  refine ⟨fun t => -f (t - t0).toNat, ?_, ?_, ?_⟩
  · change -f (t0 - t0).toNat = X0
    rw [sub_self]
    exact neg_neg X0
  · intro t t' h0 ht
    have h := step_bounds f t0 t t' h0 ht
      (step_count f s hup hdown h96 _ _ (Int.toNat_le_toNat (by omega)))
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro g hg z hz
    obtain ⟨k, hk⟩ : ∃ k : ℕ, z.1 = t0 + k + 1 := ⟨(z.1 - t0 - 1).toNat, by omega⟩
    have hg' : ∀ w : Pt 1, g w = -((-f (w.1 - t0).toNat - w.2 0) / 40) := fun w => by
      rw [hg, step_ceil]
    have e1 : (z.1 - t0).toNat = k + 1 := by omega
    have e2 : (z.1 - 1 - t0).toNat = k := by omega
    rw [step_T, hg' z, hg' (z.1 - 1, z.2), hg' (z.1 - 1, z.2 + unit 0),
      hg' (z.1 - 1, z.2 - unit 0), step_eta_shift]
    simp only [e1, e2, step_unit_add, step_unit_sub, hf, mv, ← hk]
    set p : ℤ := (z.1 + Y.1) % 132 with hp
    by_cases h : p < 96
    · have hb := step_eta_le p (z.2 0 + Y.2 0) h
      have hper : (-f k - z.2 0) % 40 = 0 →
          step_eta p (z.2 0 + Y.2 0) = step_eta p (-f k + Y.2 0) := fun h' =>
        step_eta_period _ _ _ (by omega)
      rw [ite_eq_left h]
      split_ifs <;> omega
    · rw [ite_eq_right h, step_eta_zero p _ (not_lt.1 h)]
      omega

end DirectedSandpile
