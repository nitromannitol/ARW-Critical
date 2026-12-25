import StoredChipsGroups.Claims

/-!
Least action for the groups of `q` chips read from given lists of directions. The number of
topplings made along the lists stays below every vector of topplings that leaves all sites stable,
and the run uses exactly the first `a * N i` directions of the site `i`.
-/

namespace StoredChips.Groups

open HeightStacks
open StoredChips (neighbour)

variable {d : ℕ} {V : Finset (Site d)}

/-- The chips at every site after `n i` topplings at every site `i`. -/
private def after (q a : ℕ) (e : V → ℕ → Fin d × Bool) (m n : V → ℕ) : V → ℕ :=
  fun x => m x + q * arrN e (fun j => a * n j) x - q * a * n x

private lemma after_apply (q a : ℕ) (e : V → ℕ → Fin d × Bool) (m n : V → ℕ) (x : V) :
    after q a e m n x = m x + q * arrN e (fun j => a * n j) x - q * a * n x :=
  rfl

/-- The directions not yet used after `n` topplings. -/
private def rest (a : ℕ) (e : V → ℕ → Fin d × Bool) (n : V → ℕ) : V → ℕ → Fin d × Bool :=
  fun j k => e j (a * n j + k)

/-- One more toppling at `i` uses the next `a` directions of `i`. -/
private lemma arrN_topple (a : ℕ) (e : V → ℕ → Fin d × Bool) (n : V → ℕ) (i x : V) :
    arrN e (fun j => a * (n + Pi.single i 1 : V → ℕ) j) x = arrN e (fun j => a * n j) x
      + (Finset.univ.filter fun k : Fin a =>
          neighbour (i : Site d) (rest a e n i k) = (x : Site d)).card := by
  have h : (fun j => a * (n + Pi.single i 1 : V → ℕ) j)
      = (fun j => a * n j) + Pi.single i a := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [mul_add]
    · simp [hj]
  rw [h, arrN_add_single]
  rfl

/-- The run from the state after `n` topplings stays below every stabilizing vector, and it is
either stable at the end or has made `t` further topplings. -/
private lemma run_below (q a : ℕ) (e : V → ℕ → Fin d × Bool) (m : V → ℕ) (t : ℕ) :
    ∀ n : V → ℕ, (∀ x, q * a * n x ≤ m x + q * arrN e (fun j => a * n j) x) →
      (∀ M : V → ℕ, (∀ i, m i + q * arrN e (fun j => a * M j) i < q * a * (M i + 1)) → n ≤ M) →
      ∃ n' : V → ℕ, (∀ x, q * a * n' x ≤ m x + q * arrN e (fun j => a * n' j) x) ∧
        (∀ M : V → ℕ,
          (∀ i, m i + q * arrN e (fun j => a * M j) i < q * a * (M i + 1)) → n' ≤ M) ∧
        gfwd q a t (after q a e m n) (rest a e n) = after q a e m n' ∧
        ((∀ x, after q a e m n' x < q * a) ∨ ∑ j, n j + t ≤ ∑ j, n' j) := by
  induction t with
  | zero => exact fun n hf hb => ⟨n, hf, hb, rfl, Or.inr le_rfl⟩
  | succ t ih =>
    intro n hf hb
    by_cases h : ∃ i, q * a ≤ after q a e m n i
    swap
    · refine ⟨n, hf, hb, ?_, Or.inl fun x => not_le.1 fun hx => h ⟨x, hx⟩⟩
      rw [gfwd]
      exact dite_eq_right h
    obtain ⟨i, hi⟩ : ∃ i, i = h.choose := ⟨_, rfl⟩
    have hu : q * a ≤ after q a e m n i := hi ▸ h.choose_spec
    have hu' : q * a * (n i + 1) ≤ m i + q * arrN e (fun j => a * n j) i := by
      have := hf i
      simp only [after] at hu
      rw [mul_add, mul_one]
      omega
    obtain ⟨n1, hn1⟩ : ∃ n1 : V → ℕ, n1 = n + Pi.single i 1 := ⟨_, rfl⟩
    have hn1i : n1 i = n i + 1 := by simp [hn1]
    have hn1x : ∀ x, x ≠ i → n1 x = n x := fun x hx => by simp [hn1, hx]
    have harr : ∀ x, arrN e (fun j => a * n1 j) x = arrN e (fun j => a * n j) x
        + (Finset.univ.filter fun k : Fin a =>
            neighbour (i : Site d) (rest a e n i k) = (x : Site d)).card := fun x => by
      rw [hn1]
      exact arrN_topple a e n i x
    have htop : topple q a (after q a e m n) i (fun k => rest a e n i k) = after q a e m n1 := by
      funext x
      have := hf x
      simp only [topple]
      rcases eq_or_ne x i with rfl | hx
      · rw [Function.update_self, after_apply, after_apply, harr x, mul_add q, hn1i,
          mul_add (q * a), mul_one]
        rw [mul_add, mul_one] at hu'
        omega
      · rw [Function.update_of_ne hx, after_apply, after_apply, harr x, mul_add q, hn1x x hx]
        omega
    have hrest : Function.update (rest a e n) i (fun k => rest a e n i (k + a))
        = rest a e n1 := by
      funext j k
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, rest, hn1i]
        exact congrArg _ (by ring)
      · simp only [Function.update_of_ne hj, rest, hn1x j hj]
    have hstep : gfwd q a (t + 1) (after q a e m n) (rest a e n)
        = gfwd q a t (after q a e m n1) (rest a e n1) := by
      rw [gfwd]
      refine (dite_eq_left h).trans ?_
      rw [← hi, htop, hrest]
    have hf1 : ∀ x, q * a * n1 x ≤ m x + q * arrN e (fun j => a * n1 j) x := by
      intro x
      have := hf x
      rw [harr x, mul_add q]
      rcases eq_or_ne x i with rfl | hx
      · rw [hn1i]
        exact hu'.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      · rw [hn1x x hx]
        omega
    have hb1 : ∀ M : V → ℕ,
        (∀ i, m i + q * arrN e (fun j => a * M j) i < q * a * (M i + 1)) → n1 ≤ M := by
      intro M hM x
      have h1 := hb M hM
      rcases eq_or_ne x i with rfl | hx
      · have mono := arrN_mono e (c := fun j => a * n j) (c' := fun j => a * M j)
          (fun j => Nat.mul_le_mul_left a (h1 j)) x
        have h2 : q * a * (n x + 1) < q * a * (M x + 1) :=
          (hu'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left q mono) _)).trans_lt (hM x)
        have h3 : n x + 1 < M x + 1 := Nat.lt_of_mul_lt_mul_left h2
        rw [hn1i]
        exact Nat.le_of_lt_succ h3
      · rw [hn1x x hx]
        exact h1 x
    obtain ⟨n', h1, h2, h3, h4⟩ := ih n1 hf1 hb1
    refine ⟨n', h1, h2, hstep.trans h3, h4.imp_right fun hs => ?_⟩
    have : ∑ j, n1 j = ∑ j, n j + 1 := by
      rw [hn1]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
    omega

theorem leastAction : LeastAction := by
  intro q a d _ _ V e m y hy
  have h0 : after q a e m 0 = m := by
    funext x
    simp [after, arrN]
  have r0 : rest a e 0 = e := by
    funext j k
    simp [rest]
  have key : ∀ t, ∃ n : V → ℕ, (∀ x, q * a * n x ≤ m x + q * arrN e (fun j => a * n j) x) ∧
      (∀ M : V → ℕ,
        (∀ i, m i + q * arrN e (fun j => a * M j) i < q * a * (M i + 1)) → n ≤ M) ∧
      gfwd q a t m e = after q a e m n ∧
      ((∀ x, after q a e m n x < q * a) ∨ t ≤ ∑ j, n j) := by
    intro t
    obtain ⟨n, h1, h2, h3, h4⟩ := run_below q a e m t 0 (fun x => by simp)
      (fun M _ j => Nat.zero_le _)
    rw [h0, r0] at h3
    exact ⟨n, h1, h2, h3, h4.imp_right fun h => (Nat.le_add_left _ _).trans h⟩
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, h1, h2, h3, -⟩ := key t
    have heq : ∀ i, y i + q * a * n i = m i + q * arrN e (fun j => a * n j) i := by
      intro i
      have h5 := congrFun (ht.symm.trans h3) i
      have := h1 i
      simp only [after] at h5
      omega
    refine ⟨n, ⟨fun i => ?_, fun M hM => h2 M hM⟩, heq⟩
    have := heq i
    have := hy i
    rw [mul_add, mul_one]
    omega
  · rintro ⟨N, ⟨hN, hleast⟩, heq⟩
    obtain ⟨n, h1, h2, h3, h4⟩ := key (∑ j, N j + 1)
    have hnN : n ≤ N := h2 N hN
    have hst : ∀ x, after q a e m n x < q * a := h4.resolve_right fun h => by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hnN j
      omega
    have hn : ∀ i, m i + q * arrN e (fun j => a * n j) i < q * a * (n i + 1) := by
      intro i
      have h5 := hst i
      have := h1 i
      simp only [after] at h5
      rw [mul_add, mul_one]
      omega
    obtain rfl := le_antisymm hnN (hleast hn)
    refine ⟨_, h3.trans (funext fun i => ?_)⟩
    have := heq i
    simp only [after]
    omega

end StoredChips.Groups
