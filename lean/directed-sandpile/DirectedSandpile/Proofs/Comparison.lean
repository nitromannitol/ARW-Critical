/-
Proves comparison, dirichlet.
-/
import DirectedSandpile.Defs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The sum of the values of `f` at the `2d + 1` parents of `z`. -/
private def psum (f : Pt d → ℤ) (z : Pt d) : ℤ :=
  f (z.1 - 1, z.2) + nbr (fun y => f (z.1 - 1, y)) z.2

/-- The operator `T` is the sum over the parents minus `2d + 1` times the value. -/
private theorem T_eq (f : Pt d → ℤ) (z : Pt d) : T f z = -(2 * (d : ℤ) + 1) * f z + psum f z := by
  unfold T psum
  ring

/-- Every parent lies one step earlier in time. -/
private theorem parents_fst {z w : Pt d} (h : w ∈ parents z) : w.1 = z.1 - 1 := by
  simp only [parents, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at h
  rcases h with rfl | ⟨i, rfl | rfl⟩ <;> rfl

/-- The parent sum is monotone in the values at the parents. -/
private theorem psum_mono {f f' : Pt d → ℤ} {z : Pt d} (h : ∀ w ∈ parents z, f w ≤ f' w) :
    psum f z ≤ psum f' z := by
  simp only [psum, nbr]
  refine add_le_add (h _ (Finset.mem_insert_self _ _)) (Finset.sum_le_sum fun i _ => ?_)
  refine add_le_add (h _ ?_) (h _ ?_)
  · exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

/-- The parent sum depends only on the values at the previous time. -/
private theorem psum_congr {f f' : Pt d → ℤ} {z : Pt d}
    (h : ∀ y, f (z.1 - 1, y) = f' (z.1 - 1, y)) : psum f z = psum f' z := by
  simp only [psum, h]

/-- Lemma comparison (i): on a set whose times are bounded below, a subsolution lies below a
supersolution as soon as it does so at the parents outside the set. -/
theorem comparison (A : Set (Pt d)) (t0 : ℤ) (hA : ∀ z ∈ A, t0 ≤ z.1) (ζ u v : Pt d → ℤ)
    (hu : ∀ z ∈ A, 0 ≤ T u z + ζ z) (hv : ∀ z ∈ A, T v z + ζ z ≤ 2 * (d : ℤ))
    (hb : ∀ z ∈ A, ∀ w ∈ parents z, w ∉ A → u w ≤ v w) : ∀ z ∈ A, u z ≤ v z := by
  -- Induction on the number of time steps after `t0`.
  have key : ∀ n : ℕ, ∀ z ∈ A, z.1 < t0 + n → u z ≤ v z := by
    intro n
    induction n with
    | zero =>
      intro z hz hlt
      have := hA z hz
      omega
    | succ n ih =>
      intro z hz hlt
      have hS : psum u z ≤ psum v z := by
        refine psum_mono fun w hw => ?_
        by_cases hwA : w ∈ A
        · refine ih w hwA ?_
          rw [parents_fst hw]
          omega
        · exact hb z hz w hw hwA
      have h1 := hu z hz
      have h2 := hv z hz
      rw [T_eq] at h1 h2
      by_contra hne
      have h3 : 1 ≤ u z - v z := by omega
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℤ) ≤ 2 * (d : ℤ) + 1)
      nlinarith
  intro z hz
  exact key ((z.1 - t0).toNat + 1) z hz (by omega)

/-- One step of the time recursion: inside `A` the floor of the average over the parents
(shifted by `ζ`), outside `A` the boundary values `g`. -/
private def step (A : Finset (Pt d)) (ζ g f : Pt d → ℤ) (z : Pt d) : ℤ :=
  if z ∈ A then (psum f z + ζ z) / (2 * (d : ℤ) + 1) else g z

/-- The iterates of the step, starting from `g`. -/
private def iter (A : Finset (Pt d)) (ζ g : Pt d → ℤ) : ℕ → Pt d → ℤ
  | 0 => g
  | n + 1 => step A ζ g (iter A ζ g n)

/-- Outside `A` every iterate equals `g`. -/
private theorem iter_out (A : Finset (Pt d)) (ζ g : Pt d → ℤ) (n : ℕ) {z : Pt d} (hz : z ∉ A) :
    iter A ζ g n z = g z := by
  cases n with
  | zero => rfl
  | succ n => simp only [iter, step, hz, ↓reduceIte]

/-- After `k` steps the iterates no longer change at times before `t0 + k`. -/
private theorem iter_agree (A : Finset (Pt d)) (ζ g : Pt d → ℤ) (t0 : ℤ)
    (hA : ∀ z ∈ A, t0 ≤ z.1) (k : ℕ) :
    ∀ n m, k ≤ n → k ≤ m → ∀ z : Pt d, z.1 < t0 + k → iter A ζ g n z = iter A ζ g m z := by
  induction k with
  | zero =>
    intro n m _ _ z hz
    have hzA : z ∉ A := fun h => by have := hA z h; omega
    rw [iter_out A ζ g n hzA, iter_out A ζ g m hzA]
  | succ k ih =>
    intro n m hn hm z hz
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hzA : z ∈ A
    · simp only [iter, step, hzA, ↓reduceIte]
      rw [psum_congr (f := iter A ζ g n') (f' := iter A ζ g m')
        (fun y => ih n' m' (by omega) (by omega) (z.1 - 1, y)
          (by show z.1 - 1 < t0 + (k : ℤ); omega))]
    · rw [iter_out A ζ g _ hzA, iter_out A ζ g _ hzA]

/-- The floor of the average gives `0 ≤ T f + ζ ≤ 2d`. -/
private theorem T_floor (f ζ : Pt d → ℤ) (z : Pt d)
    (h : f z = (psum f z + ζ z) / (2 * (d : ℤ) + 1)) :
    0 ≤ T f z + ζ z ∧ T f z + ζ z ≤ 2 * (d : ℤ) := by
  have hk : (0 : ℤ) < 2 * (d : ℤ) + 1 := by positivity
  have h1 := Int.mul_ediv_add_emod (psum f z + ζ z) (2 * (d : ℤ) + 1)
  have h2 := Int.emod_nonneg (psum f z + ζ z) hk.ne'
  have h3 := Int.emod_lt_of_pos (psum f z + ζ z) hk
  have e : T f z + ζ z = (psum f z + ζ z) % (2 * (d : ℤ) + 1) := by
    rw [T_eq, h]
    linear_combination -h1
  rw [e]
  constructor
  · exact h2
  · linarith

/-- Lemma comparison (iv), existence: for a finite set there is a function with the given values
outside the set which is both a subsolution and a supersolution in it. -/
theorem dirichlet (A : Finset (Pt d)) (ζ g : Pt d → ℤ) :
    ∃ f : Pt d → ℤ, (∀ w, w ∉ A → f w = g w) ∧ Subsol A ζ f ∧ Supersol A ζ f := by
  obtain ⟨t1, ht1⟩ := (A.image Prod.fst).bddAbove
  obtain ⟨s, hs⟩ := (A.image fun z : Pt d => -z.1).bddAbove
  have hup : ∀ z ∈ A, z.1 ≤ t1 := fun z hz =>
    ht1 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
  have hlow : ∀ z ∈ A, -s ≤ z.1 := fun z hz => by
    have : -z.1 ≤ s := hs (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun z : Pt d => -z.1) hz))
    omega
  set N : ℕ := (t1 + s + 1).toNat with hN
  have hNle := Int.self_le_toNat (t1 + s + 1)
  have hfix : ∀ z ∈ A, iter A ζ g N z =
      (psum (iter A ζ g N) z + ζ z) / (2 * (d : ℤ) + 1) := by
    intro z hz
    have hlt : z.1 < -s + (N : ℤ) := by
      have := hup z hz
      rw [hN]
      omega
    rw [iter_agree A ζ g (-s) hlow N N (N + 1) le_rfl (by omega) z hlt]
    simp only [iter, step, hz, ↓reduceIte]
  refine ⟨iter A ζ g N, fun w hw => iter_out A ζ g N hw, fun z hz => ?_, fun z hz => ?_⟩
  · exact (T_floor _ ζ z (hfix z hz)).1
  · exact (T_floor _ ζ z (hfix z hz)).2

end DirectedSandpile
