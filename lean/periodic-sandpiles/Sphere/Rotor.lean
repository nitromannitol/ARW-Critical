import Sphere.Base

/-!
# Cyclic sending
A finite legal run exists at every mass. Its full-cycle count satisfies
the Poisson identity with a bounded divergence error.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace Sphere

abbrev Counts := X → ℤ
def bit (p : ℤ) (i : I) : ℤ := if (idx i : ℤ) < p % 8 then 1 else 0
def sent (p : ℤ) (i : I) : ℤ := p / 8 + bit p i
def turns (F : Counts) : Counts := fun x => F x / 8
def inc (F : Counts) (x : X) : Counts := fun y => if y = x then F y + 1 else F y
def input (n : ℕ) (x : X) : ℤ := if x = 0 then n else 0
def incoming (F : Counts) (x : X) : ℤ := ∑ i : I, sent (F (x - dir i)) i
def height (n : ℕ) (F : Counts) (x : X) : ℤ := input n x + incoming F x - F x

inductive Run (n : ℕ) : Counts → Prop
  | zero : Run n 0
  | send {F} (r : Run n F) (x : X) (legal : 200 < height n F x) : Run n (inc F x)

structure Done (n : ℕ) (F : Counts) : Prop where
  run : Run n F
  stop : ∀ x, height n F x ≤ 200

variable {n : ℕ} {F G : Counts}

lemma idx_inj : Function.Injective idx := by
  intro i j
  exact (show ∀ i j : I, idx i = idx j → i = j by decide) i j

lemma index_exists (p : ℤ) : ∃ i : I, (idx i : ℤ) = p%8 := by
  have aux : ∀ r : Fin 8, ∃ i : I, idx i = r.val := by decide
  obtain ⟨i,hi⟩ := aux ⟨(p%8).toNat, by omega⟩
  refine ⟨i, ?_⟩
  simp at hi
  omega

lemma bit_bounds (p : ℤ) (i : I) : 0 ≤ bit p i ∧ bit p i ≤ 1 := by
  unfold bit
  split <;> omega

lemma sent_mono (i : I) : Monotone (fun p => sent p i) := by
  intro p r h
  simp only [sent, bit]
  split <;> split <;> omega

lemma sent_step {p : ℤ} {i : I} (hi : (idx i : ℤ) = p%8) (j : I) :
    sent (p+1) j = sent p j + (if j = i then 1 else 0) := by
  have := idx_lt j
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl]
    unfold sent bit
    split <;> split <;> omega
  · rw [if_neg hj]
    have hn := idx_inj.ne hj
    unfold sent bit
    split <;> split <;> omega

@[simp] lemma sent_zero (i : I) : sent 0 i = 0 := by simp [sent, bit]

lemma sent_total (p : ℤ) : (∑ i : I, sent p i) = p := by
  have step (r : ℤ) : (∑ j : I, sent (r+1) j) = (∑ j : I, sent r j) + 1 := by
    obtain ⟨i,h⟩ := index_exists r
    simp_rw [sent_step h, sum_add_distrib]
    simp
  induction p using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have h := step (-(i:ℤ)-1)
    rw [sub_add_cancel, ih] at h
    omega

lemma bit_total (p : ℤ) : (∑ i : I, bit p i) = p%8 := by
  have h := sent_total p
  simp [sent, sum_add_distrib] at h
  omega

lemma incoming_mono (h : ∀ x, F x ≤ G x) (x : X) : incoming F x ≤ incoming G x :=
  sum_le_sum fun i _ => sent_mono i (h _)

lemma inc_mono (F : Counts) (x y : X) : F y ≤ inc F x y := by
  unfold inc
  split <;> omega

@[simp] lemma inc_self (F : Counts) (x : X) : inc F x x = F x + 1 := by simp [inc]

lemma Run.nn (r : Run n F) (x : X) : 0 ≤ F x := by
  induction r with
  | zero => simp
  | send _ y _ ih => exact ih.trans (inc_mono _ y x)

lemma Run.retained (r : Run n F) (x : X) (pos : 0 < F x) : 200 ≤ height n F x := by
  induction r with
  | zero => simp at pos
  | @send F _ y h ih =>
    have him := incoming_mono (inc_mono F y) x
    by_cases hx : x = y
    · subst y
      unfold height at h ⊢
      rw [inc_self]
      omega
    · have eq : inc F y x = F x := if_neg hx
      rw [eq] at pos
      specialize ih pos
      unfold height at ih ⊢
      rw [eq]
      omega

lemma Run.bound (r : Run n F) (ng : ∀ x, 0 ≤ G x)
    (cap : ∀ x, height n G x ≤ 200) : ∀ x, F x ≤ G x := by
  induction r with
  | zero => exact ng
  | @send F _ x h ih =>
    intro y
    by_cases e : y = x
    · subst y
      have hu := incoming_mono ih x
      specialize cap x
      unfold height at h cap
      rw [inc_self]
      omega
    · rw [show inc F x y = F y from if_neg e]
      exact ih _

def err (F : Counts) (x : X) : ℤ := ∑ i : I, (bit (F x) i - bit (F (x-dir i)) i)

lemma err_bounds (F : Counts) (x : X) : -8 ≤ err F x ∧ err F x ≤ 8 := by
  have l : (∑ _i : I, (-1:ℤ)) ≤ err F x := by
    apply sum_le_sum
    intro i _
    have := bit_bounds (F x) i
    have := bit_bounds (F (x-dir i)) i
    omega
  have u : err F x ≤ (∑ _i : I, (1:ℤ)) := by
    apply sum_le_sum
    intro i _
    have := bit_bounds (F x) i
    have := bit_bounds (F (x-dir i)) i
    omega
  simpa using And.intro l u

theorem rotor_identity (n : ℕ) (F : Counts) (x : X) :
    lap (turns F) x = height n F x - input n x + err F x := by
  have e : (∑ i : I, turns F (x+dir i)) = ∑ i : I, turns F (x-dir i) := by
    apply Fintype.sum_equiv (⟨opp, opp, opp_opp, opp_opp⟩ : I ≃ I)
    intro i
    simp
  rw [lap_eq, e]
  unfold err height incoming
  simp only [sum_sub_distrib, bit_total, sent, sum_add_distrib, turns, nsmul_eq_mul]
  norm_num
  omega

lemma Done.retained (d : Done n F) (x : X) (h : 0 < F x) : height n F x = 200 :=
  (d.stop x).antisymm (d.run.retained x h)

lemma Done.lap_le (d : Done n F) (x : X) : lap (turns F) x ≤ 208 := by
  rw [rotor_identity n]
  have := d.stop x
  have := err_bounds F x
  unfold input
  split <;> omega

lemma Done.growth (d : Done n F) (x : X) (h : 0 < F x) (hx : x ≠ 0) :
    ∃ i, turns F x < turns F (x+dir i) := by
  by_contra! hn
  have up : lap (turns F) x ≤ 0 := sum_nonpos fun i _ => sub_nonpos.mpr (hn i)
  rw [rotor_identity n, d.retained x h, input, if_neg hx] at up
  have := err_bounds F x
  omega

lemma Run.turns_nn (r : Run n F) (x : X) : 0 ≤ turns F x := by
  have := r.nn x
  unfold turns
  omega

/-- If a family of nonnegative integer functions contains zero and admits a
finitely supported upper bound, it has a maximal member. -/
lemma maximal_under {V : Type} {P : (V → ℤ) → Prop} (z : P 0)
    (b : V → ℤ) (s : Finset V) (hb : ∀ x, x ∉ s → b x = 0)
    (bd : ∀ f, P f → ∀ x, 0 ≤ f x ∧ f x ≤ b x) :
    ∃ f, P f ∧ ∀ g, P g → (∀ x, f x ≤ g x) → ∀ x, g x ≤ f x := by
  let Q (a : ℤ) := ∃ f, P f ∧ ∑ x ∈ s, f x = a
  have B : ∃ m, ∀ a, Q a → a ≤ m := by
    refine ⟨∑ x ∈ s, b x, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact sum_le_sum fun x _ => (bd f hf x).2
  obtain ⟨_,⟨f,hf,rfl⟩,maximal⟩ := Int.exists_greatest_of_bdd B ⟨_,0,z,rfl⟩
  refine ⟨f,hf,?_⟩
  intro g hg hle x
  by_contra! h
  have mem : x ∈ s := by
    by_contra a
    have := bd f hf x
    have := bd g hg x
    specialize hb x a
    omega
  exact (sum_lt_sum (s := s) (fun j _ => hle j) ⟨x,mem,h⟩).not_ge
    (maximal _ ⟨g,hg,rfl⟩)

def tent (n : ℕ) (x : X) : ℤ := (max ((n:ℤ) - tax x) 0)^2

lemma tent_out (n : ℕ) (x : X) (hx : x ∉ cube n) : tent n x = 0 := by
  have h : (n:ℤ) < tax x := by
    by_contra! e
    exact hx (mem_cube.mpr fun j => (tax_coord x j).trans e)
  simp [tent, max_eq_right (sub_nonpos.mpr h.le)]

private lemma tent_pair (a z : ℤ) :
    (max (a - (|z - 1| - |z|)) 0)^2 + (max (a - (|z + 1| - |z|)) 0)^2
    - 2 * (max a 0)^2 ≤ 2 := by
  have line (t : ℤ) :
      (max (t-1) 0)^2 + (max (t+1) 0)^2 - 2 * (max t 0)^2 ≤ 2 := by
    by_cases h : 1 ≤ t
    · rw [max_eq_left (by omega : 0 ≤ t-1), max_eq_left (by omega : 0 ≤ t+1),
          max_eq_left (by omega : 0 ≤ t)]
      nlinarith
    · by_cases e : t = 0
      · norm_num [e]
      rw [max_eq_right (by omega : t-1 ≤ 0), max_eq_right (by omega : t+1 ≤ 0),
          max_eq_right (by omega : t ≤ 0)]
      norm_num
  rcases lt_trichotomy z 0 with h | h | h
  · rw [abs_of_nonpos (by omega : z-1 ≤ 0), abs_of_nonpos (by omega : z+1 ≤ 0),
        abs_of_neg h, show -(z-1) - -z = 1 by ring, show -(z+1) - -z = -1 by ring,
        sub_neg_eq_add]
    exact line a
  · subst z
    have mono : max (a-1) 0 ≤ max (a+1) 0 := by omega
    norm_num
    nlinarith [line a, show 0 ≤ max (a-1) 0 by omega]
  · rw [abs_of_nonneg (by omega : 0 ≤ z-1), abs_of_nonneg (by omega : 0 ≤ z+1),
        abs_of_pos h, show z-1-z = -1 by ring, show z+1-z = 1 by ring, sub_neg_eq_add,
        add_comm]
    exact line a

lemma tent_lap (n : ℕ) (x : X) : lap (tent n) x ≤ 8 := by
  rw [lap_pair]
  calc
    _ ≤ ∑ _j : Fin 4, (2:ℤ) := by
      apply sum_le_sum
      intro j _
      unfold tent
      rw [tax_step, tax_step, ← sub_sub, ← sub_sub]
      simpa [sub_eq_add_neg, two_mul] using tent_pair (n - tax x) (x j)
    _ = 8 := by norm_num

lemma tent_origin (n : ℕ) : (n:ℤ) + lap (tent n) 0 ≤ 8 := by
  have h (i : I) : tax ((0:X)+dir i) = 1 := by
    rw [tax_step]
    cases i.2 <;> simp [tax]
  rw [lap_eq]
  simp_rw [tent, h]
  simp [tax]
  rcases n with _|n
  · norm_num
  · push_cast
    rw [show (n:ℤ)+1-1 = n by ring, max_eq_left (by omega : 0 ≤ (n:ℤ))]
    nlinarith

lemma rotor_cap (n : ℕ) (x : X) : height n (fun z => 8 * tent n z) x ≤ 200 := by
  have hc (z : X) : turns (fun w => 8 * tent n w) z = tent n z := by simp [turns]
  have he : err (fun z => 8 * tent n z) x = 0 := by simp [err, bit]
  have eq := rotor_identity n (fun z => 8 * tent n z) x
  rw [he, funext hc] at eq
  by_cases h : x = 0
  · subst x
    have := tent_origin n
    simp only [input, if_true] at eq
    omega
  · have := tent_lap n x
    rw [input, if_neg h] at eq
    omega

lemma Run.cap (r : Run n F) (x : X) : F x ≤ 8 * tent n x :=
  r.bound (G := fun z => 8 * tent n z)
    (fun z => mul_nonneg (by decide) (sq_nonneg _)) (rotor_cap n) x

lemma Run.finite (r : Run n F) : {x | 0 < F x}.Finite := by
  apply (cube n).finite_toSet.subset
  intro x hx
  change 0 < F x at hx
  change x ∈ cube n
  by_contra h
  have he := r.cap x
  rw [tent_out n x h] at he
  omega

theorem done_exists (n : ℕ) : ∃ F, Done n F := by
  obtain ⟨F,r,top⟩ := maximal_under (Run.zero (n := n)) (fun x => 8*tent n x)
    (cube n) (fun x h => by simp [tent_out n x h]) (fun _ r x => ⟨r.nn x, r.cap x⟩)
  refine ⟨F,r,?_⟩
  intro x
  by_contra! h
  have e := top _ (r.send x h) (inc_mono F x) x
  rw [inc_self] at e
  omega

end Sphere
