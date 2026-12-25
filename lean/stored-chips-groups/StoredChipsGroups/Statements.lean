import StoredChips.Statements

/-!
Groups of `q` chips that jump together: the definitions and the two theorems, over the statements of
the density theorem (`StoredChips.Statements`) and Mathlib.

A site holds a number of chips. A site with at least `q a` chips topples: it sends `a` groups of `q`
chips, each group to its own uniform nearest neighbour, all chips of one group together. On a finite
set `V` a chip that leaves `V` is lost. "The cyclic rule of `a`" is the rule of the density theorem
in which the height of a site goes `0, 1, ..., a - 1, 0` and `a` chips jump at the last step: the
usual model with threshold `a`.

"S l." is a line of the text `stored-chips.tex` (Theorem 7.1, S l.429-444), "M l." a line of the
text `markov-windows.tex`. Of Theorem 7.1 the two theorems have the stationary law, the mean and the
variance. The pile from one site and the threshold for Poisson input are not here. Everything is
stated for every `q ≥ 1`, every `a ≥ 2` and every `d ≥ 1`; the text has `q ≥ 2` (S l.427), and
`q = 1` is the usual model.
-/

open scoped ENNReal

namespace StoredChips.Groups

variable {d : ℕ}

/-! ### Topplings and stabilization (S l.427) -/

/-- The configuration `η` after the site `i` has toppled with the directions `e 0, ..., e (a-1)`:
`i` loses `q a` chips and, for every `k`, the neighbour of `i` in the direction `e k` gets `q`
chips. A group that leaves `V` is lost. (S l.427) -/
def topple (q a : ℕ) {V : Finset (Site d)} (η : V → ℕ) (i : V) (e : Fin a → Fin d × Bool) : V → ℕ :=
  fun x => Function.update η i (η i - q * a) x
    + q * (Finset.univ.filter fun k : Fin a => neighbour (i : Site d) (e k) = (x : Site d)).card

/-- One step of stabilization: if some site has at least `q a` chips, one such site topples, with
directions uniform among all `(2 d) ^ a` choices. The site is a fixed function of the
configuration. A stable configuration does not change. (S l.427) -/
noncomputable def step [NeZero d] (q a : ℕ) {V : Finset (Site d)} (η : V → ℕ) : PMF (V → ℕ) :=
  open Classical in
  if h : ∃ i, q * a ≤ η i then
    (PMF.uniformOfFintype (Fin a → Fin d × Bool)).map (topple q a η h.choose)
  else PMF.pure η

/-- The configuration after `t` steps of stabilization. -/
noncomputable def run [NeZero d] (q a : ℕ) {V : Finset (Site d)} : ℕ → (V → ℕ) → PMF (V → ℕ)
  | 0, η => PMF.pure η
  | t + 1, η => (step q a η).bind (run q a t)

/-- The probability that the stabilization of `m` ends at the stable configuration `y`: the supremum
over `t` of the probability to be at `y` after `t` steps. -/
noncomputable def ends [NeZero d] (q a : ℕ) {V : Finset (Site d)} (m y : V → ℕ) : ℝ :=
  ⨆ t : ℕ, (run q a t m y).toReal

/-! ### The driven chain and its stationary laws (S l.431) -/

/-- A stable configuration: fewer than `q a` chips at every site of `V`. -/
abbrev Stable (q a : ℕ) (V : Finset (Site d)) := V → Fin (q * a)

/-- The numbers of chips of a stable configuration, as natural numbers. -/
def val {n : ℕ} {V : Finset (Site d)} (x : V → Fin n) : V → ℕ := fun i => (x i : ℕ)

/-- One step of the driven chain, on weights of stable configurations: one chip is added at a
uniform site of `V` and the configuration is stabilized. -/
noncomputable def driven [NeZero d] {q a : ℕ} {V : Finset (Site d)} (p : Stable q a V → ℝ) :
    Stable q a V → ℝ :=
  fun y => (∑ i : V, ∑ x, p x * ends q a (val x + Pi.single i 1) (val y)) / (V.card : ℝ)

/-- `p` is a stationary law of the driven chain of the groups on `V`. -/
def IsStationary [NeZero d] {q a : ℕ} {V : Finset (Site d)} (p : Stable q a V → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven p = p

/-! ### The cyclic rule of `a` -/

/-- The cyclic rule of `a`: the largest height is `a - 1`; on a chip the height `h` goes to `h + 1`,
and `a - 1` goes to `0` (addition in `Fin a`), so that `a` chips jump. -/
noncomputable def cyc (a : ℕ) (ha : 2 ≤ a) : Rule where
  B := a - 1
  one_le := by omega
  K h := PMF.pure (h + 1)
  jump h k hk := by
    have h1 : k = h + 1 := by
      by_contra hne
      exact hk (by simp [PMF.pure_apply, hne])
    rw [h1, Fin.val_add]
    exact (Nat.mod_le _ _).trans
      (Nat.add_le_add_left (by rw [Fin.val_one']; exact Nat.mod_le _ _) _)
  irreducible h k := by
    have down : ∀ x : Fin (a - 1 + 1),
        Relation.ReflTransGen (fun x y => (PMF.pure (x + 1) : PMF _) y ≠ 0) x 0 := by
      intro x
      induction x using Fin.reverseInduction with
      | last => exact Relation.ReflTransGen.single (by simp [PMF.pure_apply, Fin.last_add_one])
      | cast i ih =>
        exact Relation.ReflTransGen.head (by simp [PMF.pure_apply, Fin.coeSucc_eq_succ]) ih
    have up : ∀ x : Fin (a - 1 + 1),
        Relation.ReflTransGen (fun x y => (PMF.pure (x + 1) : PMF _) y ≠ 0) 0 x := by
      intro x
      induction x using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ i ih => exact ih.tail (by simp [PMF.pure_apply, Fin.coeSucc_eq_succ])
    exact (down h).trans (up k)

/-! ### The configurations `q η + ξ` (S l.431-434) -/

/-- The configuration `q η + ξ`, for heights `η` of the cyclic rule and remainders `ξ < q`. -/
def join {q a : ℕ} (ha : 2 ≤ a) {V : Finset (Site d)} (η : Heights (cyc a ha) V) (ξ : V → Fin q) :
    Stable q a V :=
  fun i => ⟨q * (η i : ℕ) + (ξ i : ℕ), by
    have h0 : (η i : ℕ) < a - 1 + 1 := (η i).isLt
    have h2 : q * ((η i : ℕ) + 1) ≤ q * a := Nat.mul_le_mul_left q (by omega)
    rw [Nat.mul_add, mul_one] at h2
    have h3 := (ξ i).isLt
    omega⟩

/-- `p` is the law of `q η + ξ` with `η` of weights `p0` and independent uniform remainders:
`p (q η + ξ) = p0 η / q ^ |V|`. (S l.431-434) -/
def IsProduct {q a : ℕ} (ha : 2 ≤ a) {V : Finset (Site d)} (p0 : Heights (cyc a ha) V → ℝ)
    (p : Stable q a V → ℝ) : Prop :=
  ∀ (η : Heights (cyc a ha) V) (ξ : V → Fin q), p (join ha η ξ) = p0 η / (q : ℝ) ^ V.card

/-! ### Means and variances -/

/-- The mean of `f` under the weights `p`. -/
noncomputable def mean {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ := ∑ y, p y * f y

/-- The variance of `f` under the weights `p`. -/
noncomputable def var {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ y, p y * (f y - mean p f) ^ 2

/-- The number of chips on the sites of `I`; for heights `η` it is the sum of `η` over `I`. -/
def chips {n : ℕ} {V : Finset (Site d)} (I : Finset V) (x : V → Fin n) : ℝ :=
  ∑ i ∈ I, ((x i : ℕ) : ℝ)

/-- The average number of chips on `V`. -/
noncomputable def density {n : ℕ} {V : Finset (Site d)} (x : V → Fin n) : ℝ :=
  chips Finset.univ x / (V.card : ℝ)

/-! ### Theorem 1: every dimension (S l.429-446) -/

/-- **Part 1, uniqueness** (S l.446). On every nonempty `V` the driven chain of the groups has
exactly one stationary law. -/
def Uniqueness (q a d : ℕ) [NeZero d] : Prop :=
  ∀ V : Finset (Site d), V.Nonempty → ∃! p : Stable q a V → ℝ, IsStationary p

/-- **Part 2, the law** (S l.431-434). If `p` is stationary for the groups and `p0` for the cyclic
rule on `V`, then `p (q η + ξ) = p0 η / q ^ |V|`. -/
def Law (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d] : Prop :=
  ∀ (V : Finset (Site d)) (p : Stable q a V → ℝ) (p0 : Heights (cyc a ha) V → ℝ),
    IsStationary p → StoredChips.IsStationary p0 → IsProduct ha p0 p

/-- **Part 3, the variance** (S l.439-443). For every `I ⊆ V`, also the empty one, the variance of
the number of chips in `I` is `q ^ 2` times that of the cyclic rule, plus `(q ^ 2 - 1) / 12` times
the number of sites of `I`. -/
def Variance (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d] : Prop :=
  ∀ (V : Finset (Site d)) (p : Stable q a V → ℝ) (p0 : Heights (cyc a ha) V → ℝ),
    IsStationary p → StoredChips.IsStationary p0 → ∀ I : Finset V,
      var p (chips I) = (q : ℝ) ^ 2 * var p0 (chips I) + ((q : ℝ) ^ 2 - 1) / 12 * (I.card : ℝ)

/-- **Part 4, the mean** (S l.435). For every `δ > 0` there is `M` such that on every cube of side
`m ≥ M`, wherever it lies, the mean of the average number of chips is within `δ` of
`q ρ + (q - 1) / 2`. That `q ρ` is the density of the ball of the text is not claimed. -/
def Mean (q a d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (z : Site d) (m : ℕ), M ≤ m →
    ∀ p : Stable q a (cube z m) → ℝ, IsStationary p →
      |mean p density - ((q : ℝ) * ρ + ((q : ℝ) - 1) / 2)| ≤ δ

/-- **Theorem 1** (S l.429-446). For every `a ≥ 2` and `d ≥ 1` there is a number `ρ` with
`1 / 2 ≤ ρ ≤ a - 1`, at which the average height of the cyclic rule concentrates; this rule has
exactly one stationary law on every nonempty `V`, so parts 2 and 3 speak of a law `p0` that exists;
and the four parts hold for every `q ≥ 1`. `ρ` is the stationary density of the cyclic rule; that it
is the Poisson threshold of the text is not claimed. -/
def Theorem1 : Prop :=
  ∀ (a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d], ∃ ρ : ℝ,
    1 / 2 ≤ ρ ∧ ρ ≤ (a : ℝ) - 1 ∧ Concentration (cyc a ha) d ρ ∧
      StoredChips.ExistsUniqueStationary (cyc a ha) d ∧
      ∀ q : ℕ, 1 ≤ q → Uniqueness q a d ∧ Law q a ha d ∧ Variance q a ha d ∧ Mean q a d ρ

/-! ### Theorem 2: the line (S l.455, M l.67-71) -/

/-- The sites `1, ..., n` of the line. -/
def line (n : ℕ) : Finset (Site 1) := cube (fun _ => 1) n

/-- The sites of `line n` among `s, s + 1, ..., s + m - 1`. For `1 ≤ s` and `s + m ≤ n + 1` these
are `m` sites. -/
def interval (n : ℕ) (s : ℤ) (m : ℕ) : Finset (line n) :=
  Finset.univ.filter fun i => (i : Site 1) ∈ cube (fun _ => s) m

/-- The cyclic rule of `a` has variance at most `C m ^ (2 β)` on every interval of `m ≥ 1` sites of
every `{1, ..., n}`. -/
def CyclicLineBound (a : ℕ) (ha : 2 ≤ a) (β C : ℝ) : Prop :=
  ∀ (n m : ℕ) (s : ℤ), 1 ≤ m → 1 ≤ s → s + (m : ℤ) ≤ (n : ℤ) + 1 →
    ∀ p0 : Heights (cyc a ha) (line n) → ℝ, StoredChips.IsStationary p0 →
      var p0 (chips (interval n s m)) ≤ C * (m : ℝ) ^ (2 * β)

/-- For the groups, on every interval of `m ≥ 1` sites of every `{1, ..., n}`:
`0 ≤ Var (chips in I) - (q ^ 2 - 1) m / 12 ≤ q ^ 2 C m ^ (2 β)`. (M l.67-71) -/
def GroupLineBound (q a : ℕ) (β C : ℝ) : Prop :=
  ∀ (n m : ℕ) (s : ℤ), 1 ≤ m → 1 ≤ s → s + (m : ℤ) ≤ (n : ℤ) + 1 →
    ∀ p : Stable q a (line n) → ℝ, IsStationary p →
      0 ≤ var p (chips (interval n s m)) - ((q : ℝ) ^ 2 - 1) * (m : ℝ) / 12 ∧
      var p (chips (interval n s m)) - ((q : ℝ) ^ 2 - 1) * (m : ℝ) / 12
        ≤ (q : ℝ) ^ 2 * C * (m : ℝ) ^ (2 * β)

/-- **Theorem 2, part 1: the transfer**, for every `a ≥ 2`. This part **has a premise in its
statement**: it says that a variance bound for the cyclic rule passes to the groups. It does not say
that such a bound holds, and it is not a power saving for every `a`. (M l.67-71) -/
def Transfer : Prop :=
  ∀ (a : ℕ) (ha : 2 ≤ a) (β C : ℝ), CyclicLineBound a ha β C →
    ∀ q : ℕ, 1 ≤ q → GroupLineBound q a β C

/-- **Theorem 2, part 2: `a = 2`.** The power saving for every `q ≥ 1`. (S l.455 has `q = 2`.) -/
def PairLine : Prop :=
  ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ q : ℕ, 1 ≤ q → GroupLineBound q 2 β C

/-- **Theorem 2** (the line). -/
def Theorem2 : Prop := Transfer ∧ PairLine

end StoredChips.Groups
