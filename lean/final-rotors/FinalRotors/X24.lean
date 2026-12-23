/-
Symmetry in final rotors, o(n): the four lines around a square.

The function `w` of the last passage between windows is `wOf u v` (Interfaces.lean). The unit changes from the
label `k0` to `k0 + e_j`, `j = 0, 1`, are cycles of the torus of winding `-e_j`; their lifts are the two
perpendicular families of lines. What `wPassage` gives on them is `PassAgree`.

The statements:
  `cycleLine`   a lifted cycle is a periodic simple path, at bounded distance from a straight line
  `lineSides`   such a path has two sides
  `linesMeet`   two of them with transverse periods share an edge or cross
  `fourLines`   the choice of four lines around the square
  `unitPass`    the zero sum at a site of a unit change gives `PassAgree`
The two theorems at the end are complete: `facesOfLines` follows from the first four, and with `eq_of_faces`
(X1.lean) this gives `v = u + 4k` on the square.

`w` is `k` on the four lines only where the currents agree and there is no stack loss; the premises say this
as `PassAgree` and as the agreement of `wOf` at the two ends of an edge, both on the window. The cycles
themselves are `TorusFields.unit_E`, and `ShortCycle` for them is `UniformRefs.cycle_E`.
-/
import FinalRotors.Interfaces
import FinalRotors.X1

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

/-! ### Periodic simple paths -/

/-- A two-sided simple path of the lattice that repeats after `len` steps, moved by `p`. -/
structure LatticeLine where
  X : ℤ → Z2
  D : ℤ → Fin 4
  len : ℕ
  p : Z2
  pos : 0 < len
  p_ne : p ≠ 0
  next : ∀ n, X (n + 1) = X n + step (D n)
  per : ∀ n, X (n + len) = X n + p
  inj : Function.Injective X

/-- The edge leaving `x` in direction `d` is an edge of the line, in either sense. -/
def LatticeLine.OnEdge (L : LatticeLine) (x : Z2) (d : Fin 4) : Prop :=
  ∃ n, (x = L.X n ∧ d = L.D n) ∨ (x = L.X (n + 1) ∧ d = L.D n + 2)

/-- The signed distance of `f` from the straight line through `L.X 0` along the period. -/
noncomputable def LatticeLine.off (L : LatticeLine) (f : Z2) : ℝ :=
  (toC (f - L.X 0) * (starRingEnd ℂ) (toC L.p)).im / ‖toC L.p‖

/-- The line stays within `M` of the point that moves uniformly by `p` in `len` steps. -/
def LatticeLine.Near (L : LatticeLine) (M : ℝ) : Prop :=
  ∀ n : ℤ, ‖toC (L.X n - L.X 0) - (((n : ℝ) / L.len : ℝ) : ℂ) * toC L.p‖ ≤ M

/-- Positive when the two periods are not parallel. -/
def det2 (a b : Z2) : ℤ := a 0 * b 1 - a 1 * b 0

/-! ### Lifted cycles -/

/-- The lift through the translate `z` of a unit-change cycle. The last clause reads every time of the
line as a time of the cycle, as `PassAgree` needs it. -/
def cycleLine : Prop :=
  ∀ (q h : Z2) (c : TorusCycle q h) (z : Z2) (C : ℝ), q ≠ 0 → h ≠ 0 → ShortCycle C c →
    ∃ L : LatticeLine, L.p = mulG q h ∧ L.X 0 = c.x 0 + mulG q z ∧ L.Near (C * ‖toC q‖ + ‖toC (mulG q h)‖) ∧
      ∀ m : ℤ, ∃ (n : ℕ) (z' : Z2), L.X (m + 1) = c.x (n + 1) + mulG q z' ∧ L.D m = c.d n ∧ L.D (m + 1) = c.d (n + 1)

/-! ### The two sides of a line -/

/-- A periodic simple path has two sides: a value on the faces that changes exactly across the edges of
the path and differs between the two half planes far from it. (The number of edges of the path on a ray from
the face, modulo two, is such a value.) -/
def lineSides : Prop :=
  ∀ L : LatticeLine, ∃ s : Z2 → ZMod 2,
    (∀ x d, s (Loop.face x d) = s (Loop.face x (d - 1)) ↔ ¬ L.OnEdge x d) ∧
    ∀ M : ℝ, L.Near M → ∀ f g : Z2, M + 2 < L.off f → L.off g < -(M + 2) → s f ≠ s g

/-! ### Two transverse lines meet -/

/-- The two paths share the edge number `n` of `P` and `m` of `Q`, or both go straight through a common vertex,
perpendicular to each other. -/
def MeetAt (P Q : LatticeLine) (n m : ℤ) : Prop :=
  (P.X n = Q.X m ∧ P.D n = Q.D m) ∨
  (P.X n = Q.X (m + 1) ∧ P.D n = Q.D m + 2) ∨
  (P.X (n + 1) = Q.X (m + 1) ∧ P.D (n + 1) = P.D n ∧ Q.D (m + 1) = Q.D m ∧ (Q.D m = P.D n + 1 ∨ Q.D m = P.D n + 3))

/-- Merely touching at a vertex does not move a line across another one; hence two transverse lines
either have an edge in common or cross. -/
def linesMeet : Prop :=
  ∀ P Q : LatticeLine, det2 P.p Q.p ≠ 0 → ∃ n m, MeetAt P Q n m

/-! ### The four lines -/

/-- The square of radius `K |q|` about `x`, in the supremum norm. -/
def win (K : ℝ) (q x : Z2) : Set Z2 := {y | ∀ i, |(y i : ℝ) - x i| ≤ K * ‖toC q‖}

/-- The faces at the sites of the square of radius `|q|`. -/
def sqFaces (q x : Z2) : Set Z2 := {f | ∃ y ∈ win 1 q x, ∃ d, f = Loop.face y d}

/-- One step between two faces across an edge that is on none of the four lines. -/
def FaceStep (L : Fin 2 → Bool → LatticeLine) (f g : Z2) : Prop :=
  ∃ x d, (∀ j b, ¬ (L j b).OnEdge x d) ∧
    ((f = Loop.face x d ∧ g = Loop.face x (d - 1)) ∨ (g = Loop.face x d ∧ f = Loop.face x (d - 1)))

/-- The faces reached from the square without crossing the four lines. -/
def inside (L : Fin 2 → Bool → LatticeLine) (q x : Z2) : Set Z2 :=
  {g | ∃ f ∈ sqFaces q x, Relation.ReflTransGen (FaceStep L) f g}

/-- Two lines of each family such that: the faces reached from the square stay in the square
of radius `K |q|`; so do the common vertices of two perpendicular lines; and on each line all visits to that
square lie on one arc that stays in the square of radius `K' |q|`. -/
def fourLines : Prop :=
  ∀ C : ℝ, ∃ K K' : ℝ, 1 ≤ K ∧ K ≤ K' ∧ ∀ q x : Z2, 5 ≤ ‖toC q‖ →
    ∀ c : ∀ j : Fin 2, TorusCycle q (-unitStep j), (∀ j, ShortCycle C (c j)) →
    ∃ L : Fin 2 → Bool → LatticeLine,
      (∀ j b (m : ℤ), ∃ (n : ℕ) (z : Z2), (L j b).X (m + 1) = (c j).x (n + 1) + mulG q z ∧
        (L j b).D m = (c j).d n ∧ (L j b).D (m + 1) = (c j).d (n + 1)) ∧
      (∀ b b', det2 (L 0 b).p (L 1 b').p ≠ 0) ∧
      (∀ f ∈ inside L q x, ∀ i, |(f i : ℝ) - x i| ≤ K * ‖toC q‖ - 1) ∧
      (∀ b b' n m, (L 0 b).X n = (L 1 b').X m → (L 0 b).X n ∈ win K q x) ∧
      (∀ j b, ∃ a e : ℤ, (∀ n, a ≤ n → n ≤ e → (L j b).X n ∈ win K' q x) ∧
        ∀ n, (L j b).X n ∈ win K q x → a < n ∧ n < e)

/-! ### The passages on a unit change -/

/-- The sum is the conclusion of `wPassage` for the labels `k` and `k + e_j`, and the
identity is the one of `TorusFields.unit_E`. -/
def unitPass : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m) (k : Z2) (j : Fin 2) (c : TorusCycle q (-unitStep j)),
    (∀ i x, T.E0 (k + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x
      - T.E0 k i x = c.flow i x) →
    ∀ (ζ : ℂ) (W : Set Z2) (w : Z2 → Fin 4 → ℤ),
      (∀ y ∈ W, ∑ d : Fin 4, (stepVal (T.E ζ (k + unitStep j)) y d - stepVal (T.E ζ k) y d) * (w y d : ℝ) = 0) →
      PassAgree W w c

/-! ### The step -/

/-- The premises that `eq_of_faces` takes, on the window `R = win K q x`. -/
def facesOfLines : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, 1 ≤ K ∧ ∀ q x : Z2, 5 ≤ ‖toC q‖ →
    ∀ c : ∀ j : Fin 2, TorusCycle q (-unitStep j), (∀ j, ShortCycle C (c j)) → ∀ u v : Z2 → ℤ,
    (∀ y ∈ win K q x, ∀ d, y + step d ∈ win K q x → wOf u v y d = wOf u v (y + step d) (d + 2)) →
    (∀ j, PassAgree (win K q x) (wOf u v) (c j)) →
    ∃ (S : Finset Z2) (k : ℤ),
      (∀ y ∈ win 1 q x, ∀ d, Loop.face y d ∈ S) ∧ (∀ y d, Loop.face y d ∈ S → y ∈ win K q x) ∧
      (∀ y ∈ win K q x, ∀ d, y + step d ∈ win K q x → ¬ (Loop.face y d ∈ S ↔ Loop.face y (d - 1) ∈ S) →
        wOf u v y d = k)

/-- `v - u` is the constant `4 k` on the square. -/
def squareShift : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, 1 ≤ K ∧ ∀ q x : Z2, 5 ≤ ‖toC q‖ →
    ∀ c : ∀ j : Fin 2, TorusCycle q (-unitStep j), (∀ j, ShortCycle C (c j)) → ∀ u v : Z2 → ℤ,
    (∀ y ∈ win K q x, u y ≤ v y ∧ v y ≤ u y + 4) →
    (∀ y ∈ win K q x, ∀ d, y + step d ∈ win K q x → wOf u v y d = wOf u v (y + step d) (d + 2)) →
    (∀ j, PassAgree (win K q x) (wOf u v) (c j)) →
    AcyclicOn u (win K q x) → AcyclicOn v (win K q x) →
    ∃ k : ℤ, ∀ y ∈ win 1 q x, v y = u y + 4 * k

/-! ### The derivations -/

/-- Both level sets of `w` around a vertex are cyclic intervals: opposite pairs cannot differ. -/
theorem wOf_cross (u v : Z2 → ℤ) (y : Z2) (h02 : wOf u v y 0 = wOf u v y 2) (h13 : wOf u v y 1 = wOf u v y 3) :
    wOf u v y 0 = wOf u v y 1 := by
  unfold wOf dep at *
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  omega

theorem facesOfLines_of (hlift : cycleLine) (hsides : lineSides) (hmeet : lineSides → linesMeet)
    (hfour : cycleLine → lineSides → fourLines) : facesOfLines := by
  intro C
  obtain ⟨K, K', hK, hKK, H⟩ := hfour hlift hsides C
  refine ⟨K', hK.trans hKK, fun q x hq c hc u v hcons hpass => ?_⟩
  obtain ⟨L, hcyc, hdet, hin, hcommon, harc⟩ := H q x hq c hc
  have hsub : win K q x ⊆ win K' q x := fun y hy i =>
    (hy i).trans (mul_le_mul_of_nonneg_right hKK (norm_nonneg _))
  -- the faces reached from the square form a finite set
  have hfin : (inside L q x).Finite := by
    set N : ℤ := ⌈K * ‖toC q‖⌉ with hN
    refine (Set.finite_Icc (x - fun _ => N) (x + fun _ => N)).subset fun f hf => ?_
    have key : ∀ i, -N ≤ f i - x i ∧ f i - x i ≤ N := by
      intro i
      have h1 := hin f hf i
      have h2 : K * ‖toC q‖ ≤ (N : ℝ) := Int.le_ceil _
      have h3 : |(f i : ℝ) - x i| ≤ (N : ℝ) := by linarith
      rw [abs_le] at h3
      exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (key i).1; simp only [Pi.sub_apply]; omega
    · have := (key i).2; simp only [Pi.add_apply]; omega
  set S : Finset Z2 := hfin.toFinset with hS
  have memS : ∀ f, f ∈ S ↔ f ∈ inside L q x := fun f => hfin.mem_toFinset
  have hbox : ∀ y d, Loop.face y d ∈ S → y ∈ win K q x := by
    intro y d hy i
    have h1 := hin _ ((memS _).1 hy) i
    have h2 : (Loop.face y d) i = y i ∨ (Loop.face y d) i = y i - 1 := by
      unfold Loop.face
      fin_cases d <;> fin_cases i <;> simp
    rw [abs_le] at h1 ⊢
    rcases h2 with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> constructor <;> linarith [h1.1, h1.2]
  -- `w` is constant along the arc of each line
  have along : ∀ j b (a e : ℤ), (∀ n, a ≤ n → n ≤ e → (L j b).X n ∈ win K' q x) →
      ∀ m, a ≤ m → m < e → wOf u v ((L j b).X m) ((L j b).D m) = wOf u v ((L j b).X a) ((L j b).D a) := by
    intro j b a e hW m ham
    induction m, ham using Int.leInduction with
    | base => intro _; rfl
    | succ m ham ih =>
      intro hme
      rw [← ih (by omega)]
      have hX0 := hW m ham (by omega)
      have hX1 := hW (m + 1) (by omega) (by omega)
      have hnext := (L j b).next m
      have h1 := hcons _ hX0 ((L j b).D m) (hnext ▸ hX1)
      rw [← hnext] at h1
      obtain ⟨n, z, hx, hd0, hd1⟩ := hcyc j b m
      have h2 := hpass j n z (hx ▸ hX1)
      rw [← hx, ← hd0, ← hd1] at h2
      rw [h1, h2]
  choose a e hW hvis using harc
  -- the value of a line
  set val : Fin 2 → Bool → ℤ := fun j b => wOf u v ((L j b).X (a j b)) ((L j b).D (a j b)) with hval
  have atEdge : ∀ j b m, a j b ≤ m → m < e j b → wOf u v ((L j b).X m) ((L j b).D m) = val j b :=
    fun j b m h1 h2 => along j b _ _ (hW j b) m h1 h2
  -- two perpendicular lines have the same value
  have same : ∀ b b', val 0 b = val 1 b' := by
    intro b b'
    obtain ⟨n, m, h⟩ := hmeet hsides (L 0 b) (L 1 b') (hdet b b')
    rcases h with ⟨hX, hD⟩ | ⟨hX, hD⟩ | ⟨hX, hP, hQ, hperp⟩
    · have hv := hcommon b b' n m hX
      have h0 := hvis 0 b n hv
      have h1 := hvis 1 b' m (hX ▸ hv)
      rw [← atEdge 0 b n h0.1.le h0.2, ← atEdge 1 b' m h1.1.le h1.2, hX, hD]
    · have hv := hcommon b b' n (m + 1) hX
      have h0 := hvis 0 b n hv
      have h1 := hvis 1 b' (m + 1) (hX ▸ hv)
      have hm : a 1 b' ≤ m ∧ m < e 1 b' := ⟨by omega, by omega⟩
      rw [← atEdge 0 b n h0.1.le h0.2, ← atEdge 1 b' m hm.1 hm.2]
      have hQ0 : (L 1 b').X m ∈ win K' q x := hW 1 b' m hm.1 hm.2.le
      have hQ1 : (L 1 b').X (m + 1) ∈ win K' q x := hW 1 b' (m + 1) (by omega) h1.2.le
      have hnext := (L 1 b').next m
      have h2 := hcons _ hQ0 ((L 1 b').D m) (hnext ▸ hQ1)
      rw [← hnext] at h2
      rw [hX, hD, ← h2]
    · have hv := hcommon b b' (n + 1) (m + 1) hX
      have h0 := hvis 0 b (n + 1) hv
      have h1 := hvis 1 b' (m + 1) (hX ▸ hv)
      -- at the crossing, each line takes its value on both of its edges
      have straight : ∀ j b (k : ℤ), a j b ≤ k → k + 1 < e j b → (L j b).D (k + 1) = (L j b).D k →
          wOf u v ((L j b).X (k + 1)) ((L j b).D k) = val j b ∧
          wOf u v ((L j b).X (k + 1)) ((L j b).D k + 2) = val j b := by
        intro j b k hk1 hk2 hst
        have hX0 : (L j b).X k ∈ win K' q x := hW j b k hk1 (by omega)
        have hX1 : (L j b).X (k + 1) ∈ win K' q x := hW j b (k + 1) (by omega) hk2.le
        have hnext := (L j b).next k
        have h1 := hcons _ hX0 ((L j b).D k) (hnext ▸ hX1)
        rw [← hnext] at h1
        have h2 := atEdge j b (k + 1) (by omega) hk2
        rw [hst] at h2
        have h3 := atEdge j b k hk1 (by omega)
        exact ⟨h2, h1 ▸ h3⟩
      have sP := straight 0 b n (by omega) h0.2 hP
      have sQ := straight 1 b' m (by omega) h1.2 hQ
      rw [← hX] at sQ
      have opp : ∀ (y : Z2) (d d' : Fin 4) (α β : ℤ), (d' = d + 1 ∨ d' = d + 3) →
          wOf u v y d = α → wOf u v y (d + 2) = α → wOf u v y d' = β → wOf u v y (d' + 2) = β → α = β := by
        intro y d d' α β hdd h1 h2 h3 h4
        have cross := wOf_cross u v y
        have e4 : (4 : Fin 4) = 0 := rfl
        have e5 : (5 : Fin 4) = 1 := rfl
        rcases hdd with rfl | rfl <;> fin_cases d <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at h1 h2 h3 h4 <;>
          first
            | (have := cross (h1.trans h2.symm) (h3.trans h4.symm); omega)
            | (have := cross (h1.trans h2.symm) (h4.trans h3.symm); omega)
            | (have := cross (h2.trans h1.symm) (h3.trans h4.symm); omega)
            | (have := cross (h2.trans h1.symm) (h4.trans h3.symm); omega)
            | (have := cross (h3.trans h4.symm) (h1.trans h2.symm); omega)
            | (have := cross (h3.trans h4.symm) (h2.trans h1.symm); omega)
            | (have := cross (h4.trans h3.symm) (h1.trans h2.symm); omega)
            | (have := cross (h4.trans h3.symm) (h2.trans h1.symm); omega)
      exact opp _ _ _ _ _ hperp sP.1 sP.2 sQ.1 sQ.2
  have all : ∀ j b, val j b = val 0 true := by
    intro j b
    fin_cases j
    · show val 0 b = val 0 true
      rw [same b true, ← same true true]
    · show val 1 b = val 0 true
      rw [← same true b]
  refine ⟨S, val 0 true, ?_, fun y d h => hsub (hbox y d h), ?_⟩
  · intro y hy d
    exact (memS _).2 ⟨_, ⟨y, hy, d, rfl⟩, Relation.ReflTransGen.refl⟩
  · intro y hy d hyd hne
    -- an edge between `S` and its complement is on one of the lines
    have online : ∃ j b, (L j b).OnEdge y d := by
      by_contra hcon
      push Not at hcon
      refine hne ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨f, hf, hr⟩ := (memS _).1 h
        exact (memS _).2 ⟨f, hf, hr.tail ⟨y, d, hcon, Or.inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨f, hf, hr⟩ := (memS _).1 h
        exact (memS _).2 ⟨f, hf, hr.tail ⟨y, d, hcon, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hyK : y ∈ win K q x := by
      by_cases h : Loop.face y d ∈ S
      · exact hbox y d h
      · have h' : Loop.face y (d - 1) ∈ S := by
          by_contra h'
          exact hne (iff_of_false h h')
        exact hbox y (d - 1) h'
    obtain ⟨j, b, n, h⟩ := online
    rw [← all j b]
    rcases h with ⟨hy1, hd⟩ | ⟨hy1, hd⟩
    · have h0 := hvis j b n (hy1 ▸ hyK)
      rw [hy1, hd]
      exact atEdge j b n h0.1.le h0.2
    · have h0 := hvis j b (n + 1) (hy1 ▸ hyK)
      have hn : a j b ≤ n ∧ n < e j b := ⟨by omega, by omega⟩
      have hX0 : (L j b).X n ∈ win K' q x := hW j b n hn.1 hn.2.le
      have hX1 : (L j b).X (n + 1) ∈ win K' q x := hW j b (n + 1) (by omega) h0.2.le
      have hnext := (L j b).next n
      have h1 := hcons _ hX0 ((L j b).D n) (hnext ▸ hX1)
      rw [← hnext] at h1
      rw [hy1, hd, ← h1]
      exact atEdge j b n hn.1 hn.2

theorem squareShift_of (hfaces : facesOfLines) (h25 : eq_of_faces) : squareShift := by
  intro C
  obtain ⟨K, hK, H⟩ := hfaces C
  refine ⟨K, hK, fun q x hq c hc u v huv hcons hpass hau hav => ?_⟩
  obtain ⟨S, k, hsq, hbox, hbd⟩ := H q x hq c hc u v hcons hpass
  exact ⟨k, fun y hy => h25 u v (win K q x) k S hbox huv hcons hau hav hbd y (hsq y hy)⟩

end FinalRotors

#print axioms FinalRotors.facesOfLines_of
#print axioms FinalRotors.squareShift_of
