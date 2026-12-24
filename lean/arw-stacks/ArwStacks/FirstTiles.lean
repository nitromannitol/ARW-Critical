/-
The subcubes in the middle of the cubes of a dyadic grid: inside each cube of side `2 ^ (n - j)`
of the cube of side `2 ^ n` there are `(2 ^ (κ - 2)) ^ d` disjoint subcubes of side
`2 ^ (n - j - κ)` which, together with their neighbours, lie in the middle half of the cube.
-/
import ArwStacks.FirstCut

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

namespace FirstTiles

variable {d : ℕ}

lemma mem_cube_iff {w : ℕ} {x : Site d} : x ∈ cube d w ↔ ∀ i, 0 ≤ x i ∧ x i < w := by
  simp [cube, Fintype.mem_piFinset]

lemma mem_shift_iff {w : ℕ} {z x : Site d} :
    x ∈ ArwDensity.shift d z (cube d w) ↔ ∀ i, 0 ≤ x i - z i ∧ x i - z i < w := by
  unfold ArwDensity.shift
  rw [Finset.mem_map_equiv, mem_cube_iff]
  simp [sub_eq_add_neg]

/-- A neighbour differs from the point by at most one in every coordinate. -/
lemma nbr_near (x : Site d) (a : Fin d × Bool) (i : Fin d) :
    x i - 1 ≤ nbr x a i ∧ nbr x a i ≤ x i + 1 := by
  obtain ⟨k, s⟩ := a
  by_cases h : i = k
  · subst h
    cases s <;> simp [nbr]; omega
  · simp [nbr, Function.update_of_ne h]

/-- A number lies in at most one of the blocks `[m a, m a + m)`. -/
lemma block_eq {m a b y : ℤ} (hm : 0 < m) (h1 : m * a ≤ y) (h2 : y < m * a + m)
    (h3 : m * b ≤ y) (h4 : y < m * b + m) : a = b := by
  have k1 : a < b + 1 := lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; omega) hm.le
  have k2 : b < a + 1 := lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; omega) hm.le
  omega

/-- A point whose offset from the corner `m k` of its cube of side `m = 8 R K` lies between
`3 R K - 1` and `5 R K` in every coordinate lies in the middle half of that cube and in the
large cube. -/
lemma good_point {R K J : ℕ} (hR : 1 ≤ R) (hK : 1 ≤ K) {k : Site d} (hk : k ∈ cube d J)
    {w : Site d}
    (hw : ∀ i, 3 * ((R : ℤ) * K) - 1 ≤ w i - ((R * (8 * K) : ℕ) : ℤ) * k i ∧
      w i - ((R * (8 * K) : ℕ) : ℤ) * k i ≤ 5 * ((R : ℤ) * K)) :
    w ∈ innerCube (fun i => ((R * (8 * K) : ℕ) : ℤ) * k i) (R * (8 * K)) 1 ∧
      w ∈ cube d (R * (8 * K) * J) := by
  have hm : ((R * (8 * K) : ℕ) : ℤ) = 8 * ((R : ℤ) * K) := by push_cast; ring
  have hRK : (1 : ℤ) ≤ (R : ℤ) * K := by
    have : 1 ≤ R * K := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  unfold innerCube
  rw [Set.mem_ofPred_eq, mem_shift_iff, mem_cube_iff]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩ <;> beta_reduce
  · have := hw i
    rw [hm] at this ⊢
    constructor <;> linarith
  · have := hw i
    rw [hm] at this ⊢
    rw [pow_one]
    have : |2 * (w i - 8 * ((R : ℤ) * K) * k i) - (8 * ((R : ℤ) * K) - 1)|
        ≤ 4 * ((R : ℤ) * K) := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · have h1 := hw i
    have h2 := mem_cube_iff.1 hk i
    have h3 : (0 : ℤ) ≤ ((R * (8 * K) : ℕ) : ℤ) * k i := mul_nonneg (by positivity) h2.1
    have h4 : ((R * (8 * K) : ℕ) : ℤ) * (k i + 1) ≤ ((R * (8 * K) : ℕ) : ℤ) * (J : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have h5 : ((R * (8 * K) * J : ℕ) : ℤ) = ((R * (8 * K) : ℕ) : ℤ) * (J : ℤ) := by push_cast; ring
    rw [h5]
    rw [hm] at h1 h3 h4 ⊢
    constructor <;> nlinarith

/-- The corner `M k + R t` of a subcube, with `M = 8 R K`. -/
def corner (R K : ℕ) (k : Site d) (t : Fin d → ℕ) : Site d :=
  fun i => ((R * (8 * K) : ℕ) : ℤ) * k i + (R : ℤ) * (t i : ℤ)

/-- The construction with `M = 8 R K`: the corners are `M k + R t` where every coordinate of `t`
runs through the `2 K` integers from `3 K` on. -/
theorem core (d R K J : ℕ) (hR : 1 ≤ R) (hK : 1 ≤ K) :
    ∃ Z : Site d → Finset (Site d),
      (∀ k ∈ cube d J, (Z k).card = (2 * K) ^ d) ∧
      (∀ k ∈ cube d J, ∀ k' ∈ cube d J, k ≠ k' → Disjoint (Z k) (Z k')) ∧
      (∀ k ∈ cube d J, ∀ z ∈ Z k,
        ArwDensity.shift d z (cube d R) ⊆ cube d (R * (8 * K) * J) ∧
        ∀ x ∈ ArwDensity.shift d z (cube d R),
          x ∈ innerCube (fun i => ((R * (8 * K) : ℕ) : ℤ) * k i) (R * (8 * K)) 1 ∧
          ∀ a, nbr x a ∈ innerCube (fun i => ((R * (8 * K) : ℕ) : ℤ) * k i) (R * (8 * K)) 1 ∧
            nbr x a ∈ cube d (R * (8 * K) * J)) ∧
      ∀ k ∈ cube d J, ∀ k' ∈ cube d J, ∀ z ∈ Z k, ∀ z' ∈ Z k', z ≠ z' →
        Disjoint (ArwDensity.shift d z (cube d R)) (ArwDensity.shift d z' (cube d R)) := by
  have hR0 : (0 : ℤ) < R := by omega
  have hRK : (1 : ℤ) ≤ (R : ℤ) * K := by
    have : 1 ≤ R * K := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  have hm : ((R * (8 * K) : ℕ) : ℤ) = 8 * ((R : ℤ) * K) := by push_cast; ring
  -- The coordinates of `t` give offsets `R t` between `3 R K` and `5 R K - R`.
  have hT : ∀ t ∈ Fintype.piFinset (fun _ : Fin d => Finset.Ico (3 * K) (5 * K)), ∀ i,
      3 * ((R : ℤ) * K) ≤ (R : ℤ) * t i ∧ (R : ℤ) * t i + R ≤ 5 * ((R : ℤ) * K) := by
    intro t ht i
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 ht i)
    constructor
    · have : (R : ℤ) * (3 * K) ≤ R * t i := mul_le_mul_of_nonneg_left (by omega) hR0.le
      linarith
    · have : (R : ℤ) * (t i + 1) ≤ R * (5 * K) := mul_le_mul_of_nonneg_left (by omega) hR0.le
      linarith
  have hf : ∀ (k : Site d) (t : Fin d → ℕ) i,
      corner R K k t i = (R : ℤ) * (8 * K * k i + t i) := by
    intro k t i
    simp only [corner]
    push_cast
    ring
  refine ⟨fun k => (Fintype.piFinset fun _ : Fin d => Finset.Ico (3 * K) (5 * K)).image
    (corner R K k), ?_, ?_, ?_, ?_⟩
  · intro k _
    have hinj : Function.Injective (corner R K k) := by
      intro t t' h
      funext i
      have e := congrFun h i
      simp only [corner] at e
      have e2 : (R : ℤ) * t i = R * t' i := by linarith
      exact_mod_cast mul_left_cancel₀ hR0.ne' e2
    rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset_const, Nat.card_Ico]
    congr 1
    omega
  · intro k _ k' _ hkk
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t', ht', e⟩ := Finset.mem_image.1 hz'
    apply hkk
    funext i
    have e := congrFun e i
    have a := hT t ht i
    have b := hT t' ht' i
    simp only [corner] at e
    rw [hm] at e
    exact block_eq (m := 8 * ((R : ℤ) * K))
      (y := 8 * ((R : ℤ) * K) * k i + R * t i) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · intro k hk z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    have key : ∀ x ∈ ArwDensity.shift d (corner R K k t) (cube d R), ∀ w : Site d,
        (∀ i, x i - 1 ≤ w i ∧ w i ≤ x i + 1) →
        w ∈ innerCube (fun i => ((R * (8 * K) : ℕ) : ℤ) * k i) (R * (8 * K)) 1 ∧
          w ∈ cube d (R * (8 * K) * J) := by
      intro x hx w hw
      refine good_point hR hK hk fun i => ?_
      have a := hT t ht i
      have b := mem_shift_iff.1 hx i
      have c := hw i
      simp only [corner] at b
      constructor <;> linarith
    refine ⟨fun x hx => (key x hx x fun i => ⟨by linarith, by linarith⟩).2, fun x hx =>
      ⟨(key x hx x fun i => ⟨by linarith, by linarith⟩).1, fun a => key x hx (nbr x a)
        (nbr_near x a)⟩⟩
  · intro k _ k' _ z hz z' hz' hne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hz'
    rw [Finset.disjoint_left]
    intro x hx hx'
    apply hne
    funext i
    have a := mem_shift_iff.1 hx i
    have b := mem_shift_iff.1 hx' i
    simp only [hf] at a b ⊢
    rw [block_eq hR0 (a := 8 * (K : ℤ) * k i + t i) (b := 8 * (K : ℤ) * k' i + t' i)
      (y := x i) (by linarith) (by linarith) (by linarith) (by linarith)]

end FirstTiles

open FirstTiles in
/-- Inside each cube of side `2 ^ (n - j)` of the dyadic grid of the cube of side `2 ^ n` there
are `(2 ^ (κ - 2)) ^ d` pairwise disjoint subcubes of side `2 ^ (n - j - κ)` which, with their
neighbours, lie in the middle half of that cube. -/
theorem Tiles_of : Tiles := by
  intro d n j κ hκ hjn
  have hM : 2 ^ (n - j) = 2 ^ (n - j - κ) * (8 * 2 ^ (κ - 3)) := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, ← pow_add]
    congr 1
    omega
  have hN : 2 ^ n = 2 ^ (n - j - κ) * (8 * 2 ^ (κ - 3)) * 2 ^ j := by
    rw [← hM, ← pow_add]
    congr 1
    omega
  have hC : 2 ^ (κ - 2) = 2 * 2 ^ (κ - 3) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hM, hN, hC]
  exact core d _ _ _ Nat.one_le_two_pow Nat.one_le_two_pow

end Fi

end ArwStacks
